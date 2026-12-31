//! cos and sin of many numbers at a few hundred bits, as numerical
//! integration asks for them.
//!
//! mpmath works out fixed-point values with some bits more than asked for
//! and rounds them. Their last bits depend on every step it takes, but the
//! rounded result hardly ever does. So [`cos_sin`] takes a shorter way to the
//! same number, with tables of angles, and adds how far mpmath's values can
//! be from its own. If both ends of that interval round to the same number,
//! that is mpmath's result, too. If not, the caller goes mpmath's way.
//!
//! Numbers are fractions of `N` words, the lowest first. A "unit" is the
//! last bit of these; an "ulp" is the last bit of mpmath's fixed-point
//! numbers, and at least 2**16 units.

use std::cell::RefCell;

use rsympy_num::Int;
use rsympy_num::limbs::{fraction, from_words};

use crate::constants::{pi_fixed, pi_raw, pi_ready};
use crate::elefun::{cos_sin_basecase, cos_sin_series, small_sums};
use crate::mpf::{Mpf, Rnd, from_man_exp, from_rational};

/// Angles `i/64` below pi/2.
const COARSE: usize = 101;
/// Angles `i/4096` below 1/64.
const FINE: usize = 64;
/// How often a precision is asked for before the tables are worth it.
const USES: u32 = 24;
/// `1/k!` is kept for `k` below.
const TERMS: usize = 96;
/// The precision above which mpmath takes another series.
const OTHER_SERIES: i64 = 400;
/// The first word of the fraction of pi/2.
const PI2: u64 = 0x921f_b544_42d1_8469;
/// The bits of a unit in an ulp, at least.
const GUARD: i64 = 16;

/// An angle: whether it is known, its sine and its cosine (of the fine ones 1
/// minus the cosine).
struct Angles {
    known: u128,
    words: Vec<u64>,
}

/// What does not depend on the argument, for one `N`.
struct Table {
    /// The fraction of pi/2.
    pi2: Vec<u64>,
    /// `1/k!` from `k = 2` on.
    inverse: Vec<u64>,
    coarse: Angles,
    fine: Angles,
    /// The last argument and precision with what came out: an integrand often
    /// has several functions of the same number.
    last: Option<(Int, i64, i64)>,
    last_words: Vec<u64>,
    last_quadrant: u8,
}

/// How often a size was used, and its table.
type Slot = (u32, Option<Box<Table>>);

thread_local! {
    static TABLES: RefCell<[Slot; 25]> = const { RefCell::new([const { (0, None) }; 25]) };
}

/// The least and the most that a value of mpmath can be: the same if it is
/// known. In halves, as a value can be 1, or more by its error.
type Range<const N: usize> = [[u64; N]; 2];

/// cos and sin of the angle in its quadrant.
struct Near<const N: usize> {
    cos: Range<N>,
    sin: Range<N>,
    /// The multiple of pi/2 that was taken away, modulo 4.
    quadrant: u8,
}

/// Which functions are asked for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Ask {
    CosSin,
    Cos,
    Sin,
    Tan,
}

/// The cosine and the sine (or only one that is asked for, or the tangent,
/// twice) of `±man * 2**exp`, a number of magnitude `mag` that is neither zero
/// nor very small. `wp`: the precision that `mpf_cos_sin` starts with.
pub(crate) fn cos_sin(
    x: (&Int, i64, bool),
    mag: i64,
    wp: i64,
    (prec, rnd): (i64, Rnd),
    ask: Ask,
) -> Option<(Mpf, Mpf)> {
    if mag > 6 {
        return None;
    }
    // With the 20 bits that `mod_pi2` adds. Close to a multiple of pi/2 it
    // adds more, and only then the number itself tells.
    let mut bits = if mag > 0 { wp + 20 } else { wp - mag } + GUARD;
    loop {
        let answer = match u64::try_from(bits).ok()?.div_ceil(64) {
            0..=2 => by_words::<2>(x, mag, wp, (prec, rnd), ask),
            3 => by_words::<3>(x, mag, wp, (prec, rnd), ask),
            4 => by_words::<4>(x, mag, wp, (prec, rnd), ask),
            5..=6 => by_words::<6>(x, mag, wp, (prec, rnd), ask),
            7..=8 => by_words::<8>(x, mag, wp, (prec, rnd), ask),
            9..=12 => by_words::<12>(x, mag, wp, (prec, rnd), ask),
            // (from 1500 bits on mpmath's series is another one)
            13..=23 => by_words::<24>(x, mag, wp, (prec, rnd), ask),
            _ => Err(None),
        };
        match answer {
            Ok(pair) => return Some(pair),
            Err(Some(more)) if more > bits => bits = more,
            Err(_) => return None,
        }
    }
}

/// The error is the number of bits that would be enough, if there is one.
type OrBits<T> = Result<T, Option<i64>>;

fn by_words<const N: usize>(
    (man, exp, negative): (&Int, i64, bool),
    mag: i64,
    wp: i64,
    (prec, rnd): (i64, Rnd),
    ask: Ask,
) -> OrBits<(Mpf, Mpf)> {
    let near = TABLES.with_borrow_mut(|tables| {
        let (uses, table) = &mut tables[N];
        if *uses < USES {
            *uses += 1;
            return Err(None);
        }
        let table = table.get_or_insert_with(|| Box::new(Table::new::<N>()));
        if let Some((m, e, w)) = &table.last
            && (*e, *w) == (exp, wp)
            && m == man
        {
            let words = |i: usize| std::array::from_fn(|j| table.last_words[i * N + j]);
            return Ok(Near {
                cos: [words(0), words(1)],
                sin: [words(2), words(3)],
                quadrant: table.last_quadrant,
            });
        }
        let near = near::<N>(table, man, exp, mag, wp)?;
        table.last_words.clear();
        for words in near.cos.iter().chain(&near.sin) {
            table.last_words.extend(words);
        }
        table.last = Some((man.clone(), exp, wp));
        table.last_quadrant = near.quadrant;
        Ok(near)
    })?;
    let Near { cos, sin, quadrant } = near;
    let (cos, sin) = if quadrant & 1 == 1 {
        (sin, cos)
    } else {
        (cos, sin)
    };
    // (cos of the angle in its quadrant, -sin, -cos, sin and so on)
    let cos_negative = quadrant == 1 || quadrant == 2;
    let sin_negative = (quadrant >= 2) != negative;
    let one = |[low, high]: &Range<N>, negative: bool| {
        let rounded = |v: &[u64; N]| {
            let n = whole(v);
            let n = if negative { -n } else { n };
            from_man_exp(&n, 1 - 64 * N as i64, prec, rnd)
        };
        let v = rounded(low);
        (low == high || same_rounded(low, high, prec) || rounded(high) == v).then_some(v)
    };
    let pair = || match ask {
        Ask::CosSin => Some((one(&cos, cos_negative)?, one(&sin, sin_negative)?)),
        Ask::Cos => {
            let v = one(&cos, cos_negative)?;
            Some((v.clone(), v))
        }
        Ask::Sin => {
            let v = one(&sin, sin_negative)?;
            Some((v.clone(), v))
        }
        Ask::Tan => {
            let negative = sin_negative != cos_negative;
            let signed = |n: Int| if negative { -n } else { n };
            if cos[0] == cos[1] && sin[0] == sin[1] {
                let v = from_rational(&signed(whole(&sin[0])), &whole(&cos[0]), prec, rnd).ok()?;
                return Some((v.clone(), v));
            }
            // The quotient to 32 bits more, rounded down. They tell whether
            // another one in the range could round differently.
            const MORE: i64 = 32;
            let all = prec.checked_add(MORE)?;
            let width = |[low, high]: &Range<N>| {
                let mut width = *high;
                subtract(&mut width, low);
                // (infinite if it can be 0)
                size(&width) / size(low)
            };
            let ratio = width(&sin) + width(&cos);
            let off = ratio * 2f64.powi(i32::try_from(all).ok()?) * 1.01 + 2.0;
            let (sin, cos) = (&sin[0], &cos[0]);
            let q = from_rational(&whole(sin), &whole(cos), all, Rnd::Down).ok()?;
            let below = (1u64 << (MORE - 1)) - 1;
            let zeros = u32::try_from(all - q.bc).ok()?;
            let last = (&q.man & &Int::from(below)).as_i64()? as u64;
            let last = last.checked_shl(zeros)? & below;
            if last as f64 <= off || (below - last) as f64 <= off {
                return None;
            }
            let v = from_man_exp(&signed(q.man), q.exp, prec, rnd);
            Some((v.clone(), v))
        }
    };
    pair().ok_or(None)
}

/// cos and sin of `man * 2**exp` in its quadrant.
fn near<const N: usize>(
    table: &mut Table,
    man: &Int,
    exp: i64,
    mag: i64,
    wp: i64,
) -> OrBits<Near<N>> {
    let all = 64 * N as i64;
    let (mut int, mut x) = fraction::<N>(man, exp).ok_or(None)?;
    let mut quadrant = 0;
    let wp = if mag <= 0 {
        wp - mag
    } else {
        // As `mod_pi2` does: up to 2**-10, and then ever closer to a multiple
        // of pi/2, more bits are needed.
        let pi2: &[u64; N] = table.pi2[..].try_into().expect("N words");
        let about = int as f64 + x[N - 1] as f64 / 2f64.powi(64);
        let n = (about / std::f64::consts::FRAC_PI_2) as u64;
        let (part, carry) = times(pi2, n);
        let borrow = subtract(&mut x, &part);
        let mut left = int as i64 - (n + carry + u64::from(borrow)) as i64;
        quadrant = n;
        if left < 0 {
            left += 1 + i64::from(add(&mut x, pi2));
            quadrant -= 1;
        } else if left > 1 || left == 1 && !below(&x, pi2) {
            left -= 1 + i64::from(subtract(&mut x, pi2));
            quadrant += 1;
        }
        if !(0..=1).contains(&left) {
            return Err(None);
        }
        let mut other = *pi2;
        let borrow = subtract(&mut other, &x);
        let other_int = 1 - left - i64::from(borrow);
        let distance = (left as f64 + size(&x)).min(other_int as f64 + size(&other));
        // It has to be 2**-(10 + 20*2**i) at least. At that very place
        // mpmath's distance may be on the other side.
        let mut extra = 20;
        loop {
            let ratio = distance * 2f64.powi(10 + extra as i32);
            if (ratio - 1.0).abs() < 1e-5 || extra > 1500 {
                return Err(None);
            }
            if ratio > 1.0 {
                break;
            }
            extra *= 2;
        }
        if wp + extra + GUARD > all {
            return Err(Some(wp + extra + GUARD));
        }
        // Now with the very numbers of mpmath. (It asks for pi each time, and
        // what it finds there changes what others find later.)
        let mut asked = 20;
        while asked < extra {
            pi_ready(wp + mag + asked - 1);
            asked *= 2;
        }
        let bits = wp + mag + extra;
        (int, x) = fraction::<N>(man, exp).ok_or(None)?;
        cut(&mut x, all - bits);
        let (_, pi2) = fraction::<N>(&pi_fixed(bits - 1), -bits).ok_or(None)?;
        let (part, carry) = times(&pi2, quadrant);
        let borrow = subtract(&mut x, &part);
        int = int.wrapping_sub(quadrant + carry + u64::from(borrow));
        if int > 1 {
            return Err(None);
        }
        wp + extra
    };
    if wp + GUARD > all {
        return Err(Some(wp + GUARD));
    }
    cut(&mut x, all - wp);
    let range = |cos, sin| {
        Ok(Near {
            cos,
            sin,
            quadrant: (quadrant & 3) as u8,
        })
    };
    let zeros = if int > 0 { 0 } else { zeros(&x) };
    if wp <= OTHER_SERIES && (zeros >= 14 || int == 1 && x[N - 1] >> 50 == PI2 >> 50) {
        // Next to a multiple of pi/2 one of the values is small, and the
        // relative error of mpmath's can be large: its way, then.
        let angle = Int::from(int as i64) << wp as u64;
        let angle = &angle + &scaled(&x, all - wp);
        let (cos, sin) = if zeros >= 14 {
            small_sums(&angle, wp)
        } else {
            cos_sin_basecase(&angle, wp)
        };
        let words = |n: &Int| fraction::<N>(n, -wp - 1);
        let (cos, sin) = (words(&cos).ok_or(None)?.1, words(&sin).ok_or(None)?.1);
        return range([cos; 2], [sin; 2]);
    }
    let (cos, sin) = table.cos_sin(int, x).ok_or(None)?;
    let (cos, sin) = (half(&cos), half(&sin));
    if wp <= OTHER_SERIES {
        // The terms of cos are at most 1.01 ulps too small, those of sin
        // 1.34. Then both sums are multiplied with the cosine and the sine
        // of another angle, which are right to 2 ulps, and added.
        let terms = wp as f64 / 22.0 + 2.0;
        let off = (1.7 * terms + 5.0) as i64;
        let (_, off) = fraction::<N>(&Int::from(off), -wp - 1).ok_or(None)?;
        let ends = |v| [less(v, &off), more(v, &off)];
        return range(ends(&cos), ends(&sin));
    }
    // `exponential_series`: at most 20 ulps of `extra` bits more, four times
    // that for each doubling, and then a square root. That is so little that
    // cutting off the bits nearly always gives the same number.
    let first = (0.5 * (wp as f64).sqrt()) as i64;
    let magnitude = if int > 0 { 1 } else { -zeros };
    let r = (magnitude + first).max(0);
    let extra = 10 + 2 * r.max(-magnitude);
    let ratio = 2f64.powi((2 * r + (1 - magnitude).max(1) - extra) as i32);
    let off = 40.0 * ratio + 0.02;
    let off = Int::from((off * f64::from(1 << GUARD)) as i64);
    let (_, off) = fraction::<N>(&off, -wp - GUARD - 1).ok_or(None)?;
    let ends = |v| {
        let mut ends = [less(v, &off), more(v, &off)];
        ends.iter_mut().for_each(|v| cut(v, all - wp - 1));
        ends
    };
    range(ends(&cos), ends(&sin))
}

impl Table {
    fn new<const N: usize>() -> Table {
        let bits = 64 * N as i64;
        let mut term = &Int::ONE << bits as u64;
        let mut inverse = Vec::with_capacity((TERMS - 2) * N);
        for k in 2..TERMS as i64 {
            term = term.floor_div(&Int::from(k)).expect("k > 0");
            push::<N>(&mut inverse, &term, bits);
        }
        let mut pi2 = Vec::with_capacity(N);
        push::<N>(&mut pi2, &pi_raw(bits + 30), bits + 31);
        let angles = |n: usize| Angles {
            known: 0,
            words: vec![0; 2 * N * n],
        };
        Table {
            pi2,
            inverse,
            coarse: angles(COARSE),
            fine: angles(FINE),
            last: None,
            last_words: Vec::with_capacity(4 * N),
            last_quadrant: 0,
        }
    }

    /// The sine and the cosine of the fraction `x` below pi/2, with an error
    /// of less than 500 units.
    fn cos_sin<const N: usize>(
        &mut self,
        int: u64,
        mut x: [u64; N],
    ) -> Option<([u64; N], [u64; N])> {
        let top = x[N - 1];
        let (coarse, fine) = ((int << 6 | top >> 58) as usize, (top >> 52 & 63) as usize);
        x[N - 1] = top & ((1 << 52) - 1);
        if coarse >= COARSE {
            return None;
        }
        // the sine, and 1 minus the cosine
        let (mut sin, mut rest) = self.small(&x)?;
        if fine > 0 {
            let (s, c) = self.fine.get::<N>(fine, 4096, true);
            let (mut long, mut more) = (s, c);
            add(&mut long, &sin);
            subtract(&mut long, &mul(&s, &rest));
            subtract(&mut long, &mul(&sin, &c));
            add(&mut more, &rest);
            subtract(&mut more, &mul(&c, &rest));
            add(&mut more, &mul(&s, &sin));
            (sin, rest) = (long, more);
        }
        if coarse == 0 {
            let mut cos = [0; N];
            // (1 itself is no fraction)
            return subtract(&mut cos, &rest).then_some((cos, sin));
        }
        let (s, c) = self.coarse.get::<N>(coarse, 64, false);
        let (mut cos, mut long) = (c, s);
        // (next to pi/2 they are 0 and 1 but for the error)
        if subtract(&mut cos, &mul(&c, &rest)) | subtract(&mut cos, &mul(&s, &sin)) {
            cos = [0; N];
        }
        subtract(&mut long, &mul(&s, &rest));
        if add(&mut long, &mul(&c, &sin)) {
            long = [u64::MAX; N];
        }
        Some((cos, long))
    }

    /// The sine of `x < 2**-12`, and 1 minus its cosine.
    fn small<const N: usize>(&self, x: &[u64; N]) -> Option<([u64; N], [u64; N])> {
        let y = mul(x, x);
        let zeros_y = zeros(&y);
        let inverse = |k: usize| &self.inverse[(k - 2) * N..(k - 1) * N];
        // The terms are y**k/(2*k)!, and x*y**k/(2*k + 1)!.
        let mut k = 1;
        while zeros_y * k as i64 + zeros(inverse(2 * k)) < 64 * N as i64 {
            k += 1;
            if 2 * k + 1 >= TERMS {
                return None;
            }
        }
        // As the sums are multiplied by y, they need fewer words.
        let words = |k: usize| N - ((zeros_y * k as i64 - 8).max(0) as usize / 64).min(N - 1);
        let sum = |odd: usize| {
            let (mut sum, mut product) = ([0; N], [0; N]);
            let mut now = words(k);
            sum[N - now..].copy_from_slice(&inverse(2 * k + odd)[N - now..]);
            for k in (1..k).rev() {
                let next = words(k);
                sum[..N - now].fill(0);
                product[..N - next].fill(0);
                mul_in(&sum[N - next..], &y[N - next..], &mut product[N - next..]);
                sum[N - next..].copy_from_slice(&inverse(2 * k + odd)[N - next..]);
                subtract(&mut sum, &product);
                now = next;
            }
            mul(&y, &sum)
        };
        let rest = sum(0);
        let mut sin = *x;
        subtract(&mut sin, &mul(x, &sum(1)));
        Some((sin, rest))
    }
}

impl Angles {
    /// The sine and the cosine of `i/of`, or 1 minus the cosine.
    fn get<const N: usize>(&mut self, i: usize, of: i64, less: bool) -> ([u64; N], [u64; N]) {
        let at = 2 * N * i;
        if self.known >> i & 1 == 0 {
            let bits = 64 * N as i64 + 32;
            let one = &Int::ONE << bits as u64;
            let x = (&one * &Int::from(i as i64))
                .floor_div(&Int::from(of))
                .expect("of > 0");
            let (c, s) = cos_sin_series(&x, bits);
            let c = if less { &one - &c } else { c };
            let mut words = Vec::with_capacity(2 * N);
            push::<N>(&mut words, &s, bits);
            push::<N>(&mut words, &c, bits);
            self.words[at..at + 2 * N].copy_from_slice(&words);
            self.known |= 1 << i;
        }
        let words = |at: usize| std::array::from_fn(|j| self.words[at + j]);
        (words(at), words(at + N))
    }
}

/// The fraction of `n * 2**-bits`.
fn push<const N: usize>(words: &mut Vec<u64>, n: &Int, bits: i64) {
    let (_, own) = fraction::<N>(n, -bits).expect("a small number");
    words.extend(own);
}

/// The zeros after the point before the first bit that is set.
fn zeros(x: &[u64]) -> i64 {
    let mut zeros = 0;
    for w in x.iter().rev() {
        zeros += i64::from(w.leading_zeros());
        if *w != 0 {
            break;
        }
    }
    zeros
}

/// The number in machine floats.
fn size(x: &[u64]) -> f64 {
    let word = |size: f64, w: &u64| (size + *w as f64) * 2f64.powi(-64);
    x.iter().fold(0.0, word)
}

fn below<const N: usize>(x: &[u64; N], y: &[u64; N]) -> bool {
    x.iter().rev().lt(y.iter().rev())
}

/// `x += y`, and whether it reached 1.
fn add<const N: usize>(x: &mut [u64; N], y: &[u64; N]) -> bool {
    let mut carry = false;
    for (x, y) in x.iter_mut().zip(y) {
        let (sum, c) = x.overflowing_add(*y);
        let (sum, d) = sum.overflowing_add(u64::from(carry));
        (*x, carry) = (sum, c | d);
    }
    carry
}

/// `x -= y`, and whether it went below 0.
fn subtract<const N: usize>(x: &mut [u64; N], y: &[u64; N]) -> bool {
    let mut borrow = false;
    for (x, y) in x.iter_mut().zip(y) {
        let (rest, c) = x.overflowing_sub(*y);
        let (rest, d) = rest.overflowing_sub(u64::from(borrow));
        (*x, borrow) = (rest, c | d);
    }
    borrow
}

/// `x*n`: the fraction and the whole part.
fn times<const N: usize>(x: &[u64; N], n: u64) -> ([u64; N], u64) {
    let mut carry = 0;
    let words = x.map(|w| {
        let wide = u128::from(w) * u128::from(n) + u128::from(carry);
        carry = (wide >> 64) as u64;
        wide as u64
    });
    (words, carry)
}

/// `x*y`, too small by at most `2*N` units.
fn mul<const N: usize>(x: &[u64; N], y: &[u64; N]) -> [u64; N] {
    let mut out = [0; N];
    mul_words::<N>(x, y, &mut out);
    out
}

/// The same for as many words as the slices have, at most `N`.
fn mul_in(x: &[u64], y: &[u64], out: &mut [u64]) {
    macro_rules! by_size {
        ($($n:literal)*) => {
            match out.len() {
                $($n => mul_words::<$n>(x, y, out),)*
                _ => unreachable!("at most 24 words"),
            }
        };
    }
    by_size!(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24)
}

fn mul_words<const N: usize>(x: &[u64], y: &[u64], out: &mut [u64]) {
    const WHY: &str = "N words";
    let x: &[u64; N] = x.try_into().expect(WHY);
    let y: &[u64; N] = y.try_into().expect(WHY);
    let mut sum = [0u64; N];
    for i in 0..N {
        let a = u128::from(x[i]);
        let mut carry = (a * u128::from(y[N - 1 - i])) >> 64;
        for j in 0..i {
            let wide = a * u128::from(y[N - i + j]) + u128::from(sum[j]) + carry;
            sum[j] = wide as u64;
            carry = wide >> 64;
        }
        sum[i] = carry as u64;
    }
    out.copy_from_slice(&sum);
}

/// Clears the lowest `n` bits.
fn cut<const N: usize>(x: &mut [u64; N], n: i64) {
    let (whole, rest) = ((n / 64) as usize, n % 64);
    x[..whole].fill(0);
    if let Some(w) = x.get_mut(whole) {
        *w &= u64::MAX << rest;
    }
}

/// `x`, of which the lowest `n` bits are 0, in units of `2**n`.
fn scaled<const N: usize>(x: &[u64; N], n: i64) -> Int {
    &whole(x) >> n as u64
}

fn half<const N: usize>(x: &[u64; N]) -> [u64; N] {
    std::array::from_fn(|i| x[i] >> 1 | x.get(i + 1).map_or(0, |w| w << 63))
}

/// `x - off`, or 0.
fn less<const N: usize>(x: &[u64; N], off: &[u64; N]) -> [u64; N] {
    let mut x = *x;
    if subtract(&mut x, off) {
        return [0; N];
    }
    x
}

/// `x + off` for halves.
fn more<const N: usize>(x: &[u64; N], off: &[u64; N]) -> [u64; N] {
    let mut x = *x;
    add(&mut x, off);
    x
}

fn whole<const N: usize>(x: &[u64; N]) -> Int {
    let len = x.iter().rposition(|w| *w != 0).map_or(0, |i| i + 1);
    if len == 0 {
        return Int::ZERO;
    }
    from_words::<N>(&x[..len])
}

/// Whether all numbers from `low` to `high` round to the same `prec` bits, in
/// any direction: the bits to keep and the one after them are the same, and
/// none of the numbers ends there.
fn same_rounded<const N: usize>(low: &[u64; N], high: &[u64; N], prec: i64) -> bool {
    let cut = 64 * N as i64 - zeros(low) - prec - 1;
    if prec <= 0 || cut <= 0 {
        return false;
    }
    let (at, bit) = ((cut / 64) as usize, cut % 64);
    low[at + 1..] == high[at + 1..]
        && low[at] >> bit == high[at] >> bit
        && (low[at] & ((1 << bit) - 1) != 0 || low[..at].iter().any(|w| *w != 0))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elefun::{Slowly, mpf_cos, mpf_cos_sin, mpf_sin, mpf_tan};

    /// Random arguments of every size, and some next to multiples of pi/2.
    #[test]
    fn the_same_as_the_long_way() {
        let mut state = 88172645463325252u64;
        let mut next = move |n: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state >> 11) % n
        };
        let modes = [
            Rnd::Nearest,
            Rnd::Nearest,
            Rnd::Down,
            Rnd::Up,
            Rnd::Floor,
            Rnd::Ceiling,
        ];
        let rounds = if cfg!(debug_assertions) {
            6_000
        } else {
            400_000
        };
        for round in 0..rounds {
            let prec = 20 + next(700) as i64;
            let bits = 1 + next(prec as u64 + 30) as i64;
            let mut man = Int::ONE;
            for _ in 0..bits / 32 + 1 {
                man = &(&man << 32) + &Int::from(next(1 << 32) as i64);
            }
            let most = if next(4) == 0 { 200 } else { 12 };
            let mag = 7 - next(most) as i64;
            let man = &man >> (man.bit_length() - bits as u64);
            let mut x = from_man_exp(&man, mag - bits, 0, Rnd::Nearest);
            if next(5) == 0 {
                // (a multiple of pi/2 to some bits)
                let some = 1 + next(prec as u64 + 20) as i64;
                let pi = pi_raw(some + 30);
                let n = Int::from(1 + next(40) as i64);
                x = from_man_exp(&(&pi * &n), -some - 31, some, Rnd::Nearest);
            }
            if next(2) == 0 {
                x.sign = 1;
            }
            let rnd = modes[next(6) as usize];
            let run = || {
                (
                    mpf_cos(&x, prec, rnd),
                    mpf_sin(&x, prec, rnd),
                    mpf_tan(&x, prec, rnd),
                    mpf_cos_sin(&x, prec, rnd),
                )
            };
            let fast = run();
            let slow = {
                let _slowly = Slowly::new();
                run()
            };
            assert_eq!(fast, slow, "{round}: {x:?} to {prec} bits, {rnd:?}");
        }
    }
}
