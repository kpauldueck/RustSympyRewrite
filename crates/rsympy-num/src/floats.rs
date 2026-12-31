//! Binary floats of a few words that stay on the stack, for long loops at one
//! precision.
//!
//! Each operation gives the exact result rounded to `prec` bits, which is what
//! mpmath's `libmpf` gives, so a loop may start with its numbers, compute here
//! and go back. There are no infinities or NaNs: who calls sees to that, and
//! that exponents stay far from the limits of an `i64`.

use crate::Int;
use crate::limbs::{from_words, put_words};

/// The most words.
pub const MOST: usize = 8;
/// Words for a product and one more.
const ROOM: usize = 2 * MOST + 1;

/// How the last bit is chosen.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum To {
    /// The nearest, or the even one of two.
    Nearest,
    /// Towards zero.
    Down,
}

/// `words * 2**exp`, the lowest word first. The first bit is set, but for zero.
#[derive(Clone, Copy, Debug)]
pub struct Float<const W: usize> {
    negative: bool,
    exp: i64,
    words: [u64; W],
}

/// A sum before it is rounded: `words * 2**exp`, and a bit more if `more`.
struct Sum {
    negative: bool,
    exp: i64,
    words: [u64; ROOM],
    more: bool,
}

/// `a + b + carry`.
#[inline(always)]
fn adc(a: u64, b: u64, carry: &mut bool) -> u64 {
    let (v, c) = a.overflowing_add(b);
    let (v, d) = v.overflowing_add(u64::from(*carry));
    *carry = c | d;
    v
}

/// `a - b - borrow`.
#[inline(always)]
fn sbb(a: u64, b: u64, borrow: &mut bool) -> u64 {
    let (v, c) = a.overflowing_sub(b);
    let (v, d) = v.overflowing_sub(u64::from(*borrow));
    *borrow = c | d;
    v
}

/// `words << n`, for what has as many zeros in front.
#[inline]
fn up(words: &mut [u64], n: usize) {
    if n < 64 {
        let mut low = 0;
        for w in words {
            let high = *w << n;
            (*w, low) = (high | low, (*w >> 1) >> (63 - n));
        }
        return;
    }
    let (whole, bits) = (n / 64, n % 64);
    for i in (0..words.len()).rev() {
        let word = |k: usize| i.checked_sub(k).map_or(0, |j| words[j]);
        let (high, low) = (word(whole), word(whole + 1));
        words[i] = if bits == 0 {
            high
        } else {
            high << bits | low >> (64 - bits)
        };
    }
}

/// `words >> n`, and whether a bit was lost.
fn down(words: &mut [u64], n: usize) -> bool {
    let (whole, bits, len) = (n / 64, n % 64, words.len());
    if whole >= len {
        words.fill(0);
        return true; // (they are not zero)
    }
    let mut lost = words[..whole].iter().fold(0, |a, w| a | w);
    if bits > 0 {
        lost |= words[whole] << (64 - bits);
    }
    for i in 0..len {
        let word = |j: usize| if j < len { words[j] } else { 0 };
        let (low, high) = (word(i + whole), word(i + whole + 1));
        words[i] = if bits == 0 {
            low
        } else {
            low >> bits | high << (64 - bits)
        };
    }
    lost != 0
}

impl<const W: usize> Float<W> {
    pub const ZERO: Float<W> = Float {
        negative: false,
        exp: 0,
        words: [0; W],
    };

    /// The most bits that a result can be rounded to.
    pub const BITS: u64 = 64 * W as u64 - 2;

    /// `±man * 2**exp`; `None` if it doesn't fit.
    pub fn of(negative: bool, man: &Int, exp: i64) -> Option<Self> {
        let mut all = Vec::new();
        put_words(man, &mut all);
        if all.is_empty() {
            return Some(Self::ZERO);
        }
        if all.len() > W || exp.unsigned_abs() >> 60 != 0 {
            return None;
        }
        let mut words = [0; W];
        words[..all.len()].copy_from_slice(&all);
        let n = words.iter().rev().take_while(|w| **w == 0).count() * 64;
        let n = n + words[W - 1 - n / 64].leading_zeros() as usize;
        up(&mut words, n);
        Some(Float {
            negative,
            exp: exp - n as i64,
            words,
        })
    }

    /// The sign, the odd mantissa, its exponent and its number of bits.
    pub fn parts(&self) -> (bool, Int, i64, i64) {
        if self.is_zero() {
            return (false, Int::ZERO, 0, 0);
        }
        let mut words = self.words;
        let whole = words.iter().take_while(|w| **w == 0).count();
        let n = whole * 64 + words[whole].trailing_zeros() as usize;
        down(&mut words, n);
        let len = words.iter().rposition(|w| *w != 0).map_or(0, |i| i + 1);
        let man = from_words::<W>(&words[..len]);
        let bits = 64 * W as i64 - n as i64;
        (self.negative, man, self.exp + n as i64, bits)
    }

    pub fn is_zero(&self) -> bool {
        self.words[W - 1] == 0
    }

    /// `n`, if the magnitude is from `2**(n - 1)` to below `2**n`.
    pub fn size(&self) -> i64 {
        self.exp + 64 * W as i64
    }

    /// The first 64 bits.
    pub fn top(&self) -> u64 {
        self.words[W - 1]
    }

    /// The exact product, in `2*W` words above the first.
    #[inline(always)]
    fn product(&self, rhs: &Self, out: &mut [u64; ROOM]) {
        let out = &mut out[1..=2 * W];
        for (i, x) in self.words.iter().enumerate() {
            let mut carry = 0;
            for (o, y) in out[i..i + W].iter_mut().zip(&rhs.words) {
                let v = u128::from(*x) * u128::from(*y) + u128::from(*o) + u128::from(carry);
                *o = v as u64;
                carry = (v >> 64) as u64;
            }
            out[i + W] = carry;
        }
    }

    /// `self * rhs` to be added to: with a word below it, and the first bit set.
    #[inline]
    fn term(&self, rhs: &Self) -> Sum {
        let mut words = [0; ROOM];
        if self.is_zero() || rhs.is_zero() {
            return Sum {
                negative: false,
                exp: 0,
                words,
                more: false,
            };
        }
        self.product(rhs, &mut words);
        let mut exp = self.exp + rhs.exp - 64;
        if words[2 * W] >> 63 == 0 {
            up(&mut words[..=2 * W], 1);
            exp -= 1;
        }
        Sum {
            negative: self.negative ^ rhs.negative,
            exp,
            words,
            more: false,
        }
    }

    /// `self` with a word below it.
    fn alone(&self) -> Sum {
        let mut words = [0; ROOM];
        words[1..=W].copy_from_slice(&self.words);
        Sum {
            negative: self.negative,
            exp: self.exp - 64,
            words,
            more: false,
        }
    }

    /// `a*b + c*d`.
    pub fn dot((a, b): (&Self, &Self), (c, d): (&Self, &Self), prec: u64, to: To) -> Self {
        let (mut first, mut second) = (a.term(b), c.term(d));
        let sum = plus(&mut first, &mut second, 2 * W + 1);
        Self::rounded(sum, 2 * W + 1, prec, to)
    }

    /// `a*b - c*d`.
    pub fn dot_sub((a, b): (&Self, &Self), (c, d): (&Self, &Self), prec: u64, to: To) -> Self {
        let (mut first, mut second) = (a.term(b), c.term(d));
        second.negative = !second.negative;
        let sum = plus(&mut first, &mut second, 2 * W + 1);
        Self::rounded(sum, 2 * W + 1, prec, to)
    }

    pub fn add(&self, rhs: &Self, prec: u64, to: To) -> Self {
        let (mut first, mut second) = (self.alone(), rhs.alone());
        let sum = plus(&mut first, &mut second, W + 1);
        Self::rounded(sum, W + 1, prec, to)
    }

    pub fn sub(&self, rhs: &Self, prec: u64, to: To) -> Self {
        let (mut first, mut second) = (self.alone(), rhs.alone());
        second.negative = !second.negative;
        let sum = plus(&mut first, &mut second, W + 1);
        Self::rounded(sum, W + 1, prec, to)
    }

    /// The first `len` words of a sum, rounded to `prec` bits.
    #[inline]
    fn rounded(sum: &Sum, len: usize, prec: u64, to: To) -> Self {
        debug_assert!(0 < prec && prec <= Self::BITS);
        let mut words = [0; W];
        words.copy_from_slice(&sum.words[len - W..len]);
        if words[W - 1] == 0 {
            return Self::ZERO;
        }
        let mut exp = sum.exp + 64 * (len - W) as i64;
        // the bits below `prec`: `n` of them in `words`
        let n = 64 * W - prec as usize;
        let (whole, bits) = (n / 64, n % 64);
        let mask = (1u64 << bits) - 1;
        if to == To::Nearest {
            let half = n - 1;
            let at = half / 64;
            let bit = 1u64 << (half % 64);
            let rest = sum.more
                || words[at] & (bit - 1) != 0
                || words[..at].iter().any(|w| *w != 0)
                || sum.words[..len - W].iter().any(|w| *w != 0);
            // (the last bit that stays)
            let odd = words[whole] >> bits & 1 == 1;
            if words[at] & bit != 0 && (rest || odd) {
                let mut carry = false;
                words[whole] = adc(words[whole] & !mask, 1 << bits, &mut carry);
                for w in &mut words[whole + 1..] {
                    *w = adc(*w, 0, &mut carry);
                }
                if carry {
                    words[W - 1] = 1 << 63;
                    exp += 1;
                }
            }
        }
        words[..whole].fill(0);
        words[whole] &= !mask;
        Float {
            negative: sum.negative,
            exp,
            words,
        }
    }
}

/// The sum of two that are `len` words long, of which the lowest is zero
/// or no bit is lost: so what is lost is below what decides the rounding.
#[inline(always)]
fn plus<'a>(mut a: &'a mut Sum, mut b: &'a mut Sum, len: usize) -> &'a Sum {
    if b.words[len - 1] == 0 {
        return a;
    }
    if a.words[len - 1] == 0 {
        return b;
    }
    if a.exp < b.exp {
        std::mem::swap(&mut a, &mut b);
    }
    let apart = a.exp.abs_diff(b.exp);
    if apart > 0 {
        let apart = usize::try_from(apart).unwrap_or(usize::MAX);
        a.more = down(&mut b.words[..len], apart);
    }
    let mut carry = false;
    if a.negative == b.negative {
        for (x, y) in a.words[..len].iter_mut().zip(&b.words) {
            *x = adc(*x, *y, &mut carry);
        }
        if carry {
            a.more |= a.words[0] & 1 == 1;
            down(&mut a.words[..len], 1);
            a.words[len - 1] |= 1 << 63;
            a.exp += 1;
        }
        return a;
    }
    if apart == 0 {
        // (which one is larger is not known)
        let (x, y) = (&a.words[..len], &b.words[..len]);
        match x.iter().rev().cmp(y.iter().rev()) {
            std::cmp::Ordering::Equal => {
                a.words = [0; ROOM];
                return a;
            }
            std::cmp::Ordering::Less => std::mem::swap(&mut a, &mut b),
            std::cmp::Ordering::Greater => {}
        }
    }
    // (a bit that was lost makes the difference smaller: it goes on below)
    carry = a.more;
    for (x, y) in a.words[..len].iter_mut().zip(&b.words) {
        *x = sbb(*x, *y, &mut carry);
    }
    let words = &mut a.words[..len];
    let whole = words.iter().rev().take_while(|w| **w == 0).count();
    if whole == len {
        // (only for one that lost bits, which has its first bits far below)
        return a;
    }
    let n = whole * 64 + words[len - 1 - whole].leading_zeros() as usize;
    if n > 0 {
        up(words, n);
        a.exp -= n as i64;
    }
    a
}

/// What divides by one number more than once.
pub struct Divisor<const W: usize> {
    by: Float<W>,
    /// `(2**192 - 1) // (its first two words) - 2**64`.
    inverse: u64,
}

impl<const W: usize> Divisor<W> {
    /// `by` is not zero. It takes two words or more.
    pub fn new(by: Float<W>) -> Self {
        const { assert!(W >= 2) };
        let (high, low) = (by.words[W - 1], by.words[W - 2]);
        // Möller and Granlund, "Improved division by invariant integers"
        let mut v = (u128::MAX / u128::from(high)) as u64;
        let mut p = high.wrapping_mul(v).wrapping_add(low);
        if p < low {
            v = v.wrapping_sub(1);
            if p >= high {
                v = v.wrapping_sub(1);
                p = p.wrapping_sub(high);
            }
            p = p.wrapping_sub(high);
        }
        let t = u128::from(v) * u128::from(low);
        let (sum, over) = p.overflowing_add((t >> 64) as u64);
        if over {
            v = v.wrapping_sub(1);
            if (sum, t as u64) >= (high, low) {
                v = v.wrapping_sub(1);
            }
        }
        Divisor { by, inverse: v }
    }

    /// The quotient of three words by the first two of the divisor.
    fn digit(&self, [u0, u1, u2]: [u64; 3]) -> u64 {
        let d = [self.by.words[W - 2], self.by.words[W - 1]];
        let wide = |[low, high]: [u64; 2]| u128::from(high) << 64 | u128::from(low);
        let (u, d) = (wide([u1, u2]), wide(d));
        if u >= d {
            return u64::MAX;
        }
        let q = (u128::from(self.inverse) * u128::from(u2)).wrapping_add(u);
        let (mut q1, q0) = ((q >> 64) as u64, q as u64);
        let r1 = u1.wrapping_sub(q1.wrapping_mul((d >> 64) as u64));
        let t = u128::from(d as u64) * u128::from(q1);
        let mut r = wide([u0, r1]).wrapping_sub(t).wrapping_sub(d);
        q1 = q1.wrapping_add(1);
        if (r >> 64) as u64 >= q0 {
            q1 = q1.wrapping_sub(1);
            r = r.wrapping_add(d);
        }
        if r >= d {
            q1 = q1.wrapping_add(1);
        }
        q1
    }

    /// `a / self`; `a` has at most [`Float::BITS`] bits.
    pub fn divides(&self, a: &Float<W>, prec: u64, to: To) -> Float<W> {
        if a.is_zero() {
            return Float::ZERO;
        }
        let by = &self.by.words;
        // rest = a * 2**(64*W), below the divisor * 2**(64*W)
        let mut rest = [0; ROOM];
        rest[W..2 * W].copy_from_slice(&a.words);
        let mut exp = a.exp - self.by.exp - 64 * W as i64;
        if a.words.iter().rev().ge(by.iter().rev()) {
            down(&mut rest[..2 * W], 1);
            exp += 1;
        }
        let mut words = [0; ROOM];
        for j in (0..W).rev() {
            let rest = &mut rest[j..=j + W];
            let mut q = self.digit([rest[W - 2], rest[W - 1], rest[W]]);
            let (mut carry, mut borrow) = (0, false);
            for (r, y) in rest.iter_mut().zip(by) {
                let p = u128::from(q) * u128::from(*y) + u128::from(carry);
                carry = (p >> 64) as u64;
                *r = sbb(*r, p as u64, &mut borrow);
            }
            rest[W] = sbb(rest[W], carry, &mut borrow);
            while borrow {
                q -= 1;
                let mut carry = false;
                for (r, y) in rest.iter_mut().zip(by) {
                    *r = adc(*r, *y, &mut carry);
                }
                rest[W] = adc(rest[W], 0, &mut carry);
                borrow = !carry;
            }
            words[j] = q;
        }
        let sum = Sum {
            negative: a.negative ^ self.by.negative,
            exp,
            words,
            more: rest[..W].iter().any(|w| *w != 0),
        };
        Float::rounded(&sum, W, prec, to)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::limbs::{Cut, div_round, round};

    fn next(state: &mut u64) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    }

    /// Often with long runs of ones or zeros.
    fn number(state: &mut u64, bits: u64) -> Int {
        let mut n = Int::ONE;
        while n.bit_length() < bits {
            let word = match next(state) % 4 {
                0 => 0,
                1 => u64::MAX,
                _ => next(state),
            };
            let take = 1 + next(state) % 64;
            n = (n << take) + Int::from(word >> (64 - take));
        }
        let more = n.bit_length() - bits;
        n >> more
    }

    /// `±man * 2**exp`, rounded with the integers.
    fn slowly(n: &Int, exp: i64, prec: u64, to: To) -> (bool, Int, i64) {
        if n.is_zero() {
            return (false, Int::ZERO, 0);
        }
        let cut = if to == To::Down {
            Cut::Down
        } else {
            Cut::Nearest
        };
        let odd = round(n, prec, cut).expect("short enough");
        (n.is_negative(), odd.man, exp + odd.exp)
    }

    fn all<const W: usize>(state: &mut u64) {
        let one = |state: &mut u64| {
            let bits = 1 + next(state) % Float::<W>::BITS;
            let n = number(state, bits);
            let exp = match next(state) % 4 {
                0 => (next(state) % 300) as i64 - 150,
                1 => (next(state) % 8) as i64,
                _ => -(bits as i64) + (next(state) % 4) as i64,
            };
            let negative = next(state).is_multiple_of(2);
            let zero = next(state).is_multiple_of(40);
            let n = match (zero, negative) {
                (true, _) => Int::ZERO,
                (_, true) => -n,
                _ => n,
            };
            let f = Float::<W>::of(n.is_negative(), &n.abs(), exp).expect("fits");
            assert_eq!(f.is_zero(), n.is_zero());
            (n, exp, f)
        };
        // the sum of integers with exponents
        let sum = |(a, m): (Int, i64), (b, n): (Int, i64)| {
            let low = m.min(n);
            ((a << (m - low) as u64) + (b << (n - low) as u64), low)
        };
        let same = |f: Float<W>, want: (bool, Int, i64), what: &str| {
            let (negative, man, exp, bits) = f.parts();
            assert_eq!(bits as u64, man.bit_length());
            if !man.is_zero() {
                assert_eq!(f.size(), exp + bits);
            }
            assert_eq!((negative, man, exp), want, "{what}");
        };
        for _ in 0..20_000 {
            let [a, b, c, mut d] = [(); 4].map(|_| one(state));
            if next(state).is_multiple_of(8) {
                // (nearly the same products)
                d = (&b.0 + 1, b.1, b.2);
                let man = d.0.abs();
                match Float::of(d.0.is_negative(), &man, d.1) {
                    Some(f) => d.2 = f,
                    None => continue,
                }
            }
            let c = if next(state).is_multiple_of(4) {
                a.clone()
            } else {
                c
            };
            let prec = 1 + next(state) % Float::<W>::BITS;
            let to = [To::Nearest, To::Down][(next(state) % 2) as usize];
            let (p, q) = ((&a.0 * &b.0, a.1 + b.1), (&c.0 * &d.0, c.1 + d.1));
            let minus = (-&q.0, q.1);
            let (n, exp) = sum(p.clone(), q);
            let got = Float::dot((&a.2, &b.2), (&c.2, &d.2), prec, to);
            same(got, slowly(&n, exp, prec, to), "a*b + c*d");
            let (n, exp) = sum(p, minus);
            let got = Float::dot_sub((&a.2, &b.2), (&c.2, &d.2), prec, to);
            same(got, slowly(&n, exp, prec, to), "a*b - c*d");
            let (n, exp) = sum((a.0.clone(), a.1), (d.0.clone(), d.1));
            same(a.2.add(&d.2, prec, to), slowly(&n, exp, prec, to), "a + d");
            let (n, exp) = sum((a.0.clone(), a.1), (-&d.0, d.1));
            same(a.2.sub(&d.2, prec, to), slowly(&n, exp, prec, to), "a - d");
            if b.0.is_zero() || a.0.is_zero() {
                continue;
            }
            let cut = [Cut::Nearest, Cut::Down][usize::from(to == To::Down)];
            let odd = div_round(&a.0, &b.0, prec, cut).expect("short enough");
            let negative = a.0.is_negative() != b.0.is_negative();
            let want = (negative, odd.man, a.1 - b.1 + odd.exp);
            same(Divisor::new(b.2).divides(&a.2, prec, to), want, "a / b");
        }
    }

    #[test]
    fn as_with_integers() {
        let mut state = 0x9e37_79b9_7f4a_7c15;
        all::<2>(&mut state);
        all::<3>(&mut state);
        all::<4>(&mut state);
        all::<5>(&mut state);
        all::<8>(&mut state);
    }
}
