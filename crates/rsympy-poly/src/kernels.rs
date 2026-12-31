//! Products of polynomials over ZZ, QQ and GF(p) in machine numbers.
//!
//! The coefficients become integers (over QQ with a common denominator) and
//! each monomial one number, so that a product of terms is one
//! multiplication and one addition. Sums are kept in `i64` or `i128` where
//! a bound shows that the result fits (what overflows on the way there
//! wraps around and comes back), and only the results become elements again.

use dashu_int::UBig;
use rsympy_num::limbs::{of_words, words_of};
use rsympy_num::{Int, Rational};

use crate::domain::Dom;
use crate::el::{Dmp, El};
use crate::monomials::Monom;
use crate::wide;

const PLAIN_I64: usize = 64;
const PLAIN_I128: usize = 32;

/// A number whose arithmetic wraps around.
pub(crate) trait Word: Copy + PartialEq {
    /// Up to this length, multiplying term by term is quicker.
    const PLAIN: usize;
    const ZERO: Self;
    fn of(n: i64) -> Self;
    fn plus(self, o: Self) -> Self;
    fn minus(self, o: Self) -> Self;
    fn times(self, o: Self) -> Self;
    fn int(self) -> Int;
    /// Python's `%`.
    fn modulo(self, p: i64) -> i64;
}

macro_rules! word {
    ($t:ty, $plain:expr) => {
        impl Word for $t {
            const PLAIN: usize = $plain;
            const ZERO: $t = 0;
            fn of(n: i64) -> $t {
                <$t>::from(n)
            }
            fn plus(self, o: $t) -> $t {
                self.wrapping_add(o)
            }
            fn minus(self, o: $t) -> $t {
                self.wrapping_sub(o)
            }
            fn times(self, o: $t) -> $t {
                self.wrapping_mul(o)
            }
            fn int(self) -> Int {
                Int::from(self)
            }
            fn modulo(self, p: i64) -> i64 {
                self.rem_euclid(<$t>::from(p)) as i64
            }
        }
    };
}
word!(i64, PLAIN_I64);
word!(i128, PLAIN_I128);

/// The coefficients of a factor as integers, all of them over `den`.
pub(crate) struct Coeffs {
    /// Empty if one does not fit.
    pub small: Vec<i64>,
    big: Vec<Int>,
    /// No absolute value is `2**bits` or more.
    pub bits: u64,
    pub den: Int,
}

/// What the coefficients of the product are.
pub(crate) enum Field<'a> {
    ZZ,
    QQ,
    FF(&'a Int),
}

impl Field<'_> {
    pub fn of(k: &Dom) -> Option<Field<'_>> {
        match k {
            Dom::ZZ => Some(Field::ZZ),
            Dom::QQ => Some(Field::QQ),
            Dom::FF(f) => Some(Field::FF(&f.modulus)),
            _ => None,
        }
    }
}

impl Coeffs {
    pub fn new<'e>(v: impl ExactSizeIterator<Item = &'e El> + Clone) -> Option<Coeffs> {
        let mut small = Vec::with_capacity(v.len());
        let mut most = 0u64;
        for c in v.clone() {
            let n = match c {
                El::Int(n) | El::Ff(n) => n.as_i64(),
                El::Rat(q) if q.is_integer() => q.numer().as_i64(),
                _ => None,
            };
            let Some(n) = n else { break };
            most |= n.unsigned_abs();
            small.push(n);
        }
        if small.len() == v.len() {
            return Some(Coeffs {
                small,
                big: vec![],
                bits: u64::from(u64::BITS - most.leading_zeros()),
                den: Int::ONE,
            });
        }
        let mut den = Int::ONE;
        for c in v.clone() {
            match c {
                El::Rat(q) if !q.is_integer() && den != *q.denom() => den = den.lcm(q.denom()),
                El::Int(_) | El::Ff(_) | El::Rat(_) => {}
                _ => return None,
            }
        }
        let big: Vec<Int> = v
            .map(|c| match c {
                El::Int(n) | El::Ff(n) => n.clone(),
                El::Rat(q) if *q.denom() == den => q.numer().clone(),
                El::Rat(q) => q.numer() * &den.div_exact(q.denom()),
                _ => unreachable!("looked at above"),
            })
            .collect();
        let small: Option<Vec<i64>> = big.iter().map(Int::as_i64).collect();
        Some(Coeffs {
            bits: big.iter().map(Int::bit_length).max().unwrap_or(0),
            small: small.unwrap_or_default(),
            big,
            den,
        })
    }

    pub fn of_ints(big: Vec<Int>) -> Coeffs {
        let small: Option<Vec<i64>> = big.iter().map(Int::as_i64).collect();
        Coeffs {
            bits: big.iter().map(Int::bit_length).max().unwrap_or(0),
            small: small.unwrap_or_default(),
            big,
            den: Int::ONE,
        }
    }

    pub fn of_words(small: Vec<i64>) -> Coeffs {
        let most = small.iter().fold(0, |m, c| m | c.unsigned_abs());
        Coeffs {
            small,
            big: vec![],
            bits: u64::from(u64::BITS - most.leading_zeros()),
            den: Int::ONE,
        }
    }

    pub fn is_small(&self) -> bool {
        !self.small.is_empty()
    }

    fn words<W: Word>(&self) -> Vec<W> {
        self.small.iter().map(|&n| W::of(n)).collect()
    }

    pub fn ints(&self) -> Vec<Int> {
        if self.big.is_empty() {
            self.small.iter().map(|&n| Int::from(n)).collect()
        } else {
            self.big.clone()
        }
    }

    /// The same without the common factor of its integers, and that factor.
    pub fn primitive(self) -> (Coeffs, Int) {
        let ints = self.ints();
        let d = ints
            .iter()
            .fold(Int::ZERO, |d, c| if d.is_one() { d } else { d.gcd(c) });
        if d.is_one() {
            return (self, d);
        }
        let big: Vec<Int> = ints.iter().map(|n| n.div_exact(&d)).collect();
        let small: Option<Vec<i64>> = big.iter().map(Int::as_i64).collect();
        let bits = big.iter().map(Int::bit_length).max().unwrap_or(0);
        let c = Coeffs {
            small: small.unwrap_or_default(),
            big,
            bits,
            den: self.den,
        };
        (c, d)
    }
}

/// The sums of a product before they become elements.
enum Sums {
    Word(Vec<i64>),
    Double(Vec<i128>),
    Big(Vec<Int>),
}

/// How wide the sums have to be: bits of the values, without the sign.
fn width(a: &Coeffs, b: &Coeffs, terms: usize) -> u64 {
    a.bits + b.bits + u64::from(usize::BITS - terms.leading_zeros())
}

/// Turns sums into elements of the domain, and finds those that are 0.
struct Made<'a> {
    field: Field<'a>,
    /// The modulus, if it is small.
    p: Option<i64>,
    den: Int,
    sums: Sums,
}

impl<'a> Made<'a> {
    fn new(field: Field<'a>, a: &Coeffs, b: &Coeffs, sums: Sums) -> Made<'a> {
        Made {
            p: match field {
                Field::FF(p) => p.as_i64(),
                _ => None,
            },
            field,
            den: &a.den * &b.den,
            sums,
        }
    }

    fn len(&self) -> usize {
        match &self.sums {
            Sums::Word(v) => v.len(),
            Sums::Double(v) => v.len(),
            Sums::Big(v) => v.len(),
        }
    }

    fn word<W: Word>(&self, w: W) -> Option<El> {
        if w == W::ZERO {
            return None;
        }
        if let Some(p) = self.p {
            let r = w.modulo(p);
            return (r != 0).then(|| El::Ff(Int::from(r)));
        }
        self.int(w.int())
    }

    fn int(&self, n: Int) -> Option<El> {
        if n.is_zero() {
            return None;
        }
        Some(match self.field {
            Field::ZZ => El::Int(n),
            Field::QQ if self.den.is_one() => El::Rat(Rational::from_int(n)),
            Field::QQ => El::Rat(Rational::new(n, self.den.clone()).expect("not 0")),
            Field::FF(p) => {
                let r = n.py_mod(p).expect("a prime");
                if r.is_zero() {
                    return None;
                }
                El::Ff(r)
            }
        })
    }

    /// The element for sum `i`, if it is not 0.
    fn at(&self, i: usize) -> Option<El> {
        match &self.sums {
            Sums::Word(v) => self.word(v[i]),
            Sums::Double(v) => self.word(v[i]),
            Sums::Big(v) => self.int(v[i].clone()),
        }
    }
}

/// `out += a * b`, for polynomials in one variable.
pub(crate) fn add_product<'a, W: Word>(mut a: &'a [W], mut b: &'a [W], out: &mut [W]) {
    rsympy_num::limit::tick();
    if a.len() < b.len() {
        (a, b) = (b, a);
    }
    if b.len() <= W::PLAIN {
        for (i, &c) in b.iter().enumerate() {
            if c != W::ZERO {
                for (o, &d) in out[i..].iter_mut().zip(a) {
                    *o = o.plus(c.times(d));
                }
            }
        }
        return;
    }
    if a.len() >= 2 * b.len() {
        for (i, part) in a.chunks(b.len()).enumerate() {
            add_product(part, b, &mut out[i * b.len()..]);
        }
        return;
    }
    // Karatsuba's algorithm
    let m = a.len().div_ceil(2);
    let (a0, a1) = a.split_at(m);
    if b.len() <= m {
        add_product(a0, b, out);
        add_product(a1, b, &mut out[m..]);
        return;
    }
    let (b0, b1) = b.split_at(m);
    let both = |x: &[W], y: &[W]| -> Vec<W> {
        let mut s = x.to_vec();
        for (s, &y) in s.iter_mut().zip(y) {
            *s = s.plus(y);
        }
        s
    };
    let mut mid = vec![W::ZERO; 2 * m - 1];
    add_product(&both(a0, a1), &both(b0, b1), &mut mid);
    let mut part = vec![W::ZERO; 2 * m - 1];
    add_product(a0, b0, &mut part);
    for (i, &p) in part.iter().enumerate() {
        out[i] = out[i].plus(p);
        mid[i] = mid[i].minus(p);
    }
    let high = a1.len() + b1.len() - 1;
    part[..high].fill(W::ZERO);
    add_product(a1, b1, &mut part[..high]);
    for (i, &p) in part[..high].iter().enumerate() {
        out[2 * m + i] = out[2 * m + i].plus(p);
        mid[i] = mid[i].minus(p);
    }
    for (o, &c) in out[m..].iter_mut().zip(&mid) {
        *o = o.plus(c);
    }
}

/// About how many multiplications [`add_product`] does.
fn cost<W: Word>(a: usize, b: usize) -> usize {
    let plain = W::PLAIN;
    let (a, b) = (a.max(b), a.min(b));
    if b <= plain {
        a * b
    } else {
        let one = (plain * plain) as f64 * (b as f64 / plain as f64).powf(1.585);
        a.div_ceil(b) * one as usize
    }
}

/// `f(2**(64*slot))` for coefficients below `2**(64*slot - 1)`, and whether
/// it is the negative of it.
fn pack(c: &[Int], slot: usize) -> (UBig, bool) {
    let minus = c.iter().rev().find(|c| !c.is_zero());
    let minus = minus.is_some_and(Int::is_negative);
    let mut words = vec![0u64; c.len() * slot];
    let mut borrow = false;
    for (c, out) in c.iter().zip(words.chunks_mut(slot)) {
        let negative = c.is_negative() != minus && !c.is_zero();
        let mag = c.to_ubig_abs();
        let mag = words_of(&mag);
        out[..mag.len()].copy_from_slice(&mag);
        // the two's complement of the value, less what the last one took
        if negative {
            let mut carry = true;
            for w in out.iter_mut() {
                let (v, c) = (!*w).overflowing_add(u64::from(carry));
                (*w, carry) = (v, c);
            }
        }
        if borrow {
            for w in out.iter_mut() {
                let (v, more) = w.overflowing_sub(1);
                *w = v;
                if !more {
                    break;
                }
            }
        }
        borrow = negative || borrow && c.is_zero();
    }
    (of_words(&words), minus)
}

/// The coefficients that [`pack`] would make this of.
fn unpack(n: &UBig, minus: bool, slot: usize, len: usize) -> Vec<Int> {
    let words = words_of(n);
    let mut borrow = false;
    let mut part = vec![0u64; slot];
    (0..len)
        .map(|i| {
            let from = (i * slot).min(words.len());
            let to = (from + slot).min(words.len());
            part.fill(0);
            part[..to - from].copy_from_slice(&words[from..to]);
            let negative = part[slot - 1] >> 63 == 1;
            // the value is `part + borrow`
            let mut carry = borrow != negative;
            if negative {
                // -(part + borrow) = !part + 1 - borrow
                part.iter_mut().for_each(|w| *w = !*w);
            }
            for w in &mut part {
                if !carry {
                    break;
                }
                (*w, carry) = w.overflowing_add(1);
            }
            borrow = negative;
            let c = Int::from_ubig(of_words(&part));
            if negative != minus { -c } else { c }
        })
        .collect()
}

/// The product by one multiplication of large integers (Kronecker).
pub(crate) fn by_packing(a: &[Int], b: &[Int], bits: u64) -> Vec<Int> {
    let slot = (bits + 2).div_ceil(64) as usize;
    let ((x, s), (y, t)) = (pack(a, slot), pack(b, slot));
    unpack(&(x * y), s != t, slot, a.len() + b.len() - 1)
}

/// A factor with its terms as places in one variable.
struct Factor {
    at: Vec<u32>,
    c: Coeffs,
    len: usize,
}

impl Factor {
    fn new<'e>(at: Vec<u32>, c: impl ExactSizeIterator<Item = &'e El> + Clone) -> Option<Factor> {
        let len = at.iter().max().map_or(0, |&i| i as usize + 1);
        Some(Factor {
            c: Coeffs::new(c)?,
            at,
            len,
        })
    }

    fn spread<T: Clone>(&self, c: &[T], zero: T) -> Vec<T> {
        let mut v = vec![zero; self.len];
        for (&i, c) in self.at.iter().zip(c) {
            v[i as usize] = c.clone();
        }
        v
    }
}

fn words_product<W: Word>(f: &Factor, g: &Factor, len: usize) -> Vec<W> {
    let mut out = vec![W::ZERO; len];
    let (a, b): (Vec<W>, Vec<W>) = (f.c.words(), g.c.words());
    if cost::<W>(f.len, g.len) <= a.len() * b.len() * 2 {
        add_product(&f.spread(&a, W::ZERO), &g.spread(&b, W::ZERO), &mut out);
    } else {
        for (&i, &a) in f.at.iter().zip(&a) {
            let out = &mut out[i as usize..];
            for (&j, &b) in g.at.iter().zip(&b) {
                let o = &mut out[j as usize];
                *o = o.plus(a.times(b));
            }
        }
    }
    out
}

fn product<'a>(field: Field<'a>, f: &Factor, g: &Factor) -> Made<'a> {
    let len = f.len + g.len - 1;
    let pairs = f.at.len() * g.at.len();
    let bits = width(&f.c, &g.c, f.at.len().min(g.at.len()));
    let small = f.c.is_small() && g.c.is_small();
    let sums = if small && bits < 64 {
        Sums::Word(words_product(f, g, len))
    } else if small && bits < 128 {
        Sums::Double(words_product(f, g, len))
    } else {
        let (a, b) = (f.c.ints(), g.c.ints());
        if len < 4 * pairs && pairs > 16 {
            let (a, b) = (f.spread(&a, Int::ZERO), g.spread(&b, Int::ZERO));
            Sums::Big(by_packing(&a, &b, bits))
        } else {
            let mut out = vec![Int::ZERO; len];
            for (&i, a) in f.at.iter().zip(&a) {
                for (&j, b) in g.at.iter().zip(&b) {
                    out[(i + j) as usize].add_in_place(&(a * b));
                }
            }
            Sums::Big(out)
        }
    };
    Made::new(field, &f.c, &g.c, sums)
}

// ----- dense polynomials -----

fn dense_words<W: Word>(a: &Coeffs, b: &Coeffs) -> Vec<W> {
    let (a, b): (Vec<W>, Vec<W>) = (a.words(), b.words());
    let mut out = vec![W::ZERO; a.len() + b.len() - 1];
    add_product(&a, &b, &mut out);
    out
}

/// The product of polynomials in one variable that are not 0.
pub fn dup_mul(f: &[El], g: &[El], k: &Dom) -> Option<Dmp> {
    let field = Field::of(k)?;
    let sparse = |f: &[El]| f.len() > 32 && f.iter().filter(|c| c.truthy()).count() * 8 < f.len();
    if sparse(f) && sparse(g) {
        return dmp_mul(f, g, 0, k);
    }
    let (a, b) = (Coeffs::new(f.iter().rev())?, Coeffs::new(g.iter().rev())?);
    let bits = width(&a, &b, f.len().min(g.len()));
    let small = a.is_small() && b.is_small();
    let sums = if small && bits < 64 {
        Sums::Word(dense_words(&a, &b))
    } else if small && bits < 128 {
        Sums::Double(dense_words(&a, &b))
    } else {
        Sums::Big(by_packing(&a.ints(), &b.ints(), bits))
    };
    let made = Made::new(field, &a, &b, sums);
    let n = made.len();
    let mut out = Vec::with_capacity(n);
    for i in (0..n).rev() {
        match made.at(i) {
            Some(c) => out.push(c),
            None if out.is_empty() => {}
            None => out.push(k.zero()),
        }
    }
    Some(out)
}

/// The greatest length on each level, and the number of terms.
pub(crate) fn extent(f: &[El], u: usize, len: &mut [usize]) -> usize {
    len[0] = len[0].max(f.len());
    if u == 0 {
        return f.iter().filter(|c| c.truthy()).count();
    }
    f.iter()
        .map(|c| extent(c.list(), u - 1, &mut len[1..]))
        .sum()
}

pub(crate) fn collect<'a>(f: &'a [El], step: &[u32], at: u32, out: &mut (Vec<u32>, Vec<&'a El>)) {
    let n = f.len();
    for (i, c) in f.iter().enumerate() {
        let at = at + (n - 1 - i) as u32 * step[0];
        if step.len() > 1 {
            collect(c.list(), &step[1..], at, out);
        } else if c.truthy() {
            out.0.push(at);
            out.1.push(c);
        }
    }
}

/// The nested lists again.
fn nested(m: &Made, zero: &El, len: &[usize], step: &[u32], at: usize) -> Dmp {
    let mut out: Dmp = Vec::new();
    for i in (0..len[0]).rev() {
        let at = at + i * step[0] as usize;
        if at >= m.len() {
            continue;
        }
        if len.len() > 1 {
            let c = nested(m, zero, &len[1..], &step[1..], at);
            if !(out.is_empty() && crate::densebasic::dmp_zero_p(&c, len.len() - 2)) {
                if out.is_empty() {
                    out.reserve_exact(i + 1);
                }
                out.push(El::List(c));
            }
        } else {
            match m.at(at) {
                Some(c) => {
                    if out.is_empty() {
                        out.reserve_exact(i + 1);
                    }
                    out.push(c);
                }
                None if out.is_empty() => {}
                None => out.push(zero.clone()),
            }
        }
    }
    if out.is_empty() {
        crate::densebasic::dmp_zero(len.len() - 1)
    } else {
        out
    }
}

/// The product of polynomials that are not 0, if this file can make it.
pub fn dmp_mul(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Dmp> {
    let field = Field::of(k)?;
    let (mut a, mut b) = (vec![0; u + 1], vec![0; u + 1]);
    let pairs = extent(f, u, &mut a) * extent(g, u, &mut b);
    let len: Vec<usize> = a.iter().zip(&b).map(|(a, b)| a + b - 1).collect();
    let step = steps(&len).filter(|s| len[0] * s[0] as usize <= 16 * pairs + 256);
    let step = match step {
        Some(step) if pairs > 1 => step,
        _ if u >= wide::MANY => return wide::mul(f, g, u, k),
        _ => return None,
    };
    let factor = |f| {
        let mut terms = (Vec::new(), Vec::new());
        collect(f, &step, 0, &mut terms);
        Factor::new(terms.0, terms.1.iter().copied())
    };
    let made = product(field, &factor(f)?, &factor(g)?);
    Some(nested(&made, &k.zero(), &len, &step, 0))
}

/// The place of each generator in one number, for these lengths.
pub(crate) fn steps(len: &[usize]) -> Option<Vec<u32>> {
    // (a ring may have no generators)
    let first = *len.first()?;
    let mut step = vec![1u32; len.len()];
    for i in (1..len.len()).rev() {
        step[i - 1] = u32::try_from(len[i]).ok()?.checked_mul(step[i])?;
    }
    u32::try_from(first).ok()?.checked_mul(step[0])?;
    Some(step)
}

// ----- sparse polynomials -----

/// Finds the place where a sum adds up, by the number of its monomial.
struct Places {
    /// 1 + the place of each number, or 0.
    direct: Vec<u32>,
    /// The number of each place.
    keys: Vec<u32>,
}

impl Places {
    #[inline]
    fn of(&mut self, key: u32) -> usize {
        let at = &mut self.direct[key as usize];
        if *at == 0 {
            self.keys.push(key);
            *at = self.keys.len() as u32;
        }
        *at as usize - 1
    }
}

/// The terms of a product, in the order in which SymPy's loop first meets
/// their monomials.
fn sparse_words<W: Word>(f: &Factor, g: Option<&Factor>, places: &mut Places) -> Vec<W> {
    let mut sums: Vec<W> = Vec::new();
    let a: Vec<W> = f.c.words();
    let mut add = |key: u32, c: W| {
        let i = places.of(key);
        match sums.get_mut(i) {
            Some(s) => *s = s.plus(c),
            None => sums.push(c),
        }
    };
    if let Some(g) = g {
        let b: Vec<W> = g.c.words();
        for (&i, &a) in f.at.iter().zip(&a) {
            for (&j, &b) in g.at.iter().zip(&b) {
                add(i + j, a.times(b));
            }
        }
        return sums;
    }
    for (n, (&i, &x)) in f.at.iter().zip(&a).enumerate() {
        let twice = x.plus(x);
        for (&j, &y) in f.at[..n].iter().zip(&a) {
            add(i + j, twice.times(y));
        }
    }
    for (&i, &x) in f.at.iter().zip(&a) {
        add(2 * i, x.times(x));
    }
    sums
}

fn sparse_ints(f: &Factor, g: Option<&Factor>, places: &mut Places) -> Vec<Int> {
    let mut sums: Vec<Int> = Vec::new();
    let a = f.c.ints();
    let mut add = |key: u32, c: Int| {
        let i = places.of(key);
        match sums.get_mut(i) {
            Some(s) => s.add_in_place(&c),
            None => sums.push(c),
        }
    };
    if let Some(g) = g {
        let b = g.c.ints();
        for (&i, a) in f.at.iter().zip(&a) {
            for (&j, b) in g.at.iter().zip(&b) {
                add(i + j, a * b);
            }
        }
        return sums;
    }
    for (n, (&i, x)) in f.at.iter().zip(&a).enumerate() {
        let twice = x + x;
        for (&j, y) in f.at[..n].iter().zip(&a) {
            add(i + j, &twice * y);
        }
    }
    for (&i, x) in f.at.iter().zip(&a) {
        add(2 * i, x * x);
    }
    sums
}

/// The terms of `f*g`, or of `f**2` without `g`, that are not 0: in the
/// order of `PolyElement.__mul__` and `square`.
pub fn sparse_product<'a>(
    f: &[(&'a Monom, &'a El)],
    g: Option<&[(&'a Monom, &'a El)]>,
    k: &Dom,
) -> Option<crate::densebasic::Terms> {
    let field = Field::of(k)?;
    let n = f.first()?.0.len();
    let most = |f: &[(&Monom, &El)]| {
        let mut len = vec![0usize; n];
        for (m, _) in f {
            for (l, &e) in len.iter_mut().zip(*m) {
                *l = (*l).max(usize::try_from(e).ok()?);
            }
        }
        Some(len)
    };
    let mut len = most(f)?;
    match g {
        Some(g) => len.iter_mut().zip(most(g)?).for_each(|(l, m)| *l += m + 1),
        None => len.iter_mut().for_each(|l| *l = 2 * *l + 1),
    }
    let step = steps(&len)?;
    let total = len[0] * step[0] as usize;
    let pairs = f.len() * g.map_or(f.len(), <[_]>::len);
    if total > 16 * pairs + 1024 {
        return None;
    }
    let factor = |f: &[(&Monom, &El)]| {
        let at = |m: &Monom| m.iter().zip(&step).map(|(&e, &s)| e as u32 * s).sum();
        Factor::new(f.iter().map(|t| at(t.0)).collect(), f.iter().map(|t| t.1))
    };
    let a = factor(f)?;
    let b = match g {
        Some(g) => Some(factor(g)?),
        None => None,
    };
    let other = b.as_ref().unwrap_or(&a);
    let bits = width(&a.c, &other.c, a.at.len().min(other.at.len()));
    let small = a.c.is_small() && other.c.is_small();
    let mut places = Places {
        direct: vec![0; total],
        keys: Vec::new(),
    };
    let sums = if small && bits < 64 {
        Sums::Word(sparse_words(&a, b.as_ref(), &mut places))
    } else if small && bits < 128 {
        Sums::Double(sparse_words(&a, b.as_ref(), &mut places))
    } else {
        Sums::Big(sparse_ints(&a, b.as_ref(), &mut places))
    };
    let made = Made::new(field, &a.c, &other.c, sums);
    let monom = |mut key: u32| -> Monom {
        (step.iter())
            .map(|&s| {
                let e = key / s;
                key -= e * s;
                i64::from(e)
            })
            .collect()
    };
    // (the result is often the largest thing there is: no copy, no slack)
    let Places { direct, keys } = places;
    drop(direct);
    let mut out = crate::densebasic::Terms::with_capacity(keys.len());
    for (i, &key) in keys.iter().enumerate() {
        if let Some(c) = made.at(i) {
            out.insert(monom(key), c);
        }
    }
    Some(out)
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::densebasic::Terms;
    use crate::densebasic::{dmp_strip, dmp_zero};
    use crate::el::{Name, Obj};
    use crate::orderings::Order;
    use crate::rings::PolyRing;

    pub struct Dice(pub u64);

    impl Dice {
        pub fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
        pub fn below(&mut self, n: usize) -> usize {
            (self.next() % n as u64) as usize
        }
        /// Up to `size` bits, now and then 0 or a power of 2 less 1.
        pub fn int(&mut self, size: u64) -> Int {
            let bits = self.next() % (size + 1);
            let mut n = match self.below(6) {
                0 => Int::ZERO,
                1 => &Int::from(2).pow(bits) - &Int::ONE,
                2 => Int::from(2).pow(bits),
                _ => (0..=bits / 64).fold(Int::ZERO, |n, _| {
                    &(&n * &Int::from(1u64 << 32).pow(2)) + &Int::from(self.next())
                }),
            };
            n = n.py_mod(&Int::from(2).pow(bits + 1)).expect("not 0");
            if self.below(2) == 0 { -n } else { n }
        }
        pub fn el(&mut self, k: &Dom, size: u64) -> El {
            let n = self.int(size);
            if k.is_qq() {
                let d = &self.int(size.min(20)).abs() + &Int::ONE;
                return El::Rat(Rational::new(n, d).expect("not 0"));
            }
            k.from_int(&n)
        }
        pub fn dmp(&mut self, k: &Dom, u: usize, len: usize, size: u64, holes: usize) -> Dmp {
            let n = self.below(len + 1);
            let f = (0..n).map(|_| {
                if u > 0 {
                    El::List(self.dmp(k, u - 1, len, size, holes))
                } else if self.below(holes) > 0 {
                    k.zero()
                } else {
                    self.el(k, size)
                }
            });
            let f = f.collect();
            dmp_strip(f, u)
        }
    }

    pub fn domains() -> [Dom; 5] {
        let gf = |p: &str| Dom::gf(p.parse().expect("a number"), true);
        let big = "170141183460469231731687303715884105727";
        [Dom::ZZ, Dom::QQ, gf("7"), gf("2147483647"), gf(big)]
    }

    fn plain(f: &[El], g: &[El], u: usize, k: &Dom) -> Dmp {
        if u > 0 && (crate::densebasic::dmp_zero_p(f, u) || crate::densebasic::dmp_zero_p(g, u)) {
            return dmp_zero(u);
        }
        let mut out: Vec<El> = (0..(f.len() + g.len()).saturating_sub(1))
            .map(|_| {
                if u == 0 {
                    k.zero()
                } else {
                    El::List(dmp_zero(u - 1))
                }
            })
            .collect();
        for (i, a) in f.iter().enumerate() {
            for (j, b) in g.iter().enumerate() {
                out[i + j] = if u == 0 {
                    k.add(&out[i + j], &k.mul(a, b))
                } else {
                    let c = plain(a.list(), b.list(), u - 1, k);
                    let sum = crate::densearith::dmp_add(out[i + j].list(), &c, u - 1, k);
                    El::List(sum)
                };
            }
        }
        dmp_strip(out, u)
    }

    #[test]
    fn packed_products() {
        let mut dice = Dice(0x7777_5678_9abc_def1);
        for _ in 0..5000 {
            let size = [60, 127, 300][dice.below(3)];
            let mut one = |n: usize| -> Vec<Int> {
                let n = 1 + dice.below(n);
                (0..n).map(|_| dice.int(size)).collect()
            };
            let (a, b) = (one(40), one(40));
            let mut want = vec![Int::ZERO; a.len() + b.len() - 1];
            for (i, x) in a.iter().enumerate() {
                for (j, y) in b.iter().enumerate() {
                    want[i + j] = &want[i + j] + &(x * y);
                }
            }
            let got = by_packing(&a, &b, 2 * size + 5);
            assert_eq!(got, want, "{a:?} {b:?}");
        }
    }

    #[test]
    fn dense_products() {
        let mut dice = Dice(0x1234_5678_9abc_def1);
        let mut made = 0;
        for round in 0..6000 {
            let k = &domains()[round % 5];
            let u = [0, 0, 0, 1, 2][dice.below(5)];
            let len = [3, 40, 150][dice.below(3)] >> (2 * u + 2 * usize::from(round < 3000)) | 2;
            let (size, holes) = (
                [3, 30, 60, 64, 300][dice.below(5)],
                [1, 2, 12][dice.below(3)],
            );
            let f = dice.dmp(k, u, len, size, holes);
            let g = dice.dmp(k, u, len, size, holes);
            let zero = |f: &[El]| crate::densebasic::dmp_zero_p(f, u);
            if zero(&f) || zero(&g) {
                continue;
            }
            let want = plain(&f, &g, u, k);
            let one = (u == 0).then(|| dup_mul(&f, &g, k)).flatten();
            for h in dmp_mul(&f, &g, u, k).into_iter().chain(one) {
                made += 1;
                let at = h.iter().zip(&want).position(|(a, b)| a != b);
                assert!(h == want, "{f:?} * {g:?} over {k:?}: at {at:?}");
            }
        }
        assert!(made > 4000, "{made}");
    }

    #[test]
    fn sparse_products_in_the_order_of_sympy() {
        let mut dice = Dice(0x0fed_cba9_8765_4321);
        let names = ["x", "y", "z"].map(|n| Obj::new(Name(n.into())));
        for round in 0..3000 {
            let k = &domains()[round % 5];
            let ring = PolyRing::new(names.to_vec(), k.clone(), Order::Lex);
            let size = [3, 30, 62, 200][dice.below(4)];
            let mut poly = || {
                let n = 1 + dice.below(12);
                let top = 1 + dice.below(5);
                let mut term = || {
                    let m: Monom = (0..3).map(|_| dice.below(top) as i64).collect();
                    (m, dice.el(k, size))
                };
                ring.from_terms((0..n).map(|_| term()).collect::<Vec<_>>())
            };
            let (f, g) = (poly(), poly());
            if f.d.is_empty() || g.d.is_empty() {
                continue;
            }
            let f: Vec<(&Monom, &El)> = f.d.iter().collect();
            let g: Vec<(&Monom, &El)> = g.d.iter().collect();
            let mut want = Terms::new();
            let mut add = |m: &Monom, n: &Monom, c: El| {
                let m: Monom = m.iter().zip(n).map(|(a, b)| a + b).collect();
                let old = want.setdefault_with(m, || k.zero());
                *old = k.add(old, &c);
            };
            let square = round % 2 == 0;
            if square {
                for (i, (m, a)) in f.iter().enumerate() {
                    for (n, b) in &f[..i] {
                        add(m, n, k.mul(&k.from_i64(2), &k.mul(a, b)));
                    }
                }
                for (m, a) in &f {
                    add(m, m, k.mul(a, a));
                }
            } else {
                for (m, a) in &f {
                    for (n, b) in &g {
                        add(m, n, k.mul(a, b));
                    }
                }
            }
            let want: Vec<(Monom, El)> = want.into_iter().filter(|(_, c)| c.truthy()).collect();
            let got = sparse_product(&f, (!square).then_some(&g), k).expect("a small product");
            let got: Vec<(Monom, El)> = got.iter().map(|(m, c)| (m.clone(), c.clone())).collect();
            assert_eq!(got, want, "over {k:?}");
        }
    }
}
