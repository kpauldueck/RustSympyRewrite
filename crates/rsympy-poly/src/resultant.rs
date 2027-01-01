//! Resultants over ZZ, QQ and small GF(p) from their values modulo primes
//! at points.
//!
//! The resultant is the determinant of Sylvester's matrix, a polynomial in
//! the coefficients. So it may be computed for numbers in place of all
//! generators but the first, modulo primes, and put together again: there
//! are bounds for its degrees and coefficients, and no prime or point is
//! bad if a leading coefficient that vanishes still counts as a row.

use rsympy_num::{Int, Rational};

use crate::densebasic::dmp_zero;
use crate::domain::Dom;
use crate::el::{Dmp, El};
use crate::kernels::{Coeffs, Field, collect, extent, steps};
use crate::matrices::{add_row, invert, length, lifted, prime};

/// A polynomial of the first generator, the greatest exponent first; its
/// coefficients are stored by the exponents of the others.
struct Factor {
    len: Vec<usize>,
    step: Vec<u32>,
    at: Vec<u32>,
    c: Coeffs,
}

impl Factor {
    fn new(f: &[El], u: usize) -> Option<Factor> {
        let mut len = vec![0; u + 1];
        extent(f, u, &mut len);
        let step = steps(&len)?;
        let mut terms = (Vec::new(), Vec::new());
        collect(f, &step, 0, &mut terms);
        let c = Coeffs::new(terms.1.iter().copied())?;
        Some(Factor {
            len,
            step,
            at: terms.0,
            c,
        })
    }

    fn degree(&self) -> usize {
        self.len[0] - 1
    }

    /// The greatest sum of the exponents of the first and the i-th
    /// generator.
    fn weight(&self, i: usize) -> usize {
        let e = |at: u32, i: usize| at as usize / self.step[i] as usize % self.len[i];
        (self.at.iter())
            .map(|&at| e(at, 0) + e(at, i))
            .max()
            .unwrap_or(0)
    }

    /// The logarithm of the length of the vector of the 1-norms of the
    /// coefficients.
    fn norm(&self) -> f64 {
        let mut norms = vec![Int::ZERO; self.len[0]];
        for (&at, c) in self.at.iter().zip(self.c.ints()) {
            norms[(at / self.step[0]) as usize].add_in_place(&c.abs());
        }
        length(&mut norms.iter())
    }

    /// The coefficients modulo p.
    fn values(&self, p: u64) -> Vec<u64> {
        if self.c.is_small() {
            let one = |c: &i64| c.rem_euclid(p as i64) as u64;
            return self.c.small.iter().map(one).collect();
        }
        let m = Int::from(p);
        let one = |c: Int| c.py_mod(&m).expect("not 0").as_u64().expect("below p");
        self.c.ints().into_iter().map(one).collect()
    }

    fn residues(&self, p: u64) -> Vec<u64> {
        let mut out = vec![0; self.len[0] * self.step[0] as usize];
        let n = self.len[0] - 1;
        let place = |at: u32| {
            let (e, rest) = (at / self.step[0], at % self.step[0]);
            (n - e as usize) * self.step[0] as usize + rest as usize
        };
        for (&at, c) in self.at.iter().zip(self.values(p)) {
            out[place(at)] = c;
        }
        out
    }
}

/// Remainders modulo p of numbers below `2**64` without a division
/// (Barrett's way).
#[derive(Clone, Copy)]
struct Modulus {
    p: u64,
    /// `(2**64 - 1) // p`
    m: u64,
}

impl Modulus {
    fn new(p: u64) -> Self {
        Modulus { p, m: u64::MAX / p }
    }

    #[inline]
    fn rem(self, x: u64) -> u64 {
        // q is at most 2 below x // p
        let q = ((u128::from(x) * u128::from(self.m)) >> 64) as u64;
        let mut r = x - q * self.p;
        if r >= self.p {
            r -= self.p;
        }
        if r >= self.p {
            r -= self.p;
        }
        r
    }

    #[inline]
    fn mul(self, a: u64, b: u64) -> u64 {
        self.rem(a * b)
    }

    fn power(self, mut a: u64, mut n: u64) -> u64 {
        let mut r = 1;
        while n > 0 {
            if n & 1 == 1 {
                r = self.mul(r, a);
            }
            a = self.mul(a, a);
            n >>= 1;
        }
        r
    }
}

/// The determinant of Sylvester's matrix for coefficients modulo p, of
/// which the first may be 0.
fn in_one_variable<'a>(mut a: &'a mut [u64], mut b: &'a mut [u64], p: u64) -> u64 {
    let md = Modulus::new(p);
    let square = p * p;
    let mut r = 1;
    // the inverse of b[0]
    let mut inverse = None;
    loop {
        let (n, m) = (a.len() - 1, b.len() - 1);
        if n < m {
            a.iter_mut().for_each(|c| *c = md.rem(*c));
            (a, b) = (b, a);
            inverse = None;
            r = if n * m % 2 == 1 { p - r } else { r };
            continue;
        }
        if m == 0 {
            return md.mul(r, md.power(b[0], n as u64));
        }
        a[0] = md.rem(a[0]);
        if b[0] == 0 {
            // the first column has a[0] only
            if a[0] == 0 {
                return 0;
            }
            r = md.mul(r, a[0]);
            b = &mut b[1..];
            inverse = None;
            continue;
        }
        // rows of b make a[0] 0, and then the column has b[0] only
        if a[0] != 0 {
            let q = md.mul(a[0], *inverse.get_or_insert_with(|| invert(b[0], p)));
            add_row(&mut a[1..=m], p - q, &b[1..], square);
        }
        r = md.mul(r, b[0]);
        r = if m % 2 == 1 { (p - r) % p } else { r };
        a = &mut a[1..];
    }
}

/// The resultant as a polynomial in the other generators: its coefficients
/// for exponents up to `tops`. `f` has the lengths `len.0` of the other
/// generators, `g` those of `len.1`.
fn modulo(f: &[u64], g: &[u64], len: (&[usize], &[usize]), tops: &[usize], p: u64) -> Vec<u64> {
    let Some((&top, tops)) = tops.split_last() else {
        return vec![in_one_variable(&mut f.to_vec(), &mut g.to_vec(), p)];
    };
    let ((nf, of), (ng, og)) = (
        len.0.split_last().expect("as tops"),
        len.1.split_last().expect("as tops"),
    );
    let square = p * p;
    let mut powers = vec![1u64; (*nf).max(*ng)];
    let mut values: Vec<Vec<u64>> = Vec::with_capacity(top + 1);
    for x in 0..=top as u64 {
        for i in 1..powers.len() {
            powers[i] = powers[i - 1] * x % p;
        }
        let at = |f: &[u64], n: usize| -> Vec<u64> {
            let one = |c: &[u64]| {
                let sum = c.iter().zip(&powers).fold(0, |s, (c, x)| {
                    let s = s + c * x;
                    if s >= square { s - square } else { s }
                });
                sum % p
            };
            f.chunks_exact(n).map(one).collect()
        };
        values.push(modulo(&at(f, *nf), &at(g, *ng), (of, og), tops, p));
    }
    // Newton's divided differences for the points 0, 1, 2, ...
    let size = values[0].len();
    for j in 1..=top {
        let inverse = invert(j as u64, p);
        for i in (j..=top).rev() {
            let (low, high) = values.split_at_mut(i);
            for (c, b) in high[0].iter_mut().zip(&low[i - 1]) {
                *c = (*c + p - b) * inverse % p;
            }
        }
    }
    // c[0] + x*(c[1] + (x - 1)*(c[2] + ...)), where the i-th coefficient of
    // the result is in values[i]
    for i in (0..top).rev() {
        let x = p - i as u64;
        for j in i..top {
            let (low, high) = values.split_at_mut(j + 1);
            for (c, b) in low[j].iter_mut().zip(&high[0]) {
                *c = (*c + x * b) % p;
            }
        }
    }
    let mut out = vec![0; size * (top + 1)];
    for (e, v) in values.iter().enumerate() {
        for (i, c) in v.iter().enumerate() {
            out[i * (top + 1) + e] = *c;
        }
    }
    out
}

/// The coefficients (by exponents up to `tops`) as nested lists.
pub(crate) fn nested(c: &mut [Option<El>], tops: &[usize], zero: &El) -> Dmp {
    let step = c.len() / (tops[0] + 1);
    let mut out = Dmp::new();
    for c in c.chunks_exact_mut(step).rev() {
        if tops.len() > 1 {
            let c = nested(c, &tops[1..], zero);
            if !(out.is_empty() && crate::densebasic::dmp_zero_p(&c, tops.len() - 2)) {
                out.push(El::List(c));
            }
        } else if !(out.is_empty() && c[0].is_none()) {
            out.push(c[0].take().unwrap_or_else(|| zero.clone()));
        }
    }
    if out.is_empty() {
        return dmp_zero(tops.len() - 1);
    }
    out
}

/// `dmp_resultant(f, g, u, K)`; `None` if the plain version is needed, or
/// quicker.
pub(crate) fn resultant(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<El> {
    let field = Field::of(k)?;
    if f.len() + g.len() < 6 || f.len() < 2 || g.len() < 2 {
        return None;
    }
    // (SymPy orders them by degree, and does not count what that does to
    // the sign)
    let negate = crate::euclidtools::swap_negates(f.len() as i64 - 1, g.len() as i64 - 1);
    let (f, g) = if f.len() < g.len() { (g, f) } else { (f, g) };
    let (f, g) = (Factor::new(f, u)?, Factor::new(g, u)?);
    let (n, m) = (f.degree(), g.degree());
    let mut tops = vec![];
    let mut points = 1usize;
    for i in 1..=u {
        let by_rows = m * (f.len[i] - 1) + n * (g.len[i] - 1);
        let by_weight = m * f.weight(i) + n * g.weight(i) - n * m;
        tops.push(by_rows.min(by_weight));
        points = points.checked_mul(tops[i - 1] + 1)?;
    }
    if points > 1 << 20 || points > 64 * f.at.len() * g.at.len() {
        return None;
    }
    let one = |p: u64| {
        let len = (&f.len[1..], &g.len[1..]);
        modulo(&f.residues(p), &g.residues(p), len, &tops, p)
    };
    let mut values: Vec<Option<El>> = match field {
        Field::FF(p) => {
            let p = p.as_u64().filter(|p| p >> 31 == 0)?;
            if tops.iter().any(|&t| t as u64 >= p) || !rsympy_ntheory::isprime(&Int::from(p)) {
                return None;
            }
            let el = |c| (c != 0).then(|| El::Ff(Int::from(c)));
            one(p).into_iter().map(el).collect()
        }
        _ => {
            let bits = m as f64 * f.norm() + n as f64 * g.norm() + 1.0;
            if bits * points as f64 > 1e8 {
                return None;
            }
            let (_, values) = lifted(bits, |p| (vec![], one(p)));
            let den = &f.c.den.pow(m as u64) * &g.c.den.pow(n as u64);
            let qq = matches!(field, Field::QQ);
            let el = |c: Int| {
                if c.is_zero() {
                    None
                } else if qq {
                    Some(El::Rat(Rational::new(c, den.clone()).expect("not 0")))
                } else {
                    Some(El::Int(c))
                }
            };
            values.into_iter().map(el).collect()
        }
    };
    if negate {
        values
            .iter_mut()
            .flatten()
            .for_each(|value| *value = k.neg(value));
    }
    Some(if u == 0 {
        values[0].take().unwrap_or_else(|| k.zero())
    } else {
        El::List(nested(&mut values, &tops, &k.zero()))
    })
}

/// Whether polynomials over ZZ or QQ that are not 0 have only constants in
/// common, as far as values modulo one prime can show it: `false` says
/// nothing.
///
/// The leading coefficient (in one generator) of a common factor divides
/// those of f and g. So if one of these does not vanish, neither does the
/// factor's, and its value is a common factor of the same degree.
pub(crate) fn surely_coprime(f: &[El], g: &[El], u: usize) -> bool {
    let (Some(f), Some(g)) = (Factor::new(f, u), Factor::new(g, u)) else {
        return false;
    };
    let p = prime(0);
    let common = |i: &usize| f.len[*i] > 1 && g.len[*i] > 1;
    if !(0..=u).any(|i| common(&i)) {
        return true;
    }
    let powers: Vec<Vec<u64>> = (0..=u)
        .map(|i| {
            let x = (i as u64 + 2) * 1_000_003 + 17;
            let next = |y: &u64| Some(y * x % p);
            std::iter::successors(Some(1), next)
                .take(f.len[i].max(g.len[i]))
                .collect()
        })
        .collect();
    let (a, b) = (f.values(p), g.values(p));
    let image = |f: &Factor, c: &[u64], i: usize| {
        let mut out = vec![0; f.len[i]];
        for (&at, &c) in f.at.iter().zip(c) {
            let (mut rest, mut c, mut e) = (at, c, 0);
            for (j, &s) in f.step.iter().enumerate() {
                let d = (rest / s) as usize;
                rest %= s;
                if j == i {
                    e = d;
                } else if d > 0 {
                    c = c * powers[j][d] % p;
                }
            }
            let o: &mut u64 = &mut out[f.len[i] - 1 - e];
            *o = (*o + c) % p;
        }
        out
    };
    (0..=u).filter(common).all(|i| {
        let (mut a, mut b) = (image(&f, &a, i), image(&g, &b, i));
        in_one_variable(&mut a, &mut b, p) != 0
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::densearith::dmp_mul;
    use crate::densebasic::{dmp_ground_p, dmp_strip, dmp_zero_p};
    use crate::euclidtools::{dmp_gcd, dmp_prs_resultant, dmp_resultant};

    /// Barrett's remainders against the division, at the ends of the range.
    #[test]
    fn remainders() {
        let mut dice = crate::kernels::tests::Dice(0x5eed_0fba_44e7_7777);
        for p in [2u64, 3, 65521, (1 << 31) - 1, 4294967291] {
            let md = Modulus::new(p);
            let ends = [0, 1, p - 1, p, p * p - 1, u64::MAX, u64::MAX - 1];
            for x in ends.into_iter().chain((0..2000).map(|_| dice.next())) {
                assert_eq!(md.rem(x), x % p, "{x} mod {p}");
            }
        }
    }
    use crate::kernels::tests::Dice;

    /// `surely_coprime` never says so of polynomials with a common factor,
    /// and does of nearly all others.
    #[test]
    fn coprime_only_if_it_is() {
        let mut dice = Dice(0x1234_5678_9abc_def1);
        let mut said = 0;
        for round in 0..3000 {
            let (u, k) = (round % 3, [Dom::ZZ, Dom::QQ][round % 2].clone());
            let mut one = || loop {
                let f = dice.dmp(&k, u, [6, 4, 3][u], 1 + round as u64 % 40, 3);
                if !dmp_zero_p(&f, u) {
                    return f;
                }
            };
            let (f, g, h) = (one(), one(), one());
            let known = surely_coprime(&f, &g, u);
            said += usize::from(known);
            assert!(!known || dmp_ground_p(&dmp_gcd(&f, &g, u, &k), None, u));
            if !dmp_ground_p(&h, None, u) {
                let (f, g) = (dmp_mul(&f, &h, u, &k), dmp_mul(&g, &h, u, &k));
                assert!(!surely_coprime(&f, &g, u), "{f:?} {g:?}");
            }
        }
        assert!(said > 1500, "{said}");
    }

    type Element<'a> = dyn FnMut(&mut dyn FnMut(u64) -> u64) -> El + 'a;

    #[test]
    fn as_by_remainders() {
        let mut s = 0x1234_5678_9abc_def1u64;
        let mut dice = |n: u64| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s % n
        };
        let gf = |p: i64| Dom::gf(Int::from(p), true);
        let domains = [Dom::ZZ, Dom::QQ, gf(1009), gf(1_000_003), gf(7)];
        let mut used = 0;
        for round in 0..3000 {
            let k = &domains[round % 5];
            let u = [0, 0, 1, 2][round % 4];
            let size = [5, 1000, 1 << 60][round % 3];
            let sparse = 1 + dice(3);
            let mut element = |dice: &mut dyn FnMut(u64) -> u64| {
                if dice(sparse) > 0 {
                    return k.zero();
                }
                let c = k.from_i64(dice(size) as i64 - size as i64 / 2);
                if k.is_qq() {
                    k.quo(&c, &k.from_i64(1 + dice(5) as i64))
                } else {
                    c
                }
            };
            fn poly(u: usize, n: u64, dice: &mut dyn FnMut(u64) -> u64, one: &mut Element) -> Dmp {
                let len = 1 + dice(n);
                let c = (0..len).map(|_| {
                    if u == 0 {
                        one(dice)
                    } else {
                        El::List(poly(u - 1, 3, dice, one))
                    }
                });
                let c: Vec<El> = c.collect();
                dmp_strip(c, u)
            }
            let n = [12, 5, 4][u];
            let f = poly(u, n, &mut dice, &mut element);
            let g = poly(u, n, &mut dice, &mut element);
            used += usize::from(resultant(&f, &g, u, k).is_some());
            let (fast, plain) = (
                dmp_resultant(&f, &g, u, k),
                dmp_prs_resultant(&f, &g, u, k).0,
            );
            assert_eq!(fast, plain, "{f:?} {g:?} {k:?}");
        }
        assert!(used > 1000, "{used}");
    }
}
