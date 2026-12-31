//! A quick proof that two polynomials over ZZ in several variables have no
//! common divisor but a number.
//!
//! A common divisor that contains `x` keeps its degree in `x` if the other
//! variables are replaced by numbers modulo a prime, as long as the leading
//! coefficient of one of the two does not vanish. So if the images have no
//! common divisor for every variable, nor do the polynomials.

use rsympy_num::Int;

use crate::densebasic::{Terms, dmp_to_dict};
use crate::domain::Dom;
use crate::el::El;
use crate::rings::PolyElem;
use crate::zp::{Zp, strip};

const P: u64 = (1 << 31) - 1;

/// Whether `f` and `g` are known to have only numbers as common divisors.
pub(crate) fn coprime(f: &PolyElem, g: &PolyElem) -> bool {
    let n = f.ring.ngens();
    let zp = Zp::new(&Int::from(P)).expect("a small prime");
    let (Some(f), Some(g)) = (Image::new(&f.d, n, &zp), Image::new(&g.d, n, &zp)) else {
        return false;
    };
    (0..n)
        .filter(|&x| f.degree[x] > 0 && g.degree[x] > 0)
        .all(|x| {
            let (a, b) = (f.only(x, &zp), g.only(x, &zp));
            a.len().max(1) - 1 == f.degree[x] && !b.is_empty() && zp.gcd(&a, &b).len() == 1
        })
}

/// Whether `f`, over ZZ or QQ, is known to have no square of a polynomial as
/// a divisor: the image in each variable has none.
pub(crate) fn square_free(f: &[El], u: usize, k: &Dom) -> bool {
    if u == 0 || !(k.is_zz() || k.is_qq()) {
        return false;
    }
    let terms = dmp_to_dict(f, u);
    let zp = Zp::new(&Int::from(P)).expect("a small prime");
    let Some(f) = Image::new(&terms, u + 1, &zp) else {
        return false;
    };
    (0..=u).filter(|&x| f.degree[x] > 1).all(|x| {
        let a = f.only(x, &zp);
        a.len() == f.degree[x] + 1 && zp.gcd(&a, &zp.diff(&a)).len() == 1
    })
}

/// Whether the polynomials, over ZZ or QQ and none of them 0, are known to
/// have only numbers as common divisors.
pub(crate) fn numbers_only(all: &[&[El]], u: usize, k: &Dom) -> bool {
    if !(k.is_zz() || k.is_qq()) {
        return false;
    }
    let zp = Zp::new(&Int::from(P)).expect("a small prime");
    let mut left: Vec<usize> = (0..=u).collect();
    let mut found = vec![(false, vec![]); u + 1];
    for f in all {
        let terms = dmp_to_dict(f, u);
        let Some(f) = Image::new(&terms, u + 1, &zp) else {
            return false;
        };
        left.retain(|&x| {
            if f.degree[x] == 0 {
                return false;
            }
            let a = f.only(x, &zp);
            let (whole, gcd) = &mut found[x];
            // (the gcd keeps a divisor's degree if one leading coefficient
            // stays)
            *whole |= a.len() == f.degree[x] + 1;
            *gcd = zp.gcd(gcd, &a);
            !(*whole && gcd.len() == 1)
        });
        if left.is_empty() {
            return true;
        }
    }
    false
}

/// The terms of a polynomial at one point modulo the prime.
struct Image<'a> {
    terms: Vec<(&'a [i64], u64)>,
    degree: Vec<usize>,
    /// The powers of the inverse of each variable's value.
    inverse: Vec<Vec<u64>>,
}

impl Image<'_> {
    fn new<'a>(f: &'a Terms, n: usize, zp: &Zp) -> Option<Image<'a>> {
        let mut degree = vec![0; n];
        for m in f.keys() {
            for (d, e) in degree.iter_mut().zip(m) {
                *d = (*d).max(usize::try_from(*e).ok()?);
            }
        }
        // (high powers are left to the plain way)
        if degree.iter().any(|d| *d > 200) {
            return None;
        }
        let powers = |a: u64, d: usize| -> Vec<u64> {
            std::iter::successors(Some(1), |b| Some(zp.times(*b, a)))
                .take(d + 1)
                .collect()
        };
        // any numbers will do
        let value = |i: usize| 2 + (i as u64 + 1) * 0x2545_F491 % (P - 2);
        let at: Vec<_> = (0..n).map(|i| powers(value(i), degree[i])).collect();
        let inverse = (0..n)
            .map(|i| {
                let d = degree[i];
                if d == 0 {
                    vec![1]
                } else {
                    powers(zp.inv(value(i)), d)
                }
            })
            .collect();
        let p = Int::from(P);
        let mut terms = Vec::with_capacity(f.len());
        for (m, c) in f.iter() {
            let word = |c: &Int| match c.as_i64() {
                Some(c) => Some(c.rem_euclid(P as i64) as u64),
                None => c.py_mod(&p).ok()?.as_u64(),
            };
            let mut c = match c {
                El::Int(c) => word(c)?,
                El::Rat(c) => match word(c.denom())? {
                    0 => return None,
                    1 => word(c.numer())?,
                    d => zp.times(word(c.numer())?, zp.inv(d)),
                },
                _ => return None,
            };
            for (e, at) in m.iter().zip(&at) {
                if *e > 0 {
                    c = zp.times(c, at[*e as usize]);
                }
            }
            terms.push((&m[..], c));
        }
        Some(Image {
            terms,
            degree,
            inverse,
        })
    }

    /// The image in which `x` stays a variable: coefficients from the
    /// leading one down.
    fn only(&self, x: usize, zp: &Zp) -> Vec<u64> {
        let d = self.degree[x];
        let mut out = vec![0; d + 1];
        for (m, c) in &self.terms {
            let to = &mut out[d - m[x] as usize];
            *to = (*to + zp.times(*c, self.inverse[x][m[x] as usize])) % P;
        }
        strip(out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::densearith::{dmp_mul, dmp_neg};
    use crate::densebasic::{dmp_from_dict, dmp_ground_lc, dmp_ground_p, dmp_zero, dmp_zero_p};
    use crate::densetools::dmp_diff_in;
    use crate::el::{Name, Obj};
    use crate::euclidtools::dmp_gcd;
    use crate::orderings::Order;
    use crate::rings::PolyRing;

    #[test]
    fn like_the_gcd() {
        let ring = PolyRing::new(
            ["x", "y", "z"].map(|s| Obj::new(Name(s.into()))).to_vec(),
            Dom::ZZ,
            Order::Lex,
        );
        let mut seed = 9_u64;
        let mut next = |n: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) % n
        };
        let mut poly = |terms: u64, degree: u64| {
            let term = |_| {
                let m = (0..3).map(|_| next(degree) as i64).collect();
                (m, El::Int(Int::from(next(9) as i64 - 4)))
            };
            let terms: Vec<_> = (0..terms).map(term).collect();
            ring.from_terms(terms)
        };
        let (mut yes, mut no) = (0, 0);
        for round in 0..600 {
            let (mut f, mut g) = (poly(4, 3), poly(4, 3));
            if round % 2 == 0 {
                let h = poly(2, 2);
                (f, g) = (f.mul(&h), g.mul(&h));
            }
            if f.is_zero() || g.is_zero() {
                continue;
            }
            let numbers_only = f.cofactors(&g).0.is_ground();
            let found = coprime(&f, &g);
            if found {
                // the same terms in the same order, but for the sign
                let (_, p, q) = f.cofactors(&g);
                let list = |f: &PolyElem| {
                    f.d.iter()
                        .map(|(m, c)| (m.clone(), c.clone()))
                        .collect::<Vec<_>>()
                };
                let same =
                    |a: &PolyElem, b: &PolyElem| list(a) == list(b) || list(a) == list(&b.neg());
                let (a, b) = f.without_gcd(&g);
                assert!(same(&a, &p) && same(&b, &q), "{f:?} {g:?}");
            }
            assert!(!found || numbers_only);
            *(if numbers_only { &mut yes } else { &mut no }) += 1;
            // (at this point almost never missed)
            assert_eq!(found, numbers_only);
        }
        assert!(yes > 100 && no > 100, "{yes} {no}");
    }

    /// Where the proof succeeds, SymPy's way finds the same.
    #[test]
    fn square_free_like_the_gcds() {
        let mut seed = 5_u64;
        let mut next = |n: u64| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) % n
        };
        let mut poly = |k: &Dom, terms: u64, degree: u64| {
            let term = |_| {
                let m = (0..3).map(|_| next(degree) as i64).collect();
                let c = k.from_i64(next(9) as i64 - 4);
                (
                    m,
                    if k.is_qq() {
                        k.quo(&c, &k.from_i64(6))
                    } else {
                        c
                    },
                )
            };
            let terms: Terms = (0..terms)
                .map(term)
                .collect::<Vec<_>>()
                .into_iter()
                .collect();
            dmp_from_dict(&terms, 2, k)
        };
        let (mut yes, mut no) = (0, 0);
        for round in 0..600 {
            let k = &[Dom::ZZ, Dom::QQ][round % 2];
            let mut f = poly(k, 4, 3);
            if round % 4 < 2 {
                let h = poly(k, 2, 2);
                f = dmp_mul(&f, &dmp_mul(&h, &h, 2, k), 2, k);
            }
            if dmp_zero_p(&f, 2) {
                continue;
            }
            if k.is_negative(&dmp_ground_lc(&f, 2, k)) {
                f = dmp_neg(&f, 2, k);
            }
            let gcd = (0..3).fold(f.clone(), |g, i| {
                dmp_gcd(&g, &dmp_diff_in(&f, 1, i, 2, k), 2, k)
            });
            let plain = dmp_ground_p(&gcd, None, 2);
            assert_eq!(square_free(&f, 2, k), plain, "{f:?}");
            assert!(!plain || k.is_positive(&dmp_ground_lc(&gcd, 2, k)), "{f:?}");
            let parts: Vec<&[El]> = f.iter().map(|c| &c.list()[..]).collect();
            let parts: Vec<&[El]> = parts.into_iter().filter(|c| !dmp_zero_p(c, 1)).collect();
            let gcd = parts.iter().fold(dmp_zero(1), |g, c| dmp_gcd(&g, c, 1, k));
            assert_eq!(
                numbers_only(&parts, 1, k),
                dmp_ground_p(&gcd, None, 1),
                "{f:?}"
            );
            *(if plain { &mut yes } else { &mut no }) += 1;
        }
        assert!(yes > 100 && no > 100, "{yes} {no}");
    }
}
