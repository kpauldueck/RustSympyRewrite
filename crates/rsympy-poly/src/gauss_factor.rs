//! Factorization over the Gaussian rationals, the short ways.
//!
//! SymPy takes the norm of the polynomial, factors that over the rational
//! numbers and finds each factor again with a gcd. Trigonometric and
//! hyperbolic functions written with `I` lead to such polynomials again and
//! again, and nearly all of them need no norm:
//!
//! - A polynomial `a*x + b` with a and b free of x is irreducible once the
//!   gcd of a and b is taken out.
//! - `x -> I*x` for some of the variables can make every coefficient real,
//!   or every one imaginary (`sinh(x)` is `-I*sin(I*x)`). Its factors over
//!   the rational numbers are fast to find, and one of them is a product
//!   over the Gaussian ones only as `c*g*conjugate(g)`. Then each of its
//!   degrees is even, and its values at real points have one sign.
//!
//! The factors are monic, so they are the same ones; [`sort_factors`] puts
//! them in the order of SymPy.

use rsympy_num::{Int, Rational};

use crate::densearith::*;
use crate::densebasic::*;
use crate::densetools::*;
use crate::domain::Dom;
use crate::el::{Dmp, El};
use crate::euclidtools::dmp_gcd;
use crate::factortools::{by_norm, dmp_factor_list};
use crate::sqfreetools::FactorList;

const K: &Dom = &Dom::QQI;

/// The monic irreducible factors over QQ_I of f, which is not 0, in no
/// special order.
pub(crate) fn factors(f: &[El], u: usize) -> FactorList {
    let (powers, f) = if u == 0 {
        let (j, f) = dup_terms_gcd(f);
        (vec![j], f)
    } else {
        dmp_terms_gcd(f, u, K)
    };
    let mut out: FactorList = vec![];
    for (i, n) in powers.iter().enumerate().filter(|(_, n)| **n > 0) {
        let mut m = vec![0; u + 1];
        m[i] = 1;
        let term: Terms = [(m, K.one())].into_iter().collect();
        out.push((dmp_from_dict(&term, u, K), *n));
    }
    if dmp_ground_p(&f, None, u) {
        return out;
    }
    let f = dmp_ground_monic(&f, u, K);
    let degrees = dmp_degree_list(&f, u);
    if let Some(at) = degrees.iter().position(|d| *d == 1) {
        out.extend(linear(&f, at, u));
    } else if let Some(turned) = turn(&f, u) {
        out.extend(real(&turned, u));
    } else {
        out.extend(by_norm(&f, u).1);
    }
    out
}

/// The factors of f, which has degree 1 in the variable `at`.
fn linear(f: &[El], at: usize, u: usize) -> FactorList {
    if u == 0 {
        return vec![(f.to_vec(), 1)];
    }
    let swap = |f: &[El]| dmp_swap(f, 0, at as i64, u, K);
    let g = swap(f);
    let content = dmp_gcd(g[0].list(), g[1].list(), u - 1, K);
    if dmp_ground_p(&content, None, u - 1) {
        return vec![(f.to_vec(), 1)];
    }
    let rest = (g.iter())
        .map(|c| El::List(dmp_quo(c.list(), &content, u - 1, K)))
        .collect::<Vec<_>>();
    let mut out = vec![(dmp_ground_monic(&swap(&rest), u, K), 1)];
    for (h, n) in factors(&content, u - 1) {
        let h = dmp_ground_monic(&swap(&[El::List(h)]), u, K);
        out.push((h, n));
    }
    out
}

/// f with some variables x replaced by I*x, times a unit, over QQ, and
/// which variables these are.
struct Turned {
    f: Dmp,
    by: Vec<i64>,
}

fn parts(c: &El) -> &(Rational, Rational) {
    match c {
        El::GaussQ(z) => z,
        _ => unreachable!("an element of QQ_I"),
    }
}

fn turn(f: &[El], u: usize) -> Option<Turned> {
    if u > 60 {
        return None;
    }
    // Each term gives an equation over GF(2): the sum of its exponents of
    // the variables that are turned, plus one bit that is the same for all
    // terms (the last one), is 1 if its coefficient is imaginary, else 0.
    let terms = dmp_to_dict(f, u);
    // (the equation and its right side, by its highest bit)
    let mut rows: Vec<(u64, bool)> = vec![];
    let one = 1u64 << (u + 1);
    for (m, c) in terms.iter() {
        let (re, im) = parts(c);
        let imaginary = match (re.is_zero(), im.is_zero()) {
            (false, true) => false,
            (true, false) => true,
            _ => return None,
        };
        let odd = |(i, e): (usize, &i64)| u64::from(*e % 2 == 1) << i;
        let mut row = (m.iter().enumerate().map(odd).sum::<u64>() | one, imaginary);
        for r in &rows {
            if row.0 & highest(r.0) != 0 {
                row = (row.0 ^ r.0, row.1 ^ r.1);
            }
        }
        if row.0 != 0 {
            rows.push(row);
        } else if row.1 {
            return None;
        }
    }
    // (free ones are 0; a row has only bits below its own that rows after it
    // may settle, and bits of rows before it are cleared)
    let mut known = 0u64;
    for r in rows.iter().rev() {
        let others = (r.0 & !highest(r.0) & known).count_ones() % 2 == 1;
        if r.1 ^ others {
            known |= highest(r.0);
        }
    }
    let by: Vec<i64> = (0..=u).map(|i| (known >> i & 1) as i64).collect();
    let turned = turned_terms(&terms, &by);
    let imaginary = known & one != 0;
    let mut g = Terms::default();
    for (m, c) in turned.iter() {
        let (re, im) = parts(c);
        let (value, other) = if imaginary { (im, re) } else { (re, im) };
        if !other.is_zero() {
            return None;
        }
        g.insert(m.clone(), El::Rat(value.clone()));
    }
    let f = dmp_from_dict(&g, u, &Dom::QQ);
    Some(Turned { f, by })
}

fn highest(row: u64) -> u64 {
    1 << (63 - row.leading_zeros())
}

/// The terms of f where each variable x is I**by*x.
fn turned_terms(f: &Terms, by: &[i64]) -> Terms {
    let mut out = Terms::default();
    for (m, c) in f.iter() {
        let turns: i64 = m.iter().zip(by).map(|(e, b)| e * b).sum();
        let (re, im) = parts(c).clone();
        let c = match turns.rem_euclid(4) {
            0 => (re, im),
            1 => (-im, re),
            2 => (-re, -im),
            _ => (im, -re),
        };
        out.insert(m.clone(), El::GaussQ(Box::new(c)));
    }
    out
}

fn real(turned: &Turned, u: usize) -> FactorList {
    let back: Vec<i64> = turned.by.iter().map(|b| -b).collect();
    let mut out = vec![];
    for (g, n) in dmp_factor_list(&turned.f, u, &Dom::QQ).1 {
        let over = dmp_convert(&g, u, &Dom::QQ, K);
        let g = if stays_whole(&g, u) {
            vec![(over, 1)]
        } else {
            by_norm(&over, u).1
        };
        for (h, m) in g {
            let h = turned_terms(&dmp_to_dict(&h, u), &back);
            let h = dmp_ground_monic(&dmp_from_dict(&h, u, K), u, K);
            out.push((h, n * m));
        }
    }
    out
}

/// Whether g, irreducible over QQ, is surely irreducible over QQ_I.
fn stays_whole(g: &[El], u: usize) -> bool {
    if dmp_degree_list(g, u).iter().any(|d| d % 2 == 1) {
        return true;
    }
    let mut signs = (false, false);
    for n in 0..12i64 {
        // (small numbers, not the same for each variable)
        let at = |i: usize| (n * (2 * i as i64 + 1) + i as i64) % 7 - 3;
        let point: Vec<El> = (0..=u)
            .map(|i| El::Rat(Rational::from_int(Int::from(at(i)))))
            .collect();
        let El::Rat(value) = dmp_eval_tail(g, &point, u, &Dom::QQ) else {
            return false;
        };
        if value.numer().is_positive() {
            signs.0 = true;
        } else if value.numer().is_negative() {
            signs.1 = true;
        }
        if signs == (true, true) {
            return true;
        }
    }
    false
}

#[cfg(test)]
mod tests {
    use super::factors;
    use crate::densearith::*;
    use crate::densebasic::*;
    use crate::densetools::dmp_ground_monic;
    use crate::domain::Dom;
    use crate::el::{Dmp, El};
    use crate::factortools::{by_norm, sort_factors};

    /// Small numbers, the same ones in each run.
    struct Numbers(u64);

    impl Numbers {
        fn below(&mut self, n: u64) -> i64 {
            self.0 = self
                .0
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((self.0 >> 33) % n) as i64
        }

        fn poly(&mut self, u: usize, kind: i64) -> Dmp {
            let k = &Dom::QQI;
            let mut f = Terms::default();
            for _ in 0..2 + self.below(3) {
                let m: Vec<i64> = (0..=u).map(|_| self.below(3)).collect();
                let (a, b) = (self.below(7) - 3, self.below(5) - 2);
                let c = match kind {
                    0 => k.from_i64(a),
                    // real once the first variable is turned
                    1 if m[0] % 2 == 1 => gauss(0, a),
                    1 => k.from_i64(a),
                    _ => gauss(a, b),
                };
                if c.truthy() {
                    f.insert(m, c);
                }
            }
            dmp_from_dict(&f, u, k)
        }
    }

    fn gauss(a: i64, b: i64) -> El {
        let q = |n: i64| rsympy_num::Rational::from_int(rsympy_num::Int::from(n));
        El::GaussQ(Box::new((q(a), q(b))))
    }

    #[test]
    fn the_factors_that_the_norm_gives() {
        let k = &Dom::QQI;
        let mut numbers = Numbers(7);
        let (mut compared, mut split) = (0, 0);
        for i in 0..600 {
            let (u, kind) = (i % 3, (i / 3 % 3) as i64);
            let (f, g) = (numbers.poly(u, kind), numbers.poly(u, kind));
            let mut f = dmp_mul(&f, &g, u, k);
            if i % 5 == 0 {
                f = dmp_mul(&f, &g, u, k);
            }
            if dmp_ground_p(&f, None, u) {
                continue;
            }
            let f = dmp_ground_monic(&f, u, k);
            let (mut a, mut b) = (factors(&f, u), by_norm(&f, u).1);
            sort_factors(&mut a, k);
            sort_factors(&mut b, k);
            assert_eq!(a, b, "{f:?}");
            compared += 1;
            split += usize::from(a.len() > 1);
        }
        assert!(compared > 400 && split > 200, "{compared} {split}");
    }
}
