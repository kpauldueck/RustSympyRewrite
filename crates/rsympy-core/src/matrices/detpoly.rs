//! Determinants of matrices of polynomials, computed in their ring.
//!
//! `_det_bareiss` expands and cancels every entry of every step as an
//! expression. If all entries are polynomials in symbols, each of these
//! entries is a polynomial again, and only the last one is seen.

use rsympy_poly::rings::PolyElem;

use super::{Mat, simp};
use crate::expr::Expr;
use crate::polys::{domains::poly_as_expr, polytools};

/// `_det_bareiss(M)`; `None` if it has to be done with expressions.
pub(super) fn det(m: &Mat) -> Option<Expr> {
    let n = m.rows();
    if n < 3 || !simp::intermediate(true) {
        return None;
    }
    let entries = m.flat();
    if !entries.iter().all(is_polynomial) {
        return None;
    }
    let (ring, polys, opt) = polytools::sring(&entries, &Default::default());
    if ring.symbols.is_empty() || !(ring.domain.is_zz() || ring.domain.is_qq()) {
        return None;
    }
    let rows: Vec<Vec<PolyElem>> = polys.chunks(n).map(<[_]>::to_vec).collect();
    let det = if ring.symbols.len() > n && n < 16 {
        by_minors(&rows).or_else(|| bareiss(rows))?
    } else {
        bareiss(rows)?
    };
    Some(poly_as_expr(&det, Some(&opt.gens)))
}

/// The determinant as `_det_bareiss` computes it; `None` if a step of it
/// might not be a polynomial.
fn bareiss(mut rows: Vec<Vec<PolyElem>>) -> Option<PolyElem> {
    let mut last: Option<PolyElem> = None;
    let mut negative = false;
    while rows.len() > 1 {
        let Some(at) = rows.iter().position(|r| !r[0].is_zero()) else {
            return Some(rows[0][0].ring.zero());
        };
        negative ^= at % 2 == 1;
        let top = rows.remove(at);
        for row in &mut rows {
            let mut next = Vec::with_capacity(top.len() - 1);
            for (a, b) in top.iter().zip(&*row).skip(1) {
                let e = top[0].mul(b).sub(&a.mul(&row[0]));
                next.push(match &last {
                    Some(d) => {
                        let q = e.exquo(d);
                        if stays_a_fraction(&q, d) {
                            return None;
                        }
                        q
                    }
                    None => e,
                });
            }
            *row = next;
        }
        last = top.into_iter().next();
    }
    let det = &rows[0][0];
    Some(if negative { det.neg() } else { det.clone() })
}

/// The same from the minors of the first 1, 2, ... columns, each expanded
/// along its last one. With many symbols that is far less work, as nothing
/// is computed that later has to be divided out.
fn by_minors(rows: &[Vec<PolyElem>]) -> Option<PolyElem> {
    let n = rows.len();
    let zero = rows[0][0].ring.zero();
    // by the set of rows, as bits
    let mut minors = vec![zero.clone(); 1 << n];
    minors[0] = zero.ring.one();
    // (without constant terms no minor is a constant but zero)
    let constants = rows
        .iter()
        .flatten()
        .any(|a| !a.ring.domain.is_zero(&a.constant()));
    // the rows of the pivots of `_det_bareiss`
    let mut pivots = 0_usize;
    for k in 1..=n {
        for set in (0..1_usize << n).filter(|s| s.count_ones() as usize == k) {
            let (mut plus, mut minus) = (Vec::new(), Vec::new());
            for (at, i) in (0..n).filter(|i| set >> i & 1 == 1).enumerate() {
                let (a, m) = (&rows[i][k - 1], &minors[set & !(1 << i)]);
                if !a.is_zero() && !m.is_zero() {
                    let to = if (at + k) % 2 == 1 {
                        &mut plus
                    } else {
                        &mut minus
                    };
                    to.push(a.mul(m));
                }
            }
            minors[set] = sum(plus, &zero).sub(&sum(minus, &zero));
        }
        for set in (0..1_usize << n).filter(|s| s.count_ones() as usize == k - 1) {
            minors[set] = zero.clone();
        }
        let Some(i) = (0..n)
            .filter(|i| pivots >> i & 1 == 0)
            .find(|i| !minors[pivots | 1 << i].is_zero())
        else {
            return Some(zero);
        };
        pivots |= 1 << i;
        // (then an entry of a later step might stay a fraction)
        if constants && k + 1 < n && minors[pivots].d.len() == 2 {
            return None;
        }
    }
    minors.pop()
}

/// The sum of `v`, two and two.
fn sum(mut v: Vec<PolyElem>, zero: &PolyElem) -> PolyElem {
    while v.len() > 1 {
        v = v
            .chunks(2)
            .map(|c| c.get(1).map_or_else(|| c[0].clone(), |b| c[0].add(b)))
            .collect();
    }
    v.pop().unwrap_or_else(|| zero.clone())
}

/// Whether `_dotprodsimp` might leave `q` as a fraction over `d`. It only
/// cancels what has 6 operations or more, and `x/(x + 1) + 1/(x + 1)` has
/// fewer. With a third term, or a numerator that is not a symbol or one,
/// there are enough.
fn stays_a_fraction(q: &PolyElem, d: &PolyElem) -> bool {
    d.d.len() == 2 && q.is_ground() && !q.is_zero()
}

/// Whether `e` consists of rational numbers and commutative symbols, their
/// sums, products and powers with natural numbers.
fn is_polynomial(e: &Expr) -> bool {
    if e.is_Add() || e.is_Mul() {
        return e.args().iter().all(is_polynomial);
    }
    if e.is_Pow() {
        let args = e.args();
        return args[1].is_Integer()
            && args[1].is_nonnegative() == Some(true)
            && is_polynomial(&args[0]);
    }
    e.is_Rational() || (e.is_Symbol() && e.is_commutative() == Some(true))
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::{numbers::s, ops, symbol::symbol};

    /// The same determinants as with expressions.
    pub(crate) fn like_expressions() {
        let gens = ["x", "y", "a", "b", "c", "d", "e"].map(symbol);
        let mut seed = 3_u64;
        let mut next = |n: usize| {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as usize % n
        };
        let mut done = 0;
        for round in 0..200 {
            let n = 3 + round % 2;
            let gens = &gens[..1 + round % 7];
            let mut entry = || {
                let x = &gens[next(gens.len())];
                let y = &gens[next(gens.len())];
                let c = Expr::integer(next(7) as i64 - 3);
                match next(6) {
                    0 => s::zero(),
                    1 => c,
                    2 => ops::add(x, &c),
                    3 => ops::mul(x, y),
                    4 => ops::mul(&ops::add(x, &c), y),
                    _ => x.clone(),
                }
            };
            let entries = (0..n * n).map(|_| entry()).collect();
            let m = Mat::new(super::super::MatClass::Dense, n, n, entries);
            if let Some(got) = det(&m) {
                let want = m.det_bareiss_with(&simp::is_zero_after_expand_mul);
                assert_eq!(got, want, "{:?}", m.flat());
                done += 1;
            }
        }
        assert!(done > 150, "{done}");
    }
}
