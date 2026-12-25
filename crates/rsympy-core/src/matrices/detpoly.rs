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
    let mut rows: Vec<Vec<PolyElem>> = polys.chunks(n).map(<[_]>::to_vec).collect();
    let mut last: Option<PolyElem> = None;
    let mut negative = false;
    while rows.len() > 1 {
        let Some(at) = rows.iter().position(|r| !r[0].is_zero()) else {
            return Some(crate::numbers::s::zero());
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
    let det = if negative { det.neg() } else { det.clone() };
    Some(poly_as_expr(&det, Some(&opt.gens)))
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
