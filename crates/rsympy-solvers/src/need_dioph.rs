//! What `dioph` needs besides [`crate::need`].

use rsympy_core::expr::Expr;
use rsympy_core::matrices::{Mat, MatClass};
use rsympy_core::parsing::{Obj, matobj};
use rsympy_core::polys::poly::Poly;

pub(crate) use crate::need::*;
pub(crate) use crate::solveset::solveset_real;

/// `Poly(e).total_degree()`
pub(crate) fn poly_total_degree(e: &Expr) -> i64 {
    Poly::with_gens(e, &[]).rep.total_degree()
}

/// `p = Poly(e)`: `p.gens` and `p.as_expr()`. (`GeneratorsNeeded` is a
/// `TypeError` for the caller, `diophantine`.)
pub(crate) fn poly_as_expr(e: &Expr) -> (Vec<Expr>, Expr) {
    let p = Poly::with_gens(e, &[]);
    let e = p.as_expr();
    (p.gens, e)
}

/// `Matrix(rows, cols, entries)`, as an object
pub(crate) fn matrix(rows: usize, cols: usize, entries: &[Expr]) -> Obj {
    matobj::wrap(Mat::new(MatClass::Dense, rows, cols, entries.to_vec()))
}
