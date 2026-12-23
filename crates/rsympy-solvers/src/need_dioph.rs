//! What `dioph` needs besides [`crate::need`].

use rsympy_core::error::not_ported;
use rsympy_core::expr::Expr;

pub(crate) use crate::need::*;

/// `Poly(e).total_degree()`
pub(crate) fn poly_total_degree(e: &Expr) -> i64 {
    let _ = e;
    not_ported("Poly")
}

/// `p = Poly(e)`: `p.gens` and `p.as_expr()`. (`GeneratorsNeeded` is a
/// `TypeError` for the caller, `diophantine`.)
pub(crate) fn poly_as_expr(e: &Expr) -> (Vec<Expr>, Expr) {
    let _ = e;
    not_ported("Poly")
}

/// `solveset_real(f, symbol)`
pub(crate) fn solveset_real(f: &Expr, symbol: &Expr) -> Expr {
    let _ = (f, symbol);
    not_ported("solveset_real")
}

/// `Matrix(rows, cols, entries)`, as an object
pub(crate) fn matrix(rows: usize, cols: usize, entries: &[Expr]) -> rsympy_core::parsing::Obj {
    let _ = (rows, cols, entries);
    not_ported("Matrix")
}
