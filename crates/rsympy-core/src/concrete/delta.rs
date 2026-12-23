//! `sympy.concrete.delta`: sums and products of `KroneckerDelta`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `deltasummation(f, limit, no_piecewise)`.
pub fn deltasummation(_f: &Expr, _limit: &Expr, _no_piecewise: bool) -> Expr {
    not_ported("deltasummation")
}

/// `deltaproduct(f, limit)`.
pub fn deltaproduct(_f: &Expr, _limit: &Expr) -> Expr {
    not_ported("deltaproduct")
}
