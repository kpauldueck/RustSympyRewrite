//! `sympy.integrals.heurisch`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `heurisch(f, x)` with its default options.
pub fn heurisch(_f: &Expr, _x: &Expr) -> Option<Expr> {
    not_ported("heurisch")
}

/// `heurisch_wrapper(f, x)` with its default options.
pub fn heurisch_wrapper(_f: &Expr, _x: &Expr) -> Option<Expr> {
    not_ported("heurisch_wrapper")
}
