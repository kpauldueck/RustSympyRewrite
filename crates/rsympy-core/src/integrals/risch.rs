//! `sympy.integrals.risch`: the transcendental Risch algorithm.

use crate::error::not_ported;
use crate::expr::Expr;

/// `risch_integrate(f, x)` with its default options.
pub fn risch_integrate(_f: &Expr, _x: &Expr) -> Expr {
    not_ported("risch_integrate")
}
