//! `sympy.integrals.singularityfunctions`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `singularityintegrate(f, x)`.
pub fn singularityintegrate(_f: &Expr, _x: &Expr) -> Option<Expr> {
    not_ported("singularityintegrate")
}
