//! `sympy.integrals.manualintegrate`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `manualintegrate(f, var)`.
pub fn manualintegrate(_f: &Expr, _var: &Expr) -> Expr {
    not_ported("manualintegrate")
}
