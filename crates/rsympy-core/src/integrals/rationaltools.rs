//! `sympy.integrals.rationaltools`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `ratint(f, x, **flags)`; `real` is the flag of that name.
pub fn ratint(_f: &Expr, _x: &Expr, _real: Option<bool>) -> Expr {
    not_ported("ratint")
}
