//! `sympy.integrals.trigonometry`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `trigintegrate(f, x, conds)`; `conds` is "piecewise" by default.
pub fn trigintegrate(_f: &Expr, _x: &Expr, _conds: &str) -> Option<Expr> {
    not_ported("trigintegrate")
}
