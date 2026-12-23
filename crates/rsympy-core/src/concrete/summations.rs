//! `sympy.concrete.summations`: `Sum.doit` and the functions behind it.

use crate::error::not_ported;
use crate::expr::Expr;

/// `summation(f, *symbols)`.
pub fn summation(_f: &Expr, _symbols: &[crate::concrete::Limit]) -> Expr {
    not_ported("summation")
}

/// `eval_sum(f, limits)`.
pub fn eval_sum(_f: &Expr, _limits: &Expr) -> Option<Expr> {
    not_ported("eval_sum")
}
