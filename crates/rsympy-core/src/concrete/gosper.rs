//! `sympy.concrete.gosper`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `gosper_sum(f, k)` with `k = (k, a, b)`; `None` when not summable.
pub fn gosper_sum(_f: &Expr, _k: &Expr) -> Option<Expr> {
    not_ported("gosper_sum")
}
