//! `Expr.aseries`: asymptotic expansion, by Gruntz's algorithm.

use crate::error::not_ported;
use crate::expr::Expr;

/// `e.aseries(x, n, bound, hir)`.
pub fn aseries(e: &Expr, x: Option<&Expr>, n: i64, bound: i64, hir: bool) -> Expr {
    let _ = (e, x, n, bound, hir);
    not_ported("Expr.aseries")
}
