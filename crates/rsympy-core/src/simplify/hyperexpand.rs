//! `sympy.simplify.hyperexpand`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `hyperexpand(f, allow_hyper, rewrite, place)`; `rewrite` is "default" by default.
pub fn hyperexpand(
    _f: &Expr,
    _allow_hyper: bool,
    _rewrite: Option<&str>,
    _place: Option<&Expr>,
) -> Expr {
    not_ported("hyperexpand")
}
