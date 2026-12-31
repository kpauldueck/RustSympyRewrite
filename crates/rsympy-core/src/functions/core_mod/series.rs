//! The series methods of `Mod`, which are those of its rewrite with
//! `floor`.

use crate::series::hooks::prelude::*;

/// `Mod._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    own_leading_term(&e.rewrite("floor"), x, logx, cdir)
}

/// `Mod._eval_nseries(x, n, logx, cdir)`.
pub(super) fn nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    eval_nseries(&e.rewrite("floor"), x, n, logx, cdir)
}
