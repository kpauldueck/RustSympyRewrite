//! The series methods of `zeta`.

use crate::error::{ErrorKind, catch_kind, raise};
use crate::series::hooks::prelude::*;
use crate::series::protocol::function_eval_as_leading_term;

/// `zeta._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>) -> Expr {
    let a = e.args().get(1).cloned().unwrap_or_else(s::one);
    let Some((_, exponent)) = catch_kind(ErrorKind::NotImplementedError, || {
        leadterm(&a, x, None, &s::zero())
    }) else {
        return e.clone();
    };
    if yes(exponent.is_negative()) && !yes(e.arg(0).is_positive()) {
        raise(ErrorKind::NotImplementedError, "");
    }
    function_eval_as_leading_term(e, x, logx)
}
