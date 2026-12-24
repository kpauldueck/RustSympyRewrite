//! `_eval_nseries` of the complete elliptic integrals.

use crate::series::function::eval_nseries as function_nseries;
use crate::series::hooks::prelude::*;
use crate::series::protocol::eval_nseries_to;
use crate::simplify::stages::hyperexpand;

/// `_eval_nseries` of `elliptic_k` and `elliptic_e`.
pub(super) fn nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, _cdir: &Expr) -> Expr {
    let zero = s::zero();
    if e.args().len() > 1 {
        return function_nseries(e, x, n, logx, &zero);
    }
    hyperexpand(&eval_nseries_to(&e.rewrite("hyper"), x, n, logx, &zero))
}
