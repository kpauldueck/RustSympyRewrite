//! The series methods of `Piecewise`.

use super::piecewise;
use crate::error::{ErrorKind, raise};
use crate::series::hooks::prelude::*;

/// `Piecewise._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn leading_term(e: &Expr, x: &Expr) -> Expr {
    let holds = |c: &Expr| *c == s::true_();
    for ec in e.args() {
        let (e, c) = (ec.arg(0), ec.arg(1));
        if holds(c) || holds(&at_zero(c, x)) {
            return leading(e, x);
        }
    }
    // (None in SymPy, for which `as_leading_term` raises this)
    raise(
        ErrorKind::NotImplementedError,
        format!("as_leading_term({e}, {x})"),
    )
}

/// `Piecewise._eval_nseries(x, n, logx, cdir)`.
pub(super) fn nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    piecewise(
        e.args()
            .iter()
            .map(|ec| (plain_nseries(ec.arg(0), x, n, logx), ec.arg(1).clone()))
            .collect(),
    )
}
