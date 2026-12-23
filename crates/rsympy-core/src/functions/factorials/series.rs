//! The series methods of `factorial` and `binomial`.

use crate::series::hooks::prelude::*;

/// `factorial._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn factorial_leading_term(e: &Expr, x: &Expr) -> Expr {
    let arg = leading(e.arg(0), x);
    let arg0 = at_zero(&arg, x);
    if yes(arg0.is_zero()) {
        s::one()
    } else if !yes(arg0.is_infinite()) {
        func(e, &arg)
    } else {
        cannot_expand(e)
    }
}

/// `binomial._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn binomial_leading_term(
    e: &Expr,
    x: &Expr,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    own_leading_term(&e.rewrite("gamma"), x, logx, cdir)
}
