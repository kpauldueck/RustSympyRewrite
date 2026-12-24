//! The series methods of `hyper` and `meijerg`.

use crate::add::add;
use crate::functions::factorials::{factorial, rf};
use crate::functions::special::series::order_of;
use crate::mul::mul;
use crate::series::function::{eval_nseries as function_nseries, range_stop};
use crate::series::hooks::prelude::*;
use crate::series::protocol::function_eval_as_leading_term;
use crate::simplify::stages::hyperexpand;

/// `hyper._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn hyper_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let arg = e.arg(2);
    let mut x0 = at_zero(arg, x);
    if is(&x0, C::NaN) {
        x0 = limit_from(arg, x, cdir);
    }
    if is(&x0, C::Zero) {
        return s::one();
    }
    function_eval_as_leading_term(e, x, logx)
}

/// `hyper._eval_nseries(x, n, logx, cdir)`.
pub(super) fn hyper_nseries(
    e: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    _cdir: &Expr,
) -> Expr {
    let (ap, bq, arg) = (e.arg(0), e.arg(1), e.arg(2));
    let x0 = limit_at_zero(arg, x);
    if !(arg == x && x0 == s::zero()) {
        // It would be better to do something with arg.nseries here, rather
        // than falling back on Function._eval_nseries. The code below
        // though is not sufficient if arg is something like x/(x+1).
        return hyperexpand(&function_nseries(e, x, n, logx, &s::zero()));
    }
    let product =
        |parameters: &Expr, i: &Expr| mul(parameters.args().iter().map(|a| rf(a, i)).collect());
    let terms = (0..range_stop(n))
        .map(|i| {
            let i = int(i);
            (product(ap, &i) / product(bq, &i)) * ops::pow(arg, &i) / factorial(&i)
        })
        .collect();
    add(terms) + order_of(x, n)
}

/// `meijerg._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn meijerg_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    as_leading_term(&hyperexpand(e), x, logx, cdir)
}
