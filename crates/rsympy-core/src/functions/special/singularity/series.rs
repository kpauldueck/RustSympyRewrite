//! The series methods of `SingularityFunction`.

use crate::series::hooks::prelude::*;
use crate::series::protocol::eval_nseries_to;

/// What both methods return: 0, 1 at the jump of a step, and `power(shift)`
/// where the function is a power, `shift` being the distance from `a`.
fn value_at_zero(e: &Expr, x: &Expr, cdir: &Expr, power: impl Fn(&Expr) -> Expr) -> Expr {
    let (z, a, n) = (e.arg(0), e.arg(1), e.arg(2));
    let shift = at_zero(&(z - a), x);
    if ops::lt(n, &s::zero()).truthy() {
        s::zero()
    } else if yes(n.is_zero()) && yes(shift.is_zero()) {
        if *cdir == s::negative_one() {
            s::zero()
        } else {
            s::one()
        }
    } else if yes(shift.is_positive()) {
        power(&shift)
    } else {
        s::zero()
    }
}

/// `SingularityFunction._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn leading_term(e: &Expr, x: &Expr, _logx: Option<&Expr>, cdir: &Expr) -> Expr {
    value_at_zero(e, x, cdir, |shift| ops::pow(shift, e.arg(2)))
}

/// `SingularityFunction._eval_nseries(x, n, logx, cdir)`, whose `n` is
/// overwritten by the exponent.
pub(super) fn nseries(e: &Expr, x: &Expr, _n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let (z, a, n) = (e.arg(0), e.arg(1), e.arg(2));
    value_at_zero(e, x, cdir, |_| {
        eval_nseries_to(&ops::pow(&(z - a), n), x, n, logx, cdir)
    })
}
