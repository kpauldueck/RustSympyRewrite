//! `_eval_nseries` of `polylog`.

use crate::add::add;
use crate::functions::ceiling;
use crate::functions::special::series::{leading_exponent, order_of};
use crate::series::function::{eval_nseries as function_nseries, range_stop};
use crate::series::hooks::prelude::*;
use crate::series::protocol::eval_nseries_to;

/// `polylog._eval_nseries(x, n, logx, cdir)`.
pub(super) fn polylog_nseries(
    e: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    let (nu, z) = (e.arg(0), e.arg(1));
    let mut z0 = at_zero(z, x);
    if is(&z0, C::NaN) {
        z0 = limit_from(z, x, cdir);
    }
    if yes(z0.is_zero()) {
        // In case of powers less than 1, number of terms need to be computed
        // separately to avoid repeated callings of _eval_nseries with wrong n
        let Some(ex) = leading_exponent(z, x) else {
            return e.clone();
        };
        if yes(ex.is_positive()) {
            let newn = ceiling(&(n / &ex));
            let o = order_of(x, n);
            let r = remove_o(&eval_nseries_to(z, x, n, logx, cdir));
            if is(&r, C::Zero) {
                return o;
            }
            let mut term = r.clone();
            let mut terms = vec![term.clone()];
            for k in 2..range_stop(&newn) {
                term = term * &r;
                terms.push(&term / ops::pow(&int(k), nu));
            }
            return add(terms) + o;
        }
    }
    function_nseries(e, x, n, logx, cdir)
}
