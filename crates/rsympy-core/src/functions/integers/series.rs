//! The series methods of `floor` and `ceiling`.

use crate::accumbounds::{self, is_bounds};
use crate::error::{ErrorKind, raise};
use crate::series::hooks::prelude::*;

/// The value of `floor` or `ceiling` where its argument passes the integer
/// `r` in the direction of `cdir`.
fn beside_integer(e: &Expr, x: &Expr, r: Expr, cdir: &Expr) -> Expr {
    let floor = e.is_cls(C::Floor);
    let ndir = dir_or_right(e.arg(0), x, cdir);
    if yes(ndir.is_negative()) {
        if floor { r - 1 } else { r }
    } else if yes(ndir.is_positive()) {
        if floor { r } else { r + 1 }
    } else {
        raise(
            ErrorKind::NotImplementedError,
            format!("Not sure of sign of {ndir}"),
        )
    }
}

/// `_eval_as_leading_term` of `floor` and `ceiling`.
pub(super) fn leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let arg = e.arg(0);
    let mut arg0 = at_zero(arg, x);
    let mut r = at_zero(e, x);
    if is(&arg0, C::NaN) || is_bounds(&arg0) {
        arg0 = limit_from(arg, x, cdir);
        r = func(e, &arg0);
    }
    if yes(arg0.is_finite()) {
        return if arg0 == r {
            beside_integer(e, x, r, cdir)
        } else {
            r
        };
    }
    as_leading_term(arg, x, logx, cdir)
}

/// `_eval_nseries` of `floor` and `ceiling`.
pub(super) fn nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let arg = e.arg(0);
    let mut arg0 = at_zero(arg, x);
    let mut r = at_zero(e, x);
    if is(&arg0, C::NaN) {
        arg0 = limit_from(arg, x, cdir);
        r = func(e, &arg0);
    }
    if yes(arg0.is_infinite()) {
        let series = eval_nseries(arg, x, n, logx, cdir);
        let o = if ops::le(n, &s::zero()).truthy() {
            big_o(&s::one(), x)
        } else if e.is_cls(C::Floor) {
            accumbounds::new(&s::negative_one(), &s::zero())
        } else {
            accumbounds::new(&s::zero(), &s::one())
        };
        return series + o;
    }
    if arg0 == r {
        beside_integer(e, x, r, cdir)
    } else {
        r
    }
}
