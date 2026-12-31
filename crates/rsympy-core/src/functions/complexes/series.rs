//! The series methods of `sign`, `Abs` and `arg`.

use crate::error::{ErrorKind, raise};
use crate::facts::Fact;
use crate::functions::{log, re, sign};
use crate::order::order;
use crate::series::hooks::prelude::*;
use crate::symbol::dummy;

/// `sign._eval_nseries(x, n, logx, cdir)`.
pub(super) fn sign_nseries(e: &Expr, x: &Expr, cdir: &Expr) -> Expr {
    let arg0 = e.arg(0);
    let x0 = at_zero(arg0, x);
    if x0 != s::zero() {
        return func(e, &x0);
    }
    let cdir = if *cdir != s::zero() {
        dir(arg0, x, cdir)
    } else {
        cdir.clone()
    };
    if ops::lt(&re(&cdir), &s::zero()).truthy() {
        s::negative_one()
    } else {
        s::one()
    }
}

/// `Abs._eval_nseries(x, n, logx, cdir)`.
pub(super) fn abs_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    let arg = e.arg(0);
    let mut direction = leadterm(arg, x, None, &s::zero()).0;
    let log_x = log(x);
    if direction.has(&log_x) {
        let Some(logx) = logx else {
            // direction.subs(log(x), None)
            raise(
                ErrorKind::ValueError,
                "\nWhen a single argument is passed to subs it should be a dictionary of\n\
                 old: new pairs or an iterable of (old, new) tuples.",
            )
        };
        direction = direction.subs(&log_x, logx);
    }
    let series = plain_nseries(arg, x, n, logx);
    default_expand(&(sign(&direction) * series))
}

/// `arg._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn arg_leading_term(e: &Expr, x: &Expr, cdir: &Expr) -> Expr {
    let t = dummy(Some("t"), &[(Fact::Positive, true)]);
    let cdir = if *cdir == s::zero() {
        s::one()
    } else {
        cdir.clone()
    };
    let z = e.arg(0).subs(x, &(cdir * t));
    if yes(z.is_positive()) {
        s::zero()
    } else if yes(z.is_negative()) {
        s::pi()
    } else {
        cannot_expand(e)
    }
}

/// `arg._eval_nseries(x, n, logx, cdir)`.
pub(super) fn arg_nseries(e: &Expr, x: &Expr, n: &Expr, cdir: &Expr) -> Expr {
    if ops::le(n, &s::zero()).truthy() {
        return order(&s::one(), &[]);
    }
    arg_leading_term(e, x, cdir)
}
