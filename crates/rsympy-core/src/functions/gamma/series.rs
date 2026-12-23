//! The series methods of `gamma`, `loggamma`, `polygamma`, `digamma`,
//! `trigamma` and `lowergamma`.

use super::{as_polygamma, gamma, half_log_2pi, polygamma};
use crate::add::add;
use crate::error::{ErrorKind, raise};
use crate::functions::combnumbers::bernoulli;
use crate::functions::factorials::{minus_one_to, rf};
use crate::functions::{Hints, exp, head_of, log};
use crate::order::{contains, order};
use crate::series::protocol::function_eval_aseries;
use crate::series::hooks::prelude::*;
use crate::series::protocol::getn;

/// `gamma._eval_nseries(x, n, logx, cdir)`.
pub(super) fn gamma_nseries(e: &Expr, x: &Expr, n: i64, logx: Option<&Expr>) -> Expr {
    let arg = e.arg(0);
    let x0 = limit_at_zero(arg, x);
    if !(x0.is_Integer() && !x0.p().is_positive()) {
        return function_eval_nseries(e, x, n, logx, &s::zero());
    }
    let t = arg - &x0;
    plain_nseries(&(gamma(&(t + 1)) / rf(arg, &(-x0 + 1))), x, n, logx)
}

/// `gamma._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn gamma_leading_term(e: &Expr, x: &Expr) -> Expr {
    let arg = e.arg(0);
    let x0 = at_zero(arg, x);
    if yes(x0.is_integer()) && yes(x0.is_nonpositive()) {
        let n = -x0;
        let res = minus_one_to(&n) / gamma(&(&n + 1));
        res / leading(&(arg + n), x)
    } else if !yes(x0.is_infinite()) {
        gamma(&x0)
    } else {
        raise(ErrorKind::PoleError, "")
    }
}

/// `lowergamma._eval_aseries(n, args0, x, logx)`.
pub(super) fn lowergamma_aseries(e: &Expr, n: i64, args0: &[Expr], x: &Expr) -> Expr {
    let (a, z) = (e.arg(0), e.arg(1));
    if !is(&args0[0], C::Infinity) || z.has(x) {
        function_eval_aseries(e, args0);
    }
    let coeff = ops::pow(z, a) * exp(&-z);
    let sum = (0..n - 1).fold(s::zero(), |sum, k| {
        sum + ops::pow(z, &int(k)) / rf(a, &int(k + 1))
    });
    let o = order(&(ops::pow(z, a) * ops::pow(a, &int(-n))), &[]);
    coeff * sum + o
}

/// `polygamma._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn polygamma_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>) -> Expr {
    let (n, z) = (leading(e.arg(0), x), leading(e.arg(1), x));
    let o = big_o(&z, x);
    if n == s::zero() && contains(&o, &(s::one() / x)) == Some(true) {
        let logx = logx.cloned().unwrap_or_else(|| log(x));
        getn(&o).expect("an Order has an order") * logx
    } else {
        polygamma(&n, &z)
    }
}

/// `bernoulli(2*k)`.
fn bernoulli_even(k: i64) -> Expr {
    bernoulli(&int(2 * k), None)
}

/// `polygamma._eval_aseries(n, args0, x, logx)`.
pub(super) fn polygamma_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    logx: Option<&Expr>,
) -> Expr {
    let (order_, z) = (e.arg(0), e.arg(1));
    if args0[1] != s::infinity() || !(order_.is_Integer() && yes(order_.is_nonnegative())) {
        function_eval_aseries(e, args0);
    }
    let inverse_power = |k: i64| s::one() / ops::pow(z, &int(k));
    // ceiling((n + 1)//2)
    let m = (n + 1).div_euclid(2);

    if *order_ == s::zero() {
        // digamma function series
        // Abramowitz & Stegun, p. 259, 6.3.18
        let mut r = log(z) - s::one() / (int(2) * z);
        let o = if n < 2 {
            big_o(&(s::one() / z), x)
        } else {
            let terms = (1..m)
                .map(|k| bernoulli_even(k) / (int(2 * k) * ops::pow(z, &int(2 * k))))
                .collect();
            r = r - add(terms);
            big_o(&inverse_power(n), x)
        };
        return plain_nseries(&r, x, n, logx) + o;
    }
    // proper polygamma function
    // Abramowitz & Stegun, p. 260, 6.4.10
    // We return terms to order higher than O(x**n) on purpose
    // -- otherwise we would not be able to return any terms for
    //    quite a long time!
    let mut fac = gamma(order_);
    let mut e0 = &fac + order_ * &fac / (int(2) * z);
    for k in 1..m {
        fac = fac * (int(2 * k) + order_ - 1) * (int(2 * k) + order_ - 2)
            / int(2 * k * (2 * k - 1));
        e0 = e0 + bernoulli_even(k) * &fac / ops::pow(z, &int(2 * k));
    }
    let o = match n {
        0 => big_o(&(s::one() / z), x),
        1 => big_o(&inverse_power(2), x),
        _ => big_o(&inverse_power(2 * m), x),
    };
    let r = plain_nseries(&e0, z, n, logx) + o;
    let sign = ops::pow(&(s::negative_one() / z), order_);
    plain_nseries(&(s::negative_one() * sign * r), x, n, logx)
}

/// `digamma._eval_aseries(n, args0, x, logx)` and `trigamma`'s.
pub(super) fn gamma_order_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    logx: Option<&Expr>,
) -> Expr {
    let order_ = if e.is_cls(C::Digamma) {
        s::zero()
    } else {
        s::one()
    };
    let mut all = vec![order_];
    all.extend_from_slice(args0);
    let p = as_polygamma(e);
    head_of(&p).eval_aseries(&p, n, &all, x, logx)
}

/// `digamma._eval_as_leading_term(x, logx, cdir)` and `trigamma`'s.
pub(super) fn gamma_order_leading_term(e: &Expr, x: &Expr) -> Expr {
    leading(&as_polygamma(e), x)
}

/// `loggamma._eval_nseries(x, n, logx, cdir)`.
pub(super) fn loggamma_nseries(e: &Expr, x: &Expr, n: i64, logx: Option<&Expr>) -> Expr {
    let x0 = limit_at_zero(e.arg(0), x);
    if yes(x0.is_zero()) {
        let f = super::loggamma_rewrite_intractable(e, e.args(), &Hints::default())
            .expect("it always rewrites");
        return plain_nseries(&f, x, n, logx);
    }
    function_eval_nseries(e, x, n, logx, &s::zero())
}

/// `loggamma._eval_aseries(n, args0, x, logx)`.
pub(super) fn loggamma_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    logx: Option<&Expr>,
) -> Expr {
    if args0[0] != s::infinity() {
        function_eval_aseries(e, args0);
    }
    let z = e.arg(0);
    let r = log(z) * (z - s::half()) - z + half_log_2pi();
    let terms = (1..n)
        .map(|k| {
            bernoulli_even(k) / (int(2 * k * (2 * k - 1)) * ops::pow(z, &int(2 * k - 1)))
        })
        .collect();
    let o = if n == 0 {
        big_o(&s::one(), x)
    } else {
        big_o(&(s::one() / ops::pow(z, &int(n))), x)
    };
    // It is very inefficient to first add the order and then do the nseries
    plain_nseries(&(r + add(terms)), x, n, logx) + o
}
