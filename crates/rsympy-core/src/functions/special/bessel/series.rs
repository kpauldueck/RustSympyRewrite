//! The series methods of the Bessel functions and of `_besseli` and
//! `_besselk`.

use super::{besseli, besselj};
use crate::add::add;
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expand::mexpand;
use crate::functions::factorials::{factorial, minus_one_to, rf};
use crate::functions::special::digamma;
use crate::functions::special::series::{
    half_of, leading_exponent, order_of, product_terms, terms_needed,
};
use crate::functions::{Hints, call, cos, exp, gamma::gamma, log, sin};
use crate::series::function::range_stop;
use crate::series::hooks::prelude::*;
use crate::series::protocol::{
    eval_nseries_to, function_eval_as_leading_term, function_eval_aseries,
};

/// `e._eval_nseries(x, n, logx, cdir)` of the Bessel functions, for an `n`
/// that need not be an int, as `n`, and what `Function`'s does with it.
fn function_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    crate::series::function::eval_nseries(e, x, n, logx, cdir)
}

/// `(_mexpand(e) + o).removeO()`.
fn cut_off(e: &Expr, o: &Expr) -> Expr {
    remove_o(&(mexpand(e) + o))
}

/// `z.as_leading_term(x)`, `None` where that is not implemented.
fn leading_argument(z: &Expr, x: &Expr) -> Option<Expr> {
    catch_kind(ErrorKind::NotImplementedError, || leading(z, x))
}

/// `(2*k + 1)`-type halves and factorials of the expansions at infinity:
/// `RF((2*nu - 1)/2, k)*RF((2*nu + 1)/2, k)/(base**k*z**((2*k + 1)/2)*k!)`
/// for the first `n` values of `k`.
fn asymptotic_terms(nu: &Expr, z: &Expr, base: i64, n: i64) -> Vec<Expr> {
    (0..n)
        .map(|k| {
            let k_ = int(k);
            let (a, b) = (int(2) * nu - 1, int(2) * nu + 1);
            rf(&half_of(&a), &k_) * rf(&half_of(&b), &k_)
                / (ops::pow(&int(base), &k_)
                    * ops::pow(z, &Expr::rational(2 * k + 1, 2))
                    * factorial(&k_))
        })
        .collect()
}

/// `Order(1/z**(Rational(2*n + 1, 2)), x)`.
fn asymptotic_order(z: &Expr, x: &Expr, n: i64) -> Expr {
    big_o(&(s::one() / ops::pow(z, &Expr::rational(2 * n + 1, 2))), x)
}

/// `_eval_aseries` of `besseli`, `besselk`, `_besseli` and `_besselk`.
pub(super) fn aseries(e: &Expr, n: i64, args0: &[Expr], x: &Expr, _logx: Option<&Expr>) -> Expr {
    if !is_any(&args0[1], &[C::Infinity, C::NegativeInfinity]) {
        function_eval_aseries(e, args0);
    }
    let (nu, z) = (e.arg(0), e.arg(1));
    let base = match e.cls() {
        C::Besseli | C::BesseliScaled => 2,
        _ => -2,
    };
    let mut terms = asymptotic_terms(nu, z, base, n);
    let o = asymptotic_order(z, x, n);
    match e.cls() {
        C::Besseli => {
            terms.push(o);
            exp(z) / sqrt(&(int(2) * s::pi())) * add(terms)
        }
        C::Besselk => {
            terms.push(o);
            exp(&-z) * sqrt(&(s::pi() / 2)) * add(terms)
        }
        _ => sqrt(&(s::pi() / 2)) * add(terms) + o,
    }
}

/// `_eval_nseries` of `_besseli` and `_besselk`.
pub(super) fn scaled_nseries(
    e: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    _cdir: &Expr,
) -> Expr {
    let zero = s::zero();
    if yes(limit_at_zero(e.arg(0), x).is_zero()) {
        let h = Hints::default();
        let f = if e.is_cls(C::BesseliScaled) {
            super::scaled_besseli_rewrite_intractable(e, e.args(), &h)
        } else {
            super::scaled_besselk_rewrite_intractable(e, e.args(), &h)
        };
        return eval_nseries_to(&f.expect("it always rewrites"), x, n, logx, &zero);
    }
    function_nseries(e, x, n, logx, &zero)
}

// ---------------------------------------------------------------------------
// leading terms

/// `_eval_as_leading_term` of `besselj`, `bessely` and `besseli`.
pub(super) fn leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let (nu, z) = (e.arg(0), e.arg(1));
    let Some(arg) = leading_argument(z, x) else {
        return e.clone();
    };
    let (c, ex) = arg.as_coeff_exponent(x);
    let pi = s::pi();

    if yes(ex.is_positive()) {
        if !e.is_cls(C::Bessely) {
            return ops::pow(&arg, nu) / (ops::pow(&int(2), nu) * gamma(&(nu + 1)));
        }
        let half_z = z / 2;
        let term_one = (int(2) / &pi) * log(&half_z) * besselj(nu, z);
        let term_two = if yes(nu.is_positive()) {
            -ops::pow(&half_z, &-nu) * factorial(&(nu - 1)) / &pi
        } else {
            s::zero()
        };
        let term_three = -ops::pow(&half_z, nu) / (&pi * factorial(nu))
            * (digamma(&(nu + 1)) - s::euler_gamma());
        let sum = add(vec![term_one, term_two, term_three]);
        return as_leading_term(&sum, x, logx, &s::zero());
    }
    if yes(ex.is_negative()) {
        let one = s::one();
        let cdir = if *cdir == s::zero() { &one } else { cdir };
        let sign = c * ops::pow(cdir, &ex);
        if yes(sign.is_negative()) {
            return e.clone();
        }
        // Refer Abramowitz and Stegun 1965, p. 364 and p. 377 for more
        // information on the asymptotic approximations.
        return match e.cls() {
            C::Besselj => {
                sqrt(&int(2)) * cos(&(z - &pi * (int(2) * nu + 1) / 4)) / sqrt(&(&pi * z))
            }
            C::Bessely => {
                let angle = &pi * nu / 2 - z + &pi / 4;
                sqrt(&int(2))
                    * (-sin(&angle) + int(3) * cos(&angle) / (int(8) * z))
                    * sqrt(&(one / z))
                    / sqrt(&pi)
            }
            _ => exp(z) / sqrt(&(int(2) * &pi * z)),
        };
    }
    function_eval_as_leading_term(e, x, logx)
}

/// `besselk._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn besselk_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, _cdir: &Expr) -> Expr {
    let (nu, z) = (e.arg(0), e.arg(1));
    let Some(arg) = leading_argument(z, x) else {
        return e.clone();
    };
    let (_, ex) = arg.as_coeff_exponent(x);
    if yes(ex.is_positive()) {
        let term = match nu.is_zero() {
            // Equation 9.6.8 of Abramowitz and Stegun (10th ed, 1972).
            Some(true) => -log(z) - s::euler_gamma() + log(&int(2)),
            // Equation 9.6.9 of Abramowitz and Stegun (10th ed, 1972).
            _ if yes(nu.is_nonzero()) => {
                let order = call(C::Abs, vec![nu.clone()]);
                gamma(&order) * ops::pow(&(z / 2), &-order) / 2
            }
            _ => raise(
                ErrorKind::NotImplementedError,
                format!("Cannot proceed without knowing if {nu} is zero or not."),
            ),
        };
        as_leading_term(&term, x, logx, &s::zero())
    } else if yes(ex.is_negative()) {
        // Equation 9.7.2 of Abramowitz and Stegun (10th ed, 1972).
        sqrt(&s::pi()) * exp(&-&arg) / sqrt(&(int(2) * arg))
    } else {
        call(C::Besselk, vec![nu.clone(), arg])
    }
}

// ---------------------------------------------------------------------------
// series

/// `r**nu/gamma(nu + 1)` and the terms after it, each `t/(k*(nu + k))`
/// times the one before: the series of `besselj` (with `-t`) and `besseli`.
fn regular_series(nu: &Expr, r: &Expr, t: &Expr, newn: &Expr, o: &Expr) -> Expr {
    let mut term = ops::pow(r, nu) / gamma(&(nu + 1));
    let mut terms = vec![term.clone()];
    for k in 1..terms_needed(newn) {
        term = term * (t / (int(k) * (nu + k)));
        term = cut_off(&term, o);
        terms.push(term.clone());
    }
    add(terms) + o
}

/// `_eval_nseries` of `besselj` and `besseli`.
pub(super) fn nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    // Refer https://functions.wolfram.com/Bessel-TypeFunctions/BesselJ/06/01/04/01/01/0003/
    // and https://functions.wolfram.com/Bessel-TypeFunctions/BesselI/06/01/04/01/01/0003/
    let (nu, z) = (e.arg(0), e.arg(1));

    // In case of powers less than 1, number of terms need to be computed
    // separately to avoid repeated callings of _eval_nseries with wrong n
    let Some(ex) = leading_exponent(z, x) else {
        return e.clone();
    };
    if !yes(ex.is_positive()) {
        return function_nseries(e, x, n, logx, cdir);
    }
    let newn = crate::functions::ceiling(&(n / &ex));
    let o = order_of(x, n);
    let r = remove_o(&eval_nseries_to(&(z / 2), x, n, logx, cdir));
    if is(&r, C::Zero) {
        return o;
    }
    let t = cut_off(&ops::pow(&r, &int(2)), &o);
    let t = if e.is_cls(C::Besselj) { -t } else { t };
    regular_series(nu, &r, &t, &newn, &o)
}

/// The sum with the harmonic numbers in the series of `bessely` and
/// `besselk` for an integer order, `p` being its first coefficient and
/// `t/(k*(k + nu))` the ratio of two of them.
fn digamma_series(nu: &Expr, mut p: Expr, t: &Expr, newn: &Expr, o: &Expr) -> Expr {
    let mut terms = vec![&p * (digamma(&(nu + 1)) - s::euler_gamma())];
    for k in 1..terms_needed(newn) {
        p = p * (t / (int(k) * (int(k) + nu)));
        p = cut_off(&p, o);
        terms.push(&p * (digamma(&(int(k) + nu + 1)) + digamma(&int(k + 1))));
    }
    add(terms)
}

/// `bessely._eval_nseries(x, n, logx, cdir)`.
pub(super) fn bessely_nseries(
    e: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    // Refer https://functions.wolfram.com/Bessel-TypeFunctions/BesselY/06/01/04/01/02/0008/
    // for more information on nseries expansion of bessely function.
    let (nu, z) = (e.arg(0), e.arg(1));
    let pi = s::pi();

    // In case of powers less than 1, number of terms need to be computed
    // separately to avoid repeated callings of _eval_nseries with wrong n
    let Some(ex) = leading_exponent(z, x) else {
        return e.clone();
    };
    if !(yes(ex.is_positive()) && yes(nu.is_integer())) {
        return function_nseries(e, x, n, logx, cdir);
    }
    let newn = crate::functions::ceiling(&(n / &ex));
    let a = (int(2) / &pi) * log(&(z / 2)) * besselj(nu, z);
    let a = eval_nseries_to(&a, x, n, logx, cdir);

    let o = order_of(x, n);
    let r = remove_o(&eval_nseries_to(&(z / 2), x, n, logx, cdir));
    if is(&r, C::Zero) {
        return o;
    }
    let t = cut_off(&ops::pow(&r, &int(2)), &o);

    let mut b = vec![];
    if ops::gt(nu, &s::zero()).truthy() {
        let term = ops::pow(&r, &-nu) * factorial(&(nu - 1)) / &pi;
        b = product_terms(term, 1..range_stop(nu), |term, k| {
            // (the other case, a zero denominator, cannot happen for k < nu)
            cut_off(&(term * (&t / ((nu - k) * k))), &o)
        });
    }
    let p = ops::pow(&r, nu) / (&pi * factorial(nu));
    let c = digamma_series(nu, p, &-t, &newn, &o);
    a - add(b) - c // Order term comes from a
}

/// `besselk._eval_nseries(x, n, logx, cdir)`.
pub(super) fn besselk_nseries(
    e: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    let (nu, z) = (e.arg(0), e.arg(1));
    let Some(ex) = leading_exponent(z, x) else {
        return e.clone();
    };

    // In case of powers less than 1, number of terms need to be computed
    // separately to avoid repeated callings of _eval_nseries with wrong n
    if !yes(ex.is_positive()) {
        return function_nseries(e, x, n, logx, cdir);
    }
    let r = remove_o(&eval_nseries_to(&(z / 2), x, n, logx, cdir));
    if is(&r, C::Zero) {
        return big_o(&(ops::pow(z, &-nu) + ops::pow(z, nu)), x);
    }
    let o = order_of(x, n);
    if yes(nu.is_integer()) {
        // Reference: https://functions.wolfram.com/Bessel-TypeFunctions/BesselK/06/01/04/01/02/0008/ (only for integer order)
        let newn = crate::functions::ceiling(&(n / &ex));
        let a = minus_one_to(&(nu - 1)) * log(&(z / 2)) * besseli(nu, z);
        let a = eval_nseries_to(&a, x, n, logx, cdir);
        let t = mexpand(&ops::pow(&r, &int(2)));

        let mut b = vec![];
        if ops::gt(nu, &s::zero()).truthy() {
            let term = ops::pow(&r, &-nu) * factorial(&(nu - 1)) / 2;
            b = product_terms(term, 1..range_stop(nu), |term, k| {
                cut_off(&(term * (&t / ((int(k) - nu) * k))), &o)
            });
        }
        let p = ops::pow(&r, nu) * minus_one_to(nu) / (int(2) * factorial(nu));
        let c = digamma_series(nu, p, &t, &newn, &o);
        return a + add(b) + c + o;
    }
    if yes(nu.is_noninteger()) {
        // Reference: https://functions.wolfram.com/Bessel-TypeFunctions/BesselK/06/01/04/01/01/0003/
        // (only for non-integer order).
        let half = |nu: &Expr| {
            let newn = crate::functions::ceiling(&((n + nu) / &ex));
            let terms = (0..terms_needed(&newn)).map(|k| {
                let term = gamma(nu) * ops::pow(&r, &(int(2 * k) - nu))
                    / (int(2) * rf(&(s::one() - nu), &int(k)) * factorial(&int(k)));
                mexpand(&term)
            });
            add(terms.collect())
        };
        return half(nu) + half(&-nu) + o;
    }
    raise(
        ErrorKind::NotImplementedError,
        "besselk expansion is only implemented for real order",
    )
}
