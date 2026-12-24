//! The series methods of the error functions, the exponential, logarithmic
//! and trigonometric integrals, the Fresnel integrals, `_erfs` and `_eis`.

use super::{erf, trigfunc};
use crate::add::add;
use crate::error::raise;
use crate::functions::factorials::{factorial, minus_one_to, rf};
use crate::functions::special::series::{at_infinities, leading_exponent};
use crate::functions::{Hints, call, ceiling, cos, exp, head_of, log, re, sin};
use crate::matching::replace_filter;
use crate::series::function::{eval_nseries as function_nseries, range_stop};
use crate::series::hooks::prelude::*;
use crate::series::protocol::{
    eval_nseries_to, function_eval_as_leading_term, function_eval_aseries,
};

/// `f._eval_nseries(x, n, logx)` for the result `f` of a rewrite.
fn rewritten_nseries(f: Option<Expr>, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    eval_nseries_to(&f.expect("it always rewrites"), x, n, logx, &s::zero())
}

/// `factorial2(n)`.
fn factorial2(n: i64) -> Expr {
    call(C::Factorial2, vec![int(n)])
}

/// `factorial(k)`.
fn fact(k: i64) -> Expr {
    factorial(&int(k))
}

/// `S.NegativeOne**k`.
fn alternating(k: i64) -> Expr {
    minus_one_to(&int(k))
}

/// `e**k`.
fn power(e: &Expr, k: i64) -> Expr {
    ops::pow(e, &int(k))
}

/// `Order(1/z**n, x)`.
fn inverse_order(z: &Expr, n: i64, x: &Expr) -> Expr {
    big_o(&(s::one() / power(z, n)), x)
}

/// `Add(*[term(k) for k in range(stop)], o)`.
fn sum_with(term: impl Fn(i64) -> Expr, stop: i64, o: Expr) -> Expr {
    let mut terms: Vec<Expr> = (0..stop).map(term).collect();
    terms.push(o);
    add(terms)
}

/// `self.args[0].as_leading_term(x, logx=logx, cdir=cdir)` and its value at
/// `x = 0`.
fn leading_argument(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> (Expr, Expr) {
    let arg = as_leading_term(e.arg(0), x, logx, cdir);
    let arg0 = at_zero(&arg, x);
    (arg, arg0)
}

// ---------------------------------------------------------------------------
// erf, erfc, erfi

/// `_eval_as_leading_term` of `erf`, `erfc` and `erfi`.
pub(super) fn erf_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let (arg, mut arg0) = leading_argument(e, x, logx, cdir);
    let cls = e.cls();
    if cls != C::Erfi && is(&arg0, C::ComplexInfinity) {
        let dir = if *cdir == s::negative_one() { "-" } else { "+" };
        arg0 = crate::series::outside::limit(&arg, x, &s::zero(), dir);
    }
    let at_zero = yes(arg0.is_zero());
    if cls == C::Erfc {
        return if at_zero { s::one() } else { func(e, &arg0) };
    }
    if at_zero && arg.free_symbols().contains(x) {
        return int(2) * arg / sqrt(&s::pi());
    }
    if cls == C::Erf || yes(arg0.is_finite()) {
        func(e, &arg0)
    } else {
        func(e, &arg)
    }
}

/// `erf._eval_aseries(n, args0, x, logx)`.
pub(super) fn erf_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    _logx: Option<&Expr>,
) -> Expr {
    if at_infinities(&args0[0]) {
        let z = e.arg(0);
        let Some(ex) = leading_exponent(z, x) else {
            return e.clone();
        };
        let ex = -ex; // as x->1/x for aseries
        if yes(ex.is_positive()) {
            let newn = ceiling(&(int(n) / ex));
            let o = big_o(&(s::one() / ops::pow(z, &newn)), x);
            let term = |k: i64| {
                alternating(k) * factorial2(2 * k - 1) / (power(z, 2 * k + 1) * power(&int(2), k))
            };
            let sum = sum_with(term, range_stop(&newn), o);
            return s::one() - exp(&-power(z, 2)) / sqrt(&s::pi()) * sum;
        }
    }
    function_eval_aseries(e, args0)
}

/// `erfc._eval_aseries(n, args0, x, logx)`.
pub(super) fn erfc_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    logx: Option<&Expr>,
) -> Expr {
    // (`erf(..)` can evaluate to something else, which has no such method)
    let f = erf(e.arg(0));
    let f = if f.is_cls(C::Erf) {
        erf_aseries(&f, n, args0, x, logx)
    } else {
        own_aseries(&f, n, args0, x, logx)
    };
    s::one() - f
}

/// `f._eval_aseries(n, args0, x, logx)` for what need not be a function.
fn own_aseries(f: &Expr, n: i64, args0: &[Expr], x: &Expr, logx: Option<&Expr>) -> Expr {
    if !f.is_a(crate::generated::Tag::Application) {
        raise(
            crate::error::ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute '_eval_aseries'",
                f.class_name()
            ),
        );
    }
    head_of(f).eval_aseries(f, n, args0, x, logx)
}

/// `erfi._eval_aseries(n, args0, x, logx)`.
pub(super) fn erfi_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    _logx: Option<&Expr>,
) -> Expr {
    if !is(&args0[0], C::Infinity) {
        function_eval_aseries(e, args0);
    }
    let z = e.arg(0);
    let term = |k: i64| factorial2(2 * k - 1) / (power(&int(2), k) * power(z, 2 * k + 1));
    let sum = sum_with(term, n, inverse_order(z, n, x));
    -s::imaginary_unit() + exp(&power(z, 2)) / sqrt(&s::pi()) * sum
}

// ---------------------------------------------------------------------------
// Ei, expint, li, Li

/// `log(c) + e*logx + EulerGamma` for `arg = c*x**e`.
fn logarithmic(arg: &Expr, x: &Expr, logx: Option<&Expr>) -> Expr {
    let (c, e) = arg.as_coeff_exponent(x);
    let logx = logx.cloned().unwrap_or_else(|| log(x));
    log(&c) + e * logx + s::euler_gamma()
}

/// `Ei._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn ei_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let x0 = limit_at_zero(e.arg(0), x);
    let arg = as_leading_term(e.arg(0), x, None, cdir);
    let cdir = dir(&arg, x, cdir);
    if !yes(x0.is_zero()) {
        return function_eval_as_leading_term(e, x, logx);
    }
    let below = if yes(re(&cdir).is_negative()) {
        s::imaginary_unit() * s::pi()
    } else {
        s::zero()
    };
    logarithmic(&arg, x, logx) - below
}

/// `Ei._eval_nseries(x, n, logx, cdir)`.
pub(super) fn ei_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, _cdir: &Expr) -> Expr {
    if yes(limit_at_zero(e.arg(0), x).is_zero()) {
        let f = super::ei_rewrite_si(e, e.args(), &Hints::default());
        return rewritten_nseries(f, x, n, logx);
    }
    function_nseries(e, x, n, logx, &s::zero())
}

/// `Ei._eval_aseries(n, args0, x, logx)`.
pub(super) fn ei_aseries(e: &Expr, n: i64, args0: &[Expr], x: &Expr, _logx: Option<&Expr>) -> Expr {
    if !at_infinities(&args0[0]) {
        function_eval_aseries(e, args0);
    }
    let z = e.arg(0);
    let sum = sum_with(|k| fact(k) / power(z, k), n, inverse_order(z, n, x));
    exp(z) / z * sum
}

/// `expint._eval_nseries(x, n, logx, cdir)`.
pub(super) fn expint_nseries(
    e: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    _cdir: &Expr,
) -> Expr {
    let nu = e.arg(0);
    let h = Hints::default();
    if !nu.has(x) {
        if *nu == s::one() {
            return rewritten_nseries(super::expint_rewrite_si(e, e.args(), &h), x, n, logx);
        } else if nu.is_Integer() && ops::gt(nu, &s::one()).truthy() {
            return rewritten_nseries(super::expint_rewrite_ei(e, e.args(), &h), x, n, logx);
        }
    }
    function_nseries(e, x, n, logx, &s::zero())
}

/// `expint._eval_aseries(n, args0, x, logx)`.
pub(super) fn expint_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    _logx: Option<&Expr>,
) -> Expr {
    if !is(&args0[1], C::Infinity) {
        function_eval_aseries(e, args0);
    }
    let (nu, z) = (e.arg(0), e.arg(1));
    let term = |k: i64| alternating(k) * rf(nu, &int(k)) / power(z, k);
    exp(&-z) / z * sum_with(term, n, inverse_order(z, n, x))
}

/// `li._eval_nseries(x, n, logx, cdir)`.
pub(super) fn li_nseries(
    e: &Expr,
    _x: &Expr,
    n: &Expr,
    _logx: Option<&Expr>,
    _cdir: &Expr,
) -> Expr {
    let l = log(e.arg(0));
    let terms = (1..range_stop(n))
        .map(|k| power(&l, k) / (fact(k) * k))
        .collect();
    s::euler_gamma() + log(&l) + add(terms)
}

/// `Li._eval_nseries(x, n, logx, cdir)`.
pub(super) fn li_offset_nseries(
    e: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    _cdir: &Expr,
) -> Expr {
    let f = super::li_offset_rewrite_li(e, e.args(), &Hints::default());
    rewritten_nseries(f, x, n, logx)
}

// ---------------------------------------------------------------------------
// trigonometric integrals

/// `TrigonometricIntegral._eval_nseries(x, n, logx, cdir)`.
pub(super) fn trigonometric_nseries(
    e: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    _cdir: &Expr,
) -> Expr {
    let zero = s::zero();
    // NOTE this is fairly inefficient
    if at_zero(e.arg(0), x) != zero {
        return function_nseries(e, x, n, logx, &zero);
    }
    let even = trigfunc(e.cls(), &zero) != zero;
    let mut base = eval_nseries_to(&trigfunc(e.cls(), x), x, n, logx, &zero);
    if even {
        base = base - 1;
    }
    let integrated = |p: &Expr| ops::pow(p.arg(0), p.arg(1)) / p.arg(1);
    base = replace_filter(&base, &|p| p.is_Pow(), &integrated, false);
    if even {
        base = base + (s::euler_gamma() + log(x));
    }
    eval_nseries_to(&base.subs(x, e.arg(0)), x, n, logx, &zero)
}

/// `_eval_as_leading_term` of `Si`, `Ci`, `Shi` and `Chi`.
pub(super) fn trigonometric_leading_term(
    e: &Expr,
    x: &Expr,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    let cls = e.cls();
    let arg = if cls == C::Shi {
        leading(e.arg(0), x)
    } else {
        as_leading_term(e.arg(0), x, logx, cdir)
    };
    let mut arg0 = at_zero(&arg, x);
    if is(&arg0, C::NaN) {
        arg0 = limit_from(&arg, x, cdir);
    }
    let odd = matches!(cls, C::Si | C::Shi);
    if yes(arg0.is_zero()) {
        return if odd { arg } else { logarithmic(&arg, x, logx) };
    }
    let finite = if odd {
        !yes(arg0.is_infinite())
    } else {
        yes(arg0.is_finite())
    };
    if finite { func(e, &arg0) } else { e.clone() }
}

/// `_eval_aseries` of `Si` and `Ci`.
pub(super) fn trigonometric_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    _logx: Option<&Expr>,
) -> Expr {
    let point = &args0[0];
    let is_si = e.is_cls(C::Si);
    let handled = is(point, C::Infinity) || !is_si && is(point, C::NegativeInfinity);
    if !handled {
        function_eval_aseries(e, args0);
    }
    let z = e.arg(0);
    let half = n.div_euclid(2);
    let p = |k: i64| alternating(k) * fact(2 * k) / power(z, 2 * k + 1);
    let q = |k: i64| alternating(k) * fact(2 * k + 1) / power(z, 2 * (k + 1));
    let p = sum_with(p, half + 1, inverse_order(z, n, x));
    let q = sum_with(q, half, inverse_order(z, n, x));
    if is_si {
        return s::pi() / 2 - cos(z) * p - sin(z) * q;
    }
    let result = sin(z) * p - cos(z) * q;
    if is(point, C::NegativeInfinity) {
        result + s::imaginary_unit() * s::pi()
    } else {
        result
    }
}

// ---------------------------------------------------------------------------
// Fresnel integrals

/// `1/2` at `oo` and `-1/2` at `-oo`.
fn signed_half(point: &Expr) -> Expr {
    int(if is(point, C::Infinity) { 1 } else { -1 }) * s::half()
}

/// `_eval_as_leading_term` of `fresnels` and `fresnelc`.
pub(super) fn fresnel_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let (arg, mut arg0) = leading_argument(e, x, logx, cdir);
    if is(&arg0, C::ComplexInfinity) {
        arg0 = limit_from(&arg, x, cdir);
    }
    if yes(arg0.is_zero()) {
        if e.is_cls(C::Fresnels) {
            s::pi() * power(&arg, 3) / 6
        } else {
            arg
        }
    } else if at_infinities(&arg0) {
        signed_half(&arg0) + big_o(x, x)
    } else {
        func(e, &arg0)
    }
}

/// `_eval_aseries` of `fresnels` and `fresnelc`.
pub(super) fn fresnel_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    _logx: Option<&Expr>,
) -> Expr {
    let point = &args0[0];
    // Expansion at oo and -oo; all other points are not handled
    if !at_infinities(point) {
        function_eval_aseries(e, args0);
    }
    let z = e.arg(0);
    let two = |k: i64| power(&int(2), k);
    let root = sqrt(&(int(2) / s::pi()));

    // expansion of S(x) = S1(x*sqrt(pi/2)), see reference[5] page 1-8
    // as only real infinities are dealt with, sin and cos are O(1)
    let p = (0..n).filter(|k| 4 * k + 3 < n).map(|k| {
        alternating(k) * fact(4 * k + 1)
            / (two(2 * k + 2) * power(z, 4 * k + 3) * two(2 * k) * fact(2 * k))
    });
    let q = (1..n).filter(|k| 4 * k + 1 < n).map(|k| {
        alternating(k) * fact(4 * k - 1)
            / (two(2 * k + 1) * power(z, 4 * k + 1) * two(2 * k - 1) * fact(2 * k - 1))
    });
    let q = std::iter::once(s::one() / (int(2) * z)).chain(q);

    let is_sine = e.is_cls(C::Fresnels);
    let q_root = if is_sine { -&root } else { root.clone() };
    let p = add(p.map(|t| -&root * t).collect());
    let q = add(q.map(|t| &q_root * t).collect());
    let square = power(z, 2);
    let (with_p, with_q) = if is_sine {
        (sin(&square), cos(&square))
    } else {
        (cos(&square), sin(&square))
    };
    // The expansion at oo is 1/2 + some odd powers of z
    // To get the expansion at -oo, replace z by -z and flip the sign
    // The result -1/2 + the same odd powers of z as before.
    let sum = (with_p * p + with_q * q).subs(x, &(root * x));
    signed_half(point) + sum + inverse_order(z, n, x)
}

// ---------------------------------------------------------------------------
// _erfs and _eis

/// `_erfs._eval_aseries(n, args0, x, logx)`.
pub(super) fn erfs_aseries(
    e: &Expr,
    n: i64,
    args0: &[Expr],
    x: &Expr,
    logx: Option<&Expr>,
) -> Expr {
    let point = &args0[0];
    // Expansion at oo and at I*oo (TODO in SymPy: is the series really
    // correct there?); all other points are not handled
    let at_i_oo = || {
        point
            .extract_multiplicatively(&s::imaginary_unit())
            .is_some_and(|t| is(&t, C::Infinity))
    };
    if !is(point, C::Infinity) && !at_i_oo() {
        function_eval_aseries(e, args0);
    }
    let z = e.arg(0);
    let terms = (0..n)
        .map(|k| {
            s::one() / sqrt(&s::pi()) * fact(2 * k) * power(&int(-4), -k) / fact(k)
                * power(&(s::one() / z), 2 * k + 1)
        })
        .collect();
    let o = inverse_order(z, 2 * n + 1, x);
    // It is very inefficient to first add the order and then do the nseries
    plain_nseries(&add(terms), x, n, logx) + o
}

/// `_eis._eval_aseries(n, args0, x, logx)`.
pub(super) fn eis_aseries(e: &Expr, n: i64, args0: &[Expr], x: &Expr, logx: Option<&Expr>) -> Expr {
    if !at_infinities(&args0[0]) {
        function_eval_aseries(e, args0);
    }
    let z = e.arg(0);
    let terms = (0..n)
        .map(|k| fact(k) * power(&(s::one() / z), k + 1))
        .collect();
    let o = inverse_order(z, n + 1, x);
    // It is very inefficient to first add the order and then do the nseries
    plain_nseries(&add(terms), x, n, logx) + o
}

/// `_eis._eval_rewrite_as_intractable(*self.args)` where the argument goes
/// to 0.
fn eis_at_zero(e: &Expr, x: &Expr) -> Option<Expr> {
    yes(limit_at_zero(e.arg(0), x).is_zero())
        .then(|| super::_eis_rewrite_intractable(e, e.args(), &Hints::default()))
        .flatten()
}

/// `_eis._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn eis_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    match eis_at_zero(e, x) {
        Some(f) => own_leading_term(&f, x, logx, cdir),
        None => function_eval_as_leading_term(e, x, logx),
    }
}

/// `_eis._eval_nseries(x, n, logx, cdir)`.
pub(super) fn eis_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, _cdir: &Expr) -> Expr {
    match eis_at_zero(e, x) {
        Some(f) => eval_nseries_to(&f, x, n, logx, &s::zero()),
        None => function_nseries(e, x, n, logx, &s::zero()),
    }
}
