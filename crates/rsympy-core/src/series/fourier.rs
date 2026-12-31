//! `sympy.series.fourier`: Fourier series.
//!
//! The args are `(f, Tuple(x, start, stop), Tuple(a0, an, bn))`. In a
//! `FourierSeries` `an` and `bn` are sequences of the terms (with their cos
//! and sin factors); in a `FiniteFourierSeries` they are `Dict`s from the
//! frequency to the coefficient.

use super::sequences::{self, Limits, seq_formula};
use super::series_class::{self, formula_from, is_fourier};
use crate::add::add as new_add;
use crate::containers;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Expr, WildProperty};
use crate::fu;
use crate::functions::{HintValue, Hints, call};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{self, s};
use crate::ops;
use crate::polyhooks;
use crate::py::PyDict;
use crate::symbol;

/// `isinstance(e, FiniteFourierSeries)`.
fn is_finite(e: &Expr) -> bool {
    e.is_cls(C::FiniteFourierSeries)
}

/// `Tuple(*args)`.
fn tuple(args: &[&Expr]) -> Expr {
    containers::tuple(args.iter().map(|a| (*a).clone()).collect())
}

/// `2*n*pi*x / L`.
fn angle(n: &Expr, x: &Expr, l: &Expr) -> Expr {
    let e = ops::mul(&Expr::integer(2), n);
    ops::div(&ops::mul(&ops::mul(&e, &s::pi()), x), l)
}

/// `2 * term * integrate(func * term, limits) / L`.
fn projection(func: &Expr, term: &Expr, limits: &Expr, l: &Expr) -> Expr {
    let integral = polyhooks::integrate(&ops::mul(func, term), limits);
    let e = ops::mul(&ops::mul(&Expr::integer(2), term), &integral);
    ops::div(&e, l)
}

/// `fourier_cos_seq(func, limits, n)`: `a0` and the sequence of the cos
/// terms.
pub fn fourier_cos_seq(func: &Expr, limits: &Expr, n: &Expr) -> (Expr, Expr) {
    let (x, l) = (limits.arg(0), ops::sub(limits.arg(2), limits.arg(1)));
    let cos_term = call(C::Cos, vec![angle(n, x, &l)]);
    let formula = projection(func, &cos_term, limits, &l);
    let a0 = ops::div(&formula.subs(n, &s::zero()), &Expr::integer(2));
    (a0, formula_from(&formula, n, 1))
}

/// `fourier_sin_seq(func, limits, n)`: the sequence of the sin terms.
pub fn fourier_sin_seq(func: &Expr, limits: &Expr, n: &Expr) -> Expr {
    let (x, l) = (limits.arg(0), ops::sub(limits.arg(2), limits.arg(1)));
    let sin_term = call(C::Sin, vec![angle(n, x, &l)]);
    formula_from(&projection(func, &sin_term, limits, &l), n, 1)
}

/// `_process_limits(func, limits)`: `(x, start, stop)`, by default from
/// `-pi` to `pi`.
pub fn process_limits(func: &Expr, limits: Limits) -> Expr {
    let find_x = || {
        let mut free = func.free_symbols();
        match free.len() {
            0 => symbol::dummy(Some("k"), &[]),
            1 => free.remove(0),
            _ => raise(
                ErrorKind::ValueError,
                format!(
                    " specify dummy variables for {func}. If the function contains more than \
                     one free symbol, a dummy variable should be supplied explicitly e.g. \
                     FourierSeries(m*n**2, (n, -pi, pi))"
                ),
            ),
        }
    };
    let (x, start, stop) = match limits {
        Limits::Default => (find_x(), ops::neg(&s::pi()), s::pi()),
        Limits::Bounds(a, b) => (find_x(), a, b),
        Limits::Full(x, a, b) => (x, a, b),
        Limits::Invalid => raise(ErrorKind::ValueError, "Invalid limits given"),
    };
    if !x.is_a(Tag::Symbol) {
        raise(ErrorKind::ValueError, "Invalid limits given");
    }
    let unbounded = |e: &Expr| matches!(e.cls(), C::Infinity | C::NegativeInfinity);
    if unbounded(&start) || unbounded(&stop) {
        raise(
            ErrorKind::ValueError,
            "Both the start and end value should be bounded",
        );
    }
    tuple(&[&x, &start, &stop])
}

/// `Wild('a', properties=[is_Integer, nonzero])` and
/// `Wild('b', properties=[free of x])`.
fn wilds(x: &Expr) -> (Expr, Expr) {
    let integer = WildProperty::new("is_Integer", Expr::is_Integer);
    let nonzero = WildProperty::new("nonzero", |k| *k != s::zero());
    let x = x.clone();
    let constant = WildProperty::new("free_of_x", move |k| !k.free_symbols().contains(&x));
    (
        symbol::wild_with("a", vec![], vec![integer, nonzero], &[]),
        symbol::wild_with("b", vec![], vec![constant], &[]),
    )
}

/// `k * (pi/L) * x`.
fn harmonic(k: &Expr, l: &Expr, x: &Expr) -> Expr {
    ops::mul(&ops::mul(k, &ops::div(&s::pi(), l)), x)
}

/// `finite_check(f, x, L)`: `f` rewritten in sin and cos if that is a finite
/// Fourier series.
pub fn finite_check(f: &Expr, x: &Expr, l: &Expr) -> Option<Expr> {
    let expr = fu::sincos_to_sum(&fu::tr2(&fu::tr1(f)));
    let (a, b) = wilds(x);
    let is_harmonic = |t: &Expr| {
        matches!(t.cls(), C::Sin | C::Cos)
            && t.arg(0)
                .match_(&ops::add(&harmonic(&a, l, x), &b))
                .is_some()
    };
    let finite = expr.as_coeff_add().1.iter().all(|term| {
        term.as_coeff_mul()
            .1
            .iter()
            .all(|t| !t.free_symbols().contains(x) || is_harmonic(t))
    });
    finite.then_some(expr)
}

/// `FourierSeries(f, limits, (a0, an, bn))`.
fn new(f: &Expr, limits: &Expr, exprs: Expr) -> Expr {
    crate::construct::raw(C::FourierSeries, vec![f.clone(), limits.clone(), exprs])
}

/// `FiniteFourierSeries(f, limits, exprs)`; `exprs` is `(a0, an, bn)` or
/// the series as an expression.
pub fn finite_fourier_series(f: &Expr, limits: &Expr, exprs: &Expr) -> Expr {
    let exprs = if exprs.is_cls(C::Tuple) && exprs.args().len() == 3 {
        exprs.clone()
    } else {
        fourier_form(limits, exprs)
    };
    crate::construct::raw(
        C::FiniteFourierSeries,
        vec![f.clone(), limits.clone(), exprs],
    )
}

/// The conversion of an expression to `(a0, an, bn)` in
/// `FiniteFourierSeries.__new__`.
fn fourier_form(limits: &Expr, e: &Expr) -> Expr {
    let (c, e) = e.as_coeff_add();
    let rexpr = ops::add(&c, &new_add(e.iter().map(fu::tr10).collect()));
    let mut hints = Hints::default();
    for off in ["trig", "power_base", "power_exp", "log"] {
        hints.set(off, HintValue::Bool(false));
    }
    let (mut a0, exp_ls) = rexpr.expand(true, &hints).as_coeff_add();

    let x = limits.arg(0);
    let l = half_width(limits);
    let (a, b) = wilds(x);
    let mut an: PyDict<Expr, Expr> = PyDict::new();
    let mut bn: PyDict<Expr, Expr> = PyDict::new();
    let pattern = |f: C| ops::mul(&b, &call(f, vec![harmonic(&a, &l, x)]));
    let (cos, sin) = (pattern(C::Cos), pattern(C::Sin));
    // separates the coefficients of sin and cos terms
    for p in &exp_ls {
        let (terms, m) = if let Some(m) = p.match_(&cos) {
            (&mut an, m)
        } else if let Some(m) = p.match_(&sin) {
            (&mut bn, m)
        } else {
            a0 = ops::add(&a0, p);
            continue;
        };
        let [k, v] = [&a, &b].map(|w| m.get(w).expect("a matched wild"));
        let sum = ops::add(v, &terms.get(k).cloned().unwrap_or_else(s::zero));
        terms.insert(k.clone(), sum);
    }
    let dict =
        |d: &PyDict<Expr, Expr>| containers::dict(d.iter().map(|(k, v)| tuple(&[k, v])).collect());
    containers::tuple(vec![a0, dict(&an), dict(&bn)])
}

/// `abs(limits[2] - limits[1]) / 2`.
fn half_width(limits: &Expr) -> Expr {
    let width = ops::abs(&ops::sub(limits.arg(2), limits.arg(1)));
    ops::div(&width, &Expr::integer(2))
}

/// `fourier_series(f, limits, finite)`.
pub fn fourier_series(f: &Expr, limits: Limits, finite: bool) -> Expr {
    let limits = process_limits(f, limits);
    let x = limits.arg(0);
    if !f.free_symbols().contains(x) {
        return f.clone();
    }
    if finite && let Some(e) = finite_check(f, x, &half_width(&limits)) {
        return finite_fourier_series(f, &limits, &e);
    }
    let n = symbol::dummy(Some("n"), &[]);
    let zeros = || {
        let bounds = Limits::Bounds(s::one(), s::infinity());
        seq_formula(&s::zero(), bounds)
    };
    let center = ops::div(&ops::add(limits.arg(1), limits.arg(2)), &Expr::integer(2));
    if center.is_zero() == Some(true) {
        let neg_f = f.subs(x, &ops::neg(x));
        if *f == neg_f {
            let (a0, an) = fourier_cos_seq(f, &limits, &n);
            return new(f, &limits, tuple(&[&a0, &an, &zeros()]));
        }
        if *f == ops::neg(&neg_f) {
            let an = zeros();
            let bn = fourier_sin_seq(f, &limits, &n);
            return new(f, &limits, tuple(&[&s::zero(), &an, &bn]));
        }
    }
    let (a0, an) = fourier_cos_seq(f, &limits, &n);
    let bn = fourier_sin_seq(f, &limits, &n);
    new(f, &limits, tuple(&[&a0, &an, &bn]))
}

// ---------------------------------------------------------------------------
// properties

/// `series.function`.
pub fn function(e: &Expr) -> &Expr {
    e.arg(0)
}

/// `series.x`.
pub fn x(e: &Expr) -> &Expr {
    e.arg(1).arg(0)
}

/// `series.period`: `(start, stop)`.
pub fn period(e: &Expr) -> (&Expr, &Expr) {
    (e.arg(1).arg(1), e.arg(1).arg(2))
}

/// `series.a0`, `series.an` and `series.bn`.
pub fn coefficients(e: &Expr) -> (&Expr, &Expr, &Expr) {
    let c = e.arg(2);
    (c.arg(0), c.arg(1), c.arg(2))
}

/// `series.L`: half the period.
pub fn half_period(e: &Expr) -> Expr {
    half_width(e.arg(1))
}

/// The end of `FiniteFourierSeries.interval`.
pub(super) fn finite_length(e: &Expr) -> Expr {
    let (a0, an, bn) = coefficients(e);
    let mut keys = Vec::new();
    for d in [an, bn] {
        if !d.is_cls(C::Dict) {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'keys'", d.class_name()),
            );
        }
        keys.extend(containers::dict_keys(d));
    }
    let Some(last) = keys
        .into_iter()
        .reduce(|m, k| if ops::gt(&k, &m).truthy() { k } else { m })
    else {
        raise(ErrorKind::ValueError, "max() iterable argument is empty")
    };
    let first = Expr::integer(i64::from(a0.truthy()));
    ops::add(&first, &ops::add(&last, &s::one()))
}

/// `series._eval_term(pt)`.
pub(super) fn eval_term(e: &Expr, pt: &Expr) -> Expr {
    let (a0, an, bn) = coefficients(e);
    if numbers::py_eq(pt, &s::zero()) {
        return a0.clone();
    }
    if !is_finite(e) {
        return ops::add(&sequences::coeff(an, pt), &sequences::coeff(bn, pt));
    }
    let l = half_period(e);
    let part = |f: C, d: &Expr| {
        let c = containers::dict_get(d, pt).unwrap_or_else(s::zero);
        ops::mul(&c, &call(f, vec![harmonic(pt, &l, x(e))]))
    };
    ops::add(&part(C::Cos, an), &part(C::Sin, bn))
}

/// `series.truncate(n)`: the sum of the first `n` nonzero terms; `None` is
/// an `n` that no number of terms equals, such as `oo`.
pub fn truncate(e: &Expr, n: Option<usize>) -> Expr {
    if n.is_none() && !is_finite(e) {
        not_ported("FourierSeries.truncate(oo), which never ends");
    }
    let mut out = Vec::new();
    for t in series_class::terms(e) {
        if Some(out.len()) == n {
            break;
        }
        if !t.is_cls(C::Zero) {
            out.push(t);
        }
    }
    new_add(out)
}

/// `series.sigma_approximation(n)`.
pub fn sigma_approximation(e: &Expr, n: &Expr) -> Expr {
    let terms = series_class::slice(e, None, Some(n), None);
    let damped = terms
        .iter()
        .enumerate()
        .filter(|(_, t)| !t.is_cls(C::Zero))
        .map(|(i, t)| {
            let arg = ops::div(&ops::mul(&s::pi(), &Expr::integer(i as i64)), n);
            ops::mul(&call(C::Sinc, vec![arg]), t)
        });
    new_add(damped.collect())
}

// ---------------------------------------------------------------------------
// transformations

/// The ValueError for a shift or factor that depends on `x`.
fn check_independent(e: &Expr, k: &Expr) {
    let x = x(e);
    if k.free_symbols().contains(x) {
        raise(
            ErrorKind::ValueError,
            format!("'{k}' should be independent of {x}"),
        );
    }
}

/// `self.func(f, self.args[1], exprs)`.
fn with(e: &Expr, f: &Expr, exprs: Expr) -> Expr {
    if is_finite(e) {
        finite_fourier_series(f, e.arg(1), &exprs)
    } else {
        new(f, e.arg(1), exprs)
    }
}

/// `series.shift(k)`: of the function by `k`.
pub fn shift(e: &Expr, k: &Expr) -> Expr {
    check_independent(e, k);
    let (a0, an, bn) = coefficients(e);
    let a0 = ops::add(a0, k);
    with(e, &ops::add(function(e), k), tuple(&[&a0, an, bn]))
}

/// The series with `new_x` for `x`.
fn replace_x(e: &Expr, new_x: &Expr) -> Expr {
    let x = x(e);
    let exprs = if is_finite(e) {
        truncate(e, Some(3)).subs(x, new_x)
    } else {
        let (a0, an, bn) = coefficients(e);
        tuple(&[a0, &an.subs(x, new_x), &bn.subs(x, new_x)])
    };
    with(e, &function(e).subs(x, new_x), exprs)
}

/// `series.shiftx(k)`: `x + k` for `x`.
pub fn shiftx(e: &Expr, k: &Expr) -> Expr {
    check_independent(e, k);
    replace_x(e, &ops::add(x(e), k))
}

/// `series.scalex(k)`: `k*x` for `x`.
pub fn scalex(e: &Expr, k: &Expr) -> Expr {
    check_independent(e, k);
    replace_x(e, &ops::mul(x(e), k))
}

/// `series.scale(k)`: `k` times the function. (A finite series is truncated
/// to three terms first, as SymPy does; [`shiftx`] and [`scalex`] too.)
pub fn scale(e: &Expr, k: &Expr) -> Expr {
    check_independent(e, k);
    let exprs = if is_finite(e) {
        ops::mul(&truncate(e, Some(3)), k)
    } else {
        let (a0, an, bn) = coefficients(e);
        let (an, bn) = (sequences::coeff_mul(an, k), sequences::coeff_mul(bn, k));
        tuple(&[&ops::mul(a0, k), &an, &bn])
    };
    with(e, &ops::mul(function(e), k), exprs)
}

/// `a.__add__(b)`.
pub(super) fn add(a: &Expr, b: &Expr) -> Expr {
    if is_finite(a) {
        if !is_fourier(b) {
            not_ported("a FiniteFourierSeries plus another expression, which is None in SymPy");
        }
        let limits = Limits::from_items(a.arg(1).args());
        return ops::add(b, &fourier_series(function(a), limits, false));
    }
    if !is_fourier(b) {
        return new_add(vec![a.clone(), b.clone()]);
    }
    let ((s1, e1), (s2, e2)) = (period(a), period(b));
    if s1 != s2 || e1 != e2 {
        raise(
            ErrorKind::ValueError,
            "Both the series should have same periods",
        );
    }
    let function = ops::add(function(a), &function(b).subs(x(b), x(a)));
    if !function.free_symbols().contains(x(a)) {
        return function;
    }
    let ((a0, an, bn), (b0, cn, dn)) = (coefficients(a), coefficients(b));
    let sums = tuple(&[&ops::add(a0, b0), &ops::add(an, cn), &ops::add(bn, dn)]);
    with(a, &function, sums)
}
