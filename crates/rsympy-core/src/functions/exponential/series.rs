//! The series methods of `exp`, `log` and `LambertW`.

use super::{exp_taylor_term, log_taylor_term};
use crate::accumbounds::is_bounds;
use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expand::{expand_complex, expand_multinomial};
use crate::exprtools::{py_gt, py_lt};
use crate::facts::Fact;
use crate::functions::factorials::factorial;
use crate::functions::{HintValue, Hints, call, ceiling, exp, im, log, re};
use crate::matching::{ReplaceOptions, ReplaceQuery, ReplaceValue, replace};
use crate::polyhooks::together;
use crate::powsimp::powsimp_deep_exp;
use crate::py::PyDict;
use crate::series::hooks::first_unreal_term;
use crate::series::hooks::prelude::*;
use crate::series::protocol::{getn, nseries};
use crate::simplify::logcombine;
use crate::symbol::{dummy, wild, wild_with};

/// Whether `err` is one of `except (...)`.
fn is_one_of(err: ErrorKind, kinds: &[ErrorKind]) -> bool {
    kinds.iter().any(|k| err.is_subclass_of(*k))
}

/// `try: f() except kinds: None`.
fn attempt<T>(kinds: &[ErrorKind], f: impl FnOnce() -> T) -> Option<T> {
    match catch(f) {
        Ok(v) => Some(v),
        Err(e) if is_one_of(e.kind, kinds) => None,
        Err(e) => reraise(e),
    }
}

/// An `Integer` that counts terms, for `range`.
fn count(n: &Expr) -> i64 {
    if !n.is_Integer() {
        raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                n.class_name()
            ),
        );
    }
    crate::functions::factorials::small(&n.p(), "a number of terms")
}

// ---------------------------------------------------------------------------
// exp

/// `exp(t)._taylor(t, n)`.
fn exp_taylor(t: &Expr, n: i64) -> Expr {
    let mut terms = Vec::new();
    let mut g: Option<Expr> = None;
    for i in 0..n {
        let term = nseries(&exp_taylor_term(i, t, g.as_ref()), t, n, None, &s::zero());
        terms.push(remove_o(&term));
        g = Some(term);
    }
    crate::add::add(terms)
}

/// `r.replace(S.NegativeOne**w, expand_complex(S.NegativeOne**w))` for the
/// roots of -1 whose order is 3, 4 or 6.
fn expand_roots_of_minus_one(r: &Expr) -> Expr {
    let is_simple = |x: &Expr| x.is_Rational() && [3, 4, 6].iter().any(|q| x.q() == *q);
    if !has_root(r, &is_simple) {
        return r.clone();
    }
    let simple = crate::expr::WildProperty::new("simplerat", is_simple);
    let w = wild_with("w", Vec::new(), vec![simple], &[]);
    let root = ops::pow(&s::negative_one(), &w);
    let value = ReplaceValue::Expr(expand_complex(&root, true));
    replace(
        r,
        &ReplaceQuery::Expr(root),
        &value,
        ReplaceOptions::default(),
    )
    .0
}

/// Whether `e` has a power of -1 whose exponent is simple.
fn has_root(e: &Expr, is_simple: &dyn Fn(&Expr) -> bool) -> bool {
    e.is_Pow() && *e.arg(0) == s::negative_one() && is_simple(e.arg(1))
        || e.args().iter().any(|a| has_root(a, is_simple))
}

/// `exp.taylor_term(n, x, *previous_terms)`.
pub(super) fn exp_taylor_term_after(n: i64, x: &Expr, previous: &[Expr]) -> Expr {
    exp_taylor_term(n, x, previous.last())
}

/// `exp._eval_nseries(x, n, logx, cdir)`.
pub(super) fn exp_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    let arg = e.arg(0);
    let arg_series = plain_nseries(arg, x, n, logx);
    if arg_series.is_Order() {
        return s::one() + arg_series;
    }
    let arg0 = limit_at_zero(&remove_o(&arg_series), x);
    let x_n = ops::pow(x, n);
    if is(&arg0, C::NegativeInfinity) {
        return big_o(&x_n, x);
    }
    if is(&arg0, C::Infinity) {
        return e.clone();
    }
    if yes(arg0.is_infinite()) {
        cannot_expand(e);
    }
    // checking for indecisiveness/ sign terms in arg0
    if arg0.args().iter().any(|a| a.is_cls(C::Sign)) {
        return e.clone();
    }
    let t = dummy(Some("t"), &[]);
    let mut nterms = n.clone();
    let cf = attempt(
        &[ErrorKind::NotImplementedError, ErrorKind::PoleError],
        || getn(&big_o(&as_leading_term(arg, x, logx, &s::zero()), x)),
    )
    .flatten()
    .unwrap_or_else(s::zero);
    if cf.truthy() && py_gt(&cf, &s::zero()) {
        nterms = ceiling(&(n / &cf));
    }
    let exp_series = exp_taylor(&t, count(&nterms));
    let shifted = &arg_series - &arg0;
    let mut r = exp(&arg0) * exp_series.subs(&t, &shifted);
    let back = match logx {
        Some(logx) => r.subs(logx, &log(x)),
        None => r.clone(),
    };
    if back == *e {
        return r;
    }
    let mut o = big_o(&ops::pow(&shifted, n), x);
    if cf.truthy() && py_gt(&cf, &s::one()) {
        o = o / ops::pow(x, &((&cf - 1) * n));
    }
    r = default_expand(&(r + o));
    // powsimp may introduce unexpanded (-1)**Rational; see PR #17201
    expand_roots_of_minus_one(&powsimp_deep_exp(&r))
}

/// `exp._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn exp_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let arg = as_leading_term(&cancel(e.arg(0)), x, logx, &s::zero());
    let mut arg0 = at_zero(&arg, x);
    if is(&arg, C::NaN) {
        return s::nan();
    }
    if is_bounds(&arg0) {
        // A corner case: arg0 can only be 0, AccumBounds(-oo, 0) or
        // AccumBounds(-oo, oo) when arg is an AccumBounds.
        if py_lt(&re(cdir), &s::zero()) {
            return exp(&-arg0);
        }
        return exp(&arg0);
    }
    if is(&arg0, C::NaN) {
        arg0 = limit_at_zero(&arg, x);
    }
    if arg0.is_infinite() == Some(false) {
        return exp(&arg0);
    }
    cannot_expand(e)
}

// ---------------------------------------------------------------------------
// log

/// `log.taylor_term(n, x, *previous_terms)`, of `log(1+x)`.
pub(super) fn log_taylor_term_after(n: i64, x: &Expr, previous: &[Expr]) -> Expr {
    match previous.last() {
        Some(p) if n > 0 => powsimp_deep_exp(&(int(-n) * p * x / int(n + 1))),
        _ => log_taylor_term(n, x),
    }
}

/// `coeff_exp(term, x)` in `log._eval_nseries` and `Pow._eval_nseries`:
/// the coefficient and the exponent of `x` in a term.
pub(crate) fn coeff_exp(term: &Expr, x: &Expr) -> (Expr, Expr) {
    let (mut coeff, mut exponent) = (s::one(), s::zero());
    for factor in term.mul_args() {
        if factor.has(x) {
            let (base, exp) = factor.as_base_exp();
            exponent = exp;
            if base != *x {
                return attempt(&[ErrorKind::ValueError], || {
                    leadterm(term, x, None, &s::zero())
                })
                .unwrap_or_else(|| (term.clone(), s::zero()));
            }
        } else {
            coeff = coeff * factor;
        }
    }
    (coeff, exponent)
}

/// A polynomial as a dict from exponents to coefficients.
type Terms = PyDict<Expr, Expr>;

/// `d[k] = d.get(k, S.Zero) + v`.
fn add_to(d: &mut Terms, k: &Expr, v: Expr) {
    let old = d.get(k).cloned().unwrap_or_else(s::zero);
    d.insert(k.clone(), old + v);
}

/// `mul(d1, d2)`: the product, without exponents from `n` on.
fn mul_terms(d1: &Terms, d2: &Terms, n: &Expr) -> Terms {
    let mut res = Terms::new();
    for (e1, c1) in d1.iter() {
        for (e2, c2) in d2.iter() {
            let ex = e1 + e2;
            if py_lt(&ex, n) {
                add_to(&mut res, &ex, c1 * c2);
            }
        }
    }
    res
}

/// `-2*I*pi*Heaviside(-im(coeff), 0)` for the coefficient of the first term
/// of `z` in `t` that is not real: what `log` adds when `z` starts on the
/// branch cut.
fn branch_cut_term(z: &Expr, t: &Expr) -> Option<Expr> {
    let term = first_unreal_term(z, t)?;
    let (coeff, _) = term.as_coeff_exponent(t);
    let h = call(C::Heaviside, vec![-im(&coeff), s::zero()]);
    Some(int(-2) * s::imaginary_unit() * s::pi() * h)
}

/// The hints of `expand` in `log._eval_nseries`.
fn log_flags() -> Hints {
    let mut h = Hints::flags(&[
        ("log", true),
        ("mul", false),
        ("power_exp", false),
        ("power_base", false),
        ("multinomial", false),
        ("basic", false),
        ("force", true),
    ]);
    h.set("factor", HintValue::Bool(false));
    h
}

/// `log._eval_nseries(x, n, logx, cdir)`.
pub(super) fn log_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let arg = e.arg(0);
    if arg == x {
        return logx.cloned().unwrap_or_else(|| log(x));
    }
    let t = dummy(Some("t"), &[(Fact::Positive, true)]);
    let cdir = &if *cdir == s::zero() {
        s::one()
    } else {
        cdir.clone()
    };
    let z = arg.subs(x, &(cdir * &t));

    let (k, l) = (wild("k", &[]), wild("l", &[]));
    if let Some(r) = z.match_(&(&k * ops::pow(&t, &l))) {
        let value = |w: &Expr| r.get(w).expect("a match has every Wild").clone();
        let (k, l) = (value(&k), value(&l));
        if l != s::zero() && !l.has(&t) && !k.has(&t) {
            let r = &l * logx.cloned().unwrap_or_else(|| log(x));
            // XXX true regardless of assumptions?
            return r + (log(&k) - &l * log(cdir));
        }
    }

    // TODO new and probably slow
    let one = s::one();
    let mut n = n.clone();
    let (a, b) = attempt(
        &[
            ErrorKind::ValueError,
            ErrorKind::NotImplementedError,
            ErrorKind::PoleError,
        ],
        || leadterm(&z, &t, logx, &one),
    )
    .unwrap_or_else(|| {
        let mut s_ = eval_nseries(&z, &t, &n, logx, &one);
        while s_.is_Order() {
            n = &n + 1;
            s_ = eval_nseries(&z, &t, &n, logx, &one);
        }
        let s_ = remove_o(&s_);
        attempt(&[ErrorKind::ValueError], || leadterm(&s_, &t, None, &one))
            .unwrap_or_else(|| (as_leading_term(&s_, &t, None, &one), s::zero()))
    });

    let p = cancel(&(&z / (&a * ops::pow(&t, &b)) - 1));
    let mut p = eval_nseries(&p, &t, &n, logx, &one);
    if has(&p, &[Pattern::Class(C::Exp)]) {
        p = logcombine(&p, false);
    }
    if p.is_Order() {
        n = getn(&p).expect("an Order has an order");
    }
    let (_, d) = coeff_exp(&p, &t);
    let logx = &logx.cloned().unwrap_or_else(|| log(x));
    let order = || big_o(&ops::pow(x, &n), x);

    let mut res = log(&a) - &b * log(cdir) + &b * logx;
    if !yes(d.is_positive()) {
        let flags = log_flags();
        let expr = e.expand(true, &flags);
        let back = if !a.could_extract_minus_sign() && logx.could_extract_minus_sign() {
            res.subs(&-logx, &-log(x))
        } else {
            res.subs(logx, &log(x))
        };
        if back.expand(true, &flags) == expr {
            return res;
        }
        return res + order();
    }

    let mut pterms = Terms::new();
    for term in remove_o(&p).add_args() {
        let (co1, e1) = coeff_exp(&term, &t);
        add_to(&mut pterms, &e1, co1);
    }

    let mut k = s::one();
    let mut terms = Terms::new();
    let mut pk: Terms = pterms.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    while py_lt(&(&k * &d), &n) {
        let coeff = -ops::pow(&s::negative_one(), &k) / &k;
        for (ex, c) in pk.iter() {
            add_to(&mut terms, ex, &coeff * c);
        }
        pk = mul_terms(&pk, &pterms, &n);
        k = k + 1;
    }

    for (ex, c) in terms.iter() {
        res = res + cancel(c) * ops::pow(&t, ex);
    }

    if yes(a.is_negative())
        && im(&z) != s::zero()
        && let Some(term) = branch_cut_term(&z, &t)
    {
        res = res + term;
    }

    res.subs(&t, &(x / cdir)) + order()
}

/// `log._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn log_leading_term(e: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    // Refer https://github.com/sympy/sympy/pull/23592 for more information
    // on each of the following steps involved in this method.
    let arg0 = together(e.arg(0));

    // STEP 1
    let t = dummy(Some("t"), &[(Fact::Positive, true)]);
    let cdir = &if *cdir == s::zero() {
        s::one()
    } else {
        cdir.clone()
    };
    let z = arg0.subs(x, &(cdir * &t));

    // STEP 2
    let Some((c, ex)) = attempt(&[ErrorKind::ValueError], || {
        leadterm(&z, &t, logx, &s::one())
    }) else {
        return log(&as_leading_term(&arg0, x, logx, cdir));
    };
    if c.has(&t) {
        let c = c.subs(&t, &(x / cdir));
        if ex != s::zero() {
            cannot_expand(e);
        }
        return log(&c);
    }

    // STEP 3
    if c == s::one() && ex == s::zero() {
        return as_leading_term(&(arg0 - s::one()), x, logx, &s::zero());
    }

    // STEP 4
    let mut res = log(&c) - &ex * log(cdir);
    let logx = logx.cloned().unwrap_or_else(|| log(x));
    res = res + ex * logx;

    // STEP 5
    if yes(c.is_negative())
        && im(&z) != s::zero()
        && let Some(term) = branch_cut_term(&z, &t)
    {
        res = res + term;
    }
    res
}

// ---------------------------------------------------------------------------
// LambertW

/// `LambertW._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn lambertw_leading_term(e: &Expr, x: &Expr) -> Expr {
    let [arg] = e.args() else {
        // (None in SymPy, for which `as_leading_term` raises this)
        raise(
            ErrorKind::NotImplementedError,
            format!("as_leading_term({e}, {x})"),
        )
    };
    let arg0 = cancel(&at_zero(arg, x));
    if !yes(arg0.is_zero()) {
        return func(e, &arg0);
    }
    leading(arg, x)
}

/// `LambertW._eval_nseries(x, n, logx, cdir)`.
pub(super) fn lambertw_nseries(e: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    let [arg] = e.args() else {
        return function_eval_nseries(e, x, n, logx, &s::zero());
    };
    let arg = nseries(arg, x, n, logx, &s::zero());
    let lt = as_leading_term(&arg, x, logx, &s::zero());
    let lte = if lt.is_Pow() {
        lt.arg(1).clone()
    } else {
        s::one()
    };
    let terms = ceiling(&(n / lte));
    let sum = if ops::ge(&terms, &s::one()).truthy() {
        let terms = (1..count(&terms))
            .map(|k| {
                ops::pow(&s::negative_one(), &int(k - 1)) * ops::pow(&int(k), &int(k - 2))
                    / factorial(&int(k - 1))
                    * ops::pow(&arg, &int(k))
            })
            .collect();
        expand_multinomial(&crate::add::add(terms), true)
    } else {
        s::zero()
    };
    sum + big_o(&ops::pow(x, n), x)
}
