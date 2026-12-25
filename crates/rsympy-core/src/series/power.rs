//! The series methods of `core.power.Pow`.

use std::cell::Cell;

use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expand::mexpand;
use crate::expr::Expr;
use crate::exprtools::py_lt;
use crate::functions::{Hints, call, ceiling, exp, im, log};
use crate::generated::{ClassId as C, Tag};
use crate::matching::{ReplaceOptions, ReplaceQuery, ReplaceValue, replace, replace_where};
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::cancel;
use crate::power::pow;
use crate::powsimp::powsimp_deep_exp;
use crate::py::PyDict;
use crate::simplify::logcombine;
use crate::symbol::wild_with;

use super::expr::{as_leading_term, dir, except_not_implemented, leadterm, order_term, remove_o};
use super::function::range_stop;
use super::mul::leadterm_or_whole;
use super::nested::Nested;
use super::outside::{limit_at_zero, powdenest_force, simplify, trigsimp};
use super::protocol::{
    eval_as_leading_term as own_leading_term, eval_nseries as own_nseries, nseries,
};

/// How many series of a base may be open at once: that of
/// `1/besselj(1, x)` for a negative x needs itself.
const MAX_NESTED: usize = 60;

thread_local! {
    static OPEN: Cell<usize> = const { Cell::new(0) };
}

/// `raise PoleError(...)`.
fn pole_error(message: impl Into<String>) -> ! {
    raise(ErrorKind::PoleError, message)
}

fn not_implemented() -> ! {
    raise(ErrorKind::NotImplementedError, "")
}

fn yes(b: Option<bool>) -> bool {
    b == Some(true)
}

/// `d[k] = d.get(k, S.Zero) + v`.
fn add_to(d: &mut PyDict<Expr, Expr>, k: Expr, v: &Expr) {
    let new = ops::add(d.get(&k).unwrap_or(&s::zero()), v);
    d.insert(k, new);
}

/// `coeff_exp(term, x)` in `Pow._eval_nseries`.
fn coeff_exp(term: &Expr, x: &Expr) -> (Expr, Expr) {
    let (mut coeff, mut ex) = (s::one(), s::zero());
    for factor in term.mul_args() {
        if factor.has(x) {
            let (base, e) = factor.as_base_exp();
            ex = e;
            if base != *x {
                return leadterm_or_whole(term, x);
            }
        } else {
            coeff = ops::mul(&coeff, &factor);
        }
    }
    (coeff, ex)
}

/// `exp(t)` for `t = e*log(b)`: what a power is rewritten to.
fn as_exp(b: &Expr, e: &Expr) -> Expr {
    exp(&ops::mul(e, &log(b)))
}

/// `Pow._eval_nseries(x, n, logx, cdir)`.
///
/// NOTE! This function is an important part of the gruntz algorithm for
/// computing limits. It has to return a generalized power series with
/// coefficients in C(log, log(x)): an expression
/// `c_0*x**e_0 + c_1*x**e_1 + ...` (finitely many terms) where the `e_i` are
/// numbers (not necessarily integers) and the `c_i` are expressions
/// involving only numbers, the log function, and log(x). The series
/// expansion of `b**e` is computed as follows:
/// 1. We express `b` as `f*(1 + g)` where `f` is the leading term of `b`.
///    `g` has order `O(x**d)` where `d` is strictly positive.
/// 2. Then `b**e = (f**e)*((1 + g)**e)`. `(1 + g)**e` is computed using
///    the binomial series.
pub(super) fn eval_nseries(
    slf: &Expr,
    x: &Expr,
    n: &Expr,
    logx: Option<&Expr>,
    cdir: &Expr,
) -> Expr {
    let (zero, one) = (s::zero(), s::one());
    if slf.arg(0).is_cls(C::Exp1) {
        return exp_eval_nseries(slf, x, n, logx);
    }
    let mut slf = trigsimp(&powdenest_force(slf));
    let (mut b, mut e) = slf.as_base_exp();

    let illegal = [
        s::nan(),
        s::infinity(),
        s::negative_infinity(),
        s::complex_infinity(),
    ];
    if has(&e, &illegal.map(Pattern::Expr)) {
        pole_error("");
    }

    if e.has(x) {
        return own_nseries(&as_exp(&b, &e), x, n, logx, cdir);
    }

    if let Some(logx) = logx
        && b.has_cls(C::Log)
    {
        let wild = |name| wild_with(name, vec![Pattern::Expr(x.clone())], vec![], &[]);
        let (c, ex) = (wild("c"), wild("ex"));
        let query = log(&ops::mul(&c, &ops::pow(x, &ex)));
        let value = ops::add(&log(&c), &ops::mul(&ex, logx));
        b = replace(
            &b,
            &ReplaceQuery::Expr(query),
            &ReplaceValue::Expr(value),
            ReplaceOptions::default(),
        )
        .0;
        slf = pow(&b, &e);
    }

    b = remove_o(&b);
    let m = catch(|| {
        let special = [
            Pattern::Class(C::Polygamma),
            Pattern::Expr(s::euler_gamma()),
        ];
        if has(&b, &special) && logx.is_some() {
            raise(ErrorKind::ValueError, "");
        }
        leadterm(&b, x, None, &zero).1
    });
    let m = match m {
        Ok(m) => m,
        Err(err)
            if err.kind == ErrorKind::PoleError
                || err.kind == ErrorKind::NotImplementedError
                || err.kind.is_subclass_of(ErrorKind::ValueError) =>
        {
            let two = Expr::integer(2);
            let more = if crate::exprtools::py_gt(n, &two) {
                n.clone()
            } else {
                two
            };
            let _nested = Nested::enter(&OPEN, MAX_NESTED);
            b = remove_o(&own_nseries(&b, x, &more, logx, cdir));
            if b.has(&s::nan()) || b.has(&s::complex_infinity()) {
                not_implemented();
            }
            leadterm(&b, x, None, &zero).1
        }
        Err(err) => reraise(err),
    };

    if e.has_cls(C::Log) {
        e = cancel(&logcombine(&e, false));
    }

    if !(yes(m.is_zero()) || e.is_number() && yes(e.is_real()))
        && own_leading_term(&slf, x, logx, cdir).as_ref() == Some(&slf)
    {
        let rewritten = as_exp(&b, &e);
        let res = own_nseries(&rewritten, x, n, logx, cdir);
        if res == rewritten {
            return slf;
        }
        return res;
    }

    let f = as_leading_term(&b, x, logx, &zero);
    let mut g = ops::div(&cancel(&ops::sub(&mexpand(&b), &f)), &f);
    if !m.is_number() {
        not_implemented();
    }
    let mut maxpow = ops::sub(n, &ops::mul(&m, &e));
    if maxpow.has_a(Tag::Symbol) {
        maxpow = n.clone();
    }

    if yes(maxpow.is_negative()) {
        return order_term(x, &ops::mul(&m, &e));
    }

    if yes(g.is_zero()) {
        let r = pow(&f, &e);
        if r != slf {
            return ops::add(&r, &order_term(x, n));
        }
        return r;
    }

    let lead = catch(|| leadterm(&g, x, logx, &zero));
    let (c, mut d) = match lead {
        Ok(lead) => lead,
        Err(err)
            if err.kind == ErrorKind::NotImplementedError
                || err.kind.is_subclass_of(ErrorKind::ValueError) =>
        {
            if limit_at_zero(&ops::div(&g, &ops::pow(x, &maxpow)), x) == zero {
                // g has higher order zero: first term of binomial series
                let fe = pow(&f, &e);
                return ops::add(&fe, &ops::mul(&ops::mul(&e, &fe), &g));
            }
            not_implemented();
        }
        Err(err) => reraise(err),
    };
    if c.is_Float() && d == zero {
        // Convert floats like 0.5 to exact SymPy numbers like S.Half, to
        // prevent rounding errors which can induce wrong values of d leading
        // to a NotImplementedError being returned from the block below.
        g = replace_where(&g, &|x| x.is_Float(), &crate::numbers::float_to_rational);
        d = leadterm(&g, x, logx, &zero).1;
    }
    if !yes(d.is_positive()) {
        g = simplify(&g);
        if yes(g.is_zero()) {
            return pow(&f, &e);
        }
        d = leadterm(&g, x, logx, &zero).1;
        if !yes(d.is_positive()) {
            g = ops::div(&ops::sub(&b, &f), &f).expand(true, &Hints::default());
            d = leadterm(&g, x, logx, &zero).1;
            if !yes(d.is_positive()) {
                not_implemented();
            }
        }
    }

    let gpoly = remove_o(&own_nseries(&g, x, &ceiling(&maxpow), logx, cdir));
    let mut gterms: PyDict<Expr, Expr> = PyDict::new();
    for term in gpoly.add_args() {
        let (co1, e1) = coeff_exp(&term, x);
        add_to(&mut gterms, e1, &co1);
    }

    let times = |d1: &PyDict<Expr, Expr>, d2: &PyDict<Expr, Expr>| {
        let mut res: PyDict<Expr, Expr> = PyDict::new();
        for (e1, c1) in d1.iter() {
            for (e2, c2) in d2.iter() {
                let ex = ops::add(e1, e2);
                if py_lt(&ex, &maxpow) {
                    add_to(&mut res, ex, &ops::mul(c1, c2));
                }
            }
        }
        res
    };

    let mut k = s::one();
    let mut terms: PyDict<Expr, Expr> = [(s::zero(), s::one())].into_iter().collect();
    let mut tk = gterms.clone();
    while yes(ops::sub(&ops::mul(&k, &d), &maxpow).is_negative()) {
        let coeff = ops::div(
            &call(C::FallingFactorial, vec![e.clone(), k.clone()]),
            &call(C::Factorial, vec![k.clone()]),
        );
        for (ex, c) in tk.iter() {
            add_to(&mut terms, ex.clone(), &ops::mul(&coeff, c));
        }
        tk = times(&tk, &gterms);
        k = ops::add(&k, &one);
    }

    let fe = || pow(&f, &e);
    let (inco, inex) = if !yes(e.is_integer()) && yes(m.is_zero()) && yes(f.is_negative()) {
        let ndir = im(&dir(&ops::sub(&b, &f), x, cdir));
        if yes(ndir.is_negative()) {
            coeff_exp(&ops::mul(&fe(), &full_turn_back(&e)), x)
        } else if yes(ndir.is_zero()) {
            coeff_exp(&as_leading_term(&as_exp(&b, &e), x, logx, cdir), x)
        } else {
            coeff_exp(&fe(), x)
        }
    } else {
        coeff_exp(&fe(), x)
    };
    let mut res = s::zero();
    for (e1, c) in terms.iter() {
        let ex = ops::add(e1, &inex);
        res = ops::add(&res, &ops::mul(&ops::mul(c, &inco), &ops::pow(x, &ex)));
    }

    let exact = yes(e.is_integer())
        && yes(e.is_positive())
        && yes(ops::sub(&ops::mul(&e, &d), n).is_nonpositive())
        && res == mexpand(&slf);
    if !exact {
        return match except_not_implemented(|| ops::add(&res, &order_term(x, n))) {
            Some(res) => res,
            None => own_nseries(&as_exp(&b, &e), x, n, logx, cdir),
        };
    }
    res
}

/// `(-1)**(-2*e)`: what `f**e` takes on the other side of the branch cut.
fn full_turn_back(e: &Expr) -> Expr {
    pow(&s::negative_one(), &ops::mul(&Expr::integer(-2), e))
}

/// The part of `Pow._eval_nseries` for the base E.
fn exp_eval_nseries(slf: &Expr, x: &Expr, n: &Expr, logx: Option<&Expr>) -> Expr {
    let zero = s::zero();
    let e_series = nseries(slf.arg(1), x, n, logx, &zero);
    if e_series.is_Order() {
        return ops::add(&s::one(), &e_series);
    }
    let e0 = limit_at_zero(&remove_o(&e_series), x);
    if e0.is_cls(C::NegativeInfinity) {
        return order_term(x, n);
    }
    if e0.is_cls(C::Infinity) {
        return slf.clone();
    }
    let t = ops::sub(&e_series, &e0);
    let mut term = exp(&e0);
    let mut exp_series = term.clone();
    // series of exp(e0 + t) in t
    for i in 1..range_stop(n) {
        term = ops::mul(&term, &ops::div(&t, &Expr::integer(i)));
        term = nseries(&term, x, n, logx, &zero);
        exp_series = ops::add(&exp_series, &term);
    }
    let rest = crate::order::order(&ops::pow(&t, n), std::slice::from_ref(x));
    powsimp_deep_exp(&ops::add(&exp_series, &rest))
}

/// `Pow._eval_as_leading_term(x, logx, cdir)`.
pub(super) fn eval_as_leading_term(slf: &Expr, x: &Expr, logx: Option<&Expr>, cdir: &Expr) -> Expr {
    let (b, e) = (slf.arg(0), slf.arg(1));
    if b.is_cls(C::Exp1) {
        let arg = as_leading_term(e, x, logx, &s::zero());
        let mut arg0 = arg.subs(x, &s::zero());
        if arg0.is_cls(C::NaN) {
            arg0 = limit_at_zero(&arg, x);
        }
        if arg0.is_infinite() == Some(false) {
            return pow(b, &arg0);
        }
        pole_error(format!("Cannot expand {slf} around 0"));
    }
    if e.has(x) {
        return as_leading_term(&as_exp(b, e), x, logx, cdir);
    }
    let f = match catch(|| as_leading_term(b, x, logx, cdir)) {
        Ok(f) => f,
        Err(err) if err.kind == ErrorKind::PoleError => return slf.clone(),
        Err(err) => reraise(err),
    };
    if !yes(e.is_integer()) && yes(f.is_negative()) && !f.has(x) {
        let ndir = im(&dir(&ops::sub(b, &f), x, cdir));
        if yes(ndir.is_negative()) {
            // Normally, f**e would evaluate to exp(e*log(f)) but on branch cuts
            // an other value is expected through the following computation
            // exp(e*(log(f) - 2*pi*I)) == f**e*exp(-2*e*pi*I) == f**e*(-1)**(-2*e).
            return ops::mul(&pow(&f, e), &full_turn_back(e));
        } else if yes(ndir.is_zero()) {
            // (`log(b)` can be a number or a sum here)
            let log_leadterm =
                own_leading_term(&log(b), x, logx, cdir).expect("no class returns None");
            if log_leadterm.is_infinite() == Some(false) {
                return exp(&ops::mul(e, &log_leadterm));
            }
        }
    }
    pow(&f, e)
}

/// `Pow.taylor_term(n, x, *previous_terms)`.
pub(super) fn taylor_term(slf: &Expr, n: i64, x: &Expr, previous_terms: &[Expr]) -> Expr {
    if !slf.arg(0).is_cls(C::Exp1) {
        return super::expr::taylor_term(slf, n, x);
    }
    crate::functions::exponential::exp_taylor_term(n, x, previous_terms.last())
}

/// `Pow._taylor_term(n, x)`, of `(1 + x)**e`.
pub fn binomial_taylor_term(slf: &Expr, n: i64, x: &Expr) -> Expr {
    let n = Expr::integer(n);
    let binomial = call(C::Binomial, vec![slf.arg(1).clone(), n.clone()]);
    ops::mul(&binomial, &pow(x, &n))
}
