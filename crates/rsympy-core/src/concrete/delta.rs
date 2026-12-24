//! `sympy.concrete.delta`: sums and products of `KroneckerDelta`.

use crate::basic::{Pattern, has};
use crate::compare::sorted_default;
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::call;
use crate::functions::piecewise::{piecewise, piecewise_fold};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::symbol::dummy;

use super::hooks::{as_poly, factor, solve, solve_dict};
use super::{Limit, limit3};

const DELTA: Pattern = Pattern::Class(C::KroneckerDelta);

fn delta(i: &Expr, j: &Expr) -> Expr {
    call(C::KroneckerDelta, vec![i.clone(), j.clone()])
}

fn has_delta(e: &Expr) -> bool {
    has(e, &[DELTA])
}

/// `_expand_delta(expr, index)`: expand the first Add containing a simple
/// KroneckerDelta.
fn expand_delta(expr: &Expr, index: &Expr) -> Expr {
    if !expr.is_Mul() {
        return expr.clone();
    }
    let mut delta = false;
    let mut terms = vec![s::one()];
    for h in expr.args() {
        if !delta && h.is_Add() && has_simple_delta(h, index) {
            delta = true;
            terms = h.args().iter().map(|t| &terms[0] * t).collect();
        } else {
            terms = terms.iter().map(|t| t * h).collect();
        }
    }
    // func = h.func, an Add; Add by default
    crate::add::add(terms)
}

/// `_extract_delta(expr, index)`: a simple KroneckerDelta from `expr`, and
/// the rest of it.
pub fn extract_delta(expr: &Expr, index: &Expr) -> (Option<Expr>, Expr) {
    if !has_simple_delta(expr, index) {
        return (None, expr.clone());
    }
    if expr.is_cls(C::KroneckerDelta) {
        return (Some(expr.clone()), s::one());
    }
    if !expr.is_Mul() {
        raise(ErrorKind::ValueError, "Incorrect expr");
    }
    let mut delta = None;
    let mut terms = Vec::new();
    for arg in expr.args() {
        if delta.is_none() && is_simple_delta(arg, index) {
            delta = Some(arg.clone());
        } else {
            terms.push(arg.clone());
        }
    }
    (delta, expr.func(terms))
}

/// `_has_simple_delta(expr, index)`: whether `expr` has a KroneckerDelta
/// that is nonzero for a single value of the index.
pub(crate) fn has_simple_delta(expr: &Expr, index: &Expr) -> bool {
    if has_delta(expr) {
        if is_simple_delta(expr, index) {
            return true;
        }
        if expr.is_Add() || expr.is_Mul() {
            return expr.args().iter().any(|arg| has_simple_delta(arg, index));
        }
    }
    false
}

/// `_is_simple_delta(delta, index)`.
fn is_simple_delta(delta: &Expr, index: &Expr) -> bool {
    if delta.is_cls(C::KroneckerDelta)
        && delta.has(index)
        && let Some(p) = as_poly(&(delta.arg(0) - delta.arg(1)), index)
    {
        return p.degree(0) == Some(1);
    }
    false
}

/// `_remove_multiple_delta(expr)`: evaluate products of KroneckerDelta's.
fn remove_multiple_delta(expr: &Expr) -> Expr {
    if expr.is_Add() {
        return expr.func(expr.args().iter().map(remove_multiple_delta).collect());
    }
    if !expr.is_Mul() {
        return expr.clone();
    }
    let mut eqs = Vec::new();
    let mut newargs = Vec::new();
    for arg in expr.args() {
        if arg.is_cls(C::KroneckerDelta) {
            eqs.push(arg.arg(0) - arg.arg(1));
        } else {
            newargs.push(arg.clone());
        }
    }
    if eqs.is_empty() {
        return expr.clone();
    }
    match solve_dict(&eqs).as_slice() {
        [] => s::zero(),
        [soln] => {
            newargs.extend(soln.iter().map(|(k, v)| delta(k, v)));
            let expr2 = expr.func(newargs);
            if *expr != expr2 {
                return remove_multiple_delta(&expr2);
            }
            expr.clone()
        }
        _ => expr.clone(),
    }
}

/// `_simplify_delta(expr)`: rewrite a KroneckerDelta's indices in its
/// simplest form.
pub fn simplify_delta(expr: &Expr) -> Expr {
    if expr.is_cls(C::KroneckerDelta) {
        let slns = catch_kind(ErrorKind::NotImplementedError, || {
            solve_dict(&[expr.arg(0) - expr.arg(1)])
        });
        if let Some([sln]) = slns.as_deref() {
            return crate::mul::mul(sln.iter().map(|(k, v)| delta(k, v)).collect());
        }
    }
    expr.clone()
}

/// `(b - a < 0) == True`.
fn is_empty_range(a: &Expr, b: &Expr) -> bool {
    ops::lt(&(b - a), &s::zero()) == s::true_()
}

/// `deltaproduct(f, limit)` with the limit a Tuple `(x, a, b)`.
pub fn deltaproduct(f: &Expr, limit: &Expr) -> Expr {
    let [x, a, b] = limit.args() else {
        raise(ErrorKind::IndexError, "tuple index out of range")
    };
    deltaproduct_with(f, x, a, b, false)
}

/// [`deltaproduct`]; `ints` when the bounds are Python ints.
pub(crate) fn deltaproduct_with(f: &Expr, x: &Expr, a: &Expr, b: &Expr, ints: bool) -> Expr {
    if is_empty_range(a, b) {
        return s::one();
    }
    let product = |f: &Expr| super::products::product(f, &[Limit::Expr(limit3(x, a, b))]);

    if !has_delta(f) {
        return product(f);
    }

    if f.is_Add() {
        // Identify the term in the Add that has a simple KroneckerDelta
        let mut delta: Option<Expr> = None;
        let mut terms = Vec::new();
        let mut args = f.args().to_vec();
        sorted_default(&mut args);
        for arg in args {
            if delta.is_none() && has_simple_delta(&arg, x) {
                delta = Some(arg);
            } else {
                terms.push(arg);
            }
        }
        let newexpr = f.func(terms);
        // (without a simple delta: AttributeError, None has no subs)
        let subs_delta = |v: &Expr| match &delta {
            Some(d) => d.subs(x, v),
            None => raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'subs'",
            ),
        };
        let k = dummy(Some("kprime"), &[(Fact::Integer, true)]);
        let result = if ints {
            let (lo, hi) = (a.p(), b.p());
            let mut result = deltaproduct_with(&newexpr, x, a, b, true);
            let mut sum: Option<Expr> = None; // the int 0
            let mut ik = lo;
            while ik <= hi {
                let i = Expr::integer(ik.clone());
                let term = deltaproduct_with(&newexpr, x, a, &(&i - 1), true)
                    * subs_delta(&i)
                    * deltaproduct_with(&newexpr, x, &(&i + 1), b, true);
                sum = Some(match sum {
                    None => ops::reflected::add(&s::zero(), &term),
                    Some(t) => t + term,
                });
                ik = &ik + &rsympy_num::Int::ONE;
            }
            if let Some(t) = sum {
                result = result + t;
            }
            result
        } else {
            let whole = deltaproduct_with(&newexpr, x, a, b, false);
            let summand = deltaproduct_with(&newexpr, x, a, &(&k - 1), false)
                * subs_delta(&k)
                * deltaproduct_with(&newexpr, x, &(&k + 1), b, false);
            whole + deltasummation(&summand, &limit3(&k, a, b), has_simple_delta(&newexpr, x))
        };
        return remove_multiple_delta(&result);
    }

    let (delta_, _) = extract_delta(f, x);

    if delta_.is_none() {
        let g = expand_delta(f, x);
        if *f != g {
            let made = || deltaproduct_with(&g, x, a, b, ints);
            return catch_kind(ErrorKind::AssertionError, || factor(&made())).unwrap_or_else(made);
        }
        return product(f);
    }

    remove_multiple_delta(&(f.subs(x, a) * delta(b, a)))
        + s::one() * simplify_delta(&delta(b, &(a - 1)))
}

/// `deltasummation(f, limit, no_piecewise)`.
pub fn deltasummation(f: &Expr, limit: &Expr, no_piecewise: bool) -> Expr {
    let [x, a, b] = limit.args() else {
        raise(ErrorKind::IndexError, "tuple index out of range")
    };
    let mut no_piecewise = no_piecewise;
    if is_empty_range(a, b) {
        return s::zero();
    }
    let summation = |f: &Expr| super::summations::summation(f, &[Limit::Expr(limit.clone())]);

    if !has_delta(f) {
        return summation(f);
    }

    let g = expand_delta(f, x);
    if g.is_Add() {
        return piecewise_fold(
            &g.func(
                g.args()
                    .iter()
                    .map(|h| deltasummation(h, limit, no_piecewise))
                    .collect(),
            ),
            Some(true),
        );
    }

    // try to extract a simple KroneckerDelta term
    let (delta, expr) = extract_delta(&g, x);

    if let Some(range) = delta.as_ref().and_then(|d| d.args().get(2)) {
        let (dinf, dsup) = (range.arg(0), range.arg(1));
        if ops::le(&(a - dinf), &s::zero()) == s::true_()
            && ops::ge(&(b - dsup), &s::zero()) == s::true_()
        {
            no_piecewise = true;
        }
    }

    let Some(delta) = delta else {
        return summation(f);
    };

    let value = match solve(&(delta.arg(0) - delta.arg(1)), x).as_slice() {
        [] => return s::zero(),
        [value] => value.clone(),
        _ => return super::sum(f, &[Limit::Expr(limit.clone())]),
    };
    if no_piecewise {
        return expr.subs(x, &value);
    }
    let interval = crate::sets::interval(a, b, &s::false_(), &s::false_());
    piecewise(vec![
        (
            expr.subs(x, &value),
            crate::sets::as_relational(&interval, &[value]),
        ),
        (s::zero(), s::true_()),
    ])
}
