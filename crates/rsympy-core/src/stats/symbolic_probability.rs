//! `sympy.stats.symbolic_probability`.

use crate::add::add;
use crate::compare::sorted_default;
use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::{py_eq, s};
use crate::ops;

use super::rv::is_random;

fn node(cls: C, mut args: Vec<Expr>, condition: Option<&Expr>) -> Expr {
    args.extend(condition.cloned());
    raw(cls, args)
}

fn no_matrix(e: &Expr, name: &str) {
    if e.is_Matrix() {
        not_ported(format!("stats: {name}"));
    }
}

/// `Probability(prob, condition)`.
pub fn probability(prob: &Expr, condition: Option<&Expr>) -> Expr {
    node(C::Probability, vec![prob.clone()], condition)
}

/// `Expectation(expr, condition)`.
pub fn expectation(expr: &Expr, condition: Option<&Expr>) -> Expr {
    no_matrix(expr, "ExpectationMatrix");
    if condition.is_none() && !is_random(expr) {
        return expr.clone();
    }
    node(C::Expectation, vec![expr.clone()], condition)
}

/// `Variance(arg, condition)`.
pub fn variance(arg: &Expr, condition: Option<&Expr>) -> Expr {
    no_matrix(arg, "VarianceMatrix");
    node(C::Variance, vec![arg.clone()], condition)
}

/// `Covariance(arg1, arg2, condition)`.
pub fn covariance(arg1: &Expr, arg2: &Expr, condition: Option<&Expr>) -> Expr {
    covariance_with(arg1, arg2, condition, crate::ctx::evaluate())
}

/// `Covariance(arg1, arg2, condition, evaluate=evaluate)`.
pub fn covariance_with(
    arg1: &Expr,
    arg2: &Expr,
    condition: Option<&Expr>,
    evaluate: bool,
) -> Expr {
    no_matrix(arg1, "CrossCovarianceMatrix");
    no_matrix(arg2, "CrossCovarianceMatrix");
    let mut args = vec![arg1.clone(), arg2.clone()];
    if evaluate {
        sorted_default(&mut args);
    }
    node(C::Covariance, args, condition)
}

/// `Moment(X, n, c, condition)`.
pub fn moment(x: &Expr, n: &Expr, c: &Expr, condition: Option<&Expr>) -> Expr {
    let args = vec![x.clone(), n.clone(), c.clone()];
    node(C::Moment, args, condition)
}

/// `CentralMoment(X, n, condition)`.
pub fn central_moment(x: &Expr, n: &Expr, condition: Option<&Expr>) -> Expr {
    node(C::CentralMoment, vec![x.clone(), n.clone()], condition)
}

/// `e.func(*args)` for the classes here; `None` for another class.
pub(crate) fn rebuild(e: &Expr, args: &[Expr]) -> Option<Expr> {
    let f = |i: usize| args.get(i);
    let bad = || -> ! {
        raise(
            ErrorKind::TypeError,
            format!("{}() takes another number of arguments", e.class_name()),
        )
    };
    let (least, most) = match e.cls() {
        C::Probability | C::Expectation | C::Variance => (1, 2),
        C::Covariance | C::CentralMoment => (2, 3),
        C::Moment => (2, 4),
        _ => return None,
    };
    if args.len() < least || args.len() > most {
        bad();
    }
    Some(match e.cls() {
        C::Probability => probability(&args[0], f(1)),
        C::Expectation => expectation(&args[0], f(1)),
        C::Variance => variance(&args[0], f(1)),
        C::Covariance => covariance(&args[0], &args[1], f(2)),
        C::CentralMoment => central_moment(&args[0], &args[1], f(2)),
        _ => moment(&args[0], &args[1], f(2).unwrap_or(&s::zero()), f(3)),
    })
}

/// `self._condition`.
pub(crate) fn condition(e: &Expr) -> Option<&Expr> {
    let at = match e.cls() {
        C::Covariance | C::CentralMoment => 2,
        C::Moment => 3,
        _ => 1,
    };
    e.args().get(at)
}

/// `e.expand()`, the classes' own or `Expr`'s.
fn expanded(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

/// The args of a product that are not random, and those that are.
fn split_random(m: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    m.args().iter().cloned().partition(|a| !is_random(a))
}

/// `self.expand(**hints)` of `Expectation`, `Variance` and `Covariance`
/// (which do not use the hints); `None` for another class.
pub(crate) fn expand(e: &Expr) -> Option<Expr> {
    match e.cls() {
        C::Expectation => Some(expand_expectation(e)),
        C::Variance => Some(expand_variance(e)),
        C::Covariance => Some(expand_covariance(e)),
        _ => None,
    }
}

fn expand_expectation(e: &Expr) -> Expr {
    let expr = e.arg(0);
    let condition = condition(e);
    if !is_random(expr) {
        return expr.clone();
    }
    let sum = |terms: &Expr| {
        let terms = terms.args().iter();
        add(terms
            .map(|a| expanded(&expectation(a, condition)))
            .collect())
    };
    if expr.is_Add() {
        return sum(expr);
    }
    let expand_expr = expanded(expr);
    if expand_expr.is_Add() {
        sum(&expand_expr)
    } else if expr.is_Mul() {
        let (nonrv, rv) = split_random(expr);
        ops::mul(&mul(nonrv), &expectation(&mul(rv), condition))
    } else {
        e.clone()
    }
}

fn expand_variance(e: &Expr) -> Expr {
    let arg = e.arg(0);
    let condition = condition(e);
    if !is_random(arg) {
        return s::zero();
    }
    if arg.is_cls(C::RandomSymbol) {
        return e.clone();
    }
    if arg.is_Add() {
        let rv: Vec<&Expr> = arg.args().iter().filter(|a| is_random(a)).collect();
        let variances = rv.iter().map(|xv| expanded(&variance(xv, condition)));
        let variances = add(variances.collect());
        let mut covariances = vec![];
        for (i, a) in rv.iter().enumerate() {
            for b in &rv[i + 1..] {
                let c = expanded(&covariance(a, b, condition));
                covariances.push(ops::mul(&Expr::integer(2), &c));
            }
        }
        return ops::add(&variances, &add(covariances));
    }
    if arg.is_Mul() {
        let (nonrv, rv) = split_random(arg);
        if rv.is_empty() {
            return s::zero();
        }
        let squares = nonrv.iter().map(|a| a.powi(2)).collect();
        return ops::mul(&mul(squares), &variance(&mul(rv), condition));
    }
    // this expression contains a RandomSymbol somehow:
    e.clone()
}

fn expand_covariance(e: &Expr) -> Expr {
    let condition = condition(e);
    if py_eq(e.arg(0), e.arg(1)) {
        return expanded(&variance(e.arg(0), condition));
    }
    if !is_random(e.arg(0)) || !is_random(e.arg(1)) {
        return s::zero();
    }
    let mut args = vec![e.arg(0).clone(), e.arg(1).clone()];
    sorted_default(&mut args);
    let [arg1, arg2] = [&args[0], &args[1]];
    if arg1.is_cls(C::RandomSymbol) && arg2.is_cls(C::RandomSymbol) {
        return covariance(arg1, arg2, condition);
    }
    let coeff_rv_list1 = expand_single_argument(&expanded(arg1));
    let coeff_rv_list2 = expand_single_argument(&expanded(arg2));
    let mut addends = vec![];
    for (a, r1) in &coeff_rv_list1 {
        for (b, r2) in &coeff_rv_list2 {
            let mut r = [r1.clone(), r2.clone()];
            sorted_default(&mut r);
            let c = covariance(&r[0], &r[1], condition);
            addends.push(ops::mul(&ops::mul(a, b), &c));
        }
    }
    add(addends)
}

/// `Covariance._expand_single_argument(expr)`: (coefficient, random symbol)
/// pairs.
fn expand_single_argument(expr: &Expr) -> Vec<(Expr, Expr)> {
    let split = |m: &Expr| {
        let (nonrv, rv) = split_random(m);
        (mul(nonrv), mul(rv))
    };
    if expr.is_Add() {
        let term = |a: &Expr| {
            if a.is_Mul() {
                Some(split(a))
            } else {
                is_random(a).then(|| (s::one(), a.clone()))
            }
        };
        expr.args().iter().filter_map(term).collect()
    } else if expr.is_Mul() {
        vec![split(expr)]
    } else if is_random(expr) {
        vec![(s::one(), expr.clone())]
    } else {
        raise(ErrorKind::TypeError, "'NoneType' object is not iterable")
    }
}

/// `self._eval_rewrite_as_<rule>(*args)` for the classes here: `None` when
/// the class has no such method.
pub(crate) fn eval_rewrite_as(e: &Expr, rule: &str, args: &[Expr]) -> Option<Expr> {
    let f = |i: usize| args.get(i);
    let through_expectation = || e.rewrite("Expectation").rewrite(rule);
    match (e.cls(), rule) {
        (C::Variance, "Expectation") => {
            let (arg, condition) = (f(0)?, f(1));
            let e1 = expectation(&arg.powi(2), condition);
            let e2 = expectation(arg, condition).powi(2);
            Some(ops::sub(&e1, &e2))
        }
        (C::Covariance, "Expectation") => {
            let (arg1, arg2, condition) = (f(0)?, f(1)?, f(2));
            let e1 = expectation(&ops::mul(arg1, arg2), condition);
            let e2 = ops::mul(&expectation(arg1, condition), &expectation(arg2, condition));
            Some(ops::sub(&e1, &e2))
        }
        (C::Moment, "Expectation") => {
            let base = ops::sub(f(0)?, f(2)?);
            Some(expectation(&ops::pow(&base, f(1)?), f(3)))
        }
        (C::CentralMoment, "Expectation") => {
            let mu = expectation(f(0)?, f(2));
            Some(moment(f(0)?, f(1)?, &mu, f(2)).rewrite("Expectation"))
        }
        (C::Variance | C::Covariance | C::Moment | C::CentralMoment, "Probability")
        | (C::Moment | C::CentralMoment, "Integral") => Some(through_expectation()),
        (C::Expectation, "Probability") => Some(expectation_as_probability(f(0)?, f(1))),
        (C::Probability | C::Expectation | C::Variance | C::Covariance, "Integral" | "Sum") => {
            not_ported(format!("{}.rewrite({rule})", e.class_name()))
        }
        _ => None,
    }
}

/// `Expectation._eval_rewrite_as_Probability(arg, condition)`.
fn expectation_as_probability(_arg: &Expr, _condition: Option<&Expr>) -> Expr {
    not_ported("Expectation.rewrite(Probability)")
}
