//! `sympy.stats.symbolic_probability`: `Probability`, `Expectation`,
//! `Variance`, `Covariance`, `Moment` and `CentralMoment`.
//!
//! `_condition` is the second (or last) argument, as every constructor makes
//! it.

use crate::add::add;
use crate::basic::{Pattern, atoms};
use crate::compare::sorted_default;
use crate::concrete;
use crate::construct;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints, RewriteFn, rewrite};
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::sympify_expr;
use crate::relational;
use crate::sets;
use crate::symbol::symbol;

use super::rv::{
    self, Kwargs, compute_expectation, dependent, given, has_class, is_random, is_random_symbol,
    pspace, pspace_of, random_symbols,
};
use super::{rv_interface, stochastic, symbolic_multivariate};

fn node(cls: C, mut args: Vec<Expr>, condition: Option<&Expr>) -> Expr {
    args.extend(condition.cloned());
    construct::raw(cls, args)
}

/// `Probability(prob, condition)`.
pub(crate) fn probability(prob: &Expr, condition: Option<&Expr>) -> Expr {
    node(C::Probability, vec![prob.clone()], condition)
}

/// `Expectation(expr, condition)`.
pub(crate) fn expectation(expr: &Expr, condition: Option<&Expr>) -> Expr {
    if expr.is_Matrix() {
        return symbolic_multivariate::expectation_matrix(expr, condition);
    }
    if condition.is_none() && !is_random(expr) {
        return expr.clone();
    }
    node(C::Expectation, vec![expr.clone()], condition)
}

/// `Variance(arg, condition)`.
pub(crate) fn variance(arg: &Expr, condition: Option<&Expr>) -> Expr {
    if arg.is_Matrix() {
        return symbolic_multivariate::variance_matrix(arg, condition);
    }
    node(C::Variance, vec![arg.clone()], condition)
}

/// `Covariance(arg1, arg2, condition, evaluate=evaluate)`.
pub(crate) fn covariance(
    arg1: &Expr,
    arg2: &Expr,
    condition: Option<&Expr>,
    evaluate: Option<bool>,
) -> Expr {
    if arg1.is_Matrix() || arg2.is_Matrix() {
        return symbolic_multivariate::cross_covariance_matrix(arg1, arg2, condition);
    }
    let mut args = vec![arg1.clone(), arg2.clone()];
    if evaluate.unwrap_or_else(crate::ctx::evaluate) {
        sorted_default(&mut args);
    }
    node(C::Covariance, args, condition)
}

/// `Moment(X, n, c, condition)`.
pub(crate) fn moment(x: &Expr, n: &Expr, c: &Expr, condition: Option<&Expr>) -> Expr {
    node(C::Moment, vec![x.clone(), n.clone(), c.clone()], condition)
}

/// `CentralMoment(X, n, condition)`.
pub(crate) fn central_moment(x: &Expr, n: &Expr, condition: Option<&Expr>) -> Expr {
    node(C::CentralMoment, vec![x.clone(), n.clone()], condition)
}

/// `cls(*args)` for the classes of this module; `None` for others.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    Some(match (cls, args) {
        (C::Probability, [p]) => probability(p, None),
        (C::Probability, [p, c]) => probability(p, Some(c)),
        (C::Expectation, [e]) => expectation(e, None),
        (C::Expectation, [e, c]) => expectation(e, Some(c)),
        (C::Variance, [e]) => variance(e, None),
        (C::Variance, [e, c]) => variance(e, Some(c)),
        (C::Covariance, [a, b]) => covariance(a, b, None, None),
        (C::Covariance, [a, b, c]) => covariance(a, b, Some(c), None),
        (C::Moment, [x, n]) => moment(x, n, &s::zero(), None),
        (C::Moment, [x, n, c]) => moment(x, n, c, None),
        (C::Moment, [x, n, c, d]) => moment(x, n, c, Some(d)),
        (C::CentralMoment, [x, n]) => central_moment(x, n, None),
        (C::CentralMoment, [x, n, c]) => central_moment(x, n, Some(c)),
        _ => return None,
    })
}

/// `self._condition`.
pub(crate) fn condition_of(e: &Expr) -> Option<&Expr> {
    e.args().get(match e.cls() {
        C::Covariance | C::CentralMoment => 2,
        C::Moment => 3,
        _ => 1,
    })
}

/// `isinstance(e, (Relational, Boolean))`.
fn relational_or_boolean(e: &Expr) -> bool {
    e.is_Relational() || e.is_a(Tag::Boolean)
}

/// `hints.get('evaluate', True)`.
fn evaluate_hint(hints: &Hints) -> bool {
    hints.get("evaluate").is_none() || hints.is_set("evaluate")
}

/// `self.doit(**hints)` for the classes of this module.
pub(crate) fn doit(e: &Expr, hints: &Hints) -> Expr {
    match e.cls() {
        C::Probability => probability_doit(e, hints),
        C::Expectation | C::ExpectationMatrix => expectation_doit(e, hints),
        C::Moment | C::CentralMoment => to(e, "Expectation").doit(hints),
        _ => not_ported(format!("{}.doit", e.class_name())),
    }
}

/// `self.rewrite(target)`.
fn to(e: &Expr, target: &str) -> Expr {
    rewrite(e, target, true, &Hints::default())
}

fn probability_doit(e: &Expr, hints: &Hints) -> Expr {
    let condition = e.arg(0);
    let given_condition = condition_of(e);
    let evaluate = evaluate_hint(hints);

    if condition.is_cls(C::Not) {
        return ops::sub(
            &s::one(),
            &probability(condition.arg(0), given_condition).doit(hints),
        );
    }
    if has_class(condition, C::RandomIndexedSymbol) {
        return stochastic::probability(&pspace(condition), condition, given_condition, evaluate);
    }
    if let Some(gc) = given_condition.filter(|g| is_random_symbol(g)) {
        let condrv = random_symbols(condition);
        if condrv.len() == 1 && condrv[0] == *gc {
            let p = probability(condition, None).doit(hints);
            return construct::raw(C::BernoulliDistribution, vec![p, s::zero(), s::one()]);
        }
        if condrv.iter().any(|rv| dependent(rv, gc)) {
            return probability(condition, Some(gc));
        }
        return probability(condition, None).doit(&Hints::default());
    }
    if let Some(gc) = given_condition.filter(|g| !relational_or_boolean(g)) {
        raise(
            ErrorKind::ValueError,
            format!("{gc:?} is not a relational or combination of relationals"),
        );
    }
    if given_condition == Some(&s::false_()) || *condition == s::false_() {
        return s::zero();
    }
    if !relational_or_boolean(condition) {
        raise(
            ErrorKind::ValueError,
            format!("{condition:?} is not a relational or combination of relationals"),
        );
    }
    if *condition == s::true_() {
        return s::one();
    }
    if hints.is_set("numsamples") {
        return sampling("sampling_P", condition, given_condition, hints, &[]);
    }
    if given_condition.is_some() {
        // If there is a condition, recompute on new conditional expr
        let c = given(condition, given_condition, &Kwargs::default()).expr();
        return probability(&c, None).doit(&Hints::default());
    }
    // Otherwise pass work off to the ProbabilitySpace
    let ps = pspace(condition);
    if ps == rv::empty_pspace() {
        return probability(condition, given_condition);
    }
    let result = rv::probability_of(&ps, condition, &Kwargs::default());
    if evaluate {
        result.doit(&Hints::default())
    } else {
        result
    }
}

/// `name(e, condition, numsamples=numsamples, **kw)`.
fn sampling(
    name: &str,
    e: &Expr,
    condition: Option<&Expr>,
    hints: &Hints,
    kw: &[(String, HintValue)],
) -> Expr {
    let condition = condition.cloned().map_or(Obj::None, Obj::Expr);
    let numsamples = hints.get("numsamples").expect("it is set").to_obj();
    let pos = vec![Obj::Expr(e.clone()), condition];
    sympify_expr(&super::routes::sampling(name, pos, numsamples, kw))
}

/// `isinstance(e, Expectation)`.
fn is_expectation(e: &Expr) -> bool {
    matches!(e.cls(), C::Expectation | C::ExpectationMatrix)
}

fn expectation_doit(e: &Expr, hints: &Hints) -> Expr {
    let deep = hints.get("deep").is_none() || hints.is_set("deep");
    let condition = condition_of(e);
    let mut expr = e.arg(0).clone();
    let evaluate = evaluate_hint(hints);
    if deep {
        expr = expr.doit(hints);
    }
    if !is_random(&expr) || is_expectation(&expr) {
        // expr isn't random?
        return expr;
    }
    if hints.is_set("numsamples") {
        // Computing by monte carlo sampling?
        let evalf = hints.get("evalf").cloned();
        let evalf = evalf.unwrap_or(HintValue::Bool(true));
        let kw = [("evalf".to_string(), evalf)];
        return sampling("sampling_E", &expr, condition, hints, &kw);
    }
    if has_class(&expr, C::RandomIndexedSymbol) {
        return stochastic::compute_expectation(&pspace(&expr), &expr, condition);
    }
    // Create new expr and recompute E
    if condition.is_some() {
        let g = given(&expr, condition, &Kwargs::default()).expr();
        return expectation(&g, None).doit(hints);
    }
    // A few known statements for efficiency
    if expr.is_Add() {
        // We know that E is Linear
        return add(expr
            .args()
            .iter()
            .map(|arg| {
                let v = expectation(arg, condition);
                if is_expectation(arg) {
                    v
                } else {
                    v.doit(hints)
                }
            })
            .collect());
    }
    let expectations = [C::Expectation, C::ExpectationMatrix].map(Pattern::Class);
    if expr.is_Mul() && !atoms(&expr, &expectations).is_empty() {
        return expr;
    }
    let ps = pspace(&expr);
    if ps == rv::empty_pspace() {
        return expectation(&expr, None);
    }
    // Otherwise case is simple, pass work off to the ProbabilitySpace
    let result = compute_expectation(&ps, &expr, None, Some(evaluate), &Kwargs::default());
    if evaluate { result.doit(hints) } else { result }
}

// ---------------------------------------------------------------------------
// expand

/// `self.expand(**hints)` for the classes that override it (`Expectation`,
/// `Variance`, `Covariance`), else `None`.
pub(crate) fn expand(e: &Expr) -> Option<Expr> {
    Some(match e.cls() {
        C::Expectation => expectation_expand(e),
        C::Variance => variance_expand(e),
        C::Covariance => covariance_expand(e),
        _ => return symbolic_multivariate::expand(e),
    })
}

/// `e.expand()`, whatever the class.
pub(crate) fn expanded(e: &Expr) -> Expr {
    expand(e).unwrap_or_else(|| e.expand(true, &Hints::default()))
}

/// The random and the other factors of `args`.
fn split_random(args: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    args.iter().cloned().partition(is_random)
}

fn expectation_expand(e: &Expr) -> Expr {
    let expr = e.arg(0);
    let condition = condition_of(e);
    if !is_random(expr) {
        return expr.clone();
    }
    let each = |sum: &Expr| {
        add(sum
            .args()
            .iter()
            .map(|a| expanded(&expectation(a, condition)))
            .collect())
    };
    if expr.is_Add() {
        return each(expr);
    }
    let expand_expr = expanded(expr);
    if expand_expr.is_Add() {
        return each(&expand_expr);
    }
    if expr.is_Mul() {
        let (rv, nonrv) = split_random(expr.args());
        return ops::mul(&mul(nonrv), &expectation(&mul(rv), condition));
    }
    e.clone()
}

fn variance_expand(e: &Expr) -> Expr {
    let arg = e.arg(0);
    let condition = condition_of(e);
    if !is_random(arg) {
        return s::zero();
    }
    if is_random_symbol(arg) {
        return e.clone();
    }
    if arg.is_Add() {
        let (rv, _) = split_random(arg.args());
        let variances = add(rv
            .iter()
            .map(|xv| expanded(&variance(xv, condition)))
            .collect());
        let mut covariances = Vec::new();
        for (i, a) in rv.iter().enumerate() {
            for b in &rv[i + 1..] {
                let c = expanded(&covariance(a, b, condition, None));
                covariances.push(ops::reflected::mul(&Expr::integer(2), &c));
            }
        }
        return ops::add(&variances, &add(covariances));
    }
    if arg.is_Mul() {
        let mut nonrv = Vec::new();
        let mut rv = Vec::new();
        for a in arg.args() {
            if is_random(a) {
                rv.push(a.clone());
            } else {
                nonrv.push(a.powi(2));
            }
        }
        if rv.is_empty() {
            return s::zero();
        }
        return ops::mul(&mul(nonrv), &variance(&mul(rv), condition));
    }
    // this expression contains a RandomSymbol somehow:
    e.clone()
}

fn covariance_expand(e: &Expr) -> Expr {
    let condition = condition_of(e);
    let mut pair = vec![e.arg(0).clone(), e.arg(1).clone()];
    if pair[0] == pair[1] {
        return expanded(&variance(&pair[0], condition));
    }
    if !pair.iter().all(is_random) {
        return s::zero();
    }
    sorted_default(&mut pair);
    let (arg1, arg2) = (&pair[0], &pair[1]);
    if is_random_symbol(arg1) && is_random_symbol(arg2) {
        return covariance(arg1, arg2, condition, None);
    }
    let list1 = expand_single_argument(&expanded(arg1));
    let list2 = expand_single_argument(&expanded(arg2));
    let mut addends = Vec::new();
    for (a, r1) in &list1 {
        for (b, r2) in &list2 {
            let mut r = vec![r1.clone(), r2.clone()];
            sorted_default(&mut r);
            let c = covariance(&r[0], &r[1], condition, None);
            addends.push(ops::mul(&ops::mul(a, b), &c));
        }
    }
    add(addends)
}

/// `Covariance._expand_single_argument(expr)`: (coefficient, random symbol)
/// pairs.
fn expand_single_argument(expr: &Expr) -> Vec<(Expr, Expr)> {
    let split = |m: &Expr| {
        let (rv, nonrv) = split_random(m.args());
        (mul(nonrv), mul(rv))
    };
    if is_random_symbol(expr) {
        return vec![(s::one(), expr.clone())];
    }
    if expr.is_Add() {
        return expr
            .args()
            .iter()
            .filter_map(|a| {
                if a.is_Mul() {
                    Some(split(a))
                } else {
                    is_random(a).then(|| (s::one(), a.clone()))
                }
            })
            .collect();
    }
    if expr.is_Mul() {
        return vec![split(expr)];
    }
    if is_random(expr) {
        return vec![(s::one(), expr.clone())];
    }
    raise(ErrorKind::TypeError, "'NoneType' object is not iterable")
}

// ---------------------------------------------------------------------------
// rewrite

/// The `_eval_rewrite_as_<target>` methods of this module, as
/// `functions::BUILTIN_REWRITES` lists them.
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("Probability", "Integral", probability_as_integral),
    ("Probability", "Sum", probability_as_integral),
    ("Expectation", "Probability", expectation_as_probability),
    ("Expectation", "Integral", expectation_as_integral),
    ("Expectation", "Sum", expectation_as_integral),
    ("Variance", "Expectation", variance_as_expectation),
    ("Variance", "Probability", as_probability),
    ("Variance", "Integral", variance_as_integral),
    ("Variance", "Sum", variance_as_integral),
    ("Covariance", "Expectation", covariance_as_expectation),
    ("Covariance", "Probability", as_probability),
    ("Covariance", "Integral", covariance_as_integral),
    ("Covariance", "Sum", covariance_as_integral),
    ("Moment", "Expectation", moment_as_expectation),
    ("Moment", "Probability", as_probability),
    ("Moment", "Integral", as_integral),
    (
        "CentralMoment",
        "Expectation",
        central_moment_as_expectation,
    ),
    ("CentralMoment", "Probability", as_probability),
    ("CentralMoment", "Integral", as_integral),
];

/// `self.rewrite(Expectation).rewrite(Probability)`.
fn as_probability(e: &Expr, _args: &[Expr], _hints: &Hints) -> Option<Expr> {
    Some(to(&to(e, "Expectation"), "Probability"))
}

/// `self.rewrite(Expectation).rewrite(Integral)`.
fn as_integral(e: &Expr, _args: &[Expr], _hints: &Hints) -> Option<Expr> {
    Some(to(&to(e, "Expectation"), "Integral"))
}

/// `evaluate` of the hints of a rewrite: they are `**kwargs` of `rewrite`.
fn no_evaluate(hints: &Hints) {
    if hints.get("evaluate").is_some() {
        not_ported("rewrite with evaluate");
    }
}

fn probability_as_integral(_e: &Expr, args: &[Expr], hints: &Hints) -> Option<Expr> {
    no_evaluate(hints);
    Some(probability(&args[0], args.get(1)).doit(&Hints::flags(&[("evaluate", false)])))
}

fn expectation_as_integral(_e: &Expr, args: &[Expr], hints: &Hints) -> Option<Expr> {
    no_evaluate(hints);
    let hints = Hints::flags(&[("deep", false), ("evaluate", false)]);
    Some(expectation(&args[0], args.get(1)).doit(&hints))
}

fn expectation_as_probability(_e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
    let (arg, condition) = (&args[0], args.get(1));
    let rvs = atoms(arg, &[Pattern::Tag(Tag::RandomSymbol)]);
    let rv = match rvs.as_slice() {
        [] => return Some(arg.clone()),
        [rv] => rv,
        _ => raise(ErrorKind::NotImplementedError, ""),
    };
    let ps = pspace_of(rv);
    let Some(name) = rv.arg(0).name() else {
        not_ported("Expectation.rewrite(Probability): a symbol without a name")
    };
    let first = name.chars().next().unwrap_or_else(|| {
        raise(ErrorKind::IndexError, "string index out of range");
    });
    let symbol = if first.is_uppercase() {
        symbol(&name.to_lowercase())
    } else {
        symbol(&format!("{name}_1"))
    };
    let continuous = rv::is_continuous(ps) == Some(true);
    if !continuous && rv::is_finite(ps) == Some(true) {
        raise(ErrorKind::NotImplementedError, "");
    }
    let set = rv::domain_set(&rv::domain(ps));
    // arg.replace(rv, symbol)
    let replaced =
        crate::basic::xreplace(arg, &[(rv.clone(), symbol.clone())].into_iter().collect());
    let p = probability(&relational::equality(rv, &symbol), condition);
    let f = ops::mul(&replaced, &p);
    // (rv.pspace.set.sup of a discrete space, whose domain has the same set)
    let limits = crate::containers::tuple(vec![symbol, sets::inf(&set), sets::sup(&set)]);
    Some(if continuous {
        concrete::integral(&f, &[limits.into()])
    } else if ps.is_cls(C::SingleDiscretePSpace) {
        concrete::sum(&f, &[limits.into()])
    } else {
        not_ported("Expectation.rewrite(Probability) in this probability space")
    })
}

fn variance_as_expectation(_e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
    let (arg, condition) = (&args[0], args.get(1));
    let e1 = expectation(&arg.powi(2), condition);
    let e2 = expectation(arg, condition).powi(2);
    Some(ops::sub(&e1, &e2))
}

fn variance_as_integral(e: &Expr, _args: &[Expr], _hints: &Hints) -> Option<Expr> {
    let kw = Hints::flags(&[("evaluate", false)]);
    Some(rv_interface::variance(e.arg(0), condition_of(e), &kw))
}

fn covariance_as_expectation(_e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
    let (a, b, condition) = (&args[0], &args[1], args.get(2));
    let e1 = expectation(&ops::mul(a, b), condition);
    let e2 = ops::mul(&expectation(a, condition), &expectation(b, condition));
    Some(ops::sub(&e1, &e2))
}

fn covariance_as_integral(e: &Expr, _args: &[Expr], _hints: &Hints) -> Option<Expr> {
    let kw = Hints::flags(&[("evaluate", false)]);
    Some(rv_interface::covariance(
        e.arg(0),
        e.arg(1),
        condition_of(e),
        &kw,
    ))
}

fn moment_as_expectation(_e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
    // (X - c)**n
    let base = ops::sub(&args[0], &args[2]);
    Some(expectation(&ops::pow(&base, &args[1]), args.get(3)))
}

fn central_moment_as_expectation(_e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
    let mu = expectation(&args[0], args.get(2));
    Some(to(
        &moment(&args[0], &args[1], &mu, args.get(2)),
        "Expectation",
    ))
}

/// `evaluate_integral()` and `evaluate_sum()`: `rewrite(Integral).doit()`.
pub(crate) fn evaluate_integral(e: &Expr) -> Expr {
    to(e, "Integral").doit(&Hints::default())
}

/// `hints` with `evaluate` set.
#[allow(dead_code)]
pub(crate) fn with_evaluate(hints: &Hints, evaluate: bool) -> Hints {
    let mut h = hints.clone();
    h.set("evaluate", HintValue::Bool(evaluate));
    h
}
