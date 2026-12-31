//! `sympy.stats.rv_interface`: moments, variance, entropy, median, ...

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{self, HintValue, Hints};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::relational;
use crate::sets;
use crate::symbol::dummy;

use super::rv::{
    Answer, Kwargs, call_distribution, density, empty_pspace, expectation, is_random, pop_flag,
    probability_of, pspace, pspace_ops,
};
use super::{deps, symbolic_probability as sp};

/// `expectation(expr, condition, **kwargs)`.
fn e_of(expr: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    let mut kwargs = kwargs.clone();
    let evaluate = pop_flag(&mut kwargs, "evaluate").unwrap_or(true);
    expectation(expr, condition, evaluate, &kwargs)
}

fn sqrt(x: &Expr) -> Expr {
    crate::power::pow(x, &s::half())
}

/// `moment(X, n, c, condition, evaluate=evaluate)`.
pub(crate) fn moment(
    x: &Expr,
    n: &Expr,
    c: &Expr,
    condition: Option<&Expr>,
    evaluate: bool,
) -> Expr {
    let m = sp::moment(x, n, c, condition);
    if evaluate {
        m.doit(&Hints::default())
    } else {
        functions::rewrite(&m, "Integral", true, &Hints::default())
    }
}

/// `cmoment(X, n, condition, evaluate=evaluate)`.
pub(crate) fn cmoment(x: &Expr, n: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    let evaluate = pop_flag(&mut kwargs.clone(), "evaluate").unwrap_or(true);
    let m = sp::central_moment(x, n, condition);
    if evaluate {
        m.doit(&Hints::default())
    } else {
        functions::rewrite(&m, "Integral", true, &Hints::default())
    }
}

/// `is_random(X) and pspace(X) == PSpace()`.
fn symbolic(x: &Expr) -> bool {
    is_random(x) && pspace(x) == empty_pspace()
}

/// `variance(X, condition, **kwargs)`.
pub(crate) fn variance(x: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    if symbolic(x) {
        return sp::variance(x, condition);
    }
    cmoment(x, &Expr::integer(2), condition, kwargs)
}

/// `standard_deviation(X, condition, **kwargs)`.
pub(crate) fn std(x: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    sqrt(&variance(x, condition, kwargs))
}

/// `log(x, base)`.
fn log_base(x: &Expr, base: &Expr) -> Expr {
    crate::functions::call(C::Log, vec![x.clone(), base.clone()])
}

/// `entropy(expr, condition, **kwargs)`; `b`, the base of the logarithm, is
/// one of the kwargs.
pub(crate) fn entropy(expr: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    let mut kw = kwargs.clone();
    let evaluate = pop_flag(&mut kw, "evaluate").unwrap_or(true);
    let base = match kwargs.get("b") {
        None => s::exp1(),
        Some(HintValue::Expr(e)) => e.clone(),
        Some(HintValue::Int(i)) => Expr::integer(i.clone()),
        Some(_) => not_ported("entropy with this base"),
    };
    match density(expr, condition, evaluate, &kw) {
        Answer::Dict(pdf) | Answer::FiniteDensity(pdf) => pdf
            .values()
            .map(|prob| ops::mul(&ops::neg(prob), &log_base(prob, &base)))
            .reduce(|a, b| ops::add(&a, &b))
            .map_or_else(s::zero, |v| ops::reflected::add(&s::zero(), &v)),
        Answer::Expr(pdf) => {
            let v = call_answer(&pdf, std::slice::from_ref(expr));
            e_of(&ops::neg(&log_base(&v, &base)), None, &Kwargs::default())
        }
    }
}

/// `f(*args)` for what `density` or `cdf` gave: a Lambda or a distribution.
pub(crate) fn call_answer(f: &Expr, args: &[Expr]) -> Expr {
    if f.is_cls(C::Lambda) {
        return functions::lambda::call(f, args);
    }
    call_distribution(f, args)
}

/// `covariance(X, Y, condition, **kwargs)`.
pub(crate) fn covariance(x: &Expr, y: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    if symbolic(x) || symbolic(y) {
        return sp::covariance(x, y, condition, None);
    }
    let dx = ops::sub(x, &e_of(x, condition, kwargs));
    let dy = ops::sub(y, &e_of(y, condition, kwargs));
    e_of(&ops::mul(&dx, &dy), condition, kwargs)
}

/// `correlation(X, Y, condition, **kwargs)`.
pub(crate) fn correlation(x: &Expr, y: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    let c = covariance(x, y, condition, kwargs);
    let d = ops::mul(&std(x, condition, kwargs), &std(y, condition, kwargs));
    ops::div(&c, &d)
}

/// `smoment(X, n, condition, **kwargs)`.
pub(crate) fn smoment(x: &Expr, n: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    let sigma = std(x, condition, kwargs);
    let f = ops::pow(&ops::reflected::div(&s::one(), &sigma), n);
    ops::mul(&f, &cmoment(x, n, condition, kwargs))
}

/// `skewness(X, condition, **kwargs)`.
pub(crate) fn skewness(x: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    smoment(x, &Expr::integer(3), condition, kwargs)
}

/// `kurtosis(X, condition, **kwargs)`.
pub(crate) fn kurtosis(x: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    smoment(x, &Expr::integer(4), condition, kwargs)
}

/// `factorial_moment(X, n, condition, **kwargs)`.
pub(crate) fn factorial_moment(
    x: &Expr,
    n: &Expr,
    condition: Option<&Expr>,
    kwargs: &Kwargs,
) -> Expr {
    let f = functions::call(C::FallingFactorial, vec![x.clone(), n.clone()]);
    e_of(&f, condition, kwargs)
}

/// `bool(rel)`.
pub(crate) fn py_bool(rel: &Expr) -> bool {
    if rel.is_a(Tag::Relational) {
        raise(
            ErrorKind::TypeError,
            "cannot determine truth value of Relational",
        );
    }
    rel.truthy()
}

/// `median(X)`.
pub(crate) fn median(x: &Expr) -> Expr {
    if !is_random(x) {
        return x.clone();
    }
    let ps = pspace(x);
    let kw = Kwargs::default();
    let half = s::half();
    if ps.is_instance("sympy.stats.frv.FinitePSpace") {
        let cdf = match pspace_ops(&ps).compute_cdf(&ps, x, &kw) {
            Answer::Dict(d) | Answer::FiniteDensity(d) => d,
            Answer::Expr(_) => raise(ErrorKind::AttributeError, "no attribute 'items'"),
        };
        let mut result = Vec::new();
        for (key, value) in cdf.iter() {
            if !py_bool(&relational::ge(value, &half)) {
                continue;
            }
            let p = probability_of(&ps, &relational::equality(x, key), &kw);
            let v = ops::add(&ops::reflected::sub(&s::one(), value), &p);
            if py_bool(&relational::ge(&v, &half)) {
                result.push(key.clone());
            }
        }
        return sets::finite_set(result);
    }
    if ps.is_instance("sympy.stats.crv.ContinuousPSpace")
        || ps.is_instance("sympy.stats.drv.DiscretePSpace")
    {
        let cdf = pspace_ops(&ps).compute_cdf(&ps, x, &kw).expr("the median");
        let z = dummy(Some("x"), &[]);
        let f = ops::sub(&call_answer(&cdf, std::slice::from_ref(&z)), &half);
        let f = functions::piecewise::piecewise_fold(&f, None);
        // pspace(X).set: the domain's, where there is one
        if !ps.is_instance("sympy.stats.rv.SinglePSpace") {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'set'", ps.class_name()),
            );
        }
        let set = super::rv::domain_set(&super::rv::domain(&ps));
        return deps::solveset(&f, &z, Some(&set));
    }
    raise(
        ErrorKind::NotImplementedError,
        format!("The median of {ps:?} is not implemented."),
    )
}

/// `coskewness(X, Y, Z, condition, **kwargs)`.
pub(crate) fn coskewness(
    x: &Expr,
    y: &Expr,
    z: &Expr,
    condition: Option<&Expr>,
    kwargs: &Kwargs,
) -> Expr {
    let d = |v: &Expr| ops::sub(v, &e_of(v, condition, kwargs));
    let num = e_of(&ops::mul(&ops::mul(&d(x), &d(y)), &d(z)), condition, kwargs);
    let sd = |v: &Expr| std(v, condition, kwargs);
    let den = ops::mul(&ops::mul(&sd(x), &sd(y)), &sd(z));
    ops::div(&num, &den)
}
