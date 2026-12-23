//! `sympy.stats.compound_rv`: compound distributions, whose parameters are
//! random themselves.

use super::crv::{self, call_density};
use super::deps;
use super::drv;
use super::rv::{self, Answer, DistributionOps, DomainOps, Kwargs, PSpaceOps};
use super::value::{V, v};
use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::lambda;
use crate::generated::ClassId as C;
use crate::py::PyDict;
use crate::sets;
use crate::symbol;

/// What `isinstance` tells about the class of a distribution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Kind {
    Continuous,
    Discrete,
    Finite,
}

/// The [`Kind`] of a distribution, `None` for the others.
pub(crate) fn kind(dist: &Expr) -> Option<Kind> {
    if dist.is_instance("sympy.stats.crv.ContinuousDistribution") {
        Some(Kind::Continuous)
    } else if dist.is_instance("sympy.stats.drv.DiscreteDistribution") {
        Some(Kind::Discrete)
    } else if dist.is_instance("sympy.stats.frv.SingleFiniteDistribution") {
        Some(Kind::Finite)
    } else {
        None
    }
}

/// `CompoundDistribution(dist)`: `dist` itself if no argument is random.
pub(crate) fn compound_distribution(dist: &Expr) -> Expr {
    if kind(dist).is_none() {
        raise(
            ErrorKind::NotImplementedError,
            format!("Compound Distribution for {dist} is not implemented yet"),
        );
    }
    if dist.args().iter().all(|a| rv::random_symbols(a).is_empty()) {
        return dist.clone();
    }
    raw(C::CompoundDistribution, vec![dist.clone()])
}

/// `CompoundPSpace(s, distribution)`.
pub(crate) fn compound_pspace(s: &Expr, distribution: &Expr) -> Expr {
    let s = rv::symbol_converter(s);
    let cls = match kind(distribution) {
        Some(Kind::Continuous) => C::SingleContinuousPSpace,
        Some(Kind::Discrete) => C::SingleDiscretePSpace,
        Some(Kind::Finite) => C::SingleFinitePSpace,
        None if distribution.is_cls(C::CompoundDistribution) => C::CompoundPSpace,
        None => raise(
            ErrorKind::ValueError,
            format!("{distribution} should be an isinstance of CompoundDistribution"),
        ),
    };
    raw(cls, vec![s, distribution.clone()])
}

/// `CompoundPSpace(name, CompoundDistribution(dist)).value`: what every
/// `rv(name, cls, *args)` makes when an argument is random.
pub(crate) fn compound_rv(symbol: &Expr, dist: &Expr) -> Expr {
    rv::value(&compound_pspace(symbol, &compound_distribution(dist)))
}

/// `dist.pmf(x)` of a finite distribution, `dist.pdf(x)` of the others.
fn density_at(dist: &Expr, x: &Expr) -> V {
    match kind(dist) {
        Some(Kind::Finite) => v(rv::distribution_ops(dist).pdf(dist, std::slice::from_ref(x))),
        Some(_) => call_density(dist, &[v(x)]),
        None => v(rv::distribution_ops(dist).pdf(dist, std::slice::from_ref(x))),
    }
}

/// `CompoundDistribution.pdf(x, evaluate)`.
pub(crate) fn pdf(d: &Expr, x: &V, evaluate: bool) -> Expr {
    let dist = d.arg(0);
    let y = if kind(dist) == Some(Kind::Finite) {
        let facts = [(Fact::Integer, true), (Fact::Negative, false)];
        symbol::dummy(Some("y"), &facts)
    } else {
        symbol::dummy(Some("y"), &[])
    };
    let mut expr = density_at(dist, &y);
    for r in dist.args().iter().filter(|a| rv::is_random(a)) {
        expr = v(marginalise(&expr, r, evaluate));
    }
    lambda::call(&lambda::lambda(&y, &expr.expr()), &[x.expr()])
}

/// `CompoundDistribution._marginalise(expr, rv, evaluate)`.
fn marginalise(expr: &V, r: &Expr, evaluate: bool) -> Expr {
    if !rv::is_random_symbol(r) {
        // Mul has no attribute 'pspace'
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'pspace'", r.class_name()),
        );
    }
    let ps = rv::pspace_of(r);
    let Some(dist) = rv::distribution(ps) else {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'distribution'",
                ps.class_name()
            ),
        )
    };
    let dens = if dist.is_cls(C::CompoundDistribution) {
        v(pdf(&dist, &v(r), false))
    } else {
        density_at(&dist, r)
    };
    let dom = rv::domain_set(&rv::domain(ps));
    let discrete = rv::is_discrete(ps) == Some(true) || rv::is_finite(ps) == Some(true);
    let cls = if discrete { "Sum" } else { "Integral" };
    let limit = [r, &sets::inf(&dom), &sets::sup(&dom)];
    let e = crv::with_limit(cls, &(expr * dens), &limit, &Kwargs::default());
    if evaluate { deps::doit(&e) } else { e }
}

/// `CompoundPSpace._get_newpspace(evaluate)`.
fn new_pspace(ps: &Expr, evaluate: bool) -> Expr {
    let x = symbol::dummy(Some("x"), &[]);
    let (sym, d) = (ps.arg(0), ps.arg(1));
    let dist = d.arg(0);
    let func = lambda::lambda(&x, &pdf(d, &v(&x), evaluate));
    // _transform_pspace(sym, dist, func)
    let pdf = lambda::lambda(sym, &lambda::call(&func, std::slice::from_ref(sym)));
    let set = rv::distribution_ops(dist).set(dist);
    match kind(dist) {
        Some(Kind::Continuous) => {
            let dist = crv::distribution_handmade_on(&pdf, &set);
            rv::single_pspace(C::SingleContinuousPSpace, sym, &dist)
        }
        Some(Kind::Discrete) => {
            let dist = drv::distribution_handmade_on(&pdf, &set);
            rv::single_pspace(C::SingleDiscretePSpace, sym, &dist)
        }
        Some(Kind::Finite) => {
            let density = sets::iter::list(&set)
                .into_iter()
                .map(|k| {
                    let p = lambda::call(&pdf, std::slice::from_ref(&k));
                    (k, p)
                })
                .collect();
            let dist = finite_handmade(&density);
            rv::single_pspace(C::SingleFinitePSpace, sym, &dist)
        }
        None => raise(
            ErrorKind::NotImplementedError,
            format!("Compound Distribution for {dist} is not implemented yet"),
        ),
    }
}

/// `FiniteDistributionHandmade(density)`.
fn finite_handmade(_density: &PyDict<Expr, Expr>) -> Expr {
    not_ported("FiniteDistributionHandmade.__new__")
}

/// The space without random parameters, and `expr` with its value for the
/// value of `ps`.
fn transformed(ps: &Expr, expr: &Expr, evaluate: bool) -> (Expr, Expr) {
    let new = new_pspace(ps, evaluate);
    // expr.subs({self.value: new_pspace.value})
    let expr = crate::basic::subs(
        expr,
        crate::basic::SubsArgs::Unordered(vec![(rv::value(ps), rv::value(&new))]),
        false,
    );
    (new, expr)
}

/// `compound_evaluate`, a keyword of its own in most methods.
fn compound_evaluate(kwargs: &Kwargs) -> (bool, Kwargs) {
    let mut rest = kwargs.clone();
    let evaluate = rv::pop_flag(&mut rest, "compound_evaluate").unwrap_or(true);
    (evaluate, rest)
}

/// The probability spaces of this module.
pub(crate) struct PSpaces;

impl PSpaceOps for PSpaces {
    fn domain(&self, ps: &Expr) -> Expr {
        rv::domain(&new_pspace(ps, false))
    }

    fn value(&self, ps: &Expr) -> Expr {
        rv::random_symbol(ps.arg(0), ps)
    }

    fn distribution(&self, ps: &Expr) -> Option<Expr> {
        Some(ps.arg(1).clone())
    }

    fn pdf(&self, ps: &Expr) -> Expr {
        pdf(ps.arg(1), &v(ps.arg(0)), false)
    }

    fn is_finite(&self, ps: &Expr) -> Option<bool> {
        Some(kind(ps.arg(1).arg(0)) == Some(Kind::Finite))
    }

    fn is_continuous(&self, ps: &Expr) -> Option<bool> {
        Some(kind(ps.arg(1).arg(0)) == Some(Kind::Continuous))
    }

    fn is_discrete(&self, ps: &Expr) -> Option<bool> {
        Some(kind(ps.arg(1).arg(0)) == Some(Kind::Discrete))
    }

    fn compute_density(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        let (evaluate, kwargs) = compound_evaluate(kwargs);
        let (new, expr) = transformed(ps, expr, evaluate);
        rv::compute_density(&new, &expr, &kwargs)
    }

    fn compute_cdf(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        let (evaluate, kwargs) = compound_evaluate(kwargs);
        let (new, expr) = transformed(ps, expr, evaluate);
        rv::pspace_ops(&new).compute_cdf(&new, &expr, &kwargs)
    }

    fn compute_characteristic_function(&self, ps: &Expr, _expr: &Expr, _kwargs: &Kwargs) -> Expr {
        no_method(ps, "compute_characteristic_function")
    }

    fn compute_moment_generating_function(
        &self,
        ps: &Expr,
        _expr: &Expr,
        _kwargs: &Kwargs,
    ) -> Expr {
        no_method(ps, "compute_moment_generating_function")
    }

    fn compute_quantile(&self, ps: &Expr, _expr: &Expr, _kwargs: &Kwargs) -> Answer {
        no_method(ps, "compute_quantile")
    }

    fn where_(&self, _ps: &Expr, _condition: &Expr) -> Expr {
        raise(ErrorKind::NotImplementedError, "PSpace.where")
    }

    fn compute_expectation(
        &self,
        ps: &Expr,
        expr: &Expr,
        rvs: Option<&[Expr]>,
        evaluate: Option<bool>,
        kwargs: &Kwargs,
    ) -> Expr {
        let evaluate = evaluate.unwrap_or(false);
        let (new, expr) = transformed(ps, expr, evaluate);
        if rvs.is_some_and(|r| !r.is_empty()) {
            // rvs.subs(...): a frozenset has no such method
            raise(
                ErrorKind::AttributeError,
                "'frozenset' object has no attribute 'subs'",
            );
        }
        let evaluate = (!new.is_cls(C::SingleFinitePSpace)).then_some(evaluate);
        rv::compute_expectation(&new, &expr, None, evaluate, kwargs)
    }

    fn probability(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        let (evaluate, _) = compound_evaluate(kwargs);
        let (new, condition) = transformed(ps, condition, evaluate);
        rv::probability_of(&new, &condition, &Kwargs::default())
    }

    fn conditional_space(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        let (evaluate, _) = compound_evaluate(kwargs);
        let (new, condition) = transformed(ps, condition, evaluate);
        rv::pspace_ops(&new).conditional_space(&new, &condition, &Kwargs::default())
    }
}

fn no_method(ps: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", ps.class_name()),
    )
}

/// The domains of this module: it has none.
pub(crate) struct Domains;
impl DomainOps for Domains {}

/// The distributions of this module.
pub(crate) struct Distributions;

impl DistributionOps for Distributions {
    fn set(&self, d: &Expr) -> Expr {
        let dist = d.arg(0);
        rv::distribution_ops(dist).set(dist)
    }

    fn pdf(&self, d: &Expr, args: &[Expr]) -> Expr {
        let [x] = args else {
            not_ported("CompoundDistribution.pdf with another number of arguments")
        };
        pdf(d, &v(x), false)
    }

    fn call(&self, d: &Expr, _args: &[Expr]) -> Expr {
        raise(
            ErrorKind::TypeError,
            format!("'{}' object is not callable", d.class_name()),
        )
    }
}

/// `cls(*args)` for the classes of this module; `None` for others.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    Some(match (cls, args) {
        (C::CompoundPSpace, [s, d]) => compound_pspace(s, d),
        (C::CompoundDistribution, [d]) => compound_distribution(d),
        (C::CompoundPSpace | C::CompoundDistribution, _) => crv::wrong_count(cls),
        _ => return None,
    })
}
