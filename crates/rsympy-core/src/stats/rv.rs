//! `sympy.stats.rv`: random symbols, probability spaces, domains, and the
//! operators that work on any of them (`given`, `density`, `cdf`, `where`,
//! `probability`, `expectation`, ...).
//!
//! What SymPy does by overriding a method in `crv.py`, `frv.py`, ... is a
//! method of [`PSpaceOps`], [`DomainOps`] or [`DistributionOps`] here, and
//! [`pspace_ops`], [`domain_ops`] and [`distribution_ops`] pick the module of
//! an object's class. Call the free functions below (`rv::domain(ps)`,
//! `rv::probability_of(ps, ..)`, ...) rather than the traits.
//!
//! Python sets of expressions (`PSpace.values`, `atoms`) are `Vec`s in
//! first-seen order. Nothing may depend on it.

use crate::basic::{Pattern, SubsArgs, atoms, has, subs};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{self, HintValue, Hints};
use crate::generated::{ClassId as C, Tag};
use crate::generated_stats::{STATS_CLASSES, StatsClass};
use crate::logic::boolalg;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::relational;
use crate::sets;
use crate::symbol::{dummy, symbol, symbol_with};
use crate::{compare, construct, containers};

use super::{
    compound, crv, deps, drv, frv, joint, matrix, stochastic, symbolic_multivariate,
    symbolic_probability,
};

/// `**kwargs` of the operators (`evaluate`, `meijerg`,
/// `compound_evaluate`, ...).
pub(crate) type Kwargs = Hints;

/// What `density`, `cdf` and `quantile` give: an object of SymPy, or a
/// Python dict.
#[derive(Clone, Debug)]
pub(crate) enum Answer {
    Expr(Expr),
    /// A plain `dict` (`cdf`).
    Dict(PyDict<Expr, Expr>),
    /// `frv.FiniteDensity`, a dict that can be called.
    FiniteDensity(PyDict<Expr, Expr>),
}

impl Answer {
    /// `result.doit() if hasattr(result, 'doit') else result`.
    pub fn doit(self) -> Answer {
        match self {
            Answer::Expr(e) => Answer::Expr(e.doit(&Hints::default())),
            d => d,
        }
    }

    /// `a == b`.
    pub fn equals(&self, other: &Answer) -> bool {
        match (self, other) {
            (Answer::Expr(a), Answer::Expr(b)) => a == b,
            (Answer::Expr(_), _) | (_, Answer::Expr(_)) => false,
            (Answer::Dict(a) | Answer::FiniteDensity(a), Answer::Dict(b))
            | (Answer::Dict(a) | Answer::FiniteDensity(a), Answer::FiniteDensity(b)) => {
                a.len() == b.len() && a.iter().all(|(k, v)| b.get(k) == Some(v))
            }
        }
    }

    /// The object, where a dict cannot be meant.
    pub fn expr(self, what: &str) -> Expr {
        match self {
            Answer::Expr(e) => e,
            _ => not_ported(format!("{what} of a dict")),
        }
    }
}

// ---------------------------------------------------------------------------
// the methods classes override

fn missing(e: &Expr, method: &str) -> ! {
    not_ported(format!("{}.{method}", e.class_name()))
}

/// The methods of `PSpace` and its subclasses. The defaults are those of
/// `PSpace` and `SinglePSpace` where these have one.
#[allow(unused_variables)]
pub(crate) trait PSpaceOps: Sync {
    /// `ps.domain`.
    fn domain(&self, ps: &Expr) -> Expr {
        missing(ps, "domain")
    }
    /// `ps.symbols`, a FiniteSet.
    fn symbols(&self, ps: &Expr) -> Expr {
        symbols(&self.domain(ps))
    }
    /// `ps.values`: the random symbols of the space.
    fn values(&self, ps: &Expr) -> Vec<Expr> {
        sets::iter::list(&PSpaceOps::symbols(self, ps))
            .iter()
            .map(|sym| random_symbol(sym, ps))
            .collect()
    }
    /// `ps.value`.
    fn value(&self, ps: &Expr) -> Expr {
        missing(ps, "value")
    }
    /// `ps.distribution`, or `None` where the class has no such attribute.
    fn distribution(&self, ps: &Expr) -> Option<Expr> {
        missing(ps, "distribution")
    }
    /// `ps.pdf`.
    fn pdf(&self, ps: &Expr) -> Expr {
        missing(ps, "pdf")
    }
    /// `ps.is_Finite` (the plain class attribute, unless overridden).
    fn is_finite(&self, ps: &Expr) -> Option<bool> {
        class_flag(ps, "is_Finite", |c| c.is_finite)
    }
    /// `ps.is_Continuous`.
    fn is_continuous(&self, ps: &Expr) -> Option<bool> {
        class_flag(ps, "is_Continuous", |c| c.is_continuous)
    }
    /// `ps.is_Discrete`.
    fn is_discrete(&self, ps: &Expr) -> Option<bool> {
        class_flag(ps, "is_Discrete", |c| c.is_discrete)
    }
    /// `ps.where(condition)`: a domain.
    fn where_(&self, ps: &Expr, condition: &Expr) -> Expr {
        missing(ps, "where")
    }
    /// `ps.compute_density(expr, **kwargs)`.
    fn compute_density(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        missing(ps, "compute_density")
    }
    /// `ps.compute_cdf(expr, **kwargs)`.
    fn compute_cdf(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        missing(ps, "compute_cdf")
    }
    /// `ps.compute_characteristic_function(expr, **kwargs)`.
    fn compute_characteristic_function(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
        missing(ps, "compute_characteristic_function")
    }
    /// `ps.compute_moment_generating_function(expr, **kwargs)`.
    fn compute_moment_generating_function(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
        missing(ps, "compute_moment_generating_function")
    }
    /// `ps.compute_quantile(expr, **kwargs)`.
    fn compute_quantile(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        missing(ps, "compute_quantile")
    }
    /// `ps.compute_expectation(expr, rvs, evaluate=evaluate, **kwargs)`,
    /// with `None` for what is not given.
    fn compute_expectation(
        &self,
        ps: &Expr,
        expr: &Expr,
        rvs: Option<&[Expr]>,
        evaluate: Option<bool>,
        kwargs: &Kwargs,
    ) -> Expr {
        missing(ps, "compute_expectation")
    }
    /// `ps.probability(condition, **kwargs)`.
    fn probability(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        missing(ps, "probability")
    }
    /// `ps.conditional_space(condition, **kwargs)`.
    fn conditional_space(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        missing(ps, "conditional_space")
    }
}

/// The methods of `RandomDomain` and its subclasses.
#[allow(unused_variables)]
pub(crate) trait DomainOps: Sync {
    /// `domain.symbols`, a FiniteSet.
    fn symbols(&self, d: &Expr) -> Expr {
        missing(d, "symbols")
    }
    /// `domain.set`.
    fn set(&self, d: &Expr) -> Expr {
        missing(d, "set")
    }
    /// `domain.as_boolean()`.
    fn as_boolean(&self, d: &Expr) -> Expr {
        missing(d, "as_boolean")
    }
    /// `item in domain`, with the (symbol, value) pairs of `item`.
    fn contains(&self, d: &Expr, item: &[(Expr, Expr)]) -> bool {
        missing(d, "__contains__")
    }
    /// `domain.compute_expectation(expr, variables, **kwargs)`.
    fn compute_expectation(
        &self,
        d: &Expr,
        expr: &Expr,
        variables: Option<&[Expr]>,
        kwargs: &Kwargs,
    ) -> Expr {
        missing(d, "compute_expectation")
    }
    /// `domain.integrate(expr, variables, **kwargs)`.
    fn integrate(
        &self,
        d: &Expr,
        expr: &Expr,
        variables: Option<&[Expr]>,
        kwargs: &Kwargs,
    ) -> Expr {
        missing(d, "integrate")
    }
}

/// The methods of `Distribution` and its subclasses that others call.
#[allow(unused_variables)]
pub(crate) trait DistributionOps: Sync {
    /// `dist.set`, as a Set.
    fn set(&self, d: &Expr) -> Expr {
        missing(d, "set")
    }
    /// `dist.pdf(*args)`, or `dist.pmf(x)` of a finite distribution.
    fn pdf(&self, d: &Expr, args: &[Expr]) -> Expr {
        missing(d, "pdf")
    }
    /// `dist(*args)`.
    fn call(&self, d: &Expr, args: &[Expr]) -> Expr {
        missing(d, "__call__")
    }
    /// `dist.check(*args)`: raises for bad parameters.
    fn check(&self, d: &Expr) {
        missing(d, "check")
    }
}

/// The spaces, domains and distributions of this file.
struct Base;

/// `isinstance(ps, IndependentProductPSpace)`.
fn is_product(ps: &Expr) -> bool {
    matches!(
        ps.cls(),
        C::IndependentProductPSpace | C::ProductFinitePSpace
    )
}

/// The methods of `IndependentProductPSpace`, which ProductFinitePSpace
/// inherits.
pub(crate) fn product_pspace() -> &'static dyn PSpaceOps {
    &Base
}

/// `PSpace`, `ProductPSpace` and `IndependentProductPSpace`.
impl PSpaceOps for Base {
    fn domain(&self, ps: &Expr) -> Expr {
        match ps.cls() {
            C::IndependentProductPSpace | C::ProductFinitePSpace => {
                product_domain(product_spaces(ps).iter().map(domain).collect())
            }
            _ => match ps.args().first() {
                Some(d) => d.clone(),
                None => raise(ErrorKind::IndexError, "tuple index out of range"),
            },
        }
    }

    fn symbols(&self, ps: &Expr) -> Expr {
        if !is_product(ps) {
            return symbols(&PSpaceOps::domain(self, ps));
        }
        sets::finite_set(self.values(ps).iter().map(|v| v.arg(0).clone()).collect())
    }

    fn values(&self, ps: &Expr) -> Vec<Expr> {
        if !is_product(ps) {
            return sets::iter::list(&PSpaceOps::symbols(self, ps))
                .iter()
                .map(|sym| random_symbol(sym, ps))
                .collect();
        }
        product_values(ps)
    }

    fn distribution(&self, _ps: &Expr) -> Option<Expr> {
        None
    }

    fn pdf(&self, ps: &Expr) -> Expr {
        if !is_product(ps) {
            missing(ps, "pdf");
        }
        let p = crate::mul::mul(product_spaces(ps).iter().map(pdf).collect());
        rv_subs(&p, Some(&self.values(ps)))
    }

    fn where_(&self, _ps: &Expr, _condition: &Expr) -> Expr {
        raise(ErrorKind::NotImplementedError, "")
    }

    fn compute_density(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        if !is_product(ps) {
            raise(ErrorKind::NotImplementedError, "");
        }
        Answer::Expr(product_compute_density(ps, expr, kwargs))
    }

    fn compute_cdf(&self, ps: &Expr, _expr: &Expr, _kwargs: &Kwargs) -> Answer {
        if !is_product(ps) {
            missing(ps, "compute_cdf");
        }
        raise(
            ErrorKind::ValueError,
            "CDF not well defined on multivariate expressions",
        )
    }

    fn compute_expectation(
        &self,
        ps: &Expr,
        expr: &Expr,
        rvs: Option<&[Expr]>,
        evaluate: Option<bool>,
        kwargs: &Kwargs,
    ) -> Expr {
        if !is_product(ps) {
            raise(ErrorKind::NotImplementedError, "");
        }
        let all = product_values(ps);
        let rvs = rvs.filter(|r| !r.is_empty()).unwrap_or(&all);
        let mut expr = expr.clone();
        for space in product_spaces(ps) {
            let mut inside = values(&space);
            inside.retain(|v| rvs.contains(v));
            expr = compute_expectation(&space, &expr, Some(&inside), Some(false), kwargs);
        }
        if evaluate == Some(true) {
            return expr.doit(kwargs);
        }
        expr
    }

    fn probability(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        if !is_product(ps) {
            raise(ErrorKind::NotImplementedError, "");
        }
        product_probability(ps, condition, kwargs)
    }

    fn conditional_space(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        if !is_product(ps) {
            missing(ps, "conditional_space");
        }
        product_conditional_space(ps, condition, kwargs)
    }
}

impl DomainOps for Base {
    fn symbols(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::RandomDomain | C::ContinuousDomain | C::DiscreteDomain => d.arg(0).clone(),
            C::MatrixDomain | C::SingleDomain => sets::finite_set(vec![d.arg(0).clone()]),
            C::ConditionalDomain => symbols(d.arg(0)),
            _ => product_domain_symbols(d),
        }
    }
    fn set(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::ProductDomain => product_domain_set(d),
            C::ConditionalDomain => raise(
                ErrorKind::NotImplementedError,
                "Set of Conditional Domain not Implemented",
            ),
            _ => match d.args().get(1) {
                Some(set) => set.clone(),
                None => raise(ErrorKind::IndexError, "tuple index out of range"),
            },
        }
    }
    fn as_boolean(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::ProductDomain => product_domain_as_boolean(d),
            C::ConditionalDomain => boolalg::and(vec![as_boolean(d.arg(0)), d.arg(1).clone()]),
            C::ContinuousDomain => raise(
                ErrorKind::NotImplementedError,
                "Not Implemented for generic Domains",
            ),
            _ => raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'as_boolean'", d.class_name()),
            ),
        }
    }
    fn contains(&self, d: &Expr, item: &[(Expr, Expr)]) -> bool {
        match d.cls() {
            C::ProductDomain => product_domain_contains(d, item),
            C::SingleDomain => crv::single_domain_contains(d, item),
            _ => raise(ErrorKind::NotImplementedError, ""),
        }
    }
    fn compute_expectation(
        &self,
        _d: &Expr,
        _expr: &Expr,
        _variables: Option<&[Expr]>,
        _kwargs: &Kwargs,
    ) -> Expr {
        raise(ErrorKind::NotImplementedError, "")
    }
}

impl DistributionOps for Base {}

/// The module that has the class of this probability space.
pub(crate) fn pspace_ops(ps: &Expr) -> &'static dyn PSpaceOps {
    match ps.cls() {
        C::PSpace | C::ProductPSpace | C::IndependentProductPSpace => &Base,
        C::FinitePSpace | C::SingleFinitePSpace | C::ProductFinitePSpace => &frv::PSpaces,
        C::ContinuousPSpace | C::SingleContinuousPSpace => &crv::PSpaces,
        C::DiscretePSpace | C::SingleDiscretePSpace => &drv::PSpaces,
        C::CompoundPSpace => &compound::PSpaces,
        C::JointPSpace => &joint::PSpaces,
        C::MatrixPSpace | C::RandomMatrixPSpace => &matrix::PSpaces,
        C::StochasticPSpace => &stochastic::PSpaces,
        _ => not_ported(format!("{} as a probability space", ps.class_name())),
    }
}

/// The module that has the class of this domain.
pub(crate) fn domain_ops(d: &Expr) -> &'static dyn DomainOps {
    match d.cls() {
        C::RandomDomain
        | C::ProductDomain
        | C::MatrixDomain
        | C::SingleDomain
        | C::ConditionalDomain
        | C::ContinuousDomain
        | C::DiscreteDomain => &Base,
        C::FiniteDomain
        | C::SingleFiniteDomain
        | C::ProductFiniteDomain
        | C::ConditionalFiniteDomain => &frv::Domains,
        C::SingleContinuousDomain | C::ProductContinuousDomain | C::ConditionalContinuousDomain => {
            &crv::Domains
        }
        C::SingleDiscreteDomain | C::ProductDiscreteDomain | C::ConditionalDiscreteDomain => {
            &drv::Domains
        }
        _ => not_ported(format!("{} as a domain", d.class_name())),
    }
}

/// The module that has the class of this distribution.
pub(crate) fn distribution_ops(d: &Expr) -> &'static dyn DistributionOps {
    let is = |path: &str| d.is_instance(path);
    if d.is_cls(C::CompoundDistribution) {
        &compound::Distributions
    } else if is("sympy.stats.frv.SingleFiniteDistribution") {
        &frv::Distributions
    } else if is("sympy.stats.crv.ContinuousDistribution") {
        &crv::Distributions
    } else if is("sympy.stats.drv.DiscreteDistribution") {
        &drv::Distributions
    } else if is("sympy.stats.joint_rv.JointDistribution") || d.is_cls(C::MarginalDistribution) {
        &joint::Distributions
    } else if is("sympy.stats.matrix_distributions.MatrixDistribution")
        || is("sympy.stats.random_matrix_models.RandomMatrixEnsembleModel")
    {
        &matrix::Distributions
    } else if d.is_cls(C::Distribution) {
        &Base
    } else {
        not_ported(format!("{} as a distribution", d.class_name()))
    }
}

// ---------------------------------------------------------------------------
// the same as functions

/// `ps.domain`.
pub(crate) fn domain(ps: &Expr) -> Expr {
    pspace_ops(ps).domain(ps)
}

/// `ps.symbols` or `domain.symbols`, a FiniteSet.
pub(crate) fn symbols(e: &Expr) -> Expr {
    if is_pspace(e) {
        pspace_ops(e).symbols(e)
    } else {
        domain_ops(e).symbols(e)
    }
}

/// `ps.values`.
pub(crate) fn values(ps: &Expr) -> Vec<Expr> {
    pspace_ops(ps).values(ps)
}

/// `ps.value`.
pub(crate) fn value(ps: &Expr) -> Expr {
    pspace_ops(ps).value(ps)
}

/// `ps.distribution`, `None` where there is no such attribute.
pub(crate) fn distribution(ps: &Expr) -> Option<Expr> {
    pspace_ops(ps).distribution(ps)
}

/// `ps.pdf`.
pub(crate) fn pdf(ps: &Expr) -> Expr {
    pspace_ops(ps).pdf(ps)
}

/// `ps.is_Finite`.
pub(crate) fn is_finite(ps: &Expr) -> Option<bool> {
    pspace_ops(ps).is_finite(ps)
}

/// `ps.is_Continuous`.
pub(crate) fn is_continuous(ps: &Expr) -> Option<bool> {
    pspace_ops(ps).is_continuous(ps)
}

/// `ps.is_Discrete`.
pub(crate) fn is_discrete(ps: &Expr) -> Option<bool> {
    pspace_ops(ps).is_discrete(ps)
}

/// `ps.compute_density(expr, **kwargs)`.
pub(crate) fn compute_density(ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
    pspace_ops(ps).compute_density(ps, expr, kwargs)
}

/// `ps.compute_expectation(expr, rvs, evaluate=evaluate, **kwargs)`.
pub(crate) fn compute_expectation(
    ps: &Expr,
    expr: &Expr,
    rvs: Option<&[Expr]>,
    evaluate: Option<bool>,
    kwargs: &Kwargs,
) -> Expr {
    pspace_ops(ps).compute_expectation(ps, expr, rvs, evaluate, kwargs)
}

/// `ps.probability(condition, **kwargs)`.
pub(crate) fn probability_of(ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
    pspace_ops(ps).probability(ps, condition, kwargs)
}

/// `domain.set`.
pub(crate) fn domain_set(d: &Expr) -> Expr {
    domain_ops(d).set(d)
}

/// `hasattr(domain, 'as_boolean')`.
pub(crate) fn has_as_boolean(d: &Expr) -> bool {
    let without = [
        C::RandomDomain,
        C::MatrixDomain,
        C::SingleDomain,
        C::DiscreteDomain,
    ];
    !without.contains(&d.cls())
}

/// `domain.as_boolean()`.
pub(crate) fn as_boolean(d: &Expr) -> Expr {
    domain_ops(d).as_boolean(d)
}

/// What `_print_RandomDomain` prints: the condition `as_boolean()`, or the
/// symbols and the set of a class without that method.
pub(crate) fn printed_domain(d: &Expr) -> Result<Expr, [Expr; 2]> {
    match has_as_boolean(d) {
        true => Ok(as_boolean(d)),
        false => Err([symbols(d), domain_set(d)]),
    }
}

/// `item in domain`.
pub(crate) fn domain_contains(d: &Expr, item: &[(Expr, Expr)]) -> bool {
    domain_ops(d).contains(d, item)
}

/// `dist(*args)`.
pub(crate) fn call_distribution(d: &Expr, args: &[Expr]) -> Expr {
    distribution_ops(d).call(d, args)
}

// ---------------------------------------------------------------------------
// classes

/// What the generated table says about the class of `e`.
pub(crate) fn stats_class(e: &Expr) -> Option<&'static StatsClass> {
    STATS_CLASSES.iter().find(|c| c.cls == e.cls())
}

/// The entry of the generated table for a class of `sympy.stats`.
pub(crate) fn stats_class_of(cls: C) -> &'static StatsClass {
    STATS_CLASSES
        .iter()
        .find(|c| c.cls == cls)
        .unwrap_or_else(|| not_ported("a class outside oracle/core_classes/stats.py"))
}

fn class_flag(e: &Expr, name: &str, get: impl Fn(&StatsClass) -> Option<bool>) -> Option<bool> {
    let c = stats_class(e)?;
    if c.properties.contains(&name) {
        missing(e, name);
    }
    get(c)
}

/// `NamedArgsMixin.__getattr__(self, attr)`: the argument called `name`, for
/// a class that names its arguments so.
pub(crate) fn named_arg(e: &Expr, name: &str) -> Option<Expr> {
    let c = stats_class(e)?;
    let (_, i) = c.argnames.iter().find(|(n, _)| *n == name)?;
    e.args().get(*i).cloned()
}

/// The argument called `name` of a distribution known to have it.
pub(crate) fn param(d: &Expr, name: &str) -> Expr {
    named_arg(d, name).unwrap_or_else(|| {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", d.class_name()),
        )
    })
}

/// `isinstance(e, PSpace)`.
pub(crate) fn is_pspace(e: &Expr) -> bool {
    e.is_instance("sympy.stats.rv.PSpace")
}

/// `isinstance(e, RandomDomain)`.
pub(crate) fn is_domain(e: &Expr) -> bool {
    e.is_instance("sympy.stats.rv.RandomDomain")
}

/// `isinstance(e, ConditionalDomain)`.
pub(crate) fn is_conditional_domain(e: &Expr) -> bool {
    e.is_instance("sympy.stats.rv.ConditionalDomain")
}

/// `isinstance(e, Distribution)`.
pub(crate) fn is_distribution(e: &Expr) -> bool {
    e.is_instance("sympy.stats.rv.Distribution")
}

/// `isinstance(e, RandomSymbol)`.
pub(crate) fn is_random_symbol(e: &Expr) -> bool {
    e.is_instance("sympy.stats.rv.RandomSymbol")
}

/// `rv.pspace`.
pub(crate) fn pspace_of(rv: &Expr) -> &Expr {
    match rv.cls() {
        C::RandomMatrixSymbol => rv.arg(3),
        _ => rv.arg(1),
    }
}

/// `PSpace()`.
pub(crate) fn empty_pspace() -> Expr {
    construct::raw(C::PSpace, vec![])
}

/// `RandomSymbol(symbol, pspace)` with a Symbol and a PSpace.
pub(crate) fn random_symbol(symbol: &Expr, pspace: &Expr) -> Expr {
    construct::raw(C::RandomSymbol, vec![symbol.clone(), pspace.clone()])
}

/// `_symbol_converter(sym)` for what is no string.
pub(crate) fn symbol_converter(sym: &Expr) -> Expr {
    if !sym.is_a(Tag::Symbol) {
        raise(
            ErrorKind::TypeError,
            format!("{sym:?} is neither a Symbol nor a string"),
        );
    }
    sym.clone()
}

/// The end of every `rv(name, cls, *args)`: the value of the space `cls`
/// makes of the symbol and the distribution, or of a CompoundPSpace if an
/// argument of the distribution is random.
pub(crate) fn single_rv(cls: C, symbol: &Expr, dist: &Expr) -> Expr {
    let ps = single_pspace(cls, symbol, dist);
    if dist.args().iter().any(is_random) {
        return compound::compound_rv(symbol, dist);
    }
    random_symbol(symbol, &ps)
}

/// `SinglePSpace.__new__(cls, s, distribution)`.
pub(crate) fn single_pspace(cls: C, s: &Expr, distribution: &Expr) -> Expr {
    construct::raw(cls, vec![symbol_converter(s), distribution.clone()])
}

/// `cls(*args)` with SymPy objects, for any class of `sympy.stats` that has a
/// port: what `func(*args)` does. `None` for other classes.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    let info = STATS_CLASSES.iter().find(|c| c.cls == cls)?;
    let raw = || construct::raw(cls, args.to_vec());
    let count = |n: usize| {
        if args.len() != n {
            raise(
                ErrorKind::TypeError,
                format!("{}.__new__() takes {n} arguments", info.new),
            );
        }
    };
    Some(match info.new {
        "Basic"
        | "SingleFiniteDistribution"
        | "SingleContinuousDistribution"
        | "SingleDiscreteDistribution" => raw(),
        // (lists do not occur among SymPy objects)
        "JointDistribution" => raw(),
        "RandomDomain" if !args.is_empty() => {
            let mut v = args.to_vec();
            v[0] = sets::finite_set(sets::iter::list(&args[0]));
            construct::raw(cls, v)
        }
        "SingleDomain" => {
            count(2);
            if !args[0].is_a(Tag::Symbol) {
                raise(ErrorKind::AssertionError, "");
            }
            raw()
        }
        "MatrixDomain" => {
            count(2);
            symbol_converter(&args[0]);
            raw()
        }
        "ConditionalDomain" => {
            count(2);
            conditional_domain(cls, &args[0], &args[1])
        }
        "ProductDomain" => product_domain_as(cls, args.to_vec()),
        "SinglePSpace" => {
            count(2);
            single_pspace(cls, &args[0], &args[1])
        }
        "IndependentProductPSpace" => independent_product_as(cls, args),
        "RandomSymbol" => match args {
            [sym] => new_random_symbol(cls, sym, &empty_pspace()),
            [sym, ps] => new_random_symbol(cls, sym, ps),
            _ => {
                count(2);
                raw()
            }
        },
        "Density" => match args {
            [e] => density_node(e, None),
            [e, c] => density_node(e, Some(c)),
            _ => {
                count(2);
                raw()
            }
        },
        _ => {
            return symbolic_probability::new(cls, args)
                .or_else(|| frv::new(cls, args))
                .or_else(|| crv::new(cls, args))
                .or_else(|| drv::new(cls, args))
                .or_else(|| compound::new(cls, args))
                .or_else(|| joint::new(cls, args))
                .or_else(|| matrix::new(cls, args))
                .or_else(|| symbolic_multivariate::new(cls, args))
                .or_else(|| stochastic::new(cls, args));
        }
    })
}

/// `RandomSymbol.__new__(cls, symbol, pspace)`.
fn new_random_symbol(cls: C, symbol: &Expr, pspace: &Expr) -> Expr {
    let symbol = symbol_converter(symbol);
    if !is_pspace(pspace) {
        raise(
            ErrorKind::TypeError,
            "pspace variable should be of type PSpace",
        );
    }
    let single = pspace.is_instance("sympy.stats.rv.SinglePSpace");
    let cls = if cls == C::JointRandomSymbol && single {
        C::RandomSymbol
    } else {
        cls
    };
    construct::raw(cls, vec![symbol, pspace.clone()])
}

/// `is_random(x)`.
pub(crate) fn is_random(x: &Expr) -> bool {
    if is_random_symbol(x) {
        return true;
    }
    if x.is_cls(C::Indexed) {
        return is_random(x.arg(0));
    }
    if let Some(m) = x.as_mat() {
        // is_random.register(MatrixBase)
        return m.flat().iter().any(is_random);
    }
    let atoms = x.free_symbols();
    if x.is_a(Tag::Expr) && atoms.len() == 1 && atoms[0] == *x {
        return false;
    }
    atoms.iter().any(|a| {
        if a == x {
            // is_random(i) for i == x again: endless in Python too
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        is_random(a)
    })
}

/// `rv.symbol.name`: an Indexed's is its text, an applied function's that of
/// the function.
fn symbol_name(rv: &Expr) -> String {
    let s = rv.arg(0);
    match s.name() {
        Some(n) => n.to_string(),
        None if s.is_cls(C::Indexed) => s.to_string(),
        None => not_ported("random_symbols: a symbol that is no Symbol"),
    }
}

/// Raises "not ported" where [`random_symbols`] has `X(t)` and `X(d)` of one
/// process: they have the same name, and SymPy leaves them in the order of a
/// Python set.
pub(crate) fn check_order(rvs: &[Expr]) {
    let tied = |w: &[Expr]| {
        w.iter().all(|r| r.arg(0).undef_data().is_some())
            && symbol_name(&w[0]) == symbol_name(&w[1])
    };
    if rvs.windows(2).any(tied) {
        not_ported("random_symbols: the order of X(t) and X(d)");
    }
}

/// `random_symbols(expr)`; see [`check_order`].
pub(crate) fn random_symbols(expr: &Expr) -> Vec<Expr> {
    let mut l = atoms(expr, &[Pattern::Tag(Tag::RandomSymbol)]);
    let name = symbol_name;
    if l.len() < 2 {
        return l;
    }
    compare::py_sort_by(&mut l, |a, b| name(a) < name(b));
    l
}

/// `pspace(expr)`.
pub(crate) fn pspace(expr: &Expr) -> Expr {
    if is_random_symbol(expr) {
        return pspace_of(expr).clone();
    }
    let rm = atoms(expr, &[Pattern::Class(C::RandomMatrixSymbol)]);
    if let Some(first) = rm.first() {
        if rm.iter().any(|r| pspace_of(r) != pspace_of(first)) {
            not_ported("pspace: the first of a set of RandomMatrixSymbols");
        }
        return pspace_of(first).clone();
    }
    let rvs = random_symbols(expr);
    let Some(first) = rvs.first() else {
        raise(
            ErrorKind::ValueError,
            format!("Expression containing Random Variable expected, not {expr:?}"),
        )
    };
    // If only one space present
    if rvs.iter().all(|rv| pspace_of(rv) == pspace_of(first)) {
        return pspace_of(first).clone();
    }
    for rv in &rvs {
        if matches!(pspace_of(rv).cls(), C::CompoundPSpace | C::StochasticPSpace) {
            return pspace_of(rv).clone();
        }
    }
    // Otherwise make a product space
    independent_product_pspace(
        &rvs.iter()
            .map(|rv| pspace_of(rv).clone())
            .collect::<Vec<_>>(),
    )
}

/// `rs_swap(a, b)`.
pub(crate) fn rs_swap(a: &[Expr], b: &[Expr]) -> PyDict<Expr, Expr> {
    a.iter()
        .map(|rsa| {
            let Some(rsb) = b.iter().find(|rsb| rsa.arg(0) == rsb.arg(0)) else {
                raise(ErrorKind::IndexError, "list index out of range")
            };
            (rsa.clone(), rsb.clone())
        })
        .collect()
}

/// `rv_subs(expr, symbols=None)`.
pub(crate) fn rv_subs(expr: &Expr, symbols: Option<&[Expr]>) -> Expr {
    let own;
    let symbols = match symbols {
        Some(s) => s,
        None => {
            own = random_symbols(expr);
            &own
        }
    };
    if symbols.is_empty() {
        return expr.clone();
    }
    let swapdict = symbols
        .iter()
        .map(|rv| (rv.clone(), rv.arg(0).clone()))
        .collect();
    subs(expr, SubsArgs::Unordered(swapdict), false)
}

// ---------------------------------------------------------------------------
// product spaces and domains

/// `IndependentProductPSpace(*spaces)`.
pub(crate) fn independent_product_pspace(spaces: &[Expr]) -> Expr {
    independent_product_as(C::IndependentProductPSpace, spaces)
}

/// `IndependentProductPSpace.__new__(cls, *spaces)`.
fn independent_product_as(cls: C, spaces: &[Expr]) -> Expr {
    let mut rs: Vec<Expr> = Vec::new();
    for space in spaces {
        for v in values(space) {
            if !rs.contains(&v) {
                rs.push(v);
            }
        }
    }
    let symbols_ = sets::finite_set(rs.iter().map(|v| v.arg(0).clone()).collect());
    // Overlapping symbols
    let total: usize = spaces
        .iter()
        .filter(|space| {
            let Some(d) = distribution(space) else {
                raise(
                    ErrorKind::AttributeError,
                    format!(
                        "'{}' object has no attribute 'distribution'",
                        space.class_name()
                    ),
                )
            };
            !matches!(d.cls(), C::CompoundDistribution | C::MarginalDistribution)
        })
        .map(|space| symbols(space).args().len())
        .sum();
    if symbols_.args().len() < total {
        raise(ErrorKind::ValueError, "Overlapping Random Variables");
    }
    let cls = if spaces.iter().all(|space| is_finite(space) == Some(true)) {
        C::ProductFinitePSpace
    } else {
        cls
    };
    construct::raw(cls, sets::finite_set(spaces.to_vec()).args().to_vec())
}

/// `IndependentProductPSpace.spaces`, as `for space in self.spaces` goes.
pub(crate) fn product_spaces(ps: &Expr) -> Vec<Expr> {
    sets::iter::list(&sets::finite_set(ps.args().to_vec()))
}

/// `IndependentProductPSpace.values`.
pub(crate) fn product_values(ps: &Expr) -> Vec<Expr> {
    let mut out: Vec<Expr> = Vec::new();
    for v in product_spaces(ps).iter().flat_map(values) {
        if !out.contains(&v) {
            out.push(v);
        }
    }
    out
}

/// `any(pspace(rv).is_Continuous for rv in rvs)`.
fn any_continuous(rvs: &[Expr]) -> bool {
    rvs.iter()
        .any(|rv| is_continuous(&pspace(rv)) == Some(true))
}

/// `IndependentProductPSpace.compute_density(expr, **kwargs)`.
fn product_compute_density(ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
    use crate::facts::Fact;
    let rvs = random_symbols(expr);
    let (z, delta) = if any_continuous(&rvs) {
        let z = dummy(Some("z"), &[(Fact::Real, true)]);
        let d = functions::call(C::DiracDelta, vec![ops::sub(expr, &z)]);
        (z, d)
    } else {
        let z = dummy(Some("z"), &[(Fact::Integer, true)]);
        let d = functions::call(C::KroneckerDelta, vec![expr.clone(), z.clone()]);
        (z, d)
    };
    let mut kwargs = kwargs.clone();
    let evaluate = pop_flag(&mut kwargs, "evaluate");
    let expr = compute_expectation(ps, &delta, None, evaluate, &kwargs);
    functions::lambda::lambda(&z, &expr)
}

/// `kwargs.pop(name)` for a keyword that is a parameter of the function
/// called.
pub(crate) fn pop_flag(kwargs: &mut Kwargs, name: &str) -> Option<bool> {
    let v = match kwargs.get(name) {
        None => return None,
        Some(HintValue::Bool(b)) => *b,
        Some(HintValue::None) => false,
        Some(_) => kwargs.is_set(name),
    };
    kwargs.pop(name);
    Some(v)
}

/// `IndependentProductPSpace.probability(condition, **kwargs)`.
fn product_probability(ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
    use crate::facts::Fact;
    let mut cond_inv = false;
    let mut condition = condition.clone();
    if condition.is_cls(C::Unequality) {
        condition = relational::equality(condition.arg(0), condition.arg(1));
        cond_inv = true;
    } else if condition.is_cls(C::And) || condition.is_cls(C::Or) {
        // they are independent
        let parts = condition
            .args()
            .iter()
            .map(|arg| product_probability(ps, arg, &Kwargs::default()))
            .collect();
        return if condition.is_cls(C::And) {
            crate::mul::mul(parts)
        } else {
            crate::add::add(parts)
        };
    }
    if !condition.is_Relational() {
        raise(ErrorKind::AttributeError, "no attribute 'lhs'");
    }
    let expr = ops::sub(&relational::lhs(&condition), &relational::rhs(&condition));
    let rvs = random_symbols(&expr);
    let dens = product_compute_density(ps, &expr, &Kwargs::default());
    let (space, z);
    if any_continuous(&rvs) {
        if product_values(ps).contains(&expr) {
            // Marginalize all other random symbols out of the density
            let mut rest = product_values(ps);
            rest.retain(|v| *v != expr);
            let syms: Vec<Expr> = rest.iter().map(|r| r.arg(0).clone()).collect();
            let d = domain(ps);
            let pdf = domain_ops(&d).integrate(&d, &pdf(ps), Some(&syms), kwargs);
            return functions::lambda::lambda(expr.arg(0), &pdf);
        }
        let dens = crv::distribution_handmade(&dens);
        z = dummy(Some("z"), &[(Fact::Real, true)]);
        space = single_pspace(C::SingleContinuousPSpace, &z, &dens);
    } else {
        let dens = drv::distribution_handmade(&dens);
        z = dummy(Some("z"), &[(Fact::Integer, true)]);
        space = single_pspace(C::SingleDiscretePSpace, &z, &dens);
    }
    let cond = relational::new_rel(condition.cls(), &random_symbol(&z, &space), &s::zero());
    let result = probability_of(&space, &cond, &Kwargs::default());
    if cond_inv {
        ops::sub(&s::one(), &result)
    } else {
        result
    }
}

/// `IndependentProductPSpace.conditional_space(condition, normalize,
/// **kwargs)`.
fn product_conditional_space(ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
    let mut kwargs = kwargs.clone();
    let normalize = pop_flag(&mut kwargs, "normalize").unwrap_or(true);
    let rvs = random_symbols(condition);
    let swap: PyDict<Expr, Expr> = product_values(ps)
        .iter()
        .map(|rv| (rv.clone(), rv.arg(0).clone()))
        .collect();
    let condition = condition.xreplace(&swap);
    let pspaces: Vec<Expr> = rvs.iter().map(pspace).collect();
    let (space, dom);
    if pspaces.iter().any(|p| is_continuous(p) == Some(true)) {
        space = C::ContinuousPSpace;
        dom = conditional_domain(C::ConditionalContinuousDomain, &domain(ps), &condition);
    } else if pspaces.iter().any(|p| is_discrete(p) == Some(true)) {
        space = C::DiscretePSpace;
        dom = conditional_domain(C::ConditionalDiscreteDomain, &domain(ps), &condition);
    } else if pspaces.iter().all(|p| is_finite(p) == Some(true)) {
        return frv::conditional_space(ps, &condition);
    } else {
        raise(ErrorKind::UnboundLocalError, "domain");
    }
    if !normalize {
        raise(ErrorKind::UnboundLocalError, "density");
    }
    let replacement: PyDict<Expr, Expr> = sets::iter::list(&symbols(ps))
        .iter()
        .map(|rv| {
            (
                rv.clone(),
                dummy(Some(&crate::printing::str::sstr(rv)), &[]),
            )
        })
        .collect();
    let p = pdf(ps);
    let norm = domain_ops(&dom).compute_expectation(&dom, &p, None, &kwargs);
    let p = ops::div(&p, &norm.xreplace(&replacement));
    let sig = containers::tuple(sets::iter::list(&symbols(&dom)));
    let density = functions::lambda::lambda(&sig, &p);
    construct::raw(space, vec![dom, density])
}

/// `ConditionalDomain.__new__(cls, fulldomain, condition)`.
pub(crate) fn conditional_domain(cls: C, fulldomain: &Expr, condition: &Expr) -> Expr {
    let swap: PyDict<Expr, Expr> = random_symbols(condition)
        .iter()
        .map(|rs| (rs.clone(), rs.arg(0).clone()))
        .collect();
    construct::raw(cls, vec![fulldomain.clone(), condition.xreplace(&swap)])
}

/// `ProductDomain(*domains)`.
pub(crate) fn product_domain(domains: Vec<Expr>) -> Expr {
    product_domain_as(C::ProductDomain, domains)
}

/// `ProductDomain.__new__(cls, *domains)`.
fn product_domain_as(cls: C, domains: Vec<Expr>) -> Expr {
    let mut domains2 = Vec::new();
    // Flatten any product of products
    for domain in domains {
        if stats_class(&domain).and_then(|c| c.is_product_domain) == Some(true) {
            domains2.extend(domain.args().iter().cloned());
        } else {
            domains2.push(domain);
        }
    }
    let domains2 = sets::finite_set(domains2).args().to_vec();
    let all = |get: fn(&StatsClass) -> Option<bool>| {
        domains2
            .iter()
            .all(|d| stats_class(d).and_then(get) == Some(true))
    };
    let mut cls = cls;
    if all(|c| c.is_finite) {
        cls = C::ProductFiniteDomain;
    }
    if all(|c| c.is_continuous) {
        cls = C::ProductContinuousDomain;
    }
    if all(|c| c.is_discrete) {
        cls = C::ProductDiscreteDomain;
    }
    construct::raw(cls, domains2)
}

/// `ProductDomain.symbols`.
pub(crate) fn product_domain_symbols(d: &Expr) -> Expr {
    sets::finite_set(
        d.args()
            .iter()
            .flat_map(|domain| sets::iter::list(&symbols(domain)))
            .collect(),
    )
}

/// `ProductDomain.set`.
pub(crate) fn product_domain_set(d: &Expr) -> Expr {
    sets::product_set(d.args().iter().map(domain_set).collect())
}

/// `other in ProductDomain`.
pub(crate) fn product_domain_contains(d: &Expr, other: &[(Expr, Expr)]) -> bool {
    // Split event into each subdomain
    d.args().iter().all(|domain| {
        let syms = symbols(domain);
        // Collect the parts of this event which associate to this domain
        let elem: Vec<(Expr, Expr)> = other
            .iter()
            .filter(|(sym, _)| sets::contains(&syms, sym) == s::true_())
            .cloned()
            .collect();
        // Test this sub-event
        domain_contains(domain, &elem)
    })
}

/// `ProductDomain.as_boolean()`.
pub(crate) fn product_domain_as_boolean(d: &Expr) -> Expr {
    boolalg::and(d.args().iter().map(as_boolean).collect())
}

// ---------------------------------------------------------------------------
// the operators

/// What `given` returns: Python's `True` and `False`, or an object.
#[derive(Clone, Debug)]
pub(crate) enum Given {
    Bool(bool),
    Expr(Expr),
}

impl Given {
    /// The answer after `sympify`.
    pub fn expr(self) -> Expr {
        match self {
            Given::Bool(true) => s::true_(),
            Given::Bool(false) => s::false_(),
            Given::Expr(e) => e,
        }
    }
}

/// `given(expr, condition, **kwargs)`.
pub(crate) fn given(expr: &Expr, condition: Option<&Expr>, kwargs: &Kwargs) -> Given {
    let Some(condition) = condition.filter(|c| is_random(c)) else {
        return Given::Expr(expr.clone());
    };
    if pspace_independent(expr, condition) == Some(true) {
        return Given::Expr(expr.clone());
    }
    let mut condition = condition.clone();
    if is_random_symbol(&condition) {
        condition = relational::equality(&condition, condition.arg(0));
    }
    let condsymbols = random_symbols(&condition);
    if condition.is_cls(C::Equality)
        && condsymbols.len() == 1
        && !is_conditional_domain(&domain(&pspace(expr)))
    {
        let rv = &condsymbols[0];
        let mut results = deps::solveset(&condition, rv, None);
        if results.is_cls(C::Intersection) && results.args().contains(&sets::reals()) {
            results = results.arg(1).clone();
        }
        let mut sums: Option<Expr> = None;
        for res in sets::iter::list(&results) {
            let temp = expr.subs(rv, &res);
            // (Python's `==`: 1 is True, and 0 is False)
            if crate::logic::boolalg::eq_py_bool(&temp, true) {
                return Given::Bool(true);
            }
            if !crate::logic::boolalg::eq_py_bool(&temp, false) {
                let zero = sums.as_ref().is_none_or(|v| *v == s::zero());
                sums = Some(match sums {
                    _ if zero && expr.is_Relational() => temp,
                    None => ops::reflected::add(&s::zero(), &temp),
                    Some(v) => ops::add(&v, &temp),
                });
            }
        }
        return match sums {
            Some(v) if v != s::zero() => Given::Expr(v),
            _ => Given::Bool(false),
        };
    }
    // Get full probability space of both the expression and the condition
    let fullspace = pspace(&containers::tuple(vec![expr.clone(), condition.clone()]));
    // Build new space given the condition
    let space = pspace_ops(&fullspace).conditional_space(&fullspace, &condition, kwargs);
    // Dictionary to swap out RandomSymbols in expr with new RandomSymbols
    // That point to the new conditional space
    let swapdict = rs_swap(&values(&fullspace), &values(&space));
    // Swap random variables in the expression
    Given::Expr(expr.xreplace(&swapdict))
}

/// `Expectation(..).doit(**kwargs)` and `Probability(..).doit(**kwargs)`
/// with a `kwargs['numsamples']`, `None` if there is none.
fn with_numsamples(kwargs: &Kwargs) -> Kwargs {
    let mut kwargs = kwargs.clone();
    if kwargs.get("numsamples").is_none() {
        kwargs.set("numsamples", HintValue::None);
    }
    kwargs
}

/// `expectation(expr, condition, evaluate=evaluate, **kwargs)`.
pub(crate) fn expectation(
    expr: &Expr,
    condition: Option<&Expr>,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Expr {
    if !is_random(expr) {
        // expr isn't random?
        return expr.clone();
    }
    let e = symbolic_probability::expectation(expr, condition);
    if evaluate {
        return e.doit(&with_numsamples(kwargs));
    }
    e
}

/// `probability(condition, given_condition, evaluate=evaluate, **kwargs)`.
pub(crate) fn probability(
    condition: &Expr,
    given_condition: Option<&Expr>,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Expr {
    let p = symbolic_probability::probability(condition, given_condition);
    if evaluate {
        return p.doit(&with_numsamples(kwargs));
    }
    p
}

/// `density(expr, condition, evaluate=evaluate, **kwargs)`.
pub(crate) fn density(
    expr: &Expr,
    condition: Option<&Expr>,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Answer {
    density_doit(&density_node(expr, condition), evaluate, kwargs)
}

/// `Density(expr, condition)`.
pub(crate) fn density_node(expr: &Expr, condition: Option<&Expr>) -> Expr {
    let mut args = vec![expr.clone()];
    args.extend(condition.cloned());
    construct::raw(C::Density, args)
}

/// `Density.doit(evaluate=evaluate, **kwargs)`.
pub(crate) fn density_doit(d: &Expr, evaluate: bool, kwargs: &Kwargs) -> Answer {
    let (mut expr, condition) = (d.arg(0).clone(), d.args().get(1));
    if expr.is_instance("sympy.stats.frv.SingleFiniteDistribution") {
        return frv::distribution_dict(&expr);
    }
    if condition.is_some() {
        // Recompute on new conditional expr
        expr = match given(&expr, condition, kwargs) {
            Given::Expr(e) => e,
            // random_symbols(True) is empty; x - True
            Given::Bool(_) => raise(ErrorKind::TypeError, "unsupported operand type(s) for -"),
        };
    }
    if random_symbols(&expr).is_empty() {
        let x = symbol("x");
        let delta = functions::call(C::DiracDelta, vec![ops::sub(&x, &expr)]);
        return Answer::Expr(functions::lambda::lambda(&x, &delta));
    }
    if is_random_symbol(&expr) {
        let ps = pspace_of(&expr);
        if ps.is_cls(C::RandomMatrixPSpace) {
            return Answer::Expr(matrix::model(ps));
        }
        if (ps.is_instance("sympy.stats.rv.SinglePSpace")
            || matches!(ps.cls(), C::JointPSpace | C::MatrixPSpace))
            && let Some(dist) = distribution(ps)
        {
            return Answer::Expr(dist);
        }
    }
    let rms = atoms(&expr, &[Pattern::Class(C::RandomMatrixSymbol)]);
    if rms.len() > 1 && rms.iter().all(|r| pspace_of(r).is_cls(C::MatrixPSpace)) {
        // MatrixPSpace.compute_density, whichever the first one is
        raise(
            ErrorKind::NotImplementedError,
            "Currently, no algorithm has been implemented to handle general expressions \
             containing multiple matrix distributions.",
        );
    }
    let ps = pspace(&expr);
    let mut kwargs = kwargs.clone();
    if ps.is_cls(C::CompoundPSpace) {
        kwargs.set("compound_evaluate", HintValue::Bool(evaluate));
    }
    let result = compute_density(&ps, &expr, &kwargs);
    if evaluate { result.doit() } else { result }
}

/// `cdf(expr, condition, evaluate=evaluate, **kwargs)`.
pub(crate) fn cdf(
    expr: &Expr,
    condition: Option<&Expr>,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Answer {
    if condition.is_some() {
        // Recompute on new conditional expr (without `evaluate`)
        let e = given(expr, condition, kwargs).expr();
        return cdf(&e, None, true, kwargs);
    }
    let ps = pspace(expr);
    // Otherwise pass work off to the ProbabilitySpace
    let result = pspace_ops(&ps).compute_cdf(&ps, expr, kwargs);
    if evaluate { result.doit() } else { result }
}

/// `characteristic_function(expr, condition, evaluate=evaluate, **kwargs)`.
pub(crate) fn characteristic_function(
    expr: &Expr,
    condition: Option<&Expr>,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Expr {
    if condition.is_some() {
        let e = given(expr, condition, kwargs).expr();
        return characteristic_function(&e, None, true, kwargs);
    }
    let ps = pspace(expr);
    let result = pspace_ops(&ps).compute_characteristic_function(&ps, expr, kwargs);
    if evaluate {
        result.doit(&Hints::default())
    } else {
        result
    }
}

/// `moment_generating_function(expr, condition, evaluate=evaluate,
/// **kwargs)`.
pub(crate) fn moment_generating_function(
    expr: &Expr,
    condition: Option<&Expr>,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Expr {
    if condition.is_some() {
        let e = given(expr, condition, kwargs).expr();
        return moment_generating_function(&e, None, true, kwargs);
    }
    let ps = pspace(expr);
    let result = pspace_ops(&ps).compute_moment_generating_function(&ps, expr, kwargs);
    if evaluate {
        result.doit(&Hints::default())
    } else {
        result
    }
}

/// `where(condition, given_condition, **kwargs)`.
pub(crate) fn where_(condition: &Expr, given_condition: Option<&Expr>, kwargs: &Kwargs) -> Expr {
    if given_condition.is_some() {
        // Recompute on new conditional expr
        let c = given(condition, given_condition, kwargs).expr();
        return where_(&c, None, kwargs);
    }
    // Otherwise pass work off to the ProbabilitySpace
    let ps = pspace(condition);
    pspace_ops(&ps).where_(&ps, condition)
}

/// `quantile(expr, evaluate=evaluate, **kwargs)`.
pub(crate) fn quantile(expr: &Expr, evaluate: bool, kwargs: &Kwargs) -> Answer {
    let ps = pspace(expr);
    let result = pspace_ops(&ps).compute_quantile(&ps, expr, kwargs);
    if evaluate { result.doit() } else { result }
}

/// `dependent(a, b)`.
pub(crate) fn dependent(a: &Expr, b: &Expr) -> bool {
    if pspace_independent(a, b) == Some(true) {
        return false;
    }
    let z = symbol_with("z", &[(crate::facts::Fact::Real, true)]);
    let kw = Kwargs::default();
    // Dependent if density is unchanged when one is given information about
    // the other
    let changes = |a: &Expr, b: &Expr| {
        let eq = relational::equality(b, &z);
        !density(a, Some(&eq), true, &kw).equals(&density(a, None, true, &kw))
    };
    changes(a, b) || changes(b, a)
}

/// `independent(a, b)`.
pub(crate) fn independent(a: &Expr, b: &Expr) -> bool {
    !dependent(a, b)
}

/// `pspace_independent(a, b)`.
pub(crate) fn pspace_independent(a: &Expr, b: &Expr) -> Option<bool> {
    let a_symbols = symbols(&pspace(b));
    let b_symbols = symbols(&pspace(a));
    let rb = random_symbols(b);
    if random_symbols(a).iter().any(|r| rb.contains(r)) {
        return Some(false);
    }
    if !sets::iter::list(&a_symbols)
        .iter()
        .any(|x| b_symbols.args().contains(x))
    {
        return Some(true);
    }
    None
}

/// `Density.doit(**hints)`.
pub(crate) fn density_doit_hints(d: &Expr, hints: &Hints) -> Answer {
    let mut kwargs = hints.clone();
    let evaluate = pop_flag(&mut kwargs, "evaluate").unwrap_or(true);
    density_doit(d, evaluate, &kwargs)
}

/// The `_eval_is_<fact>` handlers of this package, by defining class.
pub(crate) fn eval_is(owner: &str, e: &Expr) -> Option<bool> {
    let symbol = || e.arg(0);
    match owner {
        "RandomSymbol._eval_is_positive" => symbol().is_positive(),
        "RandomSymbol._eval_is_integer" => symbol().is_integer(),
        // self.symbol.is_real or self.pspace.is_real
        "RandomSymbol._eval_is_real" => match symbol().is_real() {
            Some(true) => Some(true),
            _ => pspace_of(e).is_real(),
        },
        "Expectation._eval_is_commutative"
        | "Variance._eval_is_commutative"
        | "Covariance._eval_is_commutative" => e.arg(0).is_commutative(),
        _ => not_ported(owner.to_string()),
    }
}

/// `free_symbols` of RandomSymbol and its subclasses.
pub(crate) fn free_symbols(e: &Expr) -> Vec<Expr> {
    let mut out = Vec::new();
    if e.is_cls(C::RandomIndexedSymbol) {
        // self.key.free_symbols
        let symbol = e.arg(0);
        let key = if symbol.is_cls(C::Indexed) { 1 } else { 0 };
        out = symbol.arg(key).free_symbols();
    }
    out.push(e.clone());
    out
}

/// `_value_check(conditions, message)`: each condition as the fuzzy bool
/// Python's `bool()` of it gives, `None` for a Relational.
pub(crate) fn value_check(conditions: &[Option<bool>], message: &str) -> bool {
    // truth = fuzzy_and(condition)
    let truth = crate::assume::fuzzy_and(conditions.iter().copied());
    if truth == Some(false) {
        raise(ErrorKind::ValueError, message.to_string());
    }
    truth == Some(true)
}

/// `S.true`, `S.false` or neither, as `fuzzy_and` reads a condition.
pub(crate) fn fuzzy(e: &Expr) -> Option<bool> {
    if *e == s::true_() {
        Some(true)
    } else if *e == s::false_() {
        Some(false)
    } else {
        None
    }
}

/// `expr.has(cls)`.
pub(crate) fn has_class(expr: &Expr, cls: C) -> bool {
    has(expr, &[Pattern::Class(cls)])
}
