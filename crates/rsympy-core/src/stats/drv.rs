//! `sympy.stats.drv`: discrete random variables.

use super::crv::{
    self, Transform, call_density, cdf_lambda, complement, distribution_set, kernel, lambda_of,
    moments, no_keywords, pspace_set, real_dummy, rebuild_relation,
    reduce_rational_inequalities_wrap, sides, single_domain_contains, single_value, symbol_list,
    to_symbols, value_transform,
};
use super::deps;
use super::distribution::head_of;
use super::rv::{self, Answer, DistributionOps, DomainOps, Kwargs, PSpaceOps};
use super::value::{V, floor, integer_dummy, le, piecewise, v};
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::functions::lambda;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::pyobj::Obj;
use crate::sets;

fn not_implemented(message: &str) -> ! {
    raise(ErrorKind::NotImplementedError, message)
}

// ---------------------------------------------------------------------------
// SingleDiscreteDistribution

/// `d.compute_cdf(**kwargs)` or another [`Transform`]: a Lambda.
pub(crate) fn dist_compute(d: &Expr, which: Transform, kwargs: &Kwargs) -> Expr {
    let h = head_of(d);
    let set = h.set(d).expr();
    match which {
        Transform::Cdf => {
            let x = integer_dummy("x").expr();
            let z = real_dummy("z");
            let left_bound = sets::inf(&set);
            // CDF is integral of PDF from left bound to z
            let pdf = h.pdf(d, &v(&x)).expr();
            let limit = [&x, &left_bound, &floor(&z).expr()];
            let cdf = deps::summation(&pdf, limit, kwargs);
            // CDF Ensure that CDF left of left_bound is zero
            cdf_lambda(&z, &cdf, &left_bound)
        }
        Transform::CharacteristicFunction => {
            let (x, t) = (real_dummy("x"), real_dummy("t"));
            transform(d, &set, &x, &t, true)
        }
        Transform::MomentGeneratingFunction => {
            let t = real_dummy("t");
            let x = integer_dummy("x").expr();
            transform(d, &set, &x, &t, false)
        }
        Transform::Quantile => {
            let x = integer_dummy("x").expr();
            let p = real_dummy("p");
            let left_bound = sets::inf(&set);
            let pdf = h.pdf(d, &v(&x)).expr();
            let cdf = deps::summation(&pdf, [&x, &left_bound, &x], kwargs);
            lambda_of(&p, &piecewise(vec![(v(&x), le(&p, cdf))]))
        }
    }
}

fn transform(d: &Expr, set: &Expr, x: &Expr, t: &Expr, characteristic: bool) -> Expr {
    let f = kernel(t, x, characteristic) * head_of(d).pdf(d, &v(x));
    let limit = [x, &sets::inf(set), &sets::sup(set)];
    let r = deps::summation(&f.expr(), limit, &Kwargs::default());
    lambda_of(t, &v(r))
}

/// `d.expectation(expr, var, evaluate, **kwargs)`.
pub(crate) fn expectation(
    d: &Expr,
    expr: &Expr,
    var: &Expr,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Expr {
    if let Some(e) = head_of(d).expectation(d, expr, var, evaluate) {
        return e.expr();
    }
    let set = distribution_set(d);
    let weighted = || v(expr) * head_of(d).pdf(d, &v(var));
    if !evaluate {
        return sum(&weighted(), var, &set, kwargs);
    }
    let summation = || {
        let limit = [var, &sets::inf(&set), &sets::sup(&set)];
        deps::summation(&weighted().expr(), limit, kwargs)
    };
    let Some(mut p) = deps::poly_coefficients(expr, var) else {
        return summation();
    };
    let t = real_dummy("t");
    let mgf = crv::dist_transform(
        d,
        Transform::MomentGeneratingFunction,
        &v(&t),
        &Kwargs::default(),
    );
    if p.is_empty() {
        // deg = -oo: range(deg + 1) raises
        p.clear();
        raise(
            ErrorKind::TypeError,
            "'NegativeInfinity' object cannot be interpreted as an integer",
        );
    }
    moments(&p, &mgf.expr(), &t).unwrap_or_else(summation)
}

/// `Sum(f, (var, set.inf, set.sup), **kwargs)`.
fn sum(f: &V, var: &Expr, set: &Expr, kwargs: &Kwargs) -> Expr {
    crv::with_limit("Sum", f, &[var, &sets::inf(set), &sets::sup(set)], kwargs)
}

/// `DiscreteDistributionHandmade(pdf)`.
pub(crate) fn distribution_handmade(pdf: &Expr) -> Expr {
    distribution_handmade_on(pdf, &sets::integers())
}

/// `DiscreteDistributionHandmade(pdf, set)`.
pub(crate) fn distribution_handmade_on(pdf: &Expr, set: &Expr) -> Expr {
    crate::construct::raw(
        C::DiscreteDistributionHandmade,
        vec![pdf.clone(), set.clone()],
    )
}

// ---------------------------------------------------------------------------
// DiscretePSpace

/// `DiscretePSpace.pdf`.
fn pspace_pdf(ps: &Expr) -> V {
    let symbols: Vec<V> = symbol_list(ps).iter().map(V::from).collect();
    call_density(ps.arg(1), &symbols)
}

/// `DiscretePSpace.where(condition)`.
fn where_(ps: &Expr, condition: &Expr) -> Expr {
    let rvs = rv::random_symbols(condition);
    let symbols = symbol_list(ps);
    if !rvs.iter().all(|r| symbols.contains(r.arg(0))) {
        raise(ErrorKind::AssertionError, "");
    }
    if rvs.len() > 1 {
        not_implemented("Multivariate discrete random variables are not yet supported.");
    }
    let Some(r) = rvs.first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    let set = reduce_rational_inequalities_wrap(condition, r);
    let set = sets::intersection(vec![set, rv::domain_set(&rv::domain(ps))]);
    crate::construct::raw(C::SingleDiscreteDomain, vec![r.arg(0).clone(), set])
}

/// `DiscretePSpace.probability(condition)`.
fn probability(ps: &Expr, condition: &Expr) -> Expr {
    let (condition, complement) = complement(condition);
    let prob = catch_kind(ErrorKind::NotImplementedError, || {
        let domain = where_(ps, &condition).arg(1).clone();
        if domain.is_cls(C::EmptySet) {
            return Err(s::zero());
        }
        if domain == rv::domain_set(&rv::domain(ps)) {
            return Err(s::one());
        }
        Ok(eval_prob(ps, &domain))
    });
    let prob = match prob {
        Some(Err(known)) => return known,
        Some(Ok(p)) => p,
        None => {
            let (lhs, rhs) = sides(&condition);
            let expr = ops::sub(lhs, rhs);
            let dens = rv::density(&expr, None, true, &Kwargs::default()).expr("the density");
            let dens = if dens.is_instance("sympy.stats.drv.DiscreteDistribution") {
                dens
            } else {
                distribution_handmade(&dens)
            };
            let z = real_dummy("z");
            let space = rv::single_pspace(C::SingleDiscretePSpace, &z, &dens);
            let zero = Obj::Int(0.into());
            let against = rebuild_relation(&condition, &rv::value(&space), &zero);
            Some(rv::probability_of(&space, &against, &Kwargs::default()))
        }
    };
    let prob = prob.unwrap_or_else(|| super::symbolic_probability::probability(&condition, None));
    if complement {
        ops::sub(&s::one(), &prob)
    } else {
        prob
    }
}

/// `DiscretePSpace.eval_prob(domain)`: `None` for a set it does not know.
fn eval_prob(ps: &Expr, domain: &Expr) -> Option<Expr> {
    let symbols = symbol_list(ps);
    let sym = &symbols[0];
    match domain.cls() {
        C::Range => {
            let n = crate::symbol::symbol_with("n", &[(crate::facts::Fact::Integer, true)]);
            let [inf, sup, step] = domain.args() else {
                unreachable!("Range has three args")
            };
            // Basic.replace(sym, value), on the whole tree
            let summand = deps::replace(&pspace_pdf(ps).expr(), sym, &ops::mul(&n, step));
            let last = ops::sub(&ops::div(sup, step), &s::one());
            let r = deps::summation(
                &summand,
                [&n, &ops::div(inf, step), &last],
                &Kwargs::default(),
            );
            Some(deps::doit(&r))
        }
        C::FiniteSet => {
            let pdf = lambda_of(sym, &pspace_pdf(ps));
            let mut total = v(0);
            for x in sets::iter::list(domain) {
                total = total + v(lambda::call(&pdf, &[x]));
            }
            Some(total.expr())
        }
        C::Union => {
            let mut total = v(0);
            for x in domain.args() {
                let Some(p) = eval_prob(ps, x) else {
                    // 0 + None
                    raise(ErrorKind::TypeError, "unsupported operand type(s) for +")
                };
                total = total + v(p);
            }
            Some(total.expr())
        }
        _ => None,
    }
}

/// `DiscretePSpace.conditional_space(condition)`.
fn conditional_space(ps: &Expr, condition: &Expr) -> Expr {
    let signature = crate::construct::raw(C::Tuple, symbol_list(ps));
    let p = ops::div(&pspace_pdf(ps).expr(), &probability(ps, condition));
    let density = lambda::lambda(&signature, &p);
    let condition = to_symbols(condition, &rv::values(ps));
    let domain = rv::conditional_domain(C::ConditionalDiscreteDomain, &rv::domain(ps), &condition);
    crate::construct::raw(C::DiscretePSpace, vec![domain, density])
}

/// `SingleDiscretePSpace.compute_expectation(expr, rvs, evaluate)`.
fn compute_expectation(
    ps: &Expr,
    expr: &Expr,
    rvs: Option<&[Expr]>,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Expr {
    let value = single_value(ps);
    let own = [value.clone()];
    let rvs = rvs.filter(|r| !r.is_empty()).unwrap_or(&own);
    if !rvs.contains(&value) {
        return expr.clone();
    }
    let expr = to_symbols(expr, rvs);
    let x = value.arg(0);
    catch_kind(ErrorKind::NotImplementedError, || {
        expectation(ps.arg(1), &expr, x, evaluate, kwargs)
    })
    .unwrap_or_else(|| sum(&(v(&expr) * pspace_pdf(ps)), x, &pspace_set(ps), kwargs))
}

/// The probability spaces of this module.
pub(crate) struct PSpaces;

fn is_single(ps: &Expr) -> bool {
    ps.is_cls(C::SingleDiscretePSpace)
}

/// `expr == self.value`, else what the methods of the class raise.
fn expect_value(ps: &Expr, expr: &Expr, method: &str) {
    if !is_single(ps) {
        // PSpace has none of these methods but compute_density
        let kind = if method == "compute_density" {
            ErrorKind::NotImplementedError
        } else {
            ErrorKind::AttributeError
        };
        raise(kind, format!("{}.{method}", ps.class_name()));
    }
    if *expr != single_value(ps) {
        not_implemented(method);
    }
}

impl PSpaceOps for PSpaces {
    fn domain(&self, ps: &Expr) -> Expr {
        if is_single(ps) {
            return crate::construct::raw(
                C::SingleDiscreteDomain,
                vec![ps.arg(0).clone(), pspace_set(ps)],
            );
        }
        ps.arg(0).clone()
    }

    fn value(&self, ps: &Expr) -> Expr {
        single_value(ps)
    }

    fn distribution(&self, ps: &Expr) -> Option<Expr> {
        is_single(ps).then(|| ps.arg(1).clone())
    }

    fn pdf(&self, ps: &Expr) -> Expr {
        pspace_pdf(ps).expr()
    }

    fn where_(&self, ps: &Expr, condition: &Expr) -> Expr {
        where_(ps, condition)
    }

    fn compute_density(&self, ps: &Expr, expr: &Expr, _kwargs: &Kwargs) -> Answer {
        expect_value(ps, expr, "compute_density");
        Answer::Expr(ps.arg(1).clone())
    }

    fn compute_cdf(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        expect_value(ps, expr, "compute_cdf");
        Answer::Expr(value_transform(ps, Transform::Cdf, "x", kwargs))
    }

    fn compute_characteristic_function(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
        expect_value(ps, expr, "compute_characteristic_function");
        value_transform(ps, Transform::CharacteristicFunction, "t", kwargs)
    }

    fn compute_moment_generating_function(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
        expect_value(ps, expr, "compute_moment_generating_function");
        value_transform(ps, Transform::MomentGeneratingFunction, "t", kwargs)
    }

    fn compute_quantile(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        expect_value(ps, expr, "compute_quantile");
        Answer::Expr(value_transform(ps, Transform::Quantile, "p", kwargs))
    }

    fn compute_expectation(
        &self,
        ps: &Expr,
        expr: &Expr,
        rvs: Option<&[Expr]>,
        evaluate: Option<bool>,
        kwargs: &Kwargs,
    ) -> Expr {
        if !is_single(ps) {
            not_implemented("PSpace.compute_expectation");
        }
        compute_expectation(ps, expr, rvs, evaluate.unwrap_or(true), kwargs)
    }

    fn probability(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        no_more(kwargs, "probability");
        probability(ps, condition)
    }

    fn conditional_space(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        no_more(kwargs, "conditional_space");
        conditional_space(ps, condition)
    }
}

/// The `TypeError` of a method without `**kwargs`.
fn no_more(kwargs: &Kwargs, method: &str) {
    if !no_keywords(kwargs) {
        raise(
            ErrorKind::TypeError,
            format!("{method}() got an unexpected keyword argument"),
        );
    }
}

/// The domains of this module.
pub(crate) struct Domains;

impl DomainOps for Domains {
    fn symbols(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::SingleDiscreteDomain => sets::finite_set(vec![d.arg(0).clone()]),
            C::ConditionalDiscreteDomain => rv::symbols(d.arg(0)),
            _ => rv::product_domain_symbols(d),
        }
    }

    fn set(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::SingleDiscreteDomain => d.arg(1).clone(),
            C::ConditionalDiscreteDomain => {
                let symbols = symbol_list(d);
                if symbols.len() > 1 {
                    not_implemented("Multivariate conditional domains are not yet implemented.");
                }
                sets::intersection(vec![
                    reduce_rational_inequalities_wrap(d.arg(1), &symbols[0]),
                    rv::domain_set(d.arg(0)),
                ])
            }
            _ => rv::product_domain_set(d),
        }
    }

    fn as_boolean(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::SingleDiscreteDomain => sets::contains_new(d.arg(0), d.arg(1), None),
            C::ConditionalDiscreteDomain => {
                crate::logic::boolalg::and(vec![rv::as_boolean(d.arg(0)), d.arg(1).clone()])
            }
            _ if d.args().is_empty() => crate::numbers::s::true_(),
            // And(*[domain.as_boolean for ...]): of the bound methods
            _ => raise(
                ErrorKind::SympifyError,
                "SympifyError: the bound method SingleDiscreteDomain.as_boolean",
            ),
        }
    }

    fn contains(&self, d: &Expr, item: &[(Expr, Expr)]) -> bool {
        match d.cls() {
            C::SingleDiscreteDomain => single_domain_contains(d, item),
            C::ProductDiscreteDomain => rv::product_domain_contains(d, item),
            _ => not_implemented(""),
        }
    }

    fn compute_expectation(
        &self,
        _d: &Expr,
        _expr: &Expr,
        _variables: Option<&[Expr]>,
        _kwargs: &Kwargs,
    ) -> Expr {
        not_implemented("RandomDomain.compute_expectation")
    }

    fn integrate(
        &self,
        d: &Expr,
        _expr: &Expr,
        _variables: Option<&[Expr]>,
        _kwargs: &Kwargs,
    ) -> Expr {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'integrate'", d.class_name()),
        )
    }
}

/// The distributions of this module.
pub(crate) struct Distributions;

impl DistributionOps for Distributions {
    fn set(&self, d: &Expr) -> Expr {
        distribution_set(d)
    }

    fn pdf(&self, d: &Expr, args: &[Expr]) -> Expr {
        crv::Distributions.pdf(d, args)
    }

    fn call(&self, d: &Expr, args: &[Expr]) -> Expr {
        crv::Distributions.pdf(d, args)
    }

    fn check(&self, d: &Expr) {
        crv::Distributions.check(d);
    }
}

/// `cls(*args)` for the classes of this module whose `__new__` does more
/// than `Basic.__new__`; `None` for others.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    Some(match (cls, args) {
        (C::DiscreteDistributionHandmade, [pdf]) => distribution_handmade(pdf),
        (C::DiscreteDistributionHandmade, [pdf, set]) => distribution_handmade_on(pdf, set),
        (C::DiscreteDistributionHandmade, _) => crv::wrong_count(cls),
        _ => return None,
    })
}
