//! `sympy.stats.crv`: continuous random variables.

use super::deps;
use super::distribution::head_of;
use super::rv::{self, Answer, DistributionOps, DomainOps, Kwargs, PSpaceOps};
use super::value::{V, abs, dummy, exp, factorial, ge, i, interval, le, oo, piecewise, v, zero};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::lambda;
use crate::generated::{ClassId as C, Tag};
use crate::ops;
use crate::parsing::eval;
use crate::parsing::pyobj::Obj;
use crate::relational;
use crate::sets;
use crate::symbol;

fn not_implemented(message: &str) -> ! {
    raise(ErrorKind::NotImplementedError, message)
}

/// `Dummy(name, real=True)`.
pub(crate) fn real_dummy(name: &str) -> Expr {
    symbol::dummy(Some(name), &[(Fact::Real, true)])
}

/// `Lambda(x, body)`.
pub(crate) fn lambda_of(x: &Expr, body: &V) -> Expr {
    lambda::lambda(x, &body.expr())
}

/// `Integral(f, limit, **kwargs)`, `limit` a tuple of these.
pub(crate) fn integral(f: &V, limit: &[&Expr], kwargs: &Kwargs) -> Expr {
    with_limit("Integral", f, limit, kwargs)
}

/// `cls(f, limit, **kwargs)` for `Integral` and `Sum`.
pub(crate) fn with_limit(cls: &str, f: &V, limit: &[&Expr], kwargs: &Kwargs) -> Expr {
    if !no_keywords(kwargs) {
        not_ported(format!("stats: {cls} with keyword arguments"));
    }
    let limit = limit.iter().map(|e| Obj::Expr((*e).clone())).collect();
    let args = vec![f.0.clone(), Obj::tuple(limit)];
    match eval::call_global(cls, args, vec![]) {
        Obj::Expr(e) => e,
        o => not_ported(format!("{cls} giving {o:?}")),
    }
}

/// `len(kwargs) == 0`.
pub(crate) fn no_keywords(kwargs: &Kwargs) -> bool {
    *kwargs == Kwargs::default()
}

/// `a * b` for SymPy objects.
fn times(a: &V, b: &V) -> V {
    a * b
}

// ---------------------------------------------------------------------------
// SingleContinuousDistribution

/// `self.set.start`: an `AttributeError` for a set that is no Interval.
fn left_bound(set: &Expr) -> Expr {
    if !sets::is_interval(set) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'start'", set.class_name()),
        );
    }
    sets::start(set)
}

/// `Lambda(z, Piecewise((cdf, z >= left_bound), (0, True)))`.
pub(crate) fn cdf_lambda(z: &Expr, cdf: &Expr, left_bound: &Expr) -> Expr {
    let body = piecewise(vec![(v(cdf), ge(z, left_bound)), (v(0), v(true))]);
    lambda_of(z, &body)
}

/// `SingleContinuousDistribution.compute_cdf(**kwargs)`.
pub(crate) fn dist_compute_cdf(d: &Expr, kwargs: &Kwargs) -> Expr {
    let h = head_of(d);
    let (x, z) = (real_dummy("x"), real_dummy("z"));
    let left = left_bound(&h.set(d).expr());
    // CDF is integral of PDF from left bound to z
    let pdf = h.pdf(d, &v(&x));
    let cdf = deps::integrate(&deps::doit(&pdf.expr()), &[&x, &left, &z], kwargs);
    cdf_lambda(&z, &cdf, &left)
}

/// `SingleContinuousDistribution.compute_characteristic_function()`.
pub(crate) fn dist_compute_characteristic_function(d: &Expr) -> Expr {
    transform(d, true)
}

/// `SingleContinuousDistribution.compute_moment_generating_function()`.
pub(crate) fn dist_compute_moment_generating_function(d: &Expr) -> Expr {
    transform(d, false)
}

fn transform(d: &Expr, characteristic: bool) -> Expr {
    let h = head_of(d);
    let (x, t) = (real_dummy("x"), real_dummy("t"));
    let pdf = h.pdf(d, &v(&x));
    let kernel = kernel(&t, &x, characteristic);
    let f = deps::integrate(
        &(kernel * pdf).expr(),
        &[&x, &h.set(d).expr()],
        &Kwargs::default(),
    );
    lambda_of(&t, &v(f))
}

/// `exp(I*t*x)` or `exp(t*x)`.
pub(crate) fn kernel(t: &Expr, x: &Expr, characteristic: bool) -> V {
    let (t, x) = (v(t), v(x));
    exp(if characteristic { i() * t * x } else { t * x })
}

/// `SingleContinuousDistribution.compute_quantile(**kwargs)`.
pub(crate) fn dist_compute_quantile(d: &Expr, kwargs: &Kwargs) -> Expr {
    let h = head_of(d);
    let (x, p) = (real_dummy("x"), real_dummy("p"));
    let set = h.set(d).expr();
    let left = left_bound(&set);
    let pdf = h.pdf(d, &v(&x)).expr();
    let cdf = deps::integrate(&pdf, &[&x, &left, &x], kwargs);
    let quantile = deps::solveset(&ops::sub(&cdf, &p), &x, Some(&set));
    let inside = ops::bitand(&ge(&p, 0).expr(), &le(&p, 1).expr());
    let nan = v(crate::numbers::s::nan());
    lambda_of(
        &p,
        &piecewise(vec![(v(quantile), v(inside)), (nan, v(true))]),
    )
}

/// `SingleContinuousDistribution.expectation(expr, var, evaluate, **kwargs)`.
pub(crate) fn base_expectation(
    d: &Expr,
    expr: &Expr,
    var: &Expr,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Expr {
    let h = head_of(d);
    let set = h.set(d).expr();
    let weighted = || v(expr) * h.pdf(d, &v(var));
    if !evaluate {
        return integral(&weighted(), &[var, &set], kwargs);
    }
    let integrate = || deps::integrate(&weighted().expr(), &[var, &set], kwargs);
    let Some(p) = deps::poly_coefficients(expr, var) else {
        return integrate();
    };
    if p.is_empty() {
        return zero().expr();
    }
    let t = real_dummy("t");
    let Some(mgf) = h.closed_moment_generating_function(d, &v(&t)) else {
        return integrate();
    };
    moments(&p, &mgf.expr(), &t).unwrap_or_else(integrate)
}

/// `sum(p_k*taylor_k*k!)` over the Taylor coefficients of `mgf`; `None` if
/// they raise `PolynomialError`.
pub(crate) fn moments(p: &[Expr], mgf: &Expr, t: &Expr) -> Option<Expr> {
    let taylor = deps::series_coefficients(mgf, t, p.len())?;
    let mut result = v(0);
    for (k, (a, b)) in p.iter().zip(&taylor).enumerate() {
        let k = i64::try_from(k).expect("a small degree");
        result = result + times(&v(a), &v(b)) * factorial(k);
    }
    Some(result.expr())
}

/// `d.expectation(expr, var, evaluate, **kwargs)`.
pub(crate) fn expectation(
    d: &Expr,
    expr: &Expr,
    var: &Expr,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Expr {
    match head_of(d).expectation(d, expr, var, evaluate) {
        Some(e) => e.expr(),
        None => base_expectation(d, expr, var, evaluate, kwargs),
    }
}

/// `list(e.symbols)` of a domain or a probability space.
pub(crate) fn symbol_list(e: &Expr) -> Vec<Expr> {
    sets::iter::list(&rv::symbols(e))
}

// ---------------------------------------------------------------------------
// domains

/// `domain.compute_expectation(expr, variables)`: an unevaluated integral.
pub(crate) fn domain_expectation(
    domain: &Expr,
    expr: &V,
    variables: Option<&[Expr]>,
    kwargs: &Kwargs,
) -> V {
    let own = symbol_list(domain);
    let variables = variables.unwrap_or(&own);
    match domain.cls() {
        C::SingleContinuousDomain => {
            if variables.is_empty() {
                return expr.clone();
            }
            if !same_set(variables, &own) {
                raise(ErrorKind::ValueError, "Values should be equal");
            }
            // assumes only intervals
            integral(expr, &[domain.arg(0), domain.arg(1)], kwargs).into()
        }
        C::ProductContinuousDomain => {
            let mut expr = expr.clone();
            for d in domain.args() {
                let symbols = symbol_list(d);
                let vars: Vec<Expr> = variables
                    .iter()
                    .filter(|s| symbols.contains(s))
                    .cloned()
                    .collect();
                if !vars.is_empty() {
                    expr = domain_expectation(d, &expr, Some(&vars), kwargs);
                }
            }
            expr
        }
        C::ConditionalContinuousDomain => {
            if variables.is_empty() {
                return expr.clone();
            }
            conditional_expectation(domain, expr, variables, &own, kwargs).into()
        }
        _ => not_ported(format!("{}.compute_expectation", domain.class_name())),
    }
}

fn same_set(a: &[Expr], b: &[Expr]) -> bool {
    a.iter().all(|x| b.contains(x)) && b.iter().all(|x| a.contains(x))
}

/// `ConditionalContinuousDomain.compute_expectation(expr, variables)`.
fn conditional_expectation(
    domain: &Expr,
    expr: &V,
    variables: &[Expr],
    own: &[Expr],
    kwargs: &Kwargs,
) -> Expr {
    // Extract the full integral
    let full = domain_expectation(domain.arg(0), expr, Some(variables), &Kwargs::default()).expr();
    if !full.is_cls(C::Integral) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'function'", full.class_name()),
        );
    }
    // separate into integrand and limits
    let mut integrand = full.arg(0).clone();
    let mut limits: Vec<Expr> = full.args()[1..].to_vec();
    let mut conditions = vec![domain.arg(1).clone()];
    while let Some(cond) = conditions.pop() {
        if !cond.is_Relational() && !cond.is_Boolean() {
            raise(
                ErrorKind::TypeError,
                format!("Condition {cond} is not a relational or Boolean"),
            );
        }
        // (a Relational is a Boolean, but its is_Boolean is overridden)
        if !cond.is_Relational() {
            match cond.cls() {
                C::And => conditions.extend(cond.args().iter().cloned()),
                C::Or => not_implemented("Or not implemented here"),
                _ => {}
            }
            continue;
        }
        if cond.is_cls(C::Equality) {
            // Add the appropriate Delta to the integrand
            let delta = ops::sub(cond.arg(0), cond.arg(1));
            integrand = ops::mul(
                &integrand,
                &crate::functions::call(C::DiracDelta, vec![delta]),
            );
            continue;
        }
        let free = cond.free_symbols();
        let mut symbols = free.iter().filter(|s| own.contains(s));
        let (Some(symbol), None) = (symbols.next(), symbols.next()) else {
            // Can't handle x > y
            not_implemented("Multivariate Inequalities not yet implemented")
        };
        // Find the limit with x, such as (x, -oo, oo)
        for limit in &mut limits {
            if limit.arg(0) == symbol {
                // Make condition into an Interval like [0, oo]
                let cintvl = reduce_rational_inequalities_wrap(&cond, symbol);
                // Make limit into an Interval like [-oo, oo]
                let lintvl = interval(limit.arg(1), limit.arg(2)).expr();
                // Intersect them to get [0, oo]
                let intvl = sets::intersection(vec![cintvl, lintvl]);
                // Put back into limits list
                if !sets::is_interval(&intvl) {
                    raise(
                        ErrorKind::AttributeError,
                        format!("'{}' object has no attribute 'left'", intvl.class_name()),
                    );
                }
                *limit = crate::construct::raw(
                    C::Tuple,
                    vec![symbol.clone(), sets::start(&intvl), sets::end(&intvl)],
                );
            }
        }
    }
    if !no_keywords(kwargs) {
        not_ported("stats: Integral with keyword arguments");
    }
    crate::concrete::with_limits(C::Integral, &integrand, &limits)
}

/// `domain.as_boolean()`.
pub(crate) fn domain_as_boolean(domain: &Expr) -> Expr {
    match domain.cls() {
        C::SingleContinuousDomain => {
            sets::as_relational(domain.arg(1), std::slice::from_ref(domain.arg(0)))
        }
        C::ProductContinuousDomain => rv::product_domain_as_boolean(domain),
        C::ConditionalContinuousDomain => {
            crate::logic::boolalg::and(vec![rv::as_boolean(domain.arg(0)), domain.arg(1).clone()])
        }
        _ => not_ported(format!("{}.as_boolean", domain.class_name())),
    }
}

/// `ConditionalContinuousDomain.set`.
pub(crate) fn conditional_set(domain: &Expr) -> Expr {
    let symbols = symbol_list(domain);
    let [symbol] = symbols.as_slice() else {
        not_implemented("Set of Conditional Domain not Implemented")
    };
    let full = rv::domain_set(domain.arg(0));
    ops::bitand(
        &full,
        &reduce_rational_inequalities_wrap(domain.arg(1), symbol),
    )
}

// ---------------------------------------------------------------------------
// ContinuousPSpace

/// `density(x)`: a distribution's pdf, or a Lambda.
pub(crate) fn call_density(density: &Expr, args: &[V]) -> V {
    if density.is_cls(C::Lambda) {
        let args: Vec<Expr> = args.iter().map(V::expr).collect();
        return lambda::call(density, &args).into();
    }
    let [x] = args else {
        raise(
            ErrorKind::TypeError,
            "pdf() takes another number of arguments",
        )
    };
    head_of(density).pdf(density, x)
}

/// `ps.set` of a SinglePSpace.
pub(crate) fn pspace_set(ps: &Expr) -> Expr {
    if !matches!(
        ps.cls(),
        C::SingleContinuousPSpace | C::SingleDiscretePSpace
    ) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'set'", ps.class_name()),
        );
    }
    distribution_set(ps.arg(1))
}

/// `d.set`.
pub(crate) fn distribution_set(d: &Expr) -> Expr {
    head_of(d).set(d).expr()
}

/// `ContinuousPSpace.pdf`.
pub(crate) fn pspace_pdf(ps: &Expr) -> V {
    let symbols: Vec<V> = symbol_list(&rv::domain(ps)).iter().map(V::from).collect();
    call_density(ps.arg(1), &symbols)
}

/// `expr.xreplace({rv: rv.symbol for rv in rvs})`.
pub(crate) fn to_symbols(expr: &Expr, rvs: &[Expr]) -> Expr {
    let mut rule = crate::py::PyDict::new();
    for r in rvs {
        rule.insert(r.clone(), r.arg(0).clone());
    }
    expr.xreplace(&rule)
}

/// `ContinuousPSpace.compute_expectation(expr, rvs)`: (never evaluated).
pub(crate) fn compute_expectation(
    ps: &Expr,
    expr: &Expr,
    rvs: Option<&[Expr]>,
    kwargs: &Kwargs,
) -> Expr {
    let own = rv::values(ps);
    let rvs = rvs.unwrap_or(&own);
    let expr = to_symbols(expr, rvs);
    let symbols: Vec<Expr> = rvs.iter().map(|r| r.arg(0).clone()).collect();
    let f = pspace_pdf(ps) * v(expr);
    domain_expectation(&rv::domain(ps), &f, Some(&symbols), kwargs).expr()
}

/// `ContinuousPSpace.compute_density(expr)`.
pub(crate) fn compute_density(ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
    let values = rv::values(ps);
    // Common case Density(X) where X in self.values
    if values.contains(expr) {
        // Marginalize all other random symbols out of the density
        let symbols: Vec<Expr> = values
            .iter()
            .filter(|r| *r != expr)
            .map(|r| r.arg(0).clone())
            .collect();
        let pdf = domain_expectation(&rv::domain(ps), &pspace_pdf(ps), Some(&symbols), kwargs);
        return lambda_of(expr.arg(0), &pdf);
    }
    let z = real_dummy("z");
    let delta = crate::functions::call(C::DiracDelta, vec![ops::sub(expr, &z)]);
    lambda_of(&z, &v(compute_expectation(ps, &delta, None, kwargs)))
}

/// `if not self.domain.set.is_Interval: raise kind(...)`; the set.
fn interval_domain(ps: &Expr, kind: ErrorKind, what: &str) -> Expr {
    let set = rv::domain_set(&rv::domain(ps));
    if !sets::is_interval(&set) {
        raise(
            kind,
            format!("{what} not well defined on multivariate expressions"),
        );
    }
    set
}

/// `ContinuousPSpace.compute_cdf(expr, **kwargs)`.
pub(crate) fn compute_cdf(ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
    let set = interval_domain(ps, ErrorKind::ValueError, "CDF");
    let d = rv::compute_density(ps, expr, kwargs).expr("the density");
    let (x, z) = (real_dummy("x"), real_dummy("z"));
    let left = sets::start(&set);
    // CDF is integral of PDF from left bound to z
    let f = call_density(&d, &[v(&x)]).expr();
    let cdf = deps::integrate(&f, &[&x, &left, &z], kwargs);
    cdf_lambda(&z, &cdf, &left)
}

/// `ContinuousPSpace.compute_characteristic_function(expr, **kwargs)` and
/// `compute_moment_generating_function`.
pub(crate) fn compute_transform(
    ps: &Expr,
    expr: &Expr,
    characteristic: bool,
    kwargs: &Kwargs,
) -> Expr {
    interval_domain(
        ps,
        ErrorKind::NotImplementedError,
        "Characteristic or moment generating function",
    );
    let d = rv::compute_density(ps, expr, kwargs).expr("the density");
    let (x, t) = (real_dummy("x"), real_dummy("t"));
    let f = kernel(&t, &x, characteristic) * call_density(&d, &[v(&x)]);
    let (a, b) = ((-oo()).expr(), oo().expr());
    let r = deps::integrate(&f.expr(), &[&x, &a, &b], kwargs);
    lambda_of(&t, &v(r))
}

/// `ContinuousPSpace.compute_quantile(expr, **kwargs)`.
pub(crate) fn compute_quantile(ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
    interval_domain(ps, ErrorKind::ValueError, "Quantile");
    let d = rv::pspace_ops(ps)
        .compute_cdf(ps, expr, kwargs)
        .expr("the cdf");
    let x = real_dummy("x");
    let p = symbol::dummy(Some("p"), &[(Fact::Positive, true)]);
    let f = lambda::call(&d, std::slice::from_ref(&x));
    let quantile = deps::solveset(&ops::sub(&f, &p), &x, Some(&pspace_set(ps)));
    lambda::lambda(&p, &quantile)
}

/// `condition.lhs`, `condition.rhs`: only a Relational has them.
pub(crate) fn sides(condition: &Expr) -> (&Expr, &Expr) {
    if !condition.is_Relational() {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'lhs'", condition.class_name()),
        );
    }
    (condition.arg(0), condition.arg(1))
}

/// `Eq(*condition.args)` for a `Ne`, and whether it was one.
pub(crate) fn complement(condition: &Expr) -> (Expr, bool) {
    if condition.is_cls(C::Unequality) {
        let eq = relational::equality(condition.arg(0), condition.arg(1));
        return (eq, true);
    }
    (condition.clone(), false)
}

/// `ContinuousPSpace.probability(condition, **kwargs)`.
pub(crate) fn probability(ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
    use crate::numbers::s;
    let z = real_dummy("z");
    let (condition, cond_inv) = complement(condition);
    // Univariate case can be handled by where
    let univariate = catch_kind(ErrorKind::NotImplementedError, || {
        let domain = rv::pspace_ops(ps).where_(ps, &condition);
        let rv = rv::values(ps)
            .into_iter()
            .find(|r| r.arg(0) == domain.arg(0))
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"));
        // Integrate out all other random variables
        let pdf = rv::compute_density(ps, &rv, kwargs).expr("the density");
        let set = domain.arg(1);
        // return S.Zero if `domain` is empty set
        if set.is_cls(C::EmptySet) || set.is_cls(C::FiniteSet) {
            return if cond_inv { s::one() } else { s::zero() };
        }
        let over = |set: &Expr| integral(&call_density(&pdf, &[v(&z)]), &[&z, set], kwargs);
        if set.is_cls(C::Union) {
            let mut total = v(0);
            for subset in set.args().iter().filter(|s| sets::is_interval(s)) {
                total = total + v(over(subset));
            }
            return total.expr();
        }
        // Integrate out the last variable over the special domain
        over(set)
    });
    if let Some(p) = univariate {
        return p;
    }
    // Other cases can be turned into univariate case
    // by computing a density handled by density computation
    let (lhs, rhs) = sides(&condition);
    let expr = ops::sub(lhs, rhs);
    let (dens, comp) = if rv::is_random(&expr) {
        (
            rv::density(&expr, None, true, kwargs).expr("the density"),
            s::zero(),
        )
    } else {
        (ps.arg(1).clone(), rhs.clone())
    };
    let dens = if dens.is_instance("sympy.stats.crv.ContinuousDistribution") {
        dens
    } else {
        distribution_handmade_on(&dens, &rv::domain_set(&rv::domain(ps)))
    };
    // Turn problem into univariate case
    let space = rv::single_pspace(C::SingleContinuousPSpace, &z, &dens);
    let comp = Obj::Expr(comp);
    let against = rebuild_relation(&condition, &rv::value(&space), &comp);
    let result = rv::probability_of(&space, &against, &Kwargs::default());
    if cond_inv {
        ops::sub(&s::one(), &result)
    } else {
        result
    }
}

/// `condition.__class__(lhs, rhs)`.
pub(crate) fn rebuild_relation(condition: &Expr, lhs: &Expr, rhs: &Obj) -> Expr {
    relational::new_rel(condition.cls(), lhs, &eval::sympify_expr(rhs))
}

/// `ContinuousDistributionHandmade(pdf, set)`.
pub(crate) fn distribution_handmade_on(pdf: &Expr, set: &Expr) -> Expr {
    crate::construct::raw(
        C::ContinuousDistributionHandmade,
        vec![pdf.clone(), set.clone()],
    )
}

/// `ContinuousDistributionHandmade(pdf)`.
pub(crate) fn distribution_handmade(pdf: &Expr) -> Expr {
    distribution_handmade_on(pdf, &sets::whole_interval())
}

/// `ContinuousPSpace.where(condition)`.
pub(crate) fn where_(ps: &Expr, condition: &Expr) -> Expr {
    let rvs = rv::random_symbols(condition);
    let values = rv::values(ps);
    let [r] = rvs.as_slice() else {
        not_implemented("Multiple continuous random variables not supported")
    };
    if !values.contains(r) {
        not_implemented("Multiple continuous random variables not supported");
    }
    let interval = reduce_rational_inequalities_wrap(condition, r);
    let interval = sets::intersection(vec![interval, rv::domain_set(&rv::domain(ps))]);
    crate::construct::raw(C::SingleContinuousDomain, vec![r.arg(0).clone(), interval])
}

/// `ContinuousPSpace.conditional_space(condition)`.
pub(crate) fn conditional_space(ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
    let condition = to_symbols(condition, &rv::values(ps));
    let domain =
        rv::conditional_domain(C::ConditionalContinuousDomain, &rv::domain(ps), &condition);
    // create a clone of the variable, so that variables in nested integrals
    // are different from the variables outside the integral
    let mut replacement = crate::py::PyDict::new();
    for s in symbol_list(ps) {
        replacement.insert(s.clone(), dummy(&s.to_string()).expr());
    }
    let pdf = pspace_pdf(ps);
    let norm = domain_expectation(&domain, &pdf, None, kwargs).expr();
    let pdf = pdf / v(norm.xreplace(&replacement));
    let signature = crate::construct::raw(C::Tuple, symbol_list(&domain));
    let density = lambda::lambda(&signature, &pdf.expr());
    crate::construct::raw(C::ContinuousPSpace, vec![domain, density])
}

// ---------------------------------------------------------------------------
// SingleContinuousPSpace

/// `SingleContinuousPSpace.compute_expectation(expr, rvs, evaluate)`.
pub(crate) fn single_compute_expectation(
    ps: &Expr,
    expr: &Expr,
    rvs: Option<&[Expr]>,
    evaluate: bool,
    kwargs: &Kwargs,
) -> Expr {
    let value = rv::value(ps);
    let own = [value.clone()];
    let rvs = rvs.filter(|r| !r.is_empty()).unwrap_or(&own);
    if !rvs.contains(&value) {
        return expr.clone();
    }
    let expr = to_symbols(expr, rvs);
    let x = value.arg(0);
    let of_distribution = || expectation(ps.arg(1), &expr, x, evaluate, kwargs);
    catch_kind(ErrorKind::PoleError, of_distribution).unwrap_or_else(|| {
        let weighted = v(&expr) * pspace_pdf(ps);
        integral(&weighted, &[x, &rv::domain_set(&rv::domain(ps))], kwargs)
    })
}

/// `SingleContinuousPSpace.compute_density(expr)`.
pub(crate) fn single_compute_density(ps: &Expr, expr: &Expr) -> Expr {
    let value = rv::value(ps);
    if *expr == value {
        return ps.arg(1).clone();
    }
    let y = real_dummy("y");
    let reals = sets::reals();
    let mut gs = deps::solveset(&ops::sub(expr, &y), &value, Some(&reals));
    if gs.is_cls(C::Intersection) && gs.args().len() == 2 && gs.arg(0).is_cls(C::Reals) {
        gs = gs.arg(1).clone();
    }
    if !sets::is_finite_flag(&gs) {
        raise(
            ErrorKind::ValueError,
            format!("Can not solve {expr} for {value}"),
        );
    }
    let fx = ps.arg(1);
    let mut fy = v(0);
    for g in gs.args() {
        let dg = crate::derivative::diff(g, std::slice::from_ref(&y));
        fy = fy + call_density(fx, &[v(g)]) * abs(dg);
    }
    lambda_of(&y, &fy)
}

// ---------------------------------------------------------------------------
// inequalities

/// `_reduce_inequalities([[condition]], var, relational=False)`.
fn reduce_inequalities(condition: &Expr, var: &Expr) -> Expr {
    catch_kind(ErrorKind::PolynomialError, || {
        deps::reduce_rational_inequalities(condition, var)
    })
    .unwrap_or_else(|| {
        raise(
            ErrorKind::ValueError,
            format!("Reduction of condition failed {condition}"),
        )
    })
}

/// `reduce_rational_inequalities_wrap(condition, var)`.
pub(crate) fn reduce_rational_inequalities_wrap(condition: &Expr, var: &Expr) -> Expr {
    if condition.is_Relational() {
        return reduce_inequalities(condition, var);
    }
    let parts = || {
        condition
            .args()
            .iter()
            .map(|a| reduce_inequalities(a, var))
            .collect::<Vec<_>>()
    };
    match condition.cls() {
        C::Or => sets::union(parts()),
        C::And => {
            let intervals = parts();
            let mut result = intervals[0].clone();
            for i in &intervals {
                result = sets::intersection(vec![result, i.clone()]);
            }
            result
        }
        // (falls off the end: None, whose first use raises AttributeError)
        _ if condition.is_a(Tag::Basic) => raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'intersect'",
        ),
        _ => not_ported("a condition that is no SymPy object"),
    }
}

// ---------------------------------------------------------------------------
// the methods of the classes

/// `Distribution.cdf(x, **kwargs)` and the three others of a single
/// continuous or discrete distribution.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Transform {
    Cdf,
    CharacteristicFunction,
    MomentGeneratingFunction,
    Quantile,
}

/// `d._cdf(x)` or the closed form of another [`Transform`], if there is one.
pub(crate) fn closed_transform(d: &Expr, which: Transform, x: &V) -> Option<V> {
    let h = head_of(d);
    match which {
        Transform::Cdf => h.closed_cdf(d, x),
        Transform::CharacteristicFunction => h.closed_characteristic_function(d, x),
        Transform::MomentGeneratingFunction => h.closed_moment_generating_function(d, x),
        Transform::Quantile => h.closed_quantile(d, x),
    }
}

/// `d.cdf(x, **kwargs)` or another [`Transform`].
pub(crate) fn dist_transform(d: &Expr, which: Transform, x: &V, kwargs: &Kwargs) -> V {
    if no_keywords(kwargs)
        && let Some(r) = closed_transform(d, which, x)
    {
        return r;
    }
    let l = compute_transform_of(d, which, kwargs);
    lambda::call(&l, &[x.expr()]).into()
}

/// `d.compute_cdf(**kwargs)` or another [`Transform`]: a Lambda.
pub(crate) fn compute_transform_of(d: &Expr, which: Transform, kwargs: &Kwargs) -> Expr {
    if d.is_instance("sympy.stats.drv.SingleDiscreteDistribution") {
        return super::drv::dist_compute(d, which, kwargs);
    }
    match which {
        Transform::Cdf => dist_compute_cdf(d, kwargs),
        Transform::CharacteristicFunction => dist_compute_characteristic_function(d),
        Transform::MomentGeneratingFunction => dist_compute_moment_generating_function(d),
        Transform::Quantile => dist_compute_quantile(d, kwargs),
    }
}

/// `Lambda(z, self.distribution.cdf(z, **kwargs))` of a SinglePSpace, with
/// `z` a real Dummy of this name.
pub(crate) fn value_transform(ps: &Expr, which: Transform, name: &str, kwargs: &Kwargs) -> Expr {
    let z = real_dummy(name);
    let f = dist_transform(ps.arg(1), which, &v(&z), kwargs);
    lambda_of(&z, &f)
}

/// The probability spaces of this module.
pub(crate) struct PSpaces;

fn is_single(ps: &Expr) -> bool {
    ps.is_cls(C::SingleContinuousPSpace)
}

fn is_value(ps: &Expr, expr: &Expr) -> bool {
    is_single(ps) && *expr == rv::value(ps)
}

impl PSpaceOps for PSpaces {
    fn domain(&self, ps: &Expr) -> Expr {
        if is_single(ps) {
            return crate::construct::raw(
                C::SingleContinuousDomain,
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

    fn compute_density(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        Answer::Expr(if is_single(ps) {
            single_compute_density(ps, expr)
        } else {
            compute_density(ps, expr, kwargs)
        })
    }

    fn compute_cdf(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        Answer::Expr(if is_value(ps, expr) {
            value_transform(ps, Transform::Cdf, "z", kwargs)
        } else {
            compute_cdf(ps, expr, kwargs)
        })
    }

    fn compute_characteristic_function(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
        if is_value(ps, expr) {
            value_transform(ps, Transform::CharacteristicFunction, "t", kwargs)
        } else {
            compute_transform(ps, expr, true, kwargs)
        }
    }

    fn compute_moment_generating_function(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
        if is_value(ps, expr) {
            value_transform(ps, Transform::MomentGeneratingFunction, "t", kwargs)
        } else {
            compute_transform(ps, expr, false, kwargs)
        }
    }

    fn compute_quantile(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        Answer::Expr(if is_value(ps, expr) {
            value_transform(ps, Transform::Quantile, "p", kwargs)
        } else {
            compute_quantile(ps, expr, kwargs)
        })
    }

    fn compute_expectation(
        &self,
        ps: &Expr,
        expr: &Expr,
        rvs: Option<&[Expr]>,
        evaluate: Option<bool>,
        kwargs: &Kwargs,
    ) -> Expr {
        if is_single(ps) {
            return single_compute_expectation(ps, expr, rvs, evaluate.unwrap_or(false), kwargs);
        }
        compute_expectation(ps, expr, rvs, kwargs)
    }

    fn probability(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        probability(ps, condition, kwargs)
    }

    fn conditional_space(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        conditional_space(ps, condition, kwargs)
    }
}

/// `SinglePSpace.value`.
pub(crate) fn single_value(ps: &Expr) -> Expr {
    if !ps.is_instance("sympy.stats.rv.SinglePSpace") {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'value'", ps.class_name()),
        );
    }
    rv::random_symbol(ps.arg(0), ps)
}

/// The domains of this module.
pub(crate) struct Domains;

impl DomainOps for Domains {
    fn symbols(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::SingleContinuousDomain => sets::finite_set(vec![d.arg(0).clone()]),
            C::ConditionalContinuousDomain => rv::symbols(d.arg(0)),
            _ => rv::product_domain_symbols(d),
        }
    }

    fn set(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::SingleContinuousDomain => d.arg(1).clone(),
            C::ConditionalContinuousDomain => conditional_set(d),
            _ => rv::product_domain_set(d),
        }
    }

    fn as_boolean(&self, d: &Expr) -> Expr {
        domain_as_boolean(d)
    }

    fn contains(&self, d: &Expr, item: &[(Expr, Expr)]) -> bool {
        match d.cls() {
            C::SingleContinuousDomain => single_domain_contains(d, item),
            C::ProductContinuousDomain => rv::product_domain_contains(d, item),
            _ => not_implemented(""),
        }
    }

    fn compute_expectation(
        &self,
        d: &Expr,
        expr: &Expr,
        variables: Option<&[Expr]>,
        kwargs: &Kwargs,
    ) -> Expr {
        domain_expectation(d, &v(expr), variables, kwargs).expr()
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

/// `other in SingleDomain`.
pub(crate) fn single_domain_contains(d: &Expr, item: &[(Expr, Expr)]) -> bool {
    let [(sym, val)] = item else { return false };
    d.arg(0) == sym && sets::is_in(val, d.arg(1))
}

/// The distributions of this module.
pub(crate) struct Distributions;

impl DistributionOps for Distributions {
    fn set(&self, d: &Expr) -> Expr {
        distribution_set(d)
    }

    fn pdf(&self, d: &Expr, args: &[Expr]) -> Expr {
        let args: Vec<V> = args.iter().map(V::from).collect();
        call_density(d, &args).expr()
    }

    fn call(&self, d: &Expr, args: &[Expr]) -> Expr {
        self.pdf(d, args)
    }

    fn check(&self, d: &Expr) {
        let args: Vec<V> = d.args().iter().map(V::from).collect();
        head_of(d).check(&args);
    }
}

/// `cls(*args)` for the classes of this module whose `__new__` does more
/// than `Basic.__new__`; `None` for others.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    Some(match (cls, args) {
        (C::ContinuousDistributionHandmade, [pdf]) => distribution_handmade(pdf),
        (C::ContinuousDistributionHandmade, [pdf, set]) => distribution_handmade_on(pdf, set),
        (C::FrechetDistribution, [_] | [_, _] | [_, _, _]) => {
            let defaults = [crate::numbers::s::one(), crate::numbers::s::zero()];
            let mut args = args.to_vec();
            args.extend_from_slice(&defaults[args.len() - 1..]);
            crate::construct::raw(cls, args)
        }
        (C::ContinuousDistributionHandmade | C::FrechetDistribution, _) => wrong_count(cls),
        _ => return None,
    })
}

/// The `TypeError` of a `__new__` that takes another number of arguments.
pub(crate) fn wrong_count(cls: C) -> ! {
    raise(
        ErrorKind::TypeError,
        format!("{cls:?}.__new__() takes another number of arguments"),
    )
}
