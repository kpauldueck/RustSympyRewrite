//! `sympy.stats.frv`: finite domains, probability spaces and distributions.
//!
//! An element of a finite domain, `frozenset({(symbol, value), ...})`, is an
//! [`Elem`]. As a SymPy object it is a FiniteSet of Tuples.

use crate::construct::raw;
use crate::containers;
use crate::error::{ErrorKind, needs_set_order, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{self, lambda, piecewise::piecewise};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::relational;
use crate::sets;
use crate::symbol::dummy;

use super::frv_types;
use super::rv::{
    self, Answer, DistributionOps, DomainOps, Kwargs, PSpaceOps, random_symbols, rv_subs, symbols,
    values,
};
use super::rv_interface::{call_answer, py_bool};

/// `frozenset({(symbol, value), ...})`.
pub(crate) type Elem = Vec<(Expr, Expr)>;

/// `sum(items)`: Python starts from the int 0.
pub(crate) fn py_sum(items: impl IntoIterator<Item = Expr>) -> Expr {
    let mut items = items.into_iter();
    match items.next() {
        None => s::zero(),
        Some(first) => items.fold(ops::reflected::add(&s::zero(), &first), |a, b| {
            ops::add(&a, &b)
        }),
    }
}

/// `sympify(elem)`: a FiniteSet of Tuples.
fn elem_expr(elem: &[(Expr, Expr)]) -> Expr {
    sets::finite_set(
        elem.iter()
            .map(|(k, v)| containers::tuple(vec![k.clone(), v.clone()]))
            .collect(),
    )
}

/// `dict(elem)`.
fn elem_dict(elem: &[(Expr, Expr)]) -> PyDict<Expr, Expr> {
    elem.iter().cloned().collect()
}

/// The pairs of a FiniteSet of Tuples.
fn expr_elem(e: &Expr) -> Elem {
    sets::iter::list(e)
        .iter()
        .map(|t| match t.args() {
            [k, v] => (k.clone(), v.clone()),
            _ => raise(ErrorKind::ValueError, "dictionary update sequence"),
        })
        .collect()
}

/// `tuple(elem)[0][1]`.
fn first_value(elem: &[(Expr, Expr)]) -> &Expr {
    match elem {
        [(_, v), more @ ..] => {
            if !more.is_empty() {
                needs_set_order("the first item of a Python set");
            }
            v
        }
        [] => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

// ---------------------------------------------------------------------------
// domains

/// `SingleFiniteDomain`, `ProductFiniteDomain`, `ConditionalFiniteDomain`.
pub(crate) struct Domains;

/// `SingleFiniteDomain(symbol, set)`, with the items of `set` or a Set.
pub(crate) fn single_domain(symbol: &Expr, set: &Expr) -> Expr {
    let set = if set.is_cls(C::FiniteSet) || set.is_cls(C::Intersection) {
        set.clone()
    } else {
        sets::finite_set(sets::iter::list(set))
    };
    raw(C::SingleFiniteDomain, vec![symbol.clone(), set])
}

/// `iter(domain)`.
pub(crate) fn iter_domain(d: &Expr) -> Vec<Elem> {
    match d.cls() {
        C::SingleFiniteDomain => {
            if !d.arg(1).is_cls(C::FiniteSet) && !d.arg(1).is_cls(C::EmptySet) {
                not_ported(format!("iterating over a {}", d.arg(1).class_name()));
            }
            sets::iter::list(d.arg(1))
                .into_iter()
                .map(|elem| vec![(d.arg(0).clone(), elem)])
                .collect()
        }
        C::ProductFiniteDomain => {
            let mut out: Vec<Elem> = vec![vec![]];
            for domain in d.args() {
                let items = iter_domain(domain);
                out = out
                    .iter()
                    .flat_map(|a| {
                        items.iter().map(move |b| {
                            let mut a = a.clone();
                            for pair in b {
                                if !a.contains(pair) {
                                    a.push(pair.clone());
                                }
                            }
                            a
                        })
                    })
                    .collect();
            }
            out
        }
        C::ConditionalFiniteDomain => {
            let mut out = iter_domain(d.arg(0));
            out.retain(|elem| test(d, elem));
            out
        }
        // iter(self.elements), and dict(item) or its pairs
        C::FiniteDomain => (sets::iter::list(d.arg(0)).iter().map(pairs)).collect(),
        _ => not_ported(format!("iterating over a {}", d.class_name())),
    }
}

/// The pairs of an item of a bare `FiniteDomain`.
fn pairs(item: &Expr) -> Elem {
    let two = |t: &Expr| match t.args() {
        [k, v] if t.is_cls(C::Tuple) => (k.clone(), v.clone()),
        _ if t.is_cls(C::Tuple) => raise(ErrorKind::ValueError, "wrong number of values to unpack"),
        _ if sets::is_set(t) => not_ported("a set as an item of a FiniteDomain"),
        _ => raise(
            ErrorKind::TypeError,
            format!("cannot unpack non-iterable {} object", t.class_name()),
        ),
    };
    if item.is_cls(C::Tuple) {
        item.args().iter().map(two).collect()
    } else if sets::is_set(item) {
        sets::iter::list(item).iter().map(two).collect()
    } else {
        raise(
            ErrorKind::TypeError,
            format!("'{}' object is not iterable", item.class_name()),
        )
    }
}

/// `domain.elements`.
pub(crate) fn elements(d: &Expr) -> Expr {
    if d.is_cls(C::FiniteDomain) {
        return d.arg(0).clone();
    }
    sets::finite_set(iter_domain(d).iter().map(|e| elem_expr(e)).collect())
}

/// `domain.dict`.
pub(crate) fn domain_dict(d: &Expr) -> Expr {
    let items = iter_domain(d)
        .iter()
        .map(|elem| {
            containers::dict(
                elem_dict(elem)
                    .iter()
                    .map(|(k, v)| containers::tuple(vec![k.clone(), v.clone()]))
                    .collect(),
            )
        })
        .collect();
    sets::finite_set(items)
}

/// `ConditionalFiniteDomain(domain, condition)`.
pub(crate) fn conditional_finite_domain(domain: &Expr, condition: &Expr) -> Expr {
    let cond = rv_subs(condition, None);
    raw(C::ConditionalFiniteDomain, vec![domain.clone(), cond])
}

/// `ConditionalFiniteDomain._test(elem)`.
pub(crate) fn test(d: &Expr, elem: &[(Expr, Expr)]) -> bool {
    let val = d.arg(1).xreplace(&elem_dict(elem));
    if let Some(b) = rv::fuzzy(&val) {
        b
    } else if val.is_cls(C::Equality) {
        val.arg(0) == val.arg(1)
    } else {
        raise(ErrorKind::ValueError, format!("Undecidable if {val:?}"))
    }
}

/// `FiniteDomain.as_boolean()`.
fn as_boolean(d: &Expr) -> Expr {
    boolalg::or(
        iter_domain(d)
            .iter()
            .map(|item| {
                boolalg::and(
                    item.iter()
                        .map(|(sym, val)| relational::equality(sym, val))
                        .collect(),
                )
            })
            .collect(),
    )
}

impl DomainOps for Domains {
    fn symbols(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::SingleFiniteDomain => sets::finite_set(vec![d.arg(0).clone()]),
            C::ProductFiniteDomain => rv::product_domain_symbols(d),
            // FiniteSet(sym for sym, val in self.elements): of one generator
            C::FiniteDomain => raise(
                ErrorKind::SympifyError,
                "cannot sympify object of type <class 'generator'>",
            ),
            _ => symbols(d.arg(0)),
        }
    }

    fn set(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::SingleFiniteDomain => d.arg(1).clone(),
            C::ProductFiniteDomain => rv::product_domain_set(d),
            C::FiniteDomain => match d.args().get(1) {
                Some(set) => set.clone(),
                None => raise(ErrorKind::IndexError, "tuple index out of range"),
            },
            _ => {
                let full = d.arg(0);
                if !full.is_cls(C::SingleFiniteDomain) {
                    raise(
                        ErrorKind::NotImplementedError,
                        "Not implemented on multi-dimensional conditional domain",
                    );
                }
                let mut items = sets::iter::list(full.arg(1));
                items.retain(|elem| self.contains(d, &[(full.arg(0).clone(), elem.clone())]));
                sets::finite_set(items)
            }
        }
    }

    fn as_boolean(&self, d: &Expr) -> Expr {
        match d.cls() {
            C::ProductFiniteDomain => rv::product_domain_as_boolean(d),
            _ => as_boolean(d),
        }
    }

    fn contains(&self, d: &Expr, item: &[(Expr, Expr)]) -> bool {
        match d.cls() {
            C::SingleFiniteDomain => {
                let [(sym, val), more @ ..] = item else {
                    raise(ErrorKind::IndexError, "tuple index out of range")
                };
                if !more.is_empty() {
                    needs_set_order("the first item of a Python set");
                }
                sym == d.arg(0) && sets::is_in(val, d.arg(1))
            }
            C::ProductFiniteDomain => rv::product_domain_contains(d, item),
            C::FiniteDomain => sets::is_in(&elem_expr(item), d.arg(0)),
            _ => rv::domain_contains(d.arg(0), item) && test(d, item),
        }
    }
}

// ---------------------------------------------------------------------------
// distributions

/// `SingleFiniteDistribution` and its subclasses.
pub(crate) struct Distributions;

impl DistributionOps for Distributions {
    fn set(&self, d: &Expr) -> Expr {
        frv_types::set(d)
    }
    fn pdf(&self, d: &Expr, args: &[Expr]) -> Expr {
        self.call(d, args)
    }
    fn call(&self, d: &Expr, args: &[Expr]) -> Expr {
        match args {
            [x] => frv_types::pmf(d, x),
            _ => raise(ErrorKind::TypeError, "pmf() takes 1 argument"),
        }
    }
    fn check(&self, d: &Expr) {
        frv_types::check(d);
    }
}

/// `dist.dict` of a SingleFiniteDistribution.
pub(crate) fn distribution_dict(d: &Expr) -> Answer {
    frv_types::dict(d)
}

// ---------------------------------------------------------------------------
// probability spaces

/// `FinitePSpace`, `SingleFinitePSpace` and `ProductFinitePSpace`.
pub(crate) struct PSpaces;

/// What the methods of `FinitePSpace` work on: the domain and `_density`.
struct Space {
    domain: Expr,
    density: PyDict<Expr, Expr>,
}

/// `FinitePSpace(self.domain, self.distribution)`, which SingleFinitePSpace
/// hands its work to; or the space itself.
fn space(ps: &Expr) -> Space {
    if ps.is_cls(C::SingleFinitePSpace) {
        let density = match frv_types::dict(ps.arg(1)) {
            Answer::Dict(d) | Answer::FiniteDensity(d) => d,
            Answer::Expr(d) if d.is_cls(C::Dict) => {
                containers::dict_items(&d).into_iter().collect()
            }
            Answer::Expr(_) => raise(ErrorKind::AttributeError, "no attribute 'items'"),
        };
        return Space {
            domain: rv::domain(ps),
            density,
        };
    }
    Space {
        domain: rv::domain(ps),
        density: density_dict(ps),
    }
}

/// `ps.density` of a ProductFinitePSpace: `Dict(self._density)`.
pub(crate) fn density(ps: &Expr) -> Expr {
    containers::dict(
        density_dict(ps)
            .iter()
            .map(|(k, v)| containers::tuple(vec![k.clone(), v.clone()]))
            .collect(),
    )
}

/// `ps._density`.
fn density_dict(ps: &Expr) -> PyDict<Expr, Expr> {
    match ps.cls() {
        C::SingleFinitePSpace => space(ps)
            .density
            .iter()
            .map(|(val, prob)| {
                let key = elem_expr(&[(ps.arg(0).clone(), val.clone())]);
                (key, prob.clone())
            })
            .collect(),
        C::ProductFinitePSpace => {
            let mut rows: Vec<(Vec<Expr>, Vec<Expr>)> = vec![(vec![], vec![])];
            for space in rv::product_spaces(ps) {
                let items: Vec<(Vec<Expr>, Expr)> = density_dict(&space)
                    .iter()
                    .map(|(k, v)| {
                        if !k.is_cls(C::FiniteSet) {
                            not_ported("ProductFinitePSpace._density: keys that are no sets");
                        }
                        (k.args().to_vec(), v.clone())
                    })
                    .collect();
                rows = rows
                    .iter()
                    .flat_map(|(elems, probs)| {
                        items.iter().map(move |(e, p)| {
                            let mut elems = elems.clone();
                            elems.extend(e.iter().cloned());
                            let mut probs = probs.clone();
                            probs.push(p.clone());
                            (elems, probs)
                        })
                    })
                    .collect();
            }
            let mut d: PyDict<Expr, Expr> = PyDict::new();
            for (elems, probs) in rows {
                let elem = sets::finite_set(elems);
                let old = d.get(&elem).cloned().unwrap_or_else(s::zero);
                d.insert(elem, ops::add(&old, &crate::mul::mul(probs)));
            }
            d
        }
        _ => containers::dict_items(ps.arg(1)).into_iter().collect(),
    }
}

impl Space {
    /// `self.prob_of(elem)`.
    fn prob_of(&self, elem: &[(Expr, Expr)]) -> Expr {
        let Some(first) = self.density.keys().next() else {
            raise(ErrorKind::IndexError, "list index out of range")
        };
        let found = if first.is_cls(C::FiniteSet) {
            self.density.get(&elem_expr(elem))
        } else {
            self.density.get(first_value(elem))
        };
        found.cloned().unwrap_or_else(s::zero)
    }

    fn compute_density(&self, expr: &Expr) -> PyDict<Expr, Expr> {
        let mut d: PyDict<Expr, Expr> = PyDict::new();
        for elem in iter_domain(&self.domain) {
            let val = expr.xreplace(&elem_dict(&elem));
            let prob = self.prob_of(&elem);
            let old = d.get(&val).cloned().unwrap_or_else(s::zero);
            d.insert(val, ops::add(&old, &prob));
        }
        d
    }

    fn compute_cdf(&self, expr: &Expr) -> PyDict<Expr, Expr> {
        let d = self.compute_density(expr);
        let mut keys: Vec<Expr> = d.keys().cloned().collect();
        // (the TypeError of an undecided comparison carries a message that
        // SymPy's cacheit cannot read)
        crate::error::catch_kind(ErrorKind::TypeError, || {
            crate::compare::py_sort_by(&mut keys, |a, b| {
                let r = relational::lt(a, b);
                if !matches!(r.cls(), C::BooleanTrue | C::BooleanFalse) {
                    raise(
                        ErrorKind::AttributeError,
                        "'LazyExceptionMessage' object has no attribute 'startswith'",
                    );
                }
                py_bool(&r)
            });
        })
        .unwrap_or_else(|| raise(ErrorKind::TypeError, "Invalid comparison"));
        let mut cum_prob = s::zero();
        keys.into_iter()
            .map(|key| {
                cum_prob = ops::add(&cum_prob, d.get(&key).expect("a key"));
                (key, cum_prob.clone())
            })
            .collect()
    }

    /// `Lambda(t, sum(exp(factor*k*t)*v for k, v in d.items()))`.
    fn transform(&self, expr: &Expr, imaginary: bool) -> Expr {
        let d = self.compute_density(expr);
        let t = dummy(Some("t"), &[(Fact::Real, true)]);
        let sum = py_sum(
            d.iter()
                .map(|(k, v)| ops::mul(&exp_kt(k, &t, imaginary), v)),
        );
        lambda::lambda(&t, &sum)
    }

    fn compute_quantile(&self, expr: &Expr) -> Expr {
        let cdf = self.compute_cdf(expr);
        quantile_lambda(&cdf)
    }

    fn compute_expectation(&self, expr: &Expr) -> Expr {
        let relational = expr.is_a(Tag::Relational);
        let elems = iter_domain(&self.domain);
        py_sum(elems.iter().map(|elem| {
            let prob = self.prob_of(elem);
            let value = expr.xreplace(&elem_dict(elem));
            let (elem, blv) = if relational {
                (first_value(elem).clone(), value)
            } else {
                (value, s::true_())
            };
            piecewise(vec![(ops::mul(&prob, &elem), blv), (s::zero(), s::true_())])
        }))
    }

    /// `where(condition)`; `syms` is `self.symbols`.
    fn where_(&self, condition: &Expr) -> Expr {
        let syms = symbols(&self.domain);
        if random_symbols(condition)
            .iter()
            .any(|r| !sets::is_in(r.arg(0), &syms))
        {
            raise(ErrorKind::AssertionError, "");
        }
        conditional_finite_domain(&self.domain, condition)
    }

    fn probability(&self, condition: &Expr) -> Expr {
        let syms = symbols(&self.domain);
        let cond_symbols = random_symbols(condition);
        let cond = rv_subs(condition, None);
        if cond_symbols
            .iter()
            .any(|rs| !syms.args().contains(rs.arg(0)))
        {
            raise(
                ErrorKind::ValueError,
                "Cannot compare foreign random symbols",
            );
        }
        if condition.is_a(Tag::Relational) {
            let free = self.domain.free_symbols();
            if cond.free_symbols().iter().any(|x| !free.contains(x)) {
                let rv = if condition.arg(1).is_a(Tag::Symbol) {
                    condition.arg(0)
                } else {
                    condition.arg(1)
                };
                return py_sum(iter_domain(&self.domain).iter().map(|elem| {
                    let c = condition.subs(rv, first_value(elem));
                    piecewise(vec![(self.prob_of(elem), c), (s::zero(), s::true_())])
                }));
            }
        }
        let domain = self.where_(condition);
        py_sum(iter_domain(&domain).iter().map(|elem| self.prob_of(elem)))
    }
}

/// `exp(I*k*t)` or `exp(k*t)`.
fn exp_kt(k: &Expr, t: &Expr, imaginary: bool) -> Expr {
    let k = if imaginary {
        ops::mul(&s::imaginary_unit(), k)
    } else {
        k.clone()
    };
    functions::call(C::Exp, vec![ops::mul(&k, t)])
}

/// The Lambda `FinitePSpace.compute_quantile` makes of a cdf.
fn quantile_lambda(cdf: &PyDict<Expr, Expr>) -> Expr {
    let p = dummy(Some("p"), &[(Fact::Real, true)]);
    let outside = ops::bitor(
        &relational::lt(&p, &s::zero()),
        &relational::gt(&p, &s::one()),
    );
    let mut set = vec![(s::nan(), outside)];
    for (key, value) in cdf.iter() {
        set.push((key.clone(), relational::le(&p, value)));
    }
    lambda::lambda(&p, &piecewise(set))
}

/// `self._is_symbolic` (False but for SingleFinitePSpace).
fn is_symbolic(ps: &Expr) -> bool {
    ps.is_cls(C::SingleFinitePSpace) && frv_types::is_symbolic(ps.arg(1))
}

fn low_high(ps: &Expr) -> (Expr, Expr) {
    (frv_types::low(ps.arg(1)), frv_types::high(ps.arg(1)))
}

/// `isinstance(expr, (Relational, Logic))`.
fn is_relational(expr: &Expr) -> bool {
    expr.is_a(Tag::Relational)
}

/// `Sum(f, (k, a, b))`.
fn sum(f: &Expr, k: &Expr, a: &Expr, b: &Expr) -> Expr {
    let limits = containers::tuple(vec![k.clone(), a.clone(), b.clone()]);
    crate::concrete::sum(f, &[limits.into()])
}

/// `SingleFinitePSpace.compute_density(expr)` for a symbolic distribution.
fn symbolic_density(ps: &Expr, expr: &Expr) -> Expr {
    let rvs = random_symbols(expr);
    let Some(rv) = rvs.first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    let k = dummy(Some("k"), &[(Fact::Integer, true)]);
    let cond = if is_relational(expr) {
        expr.subs(rv, &k)
    } else {
        s::true_()
    };
    let (low, high) = low_high(ps);
    let cond = boolalg::and(vec![
        relational::ge(&k, &low),
        relational::le(&k, &high),
        cond,
    ]);
    let pmf = frv_types::pmf(ps.arg(1), &k);
    let f = piecewise(vec![(pmf, cond), (s::zero(), s::true_())]);
    lambda::lambda(&k, &f)
}

/// `SingleFinitePSpace.compute_characteristic_function(expr)` (or the moment
/// generating function) for a symbolic distribution.
fn symbolic_transform(ps: &Expr, expr: &Expr, imaginary: bool) -> Expr {
    let d = symbolic_density(ps, expr);
    let t = dummy(Some("t"), &[(Fact::Real, true)]);
    let ki = dummy(Some("ki"), &[]);
    let f = ops::mul(
        &call_answer(&d, std::slice::from_ref(&ki)),
        &exp_kt(&ki, &t, imaginary),
    );
    let (low, high) = low_high(ps);
    lambda::lambda(&t, &sum(&f, &ki, &low, &high))
}

impl PSpaceOps for PSpaces {
    fn domain(&self, ps: &Expr) -> Expr {
        match ps.cls() {
            C::SingleFinitePSpace => single_domain(ps.arg(0), &frv_types::set(ps.arg(1))),
            C::ProductFinitePSpace => {
                rv::product_domain(rv::product_spaces(ps).iter().map(rv::domain).collect())
            }
            _ => ps.arg(0).clone(),
        }
    }

    fn symbols(&self, ps: &Expr) -> Expr {
        match ps.cls() {
            C::ProductFinitePSpace => rv::product_pspace().symbols(ps),
            _ => symbols(&self.domain(ps)),
        }
    }

    fn values(&self, ps: &Expr) -> Vec<Expr> {
        match ps.cls() {
            C::ProductFinitePSpace => rv::product_values(ps),
            _ => sets::iter::list(&self.symbols(ps))
                .iter()
                .map(|sym| rv::random_symbol(sym, ps))
                .collect(),
        }
    }

    fn value(&self, ps: &Expr) -> Expr {
        match ps.cls() {
            C::SingleFinitePSpace => rv::random_symbol(ps.arg(0), ps),
            _ => raise(ErrorKind::AttributeError, "no attribute 'value'"),
        }
    }

    fn distribution(&self, ps: &Expr) -> Option<Expr> {
        ps.is_cls(C::SingleFinitePSpace).then(|| ps.arg(1).clone())
    }

    fn pdf(&self, ps: &Expr) -> Expr {
        match ps.cls() {
            C::ProductFinitePSpace => rv::product_pspace().pdf(ps),
            // no distribution of this kind has a pdf, nor has FinitePSpace
            _ => raise(ErrorKind::AttributeError, "no attribute 'pdf'"),
        }
    }

    fn where_(&self, ps: &Expr, condition: &Expr) -> Expr {
        let syms = self.symbols(ps);
        if random_symbols(condition)
            .iter()
            .any(|r| !sets::is_in(r.arg(0), &syms))
        {
            raise(ErrorKind::AssertionError, "");
        }
        conditional_finite_domain(&self.domain(ps), condition)
    }

    fn compute_density(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        no_kwargs(kwargs);
        if is_symbolic(ps) {
            return Answer::Expr(symbolic_density(ps, expr));
        }
        let expr = rv_subs(expr, Some(&values(ps)));
        Answer::FiniteDensity(space(ps).compute_density(&expr))
    }

    fn compute_cdf(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        if ps.is_cls(C::ProductFinitePSpace) {
            return rv::product_pspace().compute_cdf(ps, expr, kwargs);
        }
        no_kwargs(kwargs);
        if is_symbolic(ps) {
            let d = symbolic_density(ps, expr);
            let k = dummy(Some("k"), &[]);
            let ki = dummy(Some("ki"), &[]);
            let f = call_answer(&d, std::slice::from_ref(&ki));
            let low = frv_types::low(ps.arg(1));
            return Answer::Expr(lambda::lambda(&k, &sum(&f, &ki, &low, &k)));
        }
        let expr = rv_subs(expr, Some(&values(ps)));
        Answer::Dict(space(ps).compute_cdf(&expr))
    }

    fn compute_characteristic_function(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
        no_kwargs(kwargs);
        if is_symbolic(ps) {
            return symbolic_transform(ps, expr, true);
        }
        let expr = rv_subs(expr, Some(&values(ps)));
        space(ps).transform(&expr, true)
    }

    fn compute_moment_generating_function(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Expr {
        no_kwargs(kwargs);
        if is_symbolic(ps) {
            return symbolic_transform(ps, expr, false);
        }
        let expr = rv_subs(expr, Some(&values(ps)));
        space(ps).transform(&expr, false)
    }

    fn compute_quantile(&self, ps: &Expr, expr: &Expr, kwargs: &Kwargs) -> Answer {
        no_kwargs(kwargs);
        if ps.is_cls(C::ProductFinitePSpace) {
            // self.compute_cdf(expr)
            return rv::product_pspace().compute_cdf(ps, expr, kwargs);
        }
        if is_symbolic(ps) {
            raise(
                ErrorKind::NotImplementedError,
                "Computing quantile for random variables with symbolic dimension",
            );
        }
        let expr = rv_subs(expr, Some(&values(ps)));
        Answer::Expr(space(ps).compute_quantile(&expr))
    }

    fn compute_expectation(
        &self,
        ps: &Expr,
        expr: &Expr,
        rvs: Option<&[Expr]>,
        evaluate: Option<bool>,
        kwargs: &Kwargs,
    ) -> Expr {
        if ps.is_cls(C::ProductFinitePSpace) {
            return rv::product_pspace().compute_expectation(ps, expr, rvs, evaluate, kwargs);
        }
        if is_symbolic(ps) {
            let rvs = random_symbols(expr);
            let Some(rv) = rvs.first() else {
                raise(ErrorKind::IndexError, "list index out of range")
            };
            let k = dummy(Some("k"), &[(Fact::Integer, true)]);
            let expr = expr.subs(rv, &k);
            let pmf = frv_types::pmf(ps.arg(1), &k);
            let (func, cond) = if is_relational(&expr) {
                (ops::mul(&pmf, &k), expr)
            } else {
                (ops::mul(&pmf, &expr), s::true_())
            };
            let (low, high) = low_high(ps);
            let f = piecewise(vec![(func, cond), (s::zero(), s::true_())]);
            return sum(&f, &k, &low, &high).doit(&Kwargs::default());
        }
        let expr = if ps.is_cls(C::SingleFinitePSpace) {
            rv_subs(expr, rvs)
        } else {
            let own;
            let rvs = match rvs.filter(|r| !r.is_empty()) {
                Some(r) => r,
                None => {
                    own = values(ps);
                    &own
                }
            };
            rv_subs(expr, Some(rvs))
        };
        space(ps).compute_expectation(&expr)
    }

    fn probability(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        no_kwargs(kwargs);
        if is_symbolic(ps) {
            raise(
                ErrorKind::NotImplementedError,
                "Currently, probability queries are not supported for random variables with \
                 symbolic sized distributions.",
            );
        }
        if ps.is_cls(C::SingleFinitePSpace) {
            return space(ps).probability(&rv_subs(condition, None));
        }
        space(ps).probability(condition)
    }

    fn conditional_space(&self, ps: &Expr, condition: &Expr, kwargs: &Kwargs) -> Expr {
        if ps.is_cls(C::ProductFinitePSpace) {
            return rv::product_pspace().conditional_space(ps, condition, kwargs);
        }
        no_kwargs(kwargs);
        conditional_space(ps, condition)
    }
}

/// These methods take no `**kwargs`: Python raises TypeError for any.
fn no_kwargs(kwargs: &Kwargs) {
    if let Some((k, _)) = kwargs.0.first() {
        raise(
            ErrorKind::TypeError,
            format!("got an unexpected keyword argument '{k}'"),
        );
    }
}

/// `FinitePSpace.conditional_space(ps, condition)`.
pub(crate) fn conditional_space(ps: &Expr, condition: &Expr) -> Expr {
    let domain = PSpaces.where_(ps, condition);
    let prob = PSpaces.probability(ps, condition, &Kwargs::default());
    let density = density_dict(ps)
        .iter()
        .filter(|(key, _)| {
            if !key.is_cls(C::FiniteSet) {
                not_ported("conditional_space: keys that are no sets");
            }
            test(&domain, &expr_elem(key))
        })
        .map(|(key, val)| (key.clone(), ops::div(val, &prob)))
        .collect();
    finite_pspace(&domain, density)
}

/// `FinitePSpace(domain, density)`.
pub(crate) fn finite_pspace(domain: &Expr, density: PyDict<Expr, Expr>) -> Expr {
    let items = density
        .iter()
        .map(|(k, v)| containers::tuple(vec![k.clone(), v.clone()]))
        .collect();
    raw(
        C::FinitePSpace,
        vec![domain.clone(), containers::dict(items)],
    )
}

/// `cls(*args)` for the classes of this module whose `__new__` does more
/// than `Basic.__new__`; `None` for others.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    let [a, b] = args else {
        return None;
    };
    Some(match cls {
        C::SingleFiniteDomain => single_domain(a, b),
        C::ConditionalFiniteDomain => conditional_finite_domain(a, b),
        C::FinitePSpace => {
            let items = if b.is_cls(C::Dict) {
                containers::dict_items(b).into_iter().collect()
            } else if b.is_instance("sympy.stats.frv.SingleFiniteDistribution") {
                match distribution_dict(b) {
                    Answer::Dict(d) | Answer::FiniteDensity(d) => d,
                    Answer::Expr(d) if d.is_cls(C::Dict) => {
                        containers::dict_items(&d).into_iter().collect()
                    }
                    Answer::Expr(_) => raise(ErrorKind::AttributeError, "no attribute 'items'"),
                }
            } else {
                raise(ErrorKind::AttributeError, "no attribute 'items'")
            };
            finite_pspace(a, items)
        }
        _ => return None,
    })
}

/// Whether nothing can happen in the finite space `ps`.
pub(crate) fn is_empty(ps: &Expr) -> bool {
    iter_domain(&rv::domain(ps)).is_empty()
}
