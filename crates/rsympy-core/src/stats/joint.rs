//! `sympy.stats.joint_rv`: joint random variables. The distributions of
//! `joint_rv_types` are in [`super::joint_types`].

use super::deps;
use super::joint_types;
use super::mx;
use super::rv::{
    self, Answer, DistributionOps, DomainOps, Kwargs, PSpaceOps, is_random_symbol, pspace_of,
    random_symbols,
};
use super::stochastic::{indexed, int};
use crate::basic::{Pattern, atoms};
use crate::concrete::{Limit, integral, sum};
use crate::construct::raw;
use crate::containers::tuple;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::lambda;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::eval::{sympify, sympify_expr};
use crate::parsing::pyobj::Obj;
use crate::printing::str::sstr;
use crate::py::PyDict;
use crate::sets;
use crate::symbol::symbol;

/// The probability spaces of this module.
pub(crate) struct PSpaces;

/// `JointPSpace`.
impl PSpaceOps for PSpaces {
    fn domain(&self, ps: &Expr) -> Expr {
        let rvs = random_symbols(ps.arg(1));
        if rvs.is_empty() {
            let args = [
                ps.arg(0).clone(),
                rv::distribution_ops(ps.arg(1)).set(ps.arg(1)),
            ];
            return rv::new(C::SingleDomain, &args).expect("a class with a port");
        }
        rv::product_domain(rvs.iter().map(|r| rv::domain(pspace_of(r))).collect())
    }
    fn symbols(&self, ps: &Expr) -> Expr {
        if random_symbols(ps.arg(1)).is_empty() {
            return sets::finite_set(vec![ps.arg(0).clone()]);
        }
        rv::symbols(&self.domain(ps))
    }
    fn value(&self, ps: &Expr) -> Expr {
        joint_random_symbol(ps.arg(0), ps)
    }
    fn distribution(&self, ps: &Expr) -> Option<Expr> {
        Some(ps.arg(1).clone())
    }
    fn pdf(&self, ps: &Expr) -> Expr {
        let n = component_number(ps);
        let sym: Vec<Expr> = (0..n).map(|i| indexed(ps.arg(0), &int(i))).collect();
        rv::call_distribution(ps.arg(1), &sym)
    }
    fn where_(&self, _ps: &Expr, _condition: &Expr) -> Expr {
        raise(ErrorKind::NotImplementedError, "")
    }
    fn compute_density(&self, _ps: &Expr, _expr: &Expr, kwargs: &Kwargs) -> Answer {
        refuse(kwargs)
    }
    fn compute_expectation(
        &self,
        ps: &Expr,
        expr: &Expr,
        rvs: Option<&[Expr]>,
        _evaluate: Option<bool>,
        _kwargs: &Kwargs,
    ) -> Expr {
        compute_expectation(ps, expr, rvs)
    }
    fn probability(&self, _ps: &Expr, _condition: &Expr, kwargs: &Kwargs) -> Expr {
        refuse(kwargs)
    }
}

/// A method that takes no keywords and only raises.
fn refuse(kwargs: &Kwargs) -> ! {
    if kwargs != &Kwargs::default() {
        not_ported("a JointPSpace query with keywords");
    }
    raise(ErrorKind::NotImplementedError, "")
}

/// The domains of this module.
pub(crate) struct Domains;
impl DomainOps for Domains {}

/// The distributions of this module.
pub(crate) struct Distributions;

/// `JointDistribution` and its subclasses, and `MarginalDistribution`.
impl DistributionOps for Distributions {
    fn set(&self, d: &Expr) -> Expr {
        distribution_set(d)
    }
    fn pdf(&self, d: &Expr, args: &[Expr]) -> Expr {
        match d.cls() {
            C::MarginalDistribution => marginal_pdf(d, args),
            // the property `pdf` fails, and __getattr__ finds the argument
            C::JointDistribution | C::JointDistributionHandmade => {
                joint_types::call_pdf(d.arg(0), args)
            }
            _ => joint_types::pdf(d, args),
        }
    }
    fn call(&self, d: &Expr, args: &[Expr]) -> Expr {
        self.pdf(d, args)
    }
    fn check(&self, d: &Expr) {
        if !d.is_cls(C::MarginalDistribution) {
            joint_types::check(d);
        }
    }
}

/// `dist.set`.
pub(crate) fn distribution_set(d: &Expr) -> Expr {
    if !d.is_cls(C::MarginalDistribution) {
        return joint_types::set(d);
    }
    sets::product_set(
        d.arg(1)
            .args()
            .iter()
            .filter(|i| is_random_symbol(i))
            .map(|i| pspace_set(pspace_of(i)))
            .collect(),
    )
}

/// `rv.pspace.set` of a single or joint space.
fn pspace_set(ps: &Expr) -> Expr {
    if ps.is_cls(C::JointPSpace) && !random_symbols(ps.arg(1)).is_empty() {
        return rv::domain_set(&rv::domain(ps));
    }
    let dist =
        rv::distribution(ps).unwrap_or_else(|| not_ported("the set of this probability space"));
    rv::distribution_ops(&dist).set(&dist)
}

/// `cls(*args)` for a `JointDistribution` class: lists become matrices.
pub(crate) fn new_distribution(cls: C, args: &[Obj]) -> Expr {
    raw(cls, args.iter().map(parameter).collect())
}

/// A sympified argument, a list as an `ImmutableMatrix`.
fn parameter(o: &Obj) -> Expr {
    match o {
        Obj::List(_) => mx::from_list(&sympify(o)),
        o => mx::immutable(o).unwrap_or_else(|| sympify_expr(o)),
    }
}

/// [`new_distribution`] with SymPy objects.
pub(crate) fn joint_distribution(cls: C, args: Vec<Expr>) -> Expr {
    raw(cls, args)
}

/// `JointPSpace(sym, dist)`.
pub(crate) fn joint_pspace(sym: &Expr, dist: &Expr) -> Expr {
    let cls = if dist.is_instance("sympy.stats.crv.SingleContinuousDistribution") {
        C::SingleContinuousPSpace
    } else if dist.is_instance("sympy.stats.drv.SingleDiscreteDistribution") {
        C::SingleDiscretePSpace
    } else {
        C::JointPSpace
    };
    rv::single_pspace(cls, sym, dist)
}

/// `JointRandomSymbol(symbol, pspace)`.
pub(crate) fn joint_random_symbol(sym: &Expr, ps: &Expr) -> Expr {
    if ps.is_instance("sympy.stats.rv.SinglePSpace") {
        return rv::random_symbol(sym, ps);
    }
    raw(C::JointRandomSymbol, vec![sym.clone(), ps.clone()])
}

/// `multivariate_rv(cls, sym, *args)`.
pub(crate) fn multivariate_rv(cls: C, sym: &Expr, args: &[Obj]) -> Expr {
    let dist = new_distribution(cls, args);
    joint_types::check(&dist);
    rv::value(&joint_pspace(sym, &dist))
}

/// `ps.component_count`.
pub(crate) fn component_count(ps: &Expr) -> Expr {
    let set = distribution_set(ps.arg(1));
    match set.cls() {
        C::ProductSet => int(set.args().len() as i64),
        C::Product => {
            let limit = &crate::concrete::limits(&set)[0];
            limit.args().last().expect("a limit").clone()
        }
        _ => s::one(),
    }
}

/// `range(self.component_count)`'s end.
fn component_number(ps: &Expr) -> i64 {
    let n = component_count(ps);
    n.as_int()
        .and_then(rsympy_num::Int::as_i64)
        .unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "a symbolic number of components cannot be interpreted as an integer",
            )
        })
}

/// `X[key]` of a JointRandomSymbol.
pub(crate) fn random_symbol_item(x: &Expr, key: &Expr) -> Option<Expr> {
    let ps = pspace_of(x);
    if !ps.is_cls(C::JointPSpace) {
        return None;
    }
    // (... <= key) == True
    if ops::le(&component_count(ps), key) == s::true_() {
        raise(ErrorKind::ValueError, "Index keys can only go up to less");
    }
    Some(indexed(x, key))
}

/// `Set.args` of a component set, where `self.set.args[index]` is read.
fn component_set(set: &Expr, i: &Expr) -> Expr {
    let Some(i) = i.as_int().and_then(rsympy_num::Int::as_i64) else {
        not_ported("a symbolic component of a joint random symbol")
    };
    let n = set.args().len() as i64;
    let at = if i < 0 { i + n } else { i };
    match usize::try_from(at).ok().and_then(|at| set.args().get(at)) {
        Some(e) => e.clone(),
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

/// `ps.marginal_distribution(*indices)`.
pub(crate) fn marginal_distribution(ps: &Expr, indices: &[Expr]) -> Expr {
    let count = component_count(ps);
    if !atoms(&count, &[Pattern::Tag(Tag::Symbol)]).is_empty() {
        raise(
            ErrorKind::ValueError,
            "Marginal distributions cannot be computed for symbolic dimensions. It is a work \
             under progress.",
        );
    }
    let count = component_number(ps);
    let orig: Vec<Expr> = (0..count).map(|i| indexed(ps.arg(0), &int(i))).collect();
    let name = |i: &Expr| symbol(&sstr(i));
    let all_syms: Vec<Expr> = orig.iter().map(name).collect();
    let replace: PyDict<Expr, Expr> = all_syms.iter().cloned().zip(orig).collect();
    let sym: Vec<Expr> = indices
        .iter()
        .map(|i| name(&indexed(ps.arg(0), i)))
        .collect();
    let dist = ps.arg(1);
    let set = distribution_set(dist);
    let limits: Vec<Expr> = all_syms
        .iter()
        .filter(|i| !sym.contains(i))
        .cloned()
        .collect();
    let out: Vec<Expr> = (0..count)
        .map(int)
        .filter(|i| !indices.contains(i))
        .collect();
    if limits.len() < out.len() {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    let limits: Vec<Limit> = limits
        .into_iter()
        .enumerate()
        .map(|(i, v)| {
            let mut limit = vec![Some(v)];
            limit.extend(out.get(i).map(|i| Some(component_set(&set, i))));
            Limit::Seq(limit)
        })
        .collect();
    let density = rv::call_distribution(dist, &all_syms);
    let f = if joint_types::is_continuous(dist) {
        deps::integrate_limits(&density, &limits)
    } else if joint_types::is_discrete(dist) {
        deps::summation_limits(&density, &limits)
    } else {
        raise(ErrorKind::UnboundLocalError, "f")
    };
    lambda::lambda(&tuple(sym), &f).xreplace(&replace)
}

/// `Indexed(str(rv.base), rv.args[1])`.
fn plain_indexed(rv: &Expr) -> Expr {
    indexed(&symbol(&sstr(rv.arg(0))), rv.arg(1))
}

/// `JointPSpace.compute_expectation(expr, rvs)`.
fn compute_expectation(ps: &Expr, expr: &Expr, rvs: Option<&[Expr]>) -> Expr {
    let value = rv::value(ps);
    let syms: Vec<Expr> = (0..component_number(ps))
        .map(|i| random_symbol_item(&value, &int(i)).expect("a JointPSpace"))
        .collect();
    let rvs = rvs.filter(|r| !r.is_empty()).unwrap_or(&syms);
    if !syms.iter().any(|i| rvs.contains(i)) {
        return expr.clone();
    }
    let mut expr = ops::mul(expr, &rv::pdf(ps));
    for r in rvs {
        let new = if r.is_cls(C::Indexed) {
            plain_indexed(r)
        } else if is_random_symbol(r) {
            r.arg(0).clone()
        } else {
            continue;
        };
        expr = expr.xreplace(&std::iter::once((r.clone(), new)).collect());
    }
    if atoms(&expr, &[Pattern::Tag(Tag::RandomSymbol)]).contains(&value) {
        raise(
            ErrorKind::NotImplementedError,
            "Expectations of expression with unindexed joint random symbols cannot be calculated \
             yet.",
        );
    }
    let set = distribution_set(ps.arg(1));
    let limits: Vec<Limit> = syms
        .iter()
        .map(|r| {
            Limit::Seq(vec![
                Some(plain_indexed(r)),
                Some(component_set(&set, r.arg(1))),
            ])
        })
        .collect();
    integral(&expr, &limits)
}

// ---------------------------------------------------------------------------
// MarginalDistribution

/// `MarginalDistribution(dist, *rvs)`.
pub(crate) fn marginal(dist: &Expr, rvs: Vec<Expr>) -> Expr {
    if !rvs
        .iter()
        .all(|r| r.is_cls(C::Indexed) || is_random_symbol(r))
    {
        raise(
            ErrorKind::ValueError,
            "Marginal distribution can be intitialised only in terms of random variables or \
             indexed random variables",
        );
    }
    if !dist.is_a(Tag::JointDistribution)
        && atoms(dist, &[Pattern::Tag(Tag::RandomSymbol)]).is_empty()
    {
        return dist.clone();
    }
    raw(C::MarginalDistribution, vec![dist.clone(), tuple(rvs)])
}

/// `MarginalDistribution.pdf(*x)`.
fn marginal_pdf(d: &Expr, x: &[Expr]) -> Expr {
    let (expr, rvs) = (d.arg(0), d.arg(1));
    if expr.is_a(Tag::JointDistribution) {
        // len(expr.domain.args): the property reads self.symbols, which
        // no class has
        raise(ErrorKind::AttributeError, "no attribute 'domain'");
    }
    let out: Vec<Expr> = random_symbols(expr)
        .into_iter()
        .filter(|i| !rvs.args().contains(i))
        .collect();
    let syms = rvs
        .args()
        .iter()
        .map(|r| {
            if is_random_symbol(r) {
                pspace_of(r).arg(0).clone()
            } else {
                r.arg(0).clone()
            }
        })
        .collect();
    // compute_pdf
    let mut expr = expr.clone();
    for r in &out {
        expr = marginalise_out(&ops::mul(&expr, &rv::pdf(pspace_of(r))), r);
    }
    lambda::call(&lambda::lambda(&tuple(syms), &expr), x)
}

/// `self.marginalise_out(expr, rv)`.
fn marginalise_out(expr: &Expr, r: &Expr) -> Expr {
    let ps = pspace_of(r);
    let sym = ps.arg(0).clone();
    let dom = pspace_set(ps);
    let expr = expr.xreplace(&std::iter::once((r.clone(), sym.clone())).collect());
    if rv::is_continuous(ps) == Some(true) {
        return integral(&expr, &[Limit::Seq(vec![Some(sym), Some(dom)])]);
    }
    if rv::is_discrete(ps) == Some(true) {
        let limit = if [sets::integers(), sets::naturals(), sets::naturals0()].contains(&dom) {
            vec![Some(sym), Some(sets::inf(&dom)), Some(sets::sup(&dom))]
        } else {
            vec![Some(sym), Some(dom)]
        };
        return sum(&expr, &[Limit::Seq(limit)]);
    }
    expr
}

/// `cls(*args)` for the classes of this module and of `joint_rv_types`.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    Some(match (cls, args) {
        (C::JointPSpace, [sym, dist]) => joint_pspace(sym, dist),
        (C::MarginalDistribution, [dist, rvs @ ..]) => {
            // a single iterable argument holds the random variables
            let rvs = match rvs {
                [t] if t.is_cls(C::Tuple) => t.args().to_vec(),
                v => v.to_vec(),
            };
            marginal(dist, rvs)
        }
        _ if crate::construct::raw(cls, vec![]).is_a(Tag::JointDistribution) => {
            joint_distribution(cls, args.to_vec())
        }
        _ => return None,
    })
}
