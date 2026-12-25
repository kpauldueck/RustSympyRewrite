//! `sympy.stats.stochastic_process` and `sympy.stats.stochastic_process_types`.
//!
//! A process is a node of its class (`DiscreteMarkovChain(sym, states, T)`,
//! ...); `X[t]` and `X(t)` are `RandomIndexedSymbol`s whose `StochasticPSpace`
//! holds the process, and the queries of `sympy.stats.rv` come back here
//! through [`probability`] and [`expectation`].

use rsympy_num::Int;

use super::mx;
use super::rv::{
    self, Answer, DistributionOps, DomainOps, Kwargs, PSpaceOps, is_random, pspace, pspace_of,
};
use super::symbolic_probability::{
    expectation as expectation_node, probability as probability_node,
};
use crate::basic::{self, Pattern, SubsArgs, atoms, has};
use crate::compare::py_sort_by;
use crate::concrete::{Limit, sum};
use crate::construct::raw;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{self, exp, piecewise::piecewise};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::eval::{new_set, sympify_expr, sympify_strict, type_error};
use crate::parsing::pyobj::Obj;
use crate::py::PyDict;
use crate::relational::{lhs, new_rel, rhs};
use crate::sets::{self, as_set::as_set, iter as set_iter};
use crate::symbol::{dummy, symbol};

/// The probability spaces of this module.
pub(crate) struct PSpaces;

/// `StochasticPSpace`.
impl PSpaceOps for PSpaces {
    fn domain(&self, _ps: &Expr) -> Expr {
        // ProductDomain(index_set, state_space) asks a Set for this
        raise(
            ErrorKind::AttributeError,
            "a Set has no attribute 'is_ProductDomain'",
        )
    }
    fn distribution(&self, ps: &Expr) -> Option<Expr> {
        Some(ps.arg(2).clone())
    }
    fn where_(&self, _ps: &Expr, _condition: &Expr) -> Expr {
        raise(ErrorKind::NotImplementedError, "")
    }
    fn compute_density(&self, _ps: &Expr, _expr: &Expr, kwargs: &Kwargs) -> Answer {
        if kwargs != &Kwargs::default() {
            not_ported("StochasticPSpace.compute_density with keywords");
        }
        raise(ErrorKind::NotImplementedError, "")
    }
    fn compute_expectation(
        &self,
        ps: &Expr,
        expr: &Expr,
        rvs: Option<&[Expr]>,
        evaluate: Option<bool>,
        _kwargs: &Kwargs,
    ) -> Expr {
        if rvs.is_some() {
            not_ported("StochasticPSpace.compute_expectation with random symbols");
        }
        process_expectation(ps.arg(1), expr, None, evaluate.unwrap_or(true))
    }
    fn probability(&self, ps: &Expr, condition: &Expr, _kwargs: &Kwargs) -> Expr {
        process_probability(ps.arg(1), condition, None, true)
    }
}

/// The domains of this module.
pub(crate) struct Domains;
impl DomainOps for Domains {}

/// The distributions of this module.
pub(crate) struct Distributions;
impl DistributionOps for Distributions {}

/// `sqrt(x)`.
pub(crate) fn sqrt(x: &Expr) -> Expr {
    ops::pow(x, &s::half())
}

/// `f(x)` for a function of one argument.
pub(crate) fn f1(cls: C, x: &Expr) -> Expr {
    functions::call(cls, vec![x.clone()])
}

pub(crate) fn int(i: i64) -> Expr {
    Expr::integer(i)
}

/// `sum(items)`: `None` for Python's `0` of an empty one.
pub(crate) fn py_sum(items: impl IntoIterator<Item = Expr>) -> Option<Expr> {
    items.into_iter().fold(None, |acc, e| {
        Some(match acc {
            None => ops::reflected::add(&int(0), &e),
            Some(a) => ops::add(&a, &e),
        })
    })
}

/// [`py_sum`] where a SymPy object is wanted, whatever its type.
fn sum_or_zero(items: impl IntoIterator<Item = Expr>) -> Expr {
    py_sum(items).unwrap_or_else(s::zero)
}

/// `Add.fromiter(items)`.
pub(crate) fn add_from(items: Vec<Expr>) -> Expr {
    crate::add::add(items)
}

/// `Mul.fromiter(items)`.
pub(crate) fn mul_from(items: Vec<Expr>) -> Expr {
    crate::mul::mul(items)
}

fn indexed_symbols(e: &Expr) -> Vec<Expr> {
    atoms(e, &[Pattern::Class(C::RandomIndexedSymbol)])
}

pub(crate) fn is_indexed_symbol(e: &Expr) -> bool {
    e.is_cls(C::RandomIndexedSymbol)
}

/// `Eq(a, b)`.
fn eq(a: &Expr, b: &Expr) -> Expr {
    crate::relational::equality(a, b)
}

/// `list(expr.atoms(RandomSymbol))`, for where the order does not matter.
fn random_atoms(e: &Expr) -> Vec<Expr> {
    atoms(e, &[Pattern::Tag(Tag::RandomSymbol)])
}

fn value_check(condition: &Expr, message: &str) {
    rv::value_check(&[rv::fuzzy(condition)], message);
}

/// `_symbol_converter(sym)`.
pub(crate) fn symbol_converter(sym: &Obj) -> Expr {
    match sym {
        Obj::Str(t) => symbol(t),
        Obj::Expr(e) => rv::symbol_converter(e),
        _ => type_error("neither a Symbol nor a string"),
    }
}

/// `Distribution()`.
pub(crate) fn empty_distribution() -> Expr {
    raw(C::Distribution, vec![])
}

/// `BernoulliDistribution(p, succ, fail)`.
fn bernoulli_distribution(p: &Expr, succ: &Expr, fail: &Expr) -> Expr {
    raw(
        C::BernoulliDistribution,
        vec![p.clone(), succ.clone(), fail.clone()],
    )
}

/// `rv(name, cls, *args)` of `frv_types`, `drv_types` or `crv_types`.
fn plain_rv(space: C, name: &str, dist: &Expr) -> Expr {
    rv::distribution_ops(dist).check(dist);
    rv::single_rv(space, &symbol(name), dist)
}

/// `RandomIndexedSymbol(idx_obj, pspace)`.
fn random_indexed_symbol(idx: &Expr, space: &Expr) -> Expr {
    raw(C::RandomIndexedSymbol, vec![idx.clone(), space.clone()])
}

/// `X.key` of a RandomIndexedSymbol.
pub(crate) fn key(x: &Expr) -> Expr {
    if !is_indexed_symbol(x) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'key'", x.class_name()),
        );
    }
    let idx = x.arg(0);
    if idx.is_cls(C::Indexed) {
        idx.arg(1).clone()
    } else {
        idx.arg(0).clone()
    }
}

/// `Indexed(base, index)` of a Symbol or of a random symbol.
pub(crate) fn indexed(base: &Expr, index: &Expr) -> Expr {
    let base = if base.is_a(Tag::Symbol) {
        raw(C::IndexedBase, vec![base.clone()])
    } else {
        base.clone()
    };
    raw(C::Indexed, vec![base, index.clone()])
}

fn is_eq_class(e: &Expr) -> bool {
    e.is_cls(C::Equality)
}

fn is_relational_or_boolean(e: &Expr) -> bool {
    e.is_a(Tag::Relational) || e.is_a(Tag::Boolean)
}

// ===========================================================================
// helpers
// ===========================================================================

/// The items of a Python list, tuple or set, or of a set or `Tuple`.
fn items_of(itr: &Obj) -> Option<Vec<Obj>> {
    Some(match itr {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::Set(v) => {
            if v.len() > 1 {
                not_ported("the order of a Python set of states");
            }
            v.to_vec()
        }
        _ => return None,
    })
}

/// `_set_converter(itr)`.
pub(crate) fn set_converter(itr: &Obj) -> Expr {
    let e = match itr {
        Obj::Set(v) => sets::finite_set(v.iter().map(sympify_expr).collect()),
        Obj::Expr(e) => e.clone(),
        o => match items_of(o) {
            Some(v) => sets::finite_set(v.iter().map(sympify_expr).collect()),
            None => type_error("not an instance of list/tuple/set."),
        },
    };
    if !sets::is_set(&e) {
        type_error("not an instance of list/tuple/set.");
    }
    e
}

/// `Tuple(*(sympify(i) if isinstance(i, str) else i for i in itr))`.
fn states_tuple(items: &[Obj]) -> Expr {
    crate::containers::tuple(items.iter().map(sympify_expr).collect())
}

fn range_size(r: &Expr) -> Expr {
    // ceiling((stop - start) / step)
    let span = ops::sub(r.arg(1), r.arg(0));
    functions::ceiling(&ops::div(&span, r.arg(2)))
}

/// `_state_converter(itr)`.
pub(crate) fn state_converter(itr: &Obj) -> Expr {
    match itr {
        Obj::Expr(e) if e.is_cls(C::Tuple) => e.clone(),
        Obj::Expr(e) if e.is_cls(C::FiniteSet) || e.is_cls(C::EmptySet) => {
            crate::containers::tuple(set_iter::list(e))
        }
        Obj::Set(_) => states_tuple(&items_of(itr).expect("a set")),
        Obj::List(_) | Obj::Tuple(_) => {
            let items = items_of(itr).expect("a sequence");
            if let Obj::Set(v) = new_set(items.clone())
                && v.len() != items.len()
            {
                raise(
                    ErrorKind::ValueError,
                    "The state space must have unique elements.",
                );
            }
            states_tuple(&items)
        }
        Obj::Expr(r) if r.is_cls(C::Range) => {
            // (iterating a symbolic Range raises, and it is kept)
            let size = catch_kind(ErrorKind::ValueError, || sets::range::size(r));
            let Some(size) = size else {
                return r.clone();
            };
            if size.is_Integer() {
                return crate::containers::tuple(set_iter::list(r));
            }
            if size.is_cls(C::Infinity) {
                not_ported("the states of an infinite Range");
            }
            r.clone()
        }
        _ => type_error("not an instance of list/tuple/set/Range/Tuple/FiniteSet."),
    }
}

/// `_sym_sympify(arg)`.
pub(crate) fn sym_sympify(arg: &Obj) -> Expr {
    match arg {
        Obj::Str(t) => symbol(t),
        o => sympify_strict(o),
    }
}

/// `_matrix_checks(matrix)`.
pub(crate) fn matrix_checks(matrix: &Obj) -> Expr {
    let Some(m) = mx::immutable(matrix) else {
        type_error("Transition probabilities either should be a Matrix or a MatrixSymbol.")
    };
    let (rows, cols) = mx::shape(&m);
    if rows != cols {
        mx::non_square();
    }
    m
}

/// `len(states)` of a Tuple, or the size of a (symbolic) Range.
fn state_count(states: &Expr) -> Expr {
    if states.is_cls(C::Range) {
        range_size(states)
    } else {
        int(states.args().len() as i64)
    }
}

// ===========================================================================
// constructors
// ===========================================================================

/// `StochasticProcess(sym, state_space)` and its abstract subclasses.
pub(crate) fn base_process(cls: C, sym: &Obj, state_space: Option<&Obj>) -> Expr {
    let sym = symbol_converter(sym);
    let states = state_space.map_or_else(sets::reals, set_converter);
    raw(cls, vec![sym, states])
}

/// `MarkovProcess._sanity_checks(state_space, trans_probs)`.
fn sanity_checks(state_space: Option<&Obj>, trans_probs: Option<&Obj>) -> (Expr, Expr) {
    match (state_space, trans_probs) {
        (None, None) => {
            let n = dummy(
                Some("n"),
                &[(Fact::Integer, true), (Fact::Nonnegative, true)],
            );
            let states = state_converter(&Obj::Expr(sets::range::new(std::slice::from_ref(&n))));
            (states, mx::matrix_symbol("_T", &n, &n))
        }
        (None, Some(t)) => {
            let t = matrix_checks(t);
            let n = mx::shape(&t).0;
            (state_converter(&Obj::Expr(sets::range::new(&[n]))), t)
        }
        (Some(states), None) => {
            let states = state_converter(states);
            let n = state_count(&states);
            (states, mx::matrix_symbol("_T", &n, &n))
        }
        (Some(states), Some(t)) => {
            let states = state_converter(states);
            let t = matrix_checks(t);
            if state_count(&states) != mx::shape(&t).0 {
                raise(
                    ErrorKind::ValueError,
                    "The size of the state space and the number of rows of the transition \
                     matrix must be the same.",
                );
            }
            (states, t)
        }
    }
}

/// `DiscreteMarkovChain(sym, state_space, trans_probs)` or
/// `ContinuousMarkovChain(sym, state_space, gen_mat)`.
pub(crate) fn markov_chain(
    cls: C,
    sym: &Obj,
    state_space: Option<&Obj>,
    matrix: Option<&Obj>,
) -> Expr {
    let sym = symbol_converter(sym);
    let (states, m) = sanity_checks(state_space, matrix);
    raw(cls, vec![sym, states, m])
}

/// `BernoulliProcess(sym, p, success=1, failure=0)`.
pub(crate) fn bernoulli_process(
    sym: &Obj,
    p: &Obj,
    success: Option<&Obj>,
    failure: Option<&Obj>,
) -> Expr {
    let p = sympify_strict(p);
    // p >= 0 and p <= 1
    let low = ops::ge(&p, &int(0));
    let cond = if low.truthy() {
        ops::le(&p, &int(1))
    } else {
        low
    };
    value_check(&cond, "Value of p must be between 0 and 1.");
    let sym = symbol_converter(sym);
    let success = success.map_or_else(s::one, sym_sympify);
    let failure = failure.map_or_else(s::zero, sym_sympify);
    raw(C::BernoulliProcess, vec![sym, p, success, failure])
}

/// `PoissonProcess(sym, lamda)`.
pub(crate) fn poisson_process(sym: &Obj, lamda: &Obj) -> Expr {
    if matches!(lamda, Obj::Str(_)) {
        type_error("'>' not supported between instances of 'str' and 'int'");
    }
    let lamda = sympify_strict(lamda);
    value_check(
        &ops::gt(&lamda, &int(0)),
        "lamda should be a positive number.",
    );
    raw(C::PoissonProcess, vec![symbol_converter(sym), lamda])
}

/// `WienerProcess(sym)`.
pub(crate) fn wiener_process(sym: &Obj) -> Expr {
    raw(C::WienerProcess, vec![symbol_converter(sym)])
}

/// `GammaProcess(sym, lamda, gamma)`.
pub(crate) fn gamma_process(sym: &Obj, lamda: &Obj, gamma: &Obj) -> Expr {
    let (lamda, gamma) = (sympify_strict(lamda), sympify_strict(gamma));
    value_check(
        &ops::gt(&lamda, &int(0)),
        "lamda should be a positive number",
    );
    value_check(
        &ops::gt(&gamma, &int(0)),
        "gamma should be a positive number",
    );
    raw(C::GammaProcess, vec![symbol_converter(sym), lamda, gamma])
}

/// `TransitionMatrixOf(process, matrix)` or `GeneratorMatrixOf(...)`.
pub(crate) fn matrix_of(cls: C, process: &Obj, matrix: &Obj) -> Expr {
    let wanted = if cls == C::GeneratorMatrixOf {
        C::ContinuousMarkovChain
    } else {
        C::DiscreteMarkovChain
    };
    match process {
        Obj::Expr(p) if p.is_cls(wanted) => raw(cls, vec![p.clone(), matrix_checks(matrix)]),
        _ => raise(
            ErrorKind::ValueError,
            "Currently only one kind of Markov chain supports this.",
        ),
    }
}

/// `StochasticStateSpaceOf(process, state_space)`.
pub(crate) fn state_space_of(process: &Obj, state_space: &Obj) -> Expr {
    match process {
        Obj::Expr(p) if is_markov_chain(p) => {
            let states = state_converter(state_space);
            let index = sets::range::new(&[state_count(&states)]);
            raw(C::StochasticStateSpaceOf, vec![p.clone(), index])
        }
        _ => raise(
            ErrorKind::ValueError,
            "Currently only DiscreteMarkovChain and ContinuousMarkovChain support \
             StochasticStateSpaceOf.",
        ),
    }
}

/// `StochasticPSpace(sym, process, distribution=None)`.
pub(crate) fn stochastic_pspace(sym: &Expr, process: &Expr, distribution: Option<Expr>) -> Expr {
    if !process.is_a(Tag::StochasticProcess) {
        type_error("`process` must be an instance of StochasticProcess.");
    }
    raw(
        C::StochasticPSpace,
        vec![
            sym.clone(),
            process.clone(),
            distribution.unwrap_or_else(empty_distribution),
        ],
    )
}

// ===========================================================================
// the properties of a process
// ===========================================================================

pub(crate) fn is_markov_chain(e: &Expr) -> bool {
    matches!(e.cls(), C::DiscreteMarkovChain | C::ContinuousMarkovChain)
}

fn nonnegative_reals() -> Expr {
    sets::interval_with(&s::zero(), &s::infinity(), false, false)
}

/// `process.index_set`.
pub(crate) fn index_set(p: &Expr) -> Expr {
    match p.cls() {
        C::DiscreteMarkovChain | C::BernoulliProcess => sets::naturals0(),
        _ if p.is_a(Tag::CountingProcess) => nonnegative_reals(),
        _ => sets::reals(),
    }
}

/// `process.state_space`.
pub(crate) fn state_space(p: &Expr) -> Expr {
    match p.cls() {
        C::BernoulliProcess => sets::finite_set(vec![p.arg(2).clone(), p.arg(3).clone()]),
        C::PoissonProcess => sets::naturals0(),
        C::WienerProcess => sets::reals(),
        C::GammaProcess => nonnegative_reals(),
        _ => {
            let states = p.arg(1);
            match states.cls() {
                C::FiniteSet | C::EmptySet | C::Range => states.clone(),
                C::Tuple => sets::finite_set(states.args().to_vec()),
                _ => raise(ErrorKind::AssertionError, "the state space of a process"),
            }
        }
    }
}

/// `process.number_of_states`.
pub(crate) fn number_of_states(p: &Expr) -> Expr {
    mx::shape(p.arg(2)).0
}

/// `process.index_of`, set by `__new__`.
pub(crate) fn index_of(p: &Expr) -> PyDict<Expr, Expr> {
    let mut d = PyDict::new();
    if number_of_states(p).is_Integer() {
        let states = if p.is_cls(C::DiscreteMarkovChain) {
            p.arg(1).clone()
        } else {
            state_space(p)
        };
        for (i, state) in state_items(&states).into_iter().enumerate() {
            d.insert(state, int(i as i64));
        }
    }
    d
}

/// `list(states)` of a Tuple, FiniteSet or Range.
fn state_items(states: &Expr) -> Vec<Expr> {
    if states.is_cls(C::Tuple) {
        states.args().to_vec()
    } else {
        set_iter::list(states)
    }
}

/// `process.distribution(key)`; `key` `None` for the deprecated call without
/// one.
pub(crate) fn distribution(p: &Expr, at: Option<&Expr>) -> Expr {
    let time = |k: &Expr| {
        if is_indexed_symbol(k) {
            crate::ctx::warn_deprecated();
            key(k)
        } else {
            k.clone()
        }
    };
    let needed = || at.unwrap_or_else(|| type_error("distribution() misses its argument 'key'"));
    match p.cls() {
        C::BernoulliProcess => match at {
            None => {
                crate::ctx::warn_deprecated();
                raw(C::BernoulliDistribution, vec![p.arg(1).clone()])
            }
            Some(_) => bernoulli_distribution(p.arg(1), p.arg(2), p.arg(3)),
        },
        C::PoissonProcess => raw(
            C::PoissonDistribution,
            vec![ops::mul(p.arg(1), &time(needed()))],
        ),
        C::WienerProcess => raw(
            C::NormalDistribution,
            vec![s::zero(), sqrt(&time(needed()))],
        ),
        C::GammaProcess => raw(
            C::GammaDistribution,
            vec![
                ops::mul(p.arg(2), &time(needed())),
                ops::div(&s::one(), p.arg(1)),
            ],
        ),
        _ => empty_distribution(),
    }
}

/// `process.density(x)`.
pub(crate) fn density(p: &Expr, x: &Expr) -> Expr {
    match p.cls() {
        C::BernoulliProcess => piecewise(vec![
            (p.arg(1).clone(), eq(x, p.arg(2))),
            (ops::sub(&int(1), p.arg(1)), eq(x, p.arg(3))),
            (s::zero(), s::true_()),
        ]),
        C::PoissonProcess => {
            let lt = ops::mul(p.arg(1), &key(x));
            let a = ops::div(&ops::pow(&lt, x), &f1(C::Factorial, x));
            ops::mul(&a, &exp(&ops::neg(&lt)))
        }
        C::WienerProcess => {
            let num = exp(&ops::div(
                &ops::neg(&ops::pow(x, &int(2))),
                &ops::mul(&int(2), &key(x)),
            ));
            let two_pi = ops::mul(&int(2), &s::pi());
            ops::div(&num, &ops::mul(&sqrt(&two_pi), &sqrt(&key(x))))
        }
        C::GammaProcess => {
            let k = ops::mul(p.arg(2), &key(x));
            let theta = ops::div(&int(1), p.arg(1));
            let num = ops::mul(
                &ops::pow(x, &ops::sub(&k, &int(1))),
                &exp(&ops::div(&ops::neg(x), &theta)),
            );
            let den = ops::mul(&f1(C::Gamma, &k), &ops::pow(&theta, &k));
            ops::div(&num, &den)
        }
        _ => raw(C::Density, vec![]),
    }
}

/// `process.simple_rv(rv)`: the plain random variable with the same
/// distribution.
pub(crate) fn simple_rv(p: &Expr, rv: &Expr) -> Expr {
    // rv.name
    let name = crate::printing::str::sstr(rv.arg(0));
    let space = match p.cls() {
        C::BernoulliProcess => C::SingleFinitePSpace,
        C::PoissonProcess => C::SingleDiscretePSpace,
        C::WienerProcess | C::GammaProcess => C::SingleContinuousPSpace,
        _ => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'simple_rv'", p.class_name()),
        ),
    };
    plain_rv(space, &name, &distribution(p, Some(&key(rv))))
}

/// `time not in self.index_set`, as the two indexing methods check it.
fn check_time(p: &Expr, time: &Expr) {
    if !time.is_symbol() && !sets::is_in(time, &index_set(p)) {
        raise(ErrorKind::IndexError, "not in the index set");
    }
}

/// `process[time]`.
pub(crate) fn getitem(p: &Expr, time: &Expr) -> Expr {
    if !p.is_a(Tag::DiscreteTimeStochasticProcess) {
        raise(
            ErrorKind::NotImplementedError,
            "Use () for indexing continuous time stochastic process.",
        );
    }
    check_time(p, time);
    let idx = indexed(p.arg(0), time);
    let space = stochastic_pspace(p.arg(0), p, Some(distribution(p, Some(time))));
    random_indexed_symbol(&idx, &space)
}

/// `Function(sym)(time)`, with the symbol's name and assumptions.
fn function_of_symbol(sym: &Expr, time: &Expr) -> Expr {
    let f = functions::application::undefined_function_from_symbol(sym, &[], None);
    functions::call_undefined(&f, vec![time.clone()])
}

/// `process(time)`.
pub(crate) fn call(p: &Expr, time: &Expr) -> Expr {
    if !p.is_a(Tag::ContinuousTimeStochasticProcess) {
        raise(
            ErrorKind::NotImplementedError,
            "Use [] for indexing discrete time stochastic process.",
        );
    }
    check_time(p, time);
    // Function(self.symbol): its name and assumptions are the symbol's
    let func = function_of_symbol(p.arg(0), time);
    let space = stochastic_pspace(p.arg(0), p, Some(distribution(p, Some(time))));
    random_indexed_symbol(&func, &space)
}

/// `process.joint_distribution(*args)`.
pub(crate) fn joint_distribution(p: &Expr, args: &[Expr]) -> Expr {
    let args: Vec<Expr> = args
        .iter()
        .map(|a| {
            if a.is_Number() {
                if sets::is_subset(&index_set(p), &sets::integers()) == Some(true) {
                    getitem(p, a)
                } else {
                    call(p, a)
                }
            } else if is_indexed_symbol(a) {
                a.clone()
            } else {
                raise(
                    ErrorKind::ValueError,
                    "Expected a RandomIndexedSymbol or key",
                )
            }
        })
        .collect();
    let Some(first) = args.first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    let first_space = pspace_of(first);
    if *first_space.arg(2) == empty_distribution() {
        return super::joint::joint_distribution(C::JointDistribution, args);
    }
    let density = mul_from(
        args.iter()
            .map(|a| density(pspace_of(a).arg(1), a))
            .collect(),
    );
    let density = functions::lambda::lambda(&crate::containers::tuple(args), &density);
    super::joint::joint_distribution(C::JointDistributionHandmade, vec![density])
}

// ===========================================================================
// queries
// ===========================================================================

/// `StochasticPSpace.probability(condition, given_condition, evaluate)`.
pub(crate) fn probability(
    ps: &Expr,
    condition: &Expr,
    given_condition: Option<&Expr>,
    evaluate: bool,
) -> Expr {
    process_probability(ps.arg(1), condition, given_condition, evaluate)
}

/// `StochasticPSpace.compute_expectation(expr, condition)`.
pub(crate) fn compute_expectation(ps: &Expr, expr: &Expr, condition: Option<&Expr>) -> Expr {
    process_expectation(ps.arg(1), expr, condition, true)
}

/// `process.probability(condition, given_condition, evaluate)`.
pub(crate) fn process_probability(
    p: &Expr,
    condition: &Expr,
    given_condition: Option<&Expr>,
    evaluate: bool,
) -> Expr {
    if p.is_a(Tag::MarkovProcess) {
        markov_probability(p, condition, given_condition, evaluate)
    } else if p.is_cls(C::BernoulliProcess) {
        substitute_probability(condition, given_condition, evaluate)
    } else if p.is_a(Tag::CountingProcess) {
        counting_probability(condition, given_condition, evaluate)
    } else {
        raise(ErrorKind::NotImplementedError, "")
    }
}

/// `process.expectation(expr, condition, evaluate)`.
pub(crate) fn process_expectation(
    p: &Expr,
    expr: &Expr,
    condition: Option<&Expr>,
    evaluate: bool,
) -> Expr {
    if p.is_a(Tag::MarkovProcess) {
        markov_expectation(p, expr, condition, evaluate)
    } else if p.is_cls(C::BernoulliProcess) {
        substitute_expectation(expr, condition, evaluate)
    } else if p.is_a(Tag::CountingProcess) {
        counting_expectation(expr, condition, evaluate)
    } else {
        raise(
            ErrorKind::NotImplementedError,
            "Abstract method for expectation queries.",
        )
    }
}

// ---------------------------------------------------------------------------
// MarkovProcess

fn is_matrix_of(e: &Expr) -> bool {
    matches!(e.cls(), C::TransitionMatrixOf | C::GeneratorMatrixOf)
}

/// `self._extract_information(given_condition)`.
fn extract_information(p: &Expr, given: Option<&Expr>) -> (Expr, Expr, Option<Expr>) {
    if p.is_cls(C::MarkovProcess) {
        let conditions = match given {
            Some(g) if g.is_cls(C::And) => g.args(),
            Some(g) => std::slice::from_ref(g),
            None => &[],
        };
        if conditions.iter().any(is_matrix_of)
            && conditions
                .iter()
                .any(|g| g.is_cls(C::StochasticStateSpaceOf))
        {
            not_ported("a bare MarkovProcess given its matrix and states");
        }
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'trans_probs'",
        );
    }
    let mut trans_probs = p.arg(2).clone();
    let mut state_index = p.arg(1).clone();
    let mut given = given.cloned();
    if let Some(g) = given.clone().filter(|g| g.is_cls(C::And)) {
        let mut rest = s::true_();
        for gc in g.args() {
            if is_matrix_of(gc) {
                trans_probs = gc.arg(1).clone();
            }
            if gc.is_cls(C::StochasticStateSpaceOf) {
                state_index = gc.arg(1).clone();
            }
            if gc.is_a(Tag::Relational) {
                rest = ops::bitand(&rest, gc);
            }
        }
        given = Some(rest);
    }
    if let Some(g) = given.clone() {
        if is_matrix_of(&g) {
            trans_probs = g.arg(1).clone();
            given = Some(s::true_());
        }
        if g.is_cls(C::StochasticStateSpaceOf) {
            state_index = g.arg(1).clone();
            given = Some(s::true_());
        }
    }
    (trans_probs, state_index, given)
}

/// `self._check_trans_probs(trans_probs, row_sum)`.
fn check_trans_probs(trans_probs: &Expr, row_sum: i64) {
    if mx::is_matrix_symbol(trans_probs) {
        return;
    }
    for row in mx::tolist(trans_probs) {
        if ops::sub(&sum_or_zero(row), &int(row_sum)) != s::zero() {
            raise(
                ErrorKind::ValueError,
                format!("Values in a row must sum to {row_sum}."),
            );
        }
    }
}

/// `FiniteSet(*range(n))`.
fn first_integers(n: &Expr) -> Expr {
    let Some(n) = n.as_int().and_then(Int::as_i64) else {
        type_error("the size of the matrix cannot be interpreted as an integer")
    };
    sets::finite_set((0..n).map(int).collect())
}

/// `self._work_out_state_index(state_index, given_condition, trans_probs)`.
fn work_out_state_index(p: &Expr, state_index: Expr, given: &Expr, trans_probs: &Expr) -> Expr {
    let mut state_index = state_index;
    let rand_var: Vec<Expr> = atoms(given, &[Pattern::Tag(Tag::RandomSymbol)])
        .into_iter()
        .filter(|a| !is_indexed_symbol(a))
        .collect();
    if let [rv] = rand_var.as_slice() {
        let dist = rv::distribution(pspace_of(rv))
            .unwrap_or_else(|| not_ported("the set of this probability space"));
        state_index = rv::distribution_ops(&dist).set(&dist);
    }
    let n = mx::shape(trans_probs).0;
    if number_of_states(p).is_Integer() {
        let len = if state_index.is_cls(C::Tuple) {
            Expr::integer(state_index.args().len() as i64)
        } else {
            Expr::integer(set_iter::len(&state_index))
        };
        if len != n {
            raise(
                ErrorKind::ValueError,
                "state space is not compatible with the transition probabilities.",
            );
        }
    }
    if !n.is_a(Tag::Symbol) {
        state_index = first_integers(&n);
    }
    state_index
}

/// What `self._preprocess(given_condition, evaluate)` returns when the
/// information is sufficient, and else the given condition it returns.
struct Pre {
    mat: Expr,
    state_index: Expr,
    given: Expr,
}

fn preprocess(p: &Expr, given: Option<&Expr>, evaluate: bool) -> Result<Pre, Option<Expr>> {
    if !evaluate {
        return Err(None);
    }
    let (mat, state_index, given) = extract_information(p, given);
    let Some(given) = given else { return Err(None) };
    check_trans_probs(&mat, i64::from(p.is_cls(C::DiscreteMarkovChain)));
    let state_index = work_out_state_index(p, state_index, &given, &mat);
    Ok(Pre {
        mat,
        state_index,
        given,
    })
}

/// `self.replace_with_index(condition)`.
fn replace_with_index(p: &Expr, condition: &Expr) -> Expr {
    if !condition.is_a(Tag::Relational) {
        return condition.clone();
    }
    let (mut l, mut r) = (lhs(condition), rhs(condition));
    if !is_indexed_symbol(&l) {
        std::mem::swap(&mut l, &mut r);
    }
    let d = index_of(p);
    let at = |e: &Expr| d.get(e).unwrap_or(e).clone();
    new_rel(condition.cls(), &at(&l), &at(&r))
}

/// `self.transition_probabilities(gen_mat)` of a `ContinuousMarkovChain`.
pub(crate) fn transition_function(gen_mat: Option<&Expr>) -> Option<Expr> {
    let gen_mat = gen_mat?;
    let t = dummy(Some("t"), &[]);
    let body = if mx::is_explicit(gen_mat) && mx::is_diagonalizable(gen_mat) {
        // Q*exp(t*D)*Q.inv()
        let (q, d) = mx::diagonalize(gen_mat);
        let e = mx::exp(&mx::mul(&t, &d));
        mx::mul(&mx::mul(&q, &e), &mx::inv(&q))
    } else {
        mx::exp(&mx::mul(&t, gen_mat))
    };
    Some(functions::lambda::lambda(&t, &body))
}

/// The one item of `list(expr.atoms(RandomIndexedSymbol))` that SymPy takes
/// the first of.
fn first_of(rvs: &[Expr]) -> &Expr {
    if rvs.len() > 1 {
        not_ported("a query that depends on the order of a set of random symbols");
    }
    &rvs[0]
}

/// `MarkovProcess.probability`.
fn markov_probability(
    p: &Expr,
    condition: &Expr,
    given_condition: Option<&Expr>,
    evaluate: bool,
) -> Expr {
    let pre = preprocess(p, given_condition, evaluate);
    let rv = indexed_symbols(condition);
    let symbolic = rv.iter().any(|r| key(r).is_symbol());
    let Pre {
        mat,
        state_index,
        given: new_given,
    } = match pre {
        Ok(pre) => pre,
        Err(given) => return probability_node(condition, given.as_ref()),
    };
    let discrete = p.is_cls(C::DiscreteMarkovChain);
    let trans_probs = if discrete {
        mat.clone()
    } else {
        transition_function(Some(&mat)).expect("a generator matrix")
    };
    let mut condition = replace_with_index(p, condition);
    let given_condition = given_condition.map(|g| replace_with_index(p, g));
    let new_given = replace_with_index(p, &new_given);
    let prob_of = |c: &Expr, g: &Expr| markov_probability(p, c, Some(g), true);

    if condition.is_a(Tag::Relational) {
        let gcs: Vec<Expr> = if new_given.is_cls(C::And) {
            new_given.args().to_vec()
        } else {
            vec![new_given.clone()]
        };
        let min_key_rv = indexed_symbols(&new_given);
        if min_key_rv.is_empty() {
            return probability_node(&condition, None);
        }
        let min_key_rv = first_of(&min_key_rv).clone();
        for r in &rv {
            let (m, k) = (key(&min_key_rv), key(r));
            if m.is_symbol() || k.is_symbol() {
                continue;
            }
            if ops::gt(&m, &k).truthy() {
                return probability_node(&condition, None);
            }
        }
        if symbolic {
            return symbolic_probability(p, &condition, &new_given, &rv, &min_key_rv);
        }
        if rv.len() > 1 {
            return two_times(p, &mut condition, &new_given, &prob_of);
        }
        let Some(rv) = rv.first() else {
            raise(ErrorKind::IndexError, "list index out of range")
        };
        let mut states = as_set(&condition);
        let mut prob: PyDict<Expr, Expr> = PyDict::new();
        let mut gstate: Option<Expr> = None;
        for gc in &gcs {
            if !has(gc, &[Pattern::Expr(min_key_rv.clone())]) {
                continue;
            }
            if has(gc, &[Pattern::Class(C::Probability)]) {
                let (value, gp) = if lhs(gc).is_cls(C::Probability) {
                    (rhs(gc), lhs(gc))
                } else {
                    (lhs(gc), rhs(gc))
                };
                let gset = sets::intersection(vec![as_set(gp.arg(0)), state_index.clone()]);
                gstate = Some(first_item(&gset));
                prob.insert(gset, value);
            } else {
                gstate = Some(if is_indexed_symbol(&lhs(gc)) {
                    rhs(gc)
                } else {
                    // (gc.rhs.key is read first)
                    key(&rhs(gc));
                    lhs(gc)
                });
            }
        }
        let times = index_set(p);
        if !(sets::is_in(&key(rv), &times) && sets::is_in(&key(&min_key_rv), &times)) {
            raise(
                ErrorKind::IndexError,
                "The timestamps of the process are not in it's index set.",
            );
        }
        if !number_of_states(p).is_a(Tag::Symbol) {
            states = sets::intersection(vec![states, state_index.clone()]);
        }
        let given_state = gstate
            .clone()
            .unwrap_or_else(|| not_ported("a Markov query without a given state"));
        let all = sets::union(vec![states.clone(), sets::finite_set(vec![given_state])]);
        for state in set_iter::list(&all) {
            // (`Ge(state, n) is True` never holds: Ge gives S.true)
            if !state.is_Integer() {
                raise(
                    ErrorKind::IndexError,
                    "No information is available for the state in the transition probabilities.",
                );
            }
        }
        let mut gprob = s::one();
        if !prob.is_empty() {
            let gstates = sets::union(prob.keys().cloned().collect());
            let n = set_iter::len(&gstates);
            if n == Int::ONE {
                gstate = Some(first_item(&gstates));
                gprob = prob.values().next().expect("not empty").clone();
                prob.insert(gstates, gprob.clone());
            } else if n == &set_iter::len(&state_index) - &Int::ONE {
                let rest = sets::complement(&state_index, &gstates);
                gstate = Some(first_item(&rest));
                gprob = ops::sub(&s::one(), &sum_or_zero(prob.values().cloned()));
                prob.insert(rest, gprob.clone());
            } else {
                raise(ErrorKind::ValueError, "Conflicting information.");
            }
        }
        let gstate = gstate.expect("checked above");
        if min_key_rv == *rv {
            let v = py_sum(set_iter::list(&states).into_iter().map(|state| {
                let one = sets::finite_set(vec![state]);
                prob.get(&one)
                    .unwrap_or_else(|| raise(ErrorKind::KeyError, "a state"))
                    .clone()
            }));
            return v.unwrap_or_else(|| not_ported("a probability that is Python's 0"));
        }
        let span = ops::sub(&key(rv), &key(&min_key_rv));
        // (computed for each state in SymPy: not at all for no state)
        let mut power: Option<Expr> = None;
        let items: Vec<Expr> = set_iter::list(&states)
            .into_iter()
            .map(|state| {
                let m = power.get_or_insert_with(|| {
                    if discrete {
                        mx::pow(&trans_probs, &span)
                    } else {
                        functions::lambda::call(&trans_probs, std::slice::from_ref(&span))
                    }
                });
                mx::item(m, &gstate, &state)
            })
            .collect();
        return ops::mul(&gprob, &sum_or_zero(items));
    }

    if condition.is_cls(C::Not) {
        let inner = markov_probability(p, condition.arg(0), given_condition.as_ref(), evaluate);
        return ops::sub(&s::one(), &inner);
    }
    if condition.is_cls(C::And) {
        return markov_and(
            p,
            &condition,
            given_condition.as_ref(),
            evaluate,
            &mat,
            &state_index,
        );
    }
    if condition.is_cls(C::Or) {
        return sum_or_zero(
            condition
                .args()
                .iter()
                .map(|e| markov_probability(p, e, given_condition.as_ref(), evaluate)),
        );
    }
    raise(
        ErrorKind::NotImplementedError,
        "Mechanism for handling these queries hasn't been implemented yet.",
    )
}

/// `list(set_)[0]`.
fn first_item(set_: &Expr) -> Expr {
    set_iter::list(set_)
        .into_iter()
        .next()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// The branch of `MarkovProcess.probability` for a relation between the
/// states at two times.
fn two_times(
    p: &Expr,
    condition: &mut Expr,
    new_given: &Expr,
    prob_of: &dyn Fn(&Expr, &Expr) -> Expr,
) -> Expr {
    let (mut a, mut b) = (lhs(condition), rhs(condition));
    if ops::lt(&key(&a), &key(&b)).truthy() {
        std::mem::swap(&mut a, &mut b);
        let flipped = match condition.cls() {
            C::StrictGreaterThan => Some(C::StrictLessThan),
            C::StrictLessThan => Some(C::StrictGreaterThan),
            C::GreaterThan => Some(C::LessThan),
            C::LessThan => Some(C::GreaterThan),
            _ => None,
        };
        if let Some(cls) = flipped {
            *condition = new_rel(cls, &lhs(condition), &rhs(condition));
        }
    }
    let n = set_iter::len(&state_space(p))
        .as_i64()
        .unwrap_or_else(|| not_ported("that many states"));
    let one = s::one();
    let step = |i: i64, j: i64| {
        ops::mul(
            &prob_of(&eq(&a, &int(i)), &eq(&b, &int(j))),
            &prob_of(&eq(&b, &int(j)), new_given),
        )
    };
    let mut total = s::zero();
    if matches!(condition.cls(), C::Equality | C::Unequality) {
        for i in 0..n {
            total = ops::add(&total, &step(i, i));
        }
        return if is_eq_class(condition) {
            total
        } else {
            ops::sub(&one, &total)
        };
    }
    let upper = i64::from(matches!(
        condition.cls(),
        C::GreaterThan | C::StrictLessThan
    ));
    let greater = matches!(condition.cls(), C::GreaterThan | C::StrictGreaterThan);
    for i in 0..n {
        if i <= n / 2 {
            for j in 0..i + upper {
                total = ops::add(&total, &step(i, j));
            }
        } else {
            total = ops::add(&total, &prob_of(&eq(&a, &int(i)), new_given));
            for j in i + upper..n {
                total = ops::sub(&total, &step(i, j));
            }
        }
    }
    if greater {
        total
    } else {
        ops::sub(&one, &total)
    }
}

/// The `And` branch of `MarkovProcess.probability`.
fn markov_and(
    p: &Expr,
    condition: &Expr,
    given: Option<&Expr>,
    evaluate: bool,
    mat: &Expr,
    state_index: &Expr,
) -> Expr {
    let mut compute_later = Vec::new();
    let mut state2cond: PyDict<Expr, Expr> = PyDict::new();
    for e in condition.args() {
        if e.is_a(Tag::Relational) {
            let rvs = indexed_symbols(e);
            if rvs.is_empty() {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            let c = state2cond.setdefault_with(first_of(&rvs).clone(), s::true_);
            *c = ops::bitand(c, e);
        } else {
            compute_later.push(e.clone());
        }
    }
    let mut ris: Vec<Expr> = state2cond.keys().cloned().collect();
    for ri in &ris {
        let cset = sets::intersection(vec![
            as_set(state2cond.get(ri).expect("a key")),
            state_index.clone(),
        ]);
        if set_iter::len(&cset).is_zero() {
            return s::zero();
        }
        let c = sets::as_relational(&cset, std::slice::from_ref(ri));
        state2cond.insert(ri.clone(), c);
    }
    py_sort_by(&mut ris, |a, b| ops::lt(&key(a), &key(b)).truthy());
    let cond_of = |ri: &Expr| state2cond.get(ri).expect("a key").clone();
    let Some(first) = ris.first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    let mut prod = markov_probability(p, &cond_of(first), given, evaluate);
    for w in ris.windows(2) {
        let (prev, ri) = (cond_of(&w[0]), cond_of(&w[1]));
        if !is_eq_class(&ri) {
            raise(
                ErrorKind::ValueError,
                "The process is in multiple states, unable to determine the probability.",
            );
        }
        let g = ops::bitand(&prev, &matrix_information(p, mat));
        let g = ops::bitand(
            &g,
            &state_space_of(&Obj::Expr(p.clone()), &Obj::Expr(state_index.clone())),
        );
        prod = ops::mul(&prod, &markov_probability(p, &ri, Some(&g), evaluate));
    }
    for e in &compute_later {
        prod = ops::mul(&prod, &markov_probability(p, e, given, evaluate));
    }
    prod
}

/// `TransitionMatrixOf(self, mat)` or `GeneratorMatrixOf(self, mat)`.
fn matrix_information(p: &Expr, mat: &Expr) -> Expr {
    let cls = if p.is_cls(C::DiscreteMarkovChain) {
        C::TransitionMatrixOf
    } else {
        C::GeneratorMatrixOf
    };
    matrix_of(cls, &Obj::Expr(p.clone()), &Obj::Expr(mat.clone()))
}

/// `self._symbolic_probability(condition, new_given_condition, rv, min_key_rv)`.
fn symbolic_probability(
    p: &Expr,
    condition: &Expr,
    new_given: &Expr,
    rv: &[Expr],
    min_key_rv: &Expr,
) -> Expr {
    if !new_given.is_a(Tag::Relational) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'lhs'", new_given.class_name()),
        );
    }
    let side = |e: &Expr| {
        if is_indexed_symbol(&lhs(e)) {
            rhs(e)
        } else {
            lhs(e)
        }
    };
    let curr_state = side(new_given);
    let next_state = side(condition);
    let rv = first_of(rv);
    let (k0, k1) = (key(rv), key(min_key_rv));
    let answer = |prob: Expr| {
        piecewise(vec![
            (prob, ops::gt(&k0, &k1)),
            (probability_node(condition, None), s::true_()),
        ])
    };
    if matches!(condition.cls(), C::Equality | C::Unequality) {
        let span = ops::sub(&k0, &k1);
        let m = if p.is_cls(C::DiscreteMarkovChain) {
            mx::pow(p.arg(2), &span)
        } else {
            mx::exp(&mx::mul(p.arg(2), &span))
        };
        let item = mx::item(&m, &curr_state, &next_state);
        return answer(if is_eq_class(condition) {
            item
        } else {
            ops::sub(&int(1), &item)
        });
    }
    let upper = i64::from(!matches!(
        condition.cls(),
        C::GreaterThan | C::StrictLessThan
    ));
    let greater = matches!(condition.cls(), C::GreaterThan | C::StrictGreaterThan);
    let k = dummy(Some("k"), &[]);
    let at_k = if is_indexed_symbol(&lhs(condition)) {
        eq(&lhs(condition), &k)
    } else {
        eq(&rhs(condition), &k)
    };
    let inner = markov_probability(p, &at_k, Some(new_given), true);
    let total = sum(
        &inner,
        &[Limit::Seq(vec![
            Some(k),
            Some(ops::add(&next_state, &int(upper))),
            Some(sets::sup(&state_space(p))),
        ])],
    );
    // (Probability(condition) is of the new condition here)
    let prob = if greater {
        total
    } else {
        ops::sub(&int(1), &total)
    };
    piecewise(vec![
        (prob, ops::gt(&k0, &k1)),
        (probability_node(&at_k, None), s::true_()),
    ])
}

/// `MarkovProcess.expectation`.
fn markov_expectation(p: &Expr, expr: &Expr, condition: Option<&Expr>, evaluate: bool) -> Expr {
    let Pre {
        mat,
        state_index,
        given: condition,
    } = match preprocess(p, condition, evaluate) {
        Ok(pre) => pre,
        Err(c) => return expectation_node(expr, c.as_ref()),
    };
    let rvs = random_atoms(expr);
    if expr.is_a(Tag::Expr) && is_eq_class(&condition) && rvs.len() == 1 {
        let condition = replace_with_index(p, &condition);
        let rv = &rvs[0];
        // (an evaluated relation has no lhs)
        if !condition.is_a(Tag::Relational) {
            raise(ErrorKind::AttributeError, "no attribute 'lhs'");
        }
        let (mut l, mut r) = (lhs(&condition), rhs(&condition));
        if !is_indexed_symbol(&l) {
            std::mem::swap(&mut l, &mut r);
        }
        if !sets::is_in(&r, &state_index) {
            raise(
                ErrorKind::ValueError,
                "the state is not in the state space.",
            );
        }
        if ops::lt(&key(rv), &key(&l)).truthy() {
            raise(ErrorKind::ValueError, "Incorrect given condition is given");
        }
        let cond = ops::bitand(&condition, &matrix_information(p, &mat));
        let cond = ops::bitand(
            &cond,
            &state_space_of(&Obj::Expr(p.clone()), &Obj::Expr(state_index.clone())),
        );
        let names = p.arg(1);
        return sum_or_zero(set_iter::list(&state_index).into_iter().map(|st| {
            let pr = markov_probability(p, &eq(rv, &st), Some(&cond), true);
            let i = st.as_int().expect("an index");
            let name = if names.is_cls(C::Tuple) {
                crate::containers::tuple_item(names, i.as_i64().expect("small"))
            } else {
                sets::range::item(names, i)
            };
            ops::mul(&pr, &expr.subs(rv, &name))
        }));
    }
    raise(
        ErrorKind::NotImplementedError,
        "Mechanism for handling these queries hasn't been implemented yet.",
    )
}

// ---------------------------------------------------------------------------
// _SubstituteRV

/// `expr.subs({X(t): simple random variable, ...})`.
fn swap_simple(expr: &Expr) -> Expr {
    let swap: Vec<(Expr, Expr)> = indexed_symbols(expr)
        .into_iter()
        .map(|rv| {
            let simple = simple_rv(pspace_of(&rv).arg(1), &rv);
            (rv, simple)
        })
        .collect();
    if swap.is_empty() {
        return expr.clone();
    }
    basic::subs(expr, SubsArgs::Unordered(swap), false)
}

fn given(expr: &Expr, condition: &Expr) -> Expr {
    rv::given(expr, Some(condition), &Kwargs::default()).expr()
}

fn space_expectation(space: &Expr, expr: &Expr, evaluate: bool) -> Expr {
    rv::compute_expectation(space, expr, None, Some(evaluate), &Kwargs::default())
}

/// `_SubstituteRV._expectation(expr, condition, evaluate)`.
fn substitute_expectation(expr: &Expr, condition: Option<&Expr>, evaluate: bool) -> Expr {
    let mut new_expr = swap_simple(expr);
    let new_condition = condition.map(swap_simple);
    if !is_random(&new_expr) {
        return new_expr;
    }
    let space = pspace(&new_expr);
    if let Some(c) = &new_condition {
        new_expr = match rv::given(&new_expr, Some(c), &Kwargs::default()) {
            rv::Given::Expr(e) => e,
            rv::Given::Bool(_) => raise(
                ErrorKind::AttributeError,
                "'bool' object has no attribute 'is_Add'",
            ),
        };
    }
    if new_expr.is_Add() {
        return add_from(
            new_expr
                .args()
                .iter()
                .map(|a| space_expectation(&space, a, evaluate))
                .collect(),
        );
    }
    space_expectation(&space, &new_expr, evaluate)
}

fn is_py_false(e: &Expr) -> bool {
    crate::logic::boolalg::eq_py_bool(e, false)
}

/// `_SubstituteRV._probability(condition, given_condition, evaluate)`.
fn substitute_probability(condition: &Expr, given_cond: Option<&Expr>, evaluate: bool) -> Expr {
    let condition = swap_simple(condition);
    let given_cond = given_cond.map(swap_simple);
    let not_a_relation = || -> ! {
        raise(
            ErrorKind::ValueError,
            "not a relational or combination of relationals",
        )
    };
    if let Some(g) = given_cond.as_ref().filter(|g| g.is_a(Tag::RandomSymbol)) {
        let condrv = random_atoms(&condition);
        if condrv.len() == 1 && condrv[0] == *g {
            let p = substitute_probability(&condition, None, true);
            return bernoulli_distribution(&p, &s::zero(), &s::one());
        }
        if condrv.iter().any(|rv| rv::dependent(rv, g)) {
            return probability_node(&condition, Some(g));
        }
        return substitute_probability(&condition, None, true);
    }
    if let Some(g) = &given_cond
        && !is_relational_or_boolean(g)
    {
        not_a_relation();
    }
    if given_cond.as_ref().is_some_and(is_py_false) || is_py_false(&condition) {
        return s::zero();
    }
    if crate::logic::boolalg::eq_py_bool(&condition, true) {
        return s::one();
    }
    if !is_relational_or_boolean(&condition) {
        not_a_relation();
    }
    if let Some(g) = &given_cond {
        return substitute_probability(&given(&condition, g), None, true);
    }
    let result = rv::probability_of(&pspace(&condition), &condition, &Kwargs::default());
    if evaluate {
        result.doit(&Kwargs::default())
    } else {
        result
    }
}

// ---------------------------------------------------------------------------
// CountingProcess

/// `get_timerv_swaps(expr, condition)`.
pub(crate) fn timerv_swaps(expr: &Expr, condition: &Expr) -> (Vec<Expr>, Vec<(Expr, Expr)>) {
    if !is_relational_or_boolean(condition) {
        raise(
            ErrorKind::ValueError,
            "not a relational or combination of relationals",
        );
    }
    let args: Vec<Expr> = if matches!(condition.cls(), C::And | C::Or) {
        condition.args().to_vec()
    } else {
        vec![condition.clone()]
    };
    let mut rv_swap = PyDict::new();
    let mut intervals = Vec::new();
    for sym in indexed_symbols(expr) {
        let k = key(&sym);
        for arg in &args {
            if !(has(arg, &[Pattern::Expr(k.clone())]) && k.is_a(Tag::Symbol)) {
                continue;
            }
            let intv = set_converter(&Obj::Expr(arg.arg(1).clone()));
            let mut diff = ops::sub(&sets::sup(&intv), &sets::inf(&intv));
            if diff.is_cls(C::Infinity) {
                raise(
                    ErrorKind::ValueError,
                    "the variable should have finite bounds",
                );
            } else if diff == s::zero() {
                diff = sets::sup(&intv);
            }
            rv_swap.insert(sym.clone(), sym.subs(&k, &diff));
            intervals.push(intv);
        }
    }
    (
        intervals,
        rv_swap
            .iter()
            .map(|(a, b)| (a.clone(), b.clone()))
            .collect(),
    )
}

/// `len(intervals) == 1 or` they do not overlap.
fn independent_intervals(intervals: &[Expr]) -> bool {
    if intervals.len() == 1 {
        return true;
    }
    intervals.iter().enumerate().all(|(i, a)| {
        intervals[i + 1..]
            .iter()
            .all(|b| sets::intersection(vec![a.clone(), b.clone()]) == s::empty_set())
    })
}

/// `CountingProcess.expectation`.
fn counting_expectation(expr: &Expr, condition: Option<&Expr>, evaluate: bool) -> Expr {
    let mut expr = expr.clone();
    if let Some(condition) = condition {
        let (intervals, rv_swap) = timerv_swaps(&expr, condition);
        if !independent_intervals(&intervals) {
            return expectation_node(&expr, Some(condition));
        }
        if expr.is_Add() {
            return add_from(
                expr.args()
                    .iter()
                    .map(|a| counting_expectation(a, Some(condition), true))
                    .collect(),
            );
        }
        expr = basic::subs(&expr, SubsArgs::Unordered(rv_swap), false);
    }
    substitute_expectation(&expr, None, evaluate)
}

fn process_of(rv: &Expr) -> Expr {
    pspace_of(rv).arg(1).clone()
}

fn first_key(arg: &Expr) -> Expr {
    if arg.args().is_empty() {
        // `x.args[0]` of true
        raise(ErrorKind::IndexError, "tuple index out of range");
    }
    key(arg.arg(0))
}

/// `self._solve_argwith_tworvs(arg)`.
fn solve_argwith_tworvs(arg: &Expr) -> Expr {
    let (a, b) = (arg.arg(0), arg.arg(1));
    let (diff, rv) = if ops::ge(&key(a), &key(b)).truthy() || is_eq_class(arg) {
        (ops::abs(&ops::sub(&key(a), &key(b))), a)
    } else {
        (ops::sub(&key(b), &key(a)), b)
    };
    new_rel(arg.cls(), &call(&process_of(rv), &diff), &int(0))
}

/// `self._solve_numerical(condition, given_condition)`.
fn solve_numerical(condition: &Expr, given_cond: Option<&Expr>) -> Expr {
    let split = |e: &Expr| {
        if e.is_cls(C::And) {
            e.args().to_vec()
        } else {
            vec![e.clone()]
        }
    };
    let cond_args = split(condition);
    let mut args_list = cond_args.clone();
    if let Some(g) = given_cond {
        args_list.extend(split(g));
    }
    py_sort_by(&mut args_list, |a, b| {
        ops::lt(&first_key(a), &first_key(b)).truthy()
    });
    let prob = |c: &Expr| substitute_probability(c, None, true);
    let mut result = Vec::new();
    let first = &args_list[0];
    let both_random = is_random(first.arg(0)) && is_random(first.arg(1));
    if cond_args.contains(first) && !both_random {
        result.push(prob(first));
    }
    if both_random {
        result.push(prob(&solve_argwith_tworvs(first)));
    }
    for w in args_list.windows(2) {
        let (curr, nex) = (&w[0], &w[1]);
        let diff = ops::sub(&first_key(nex), &first_key(curr));
        let process = process_of(curr.arg(0));
        let at = || call(&process, &diff);
        let mut working = state_space(&process);
        if ops::gt(curr.arg(1), nex.arg(1)).truthy() {
            result.push(s::zero());
            break;
        }
        let of_curr = if is_eq_class(curr) {
            sets::interval_with(curr.arg(1), &s::infinity(), true, false)
        } else {
            as_set(curr)
        };
        working = sets::intersection(vec![working, of_curr]);
        let of_next = if is_eq_class(nex) {
            sets::interval_with(&s::negative_infinity(), nex.arg(1), false, false)
        } else {
            as_set(nex)
        };
        working = sets::intersection(vec![working, of_next]);
        if working == s::empty_set() {
            result.push(prob(&eq(&at(), &int(0))));
        } else if sets::is_finite_set(&working) == Some(true) {
            let n = set_iter::len(&working)
                .as_i64()
                .unwrap_or_else(|| not_ported("a set of that size"));
            match (is_eq_class(curr), is_eq_class(nex)) {
                (true, true) => result.push(prob(&eq(&at(), &int(n)))),
                (false, false) => result.push(add_from(
                    (0..n)
                        .map(|x| ops::reflected::mul(&int(n - x), &prob(&eq(&at(), &int(x)))))
                        .collect(),
                )),
                _ => result.push(add_from(
                    (0..n).map(|x| prob(&eq(&at(), &int(x)))).collect(),
                )),
            }
        } else {
            let width = ops::sub(&sets::sup(&working), &sets::inf(&working));
            result.push(prob(&ops::le(&at(), &width)));
        }
    }
    mul_from(result)
}

/// `CountingProcess.probability`.
fn counting_probability(condition: &Expr, given_cond: Option<&Expr>, evaluate: bool) -> Expr {
    let mut condition = condition.clone();
    let split = |e: &Expr| {
        if matches!(e.cls(), C::And | C::Or) {
            e.args().to_vec()
        } else {
            vec![e.clone()]
        }
    };
    let check_numeric = split(&condition).iter().all(|a| {
        let first = a
            .args()
            .first()
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"));
        key(first).is_number()
    });
    if let Some(g) = given_cond {
        let contains = Pattern::Class(C::Contains);
        let given_numeric = !has(g, std::slice::from_ref(&contains));
        if check_numeric && given_numeric {
            let mut res = Vec::new();
            if condition.is_cls(C::Or) {
                res.push(add_from(
                    condition
                        .args()
                        .iter()
                        .map(|a| solve_numerical(a, Some(g)))
                        .collect(),
                ));
            }
            if g.is_cls(C::Or) {
                res.push(add_from(
                    g.args()
                        .iter()
                        .map(|a| solve_numerical(&condition, Some(a)))
                        .collect(),
                ));
            }
            if !res.is_empty() {
                return add_from(res);
            }
            return solve_numerical(&condition, Some(g));
        }
        if !split(g)
            .iter()
            .all(|a| has(a, std::slice::from_ref(&contains)))
        {
            raise(
                ErrorKind::ValueError,
                "If given condition is passed with `Contains`, then please pass the evaluated \
                 condition with its corresponding information in terms of intervals of each time \
                 stamp to be passed in given condition.",
            );
        }
        let (intervals, rv_swap) = timerv_swaps(&condition, g);
        if !independent_intervals(&intervals) {
            return probability_node(&condition, Some(g));
        }
        let each = || {
            condition
                .args()
                .iter()
                .map(|a| counting_probability(a, Some(g), true))
                .collect()
        };
        match condition.cls() {
            C::And => return mul_from(each()),
            C::Or => return add_from(each()),
            _ => {}
        }
        condition = basic::subs(&condition, SubsArgs::Unordered(rv_swap), false);
    }
    if check_numeric {
        return solve_numerical(&condition, None);
    }
    substitute_probability(&condition, None, evaluate)
}

// ---------------------------------------------------------------------------
// PoissonProcess

/// `a + b` for a PoissonProcess `a`.
pub(crate) fn poisson_add(a: &Expr, b: &Expr) -> Expr {
    if !b.is_cls(C::PoissonProcess) {
        raise(
            ErrorKind::ValueError,
            "Only instances of Poisson Process can be merged",
        );
    }
    let name = |p: &Expr| p.arg(0).name().expect("a Symbol").to_string();
    let sym = dummy(Some(&format!("{}{}", name(a), name(b))), &[]);
    let lamda = ops::add(a.arg(1), b.arg(1));
    poisson_process(&Obj::Expr(sym), &Obj::Expr(lamda))
}

/// `process.split(l1, l2)`.
pub(crate) fn poisson_split(p: &Expr, l1: &Expr, l2: &Expr) -> (Expr, Expr) {
    if ops::add(l1, l2) != *p.arg(1) {
        raise(ErrorKind::ValueError, "Sum of l1 and l2 should be lamda");
    }
    let part = |name: &str, l: &Expr| {
        let sym = dummy(Some(name), &[]);
        poisson_process(&Obj::Expr(sym), &Obj::Expr(l.clone()))
    };
    let first = part("l1", l1);
    (first, part("l2", l2))
}

// ===========================================================================
// DiscreteMarkovChain
// ===========================================================================

/// `strongly_connected_components((range(n), E))`: Tarjan's algorithm of
/// `sympy.utilities.iterables`, with `E` in the order given.
fn strongly_connected_components(n: usize, edges: &[(usize, usize)]) -> Vec<Vec<usize>> {
    let mut gmap: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(a, b) in edges {
        gmap[a].push(b);
    }
    let mut lowlink: Vec<Option<usize>> = vec![None; n];
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut call_stack: Vec<(usize, usize)> = Vec::new();
    let mut components = Vec::new();
    for start in 0..n {
        if indices[start].is_some() {
            continue;
        }
        call_stack.push((start, 0));
        indices[start] = Some(stack.len());
        lowlink[start] = Some(stack.len());
        stack.push(start);
        while let Some(&mut (v, ref mut it)) = call_stack.last_mut() {
            if let Some(&w) = gmap[v].get(*it) {
                *it += 1;
                if indices[w].is_none() {
                    indices[w] = Some(stack.len());
                    lowlink[w] = Some(stack.len());
                    stack.push(w);
                    call_stack.push((w, 0));
                } else if stack.contains(&w) {
                    lowlink[v] = lowlink[v].min(indices[w]);
                }
            } else {
                call_stack.pop();
                if let Some(&(parent, _)) = call_stack.last() {
                    lowlink[parent] = lowlink[parent].min(lowlink[v]);
                }
                if lowlink[v] == indices[v] {
                    let at = stack.iter().rposition(|x| *x == v).expect("on the stack");
                    components.push(stack.split_off(at));
                }
            }
        }
    }
    components
}

/// The order CPython iterates `{i for i in items}` in, for small
/// non-negative integers (which hash to themselves).
fn small_int_set(items: impl IntoIterator<Item = usize>) -> Vec<usize> {
    const LINEAR_PROBES: usize = 9;
    fn put(table: &mut [Option<usize>], v: usize) -> bool {
        let mask = table.len() - 1;
        let (mut i, mut perturb) = (v & mask, v);
        loop {
            let probes = if i + LINEAR_PROBES <= mask {
                LINEAR_PROBES
            } else {
                0
            };
            for slot in &mut table[i..=i + probes] {
                match slot {
                    None => {
                        *slot = Some(v);
                        return true;
                    }
                    Some(x) if *x == v => return false,
                    _ => {}
                }
            }
            perturb >>= 5;
            i = (i * 5 + 1 + perturb) & mask;
        }
    }
    let mut table = vec![None; 8];
    let mut used = 0;
    for v in items {
        if put(&mut table, v) {
            used += 1;
            if used * 5 >= (table.len() - 1) * 3 {
                let mut size = 8;
                while size <= used * 4 {
                    size *= 2;
                }
                let mut bigger = vec![None; size];
                for x in table.into_iter().flatten() {
                    put(&mut bigger, x);
                }
                table = bigger;
            }
        }
    }
    table.into_iter().flatten().collect()
}

/// One of the classes `communication_classes` returns.
pub(crate) struct Class {
    pub states: Vec<Expr>,
    pub recurrent: bool,
    pub period: i64,
}

/// `T.tolist()` of a chain whose matrix must not be symbolic.
fn explicit_rows(p: &Expr) -> Vec<Vec<Expr>> {
    let t = p.arg(2);
    if mx::is_matrix_symbol(t) {
        raise(
            ErrorKind::NotImplementedError,
            "Cannot perform the operation with a symbolic matrix.",
        );
    }
    mx::tolist(t)
}

/// `chain.communication_classes()`.
pub(crate) fn communication_classes(p: &Expr) -> Vec<Class> {
    let t = explicit_rows(p);
    let n = t.len();
    let nonzero = |i: usize, j: usize| t[i][j] != s::zero();
    let edges: Vec<(usize, usize)> = (0..n)
        .flat_map(|i| (0..n).map(move |j| (i, j)))
        .filter(|&(i, j)| nonzero(i, j))
        .collect();
    let names = state_items(p.arg(1));
    let mut out = Vec::new();
    for class in strongly_connected_components(n, &edges) {
        let recurrent = class.iter().all(|&i| {
            let row = sum_or_zero(class.iter().map(|&j| t[i][j].clone()));
            ops::sub(&row, &int(1)) == s::zero()
        });
        let mut non_tree: Vec<i64> = Vec::new();
        let mut visited = vec![class[0]];
        let mut newly_visited = vec![class[0]];
        let mut level: PyDict<usize, i64> = PyDict::new();
        level.insert(class[0], 0);
        let mut current_level = 0;
        let mut done = false;
        while !done {
            done = visited.len() == class.len();
            current_level += 1;
            for i in std::mem::take(&mut newly_visited) {
                newly_visited = small_int_set(class.iter().copied().filter(|&j| nonzero(i, j)));
                let (old, new): (Vec<usize>, Vec<usize>) =
                    newly_visited.iter().partition(|j| visited.contains(j));
                for &j in &new {
                    level.insert(j, current_level);
                }
                let at = |j: &usize| *level.get(j).expect("visited");
                for j in &old {
                    non_tree.push(at(&i) - at(j) + 1);
                }
                visited.extend(new);
            }
        }
        non_tree.retain(|v| *v > 0);
        let period = non_tree
            .iter()
            .copied()
            .reduce(|a, b| Int::from(a).gcd(&Int::from(b)).as_i64().expect("small"))
            .unwrap_or(class.len() as i64);
        out.push(Class {
            states: class.iter().map(|&i| names[i].clone()).collect(),
            recurrent,
            period,
        });
    }
    out
}

/// `chain.is_regular()`.
pub(crate) fn is_regular(p: &Expr) -> Expr {
    let classes = communication_classes(p);
    match classes.first() {
        None => s::false_(),
        Some(c) => sets::boolean(classes.len() == 1 && c.period == 1),
    }
}

/// `chain.is_ergodic()`.
pub(crate) fn is_ergodic(p: &Expr) -> Expr {
    sets::boolean(communication_classes(p).len() == 1)
}

/// `chain.is_absorbing_state(state)`.
pub(crate) fn is_absorbing_state(p: &Expr, state: &Expr) -> Option<bool> {
    let t = p.arg(2);
    // (a bool is the index 0 or 1 too)
    let index = state.is_cls(C::BooleanTrue).then(crate::numbers::s::one);
    let index = index.or_else(|| state.is_cls(C::BooleanFalse).then(crate::numbers::s::zero));
    let state = index.as_ref().unwrap_or(state);
    if mx::is_explicit(t) && ops::lt(state, &mx::shape(t).0).truthy() {
        return Some(mx::item(t, state, state).is_cls(C::One));
    }
    None
}

/// `chain.decompose()`: the states, and the matrices A, B and C.
pub(crate) fn decompose(p: &Expr) -> (Vec<Expr>, Expr, Expr, Expr) {
    let t = explicit_rows(p);
    let (mut r_states, mut t_states) = (Vec::new(), Vec::new());
    for c in communication_classes(p) {
        if c.recurrent {
            r_states.extend(c.states);
        } else {
            t_states.extend(c.states);
        }
    }
    let r = r_states.len();
    let states: Vec<Expr> = r_states.into_iter().chain(t_states).collect();
    let index = index_of(p);
    let at: Vec<usize> = states
        .iter()
        .map(|st| {
            let i = index.get(st).expect("a state").as_int().expect("an index");
            i.as_i64().expect("small") as usize
        })
        .collect();
    let block = |rows: &[usize], cols: &[usize]| {
        let flat = rows
            .iter()
            .flat_map(|&i| cols.iter().map(move |&j| (i, j)))
            .map(|(i, j)| t[i][j].clone())
            .collect();
        mx::dense(rows.len(), cols.len(), flat)
    };
    let (rec, tra) = at.split_at(r);
    let (a, b, c) = (block(rec, rec), block(tra, rec), block(tra, tra));
    (states, a, b, c)
}

/// `chain.canonical_form()`.
pub(crate) fn canonical_form(p: &Expr) -> (Vec<Expr>, Expr) {
    let (states, a, b, c) = decompose(p);
    let (a, b, c) = (mx::tolist(&a), mx::tolist(&b), mx::tolist(&c));
    let n = states.len();
    if n == 0 {
        return (states, mx::dense(0, 0, vec![]));
    }
    let mut flat = Vec::new();
    for row in &a {
        flat.extend(row.iter().cloned());
        flat.extend(std::iter::repeat_n(s::zero(), n - row.len()));
    }
    for (left, right) in b.iter().zip(&c) {
        flat.extend(left.iter().chain(right).cloned());
    }
    (states, mx::dense(n, n, flat))
}

/// `chain.is_absorbing_chain()`.
pub(crate) fn is_absorbing_chain(p: &Expr) -> Expr {
    let a = mx::tolist(&decompose(p).1);
    let identity = a.iter().enumerate().all(|(i, row)| {
        row.iter()
            .enumerate()
            .all(|(j, e)| e.is_cls(if i == j { C::One } else { C::Zero }))
    });
    sets::boolean(!a.is_empty() && identity)
}

/// `chain.stationary_distribution(condition_set)`.
pub(crate) fn stationary_distribution(p: &Expr, condition_set: bool) -> Expr {
    let t = p.arg(2);
    let n = number_of_states(p);
    if n == s::zero() {
        return mx::dense(1, 0, vec![]);
    }
    if mx::is_matrix_symbol(t) {
        let wm = mx::matrix_symbol("wm", &int(1), &n);
        let relation = eq(&mx::mul(&wm, t), &wm);
        return if condition_set {
            sets::conditionset::new(&wm, &relation, &sets::universal_set())
        } else {
            functions::lambda::lambda(&crate::containers::tuple(vec![wm, t.clone()]), &relation)
        };
    }
    // a = (T - I).T with its first row replaced by ones; b = (1, 0, ...)
    let rows = mx::tolist(t);
    let size = rows.len();
    let system: Vec<Vec<Expr>> = (0..size)
        .map(|i| {
            let mut row: Vec<Expr> = (0..size)
                .map(|j| {
                    if i == 0 {
                        s::one()
                    } else if i == j {
                        ops::add(&rows[j][i], &s::negative_one())
                    } else {
                        rows[j][i].clone()
                    }
                })
                .collect();
            row.push(if i == 0 { s::one() } else { s::zero() });
            row
        })
        .collect();
    let tau = |_, k| symbol(&format!("tau{k}"));
    mx::dense(1, size, super::deps::linsolve_augmented(&system, &tau))
}

/// `chain.fundamental_matrix()`.
pub(crate) fn fundamental_matrix(p: &Expr) -> Expr {
    let q = decompose(p).3;
    let no_matrix = || -> ! {
        raise(
            ErrorKind::ValueError,
            "The fundamental matrix doesn't exist.",
        )
    };
    let rows = mx::tolist(&q);
    let m = if !rows.is_empty() {
        mx::sub(&mx::eye(rows.len()), &q)
    } else {
        let t = p.arg(2);
        let size = mx::tolist(t).len();
        let w = mx::tolist(&stationary_distribution(p, false)).concat();
        let w = mx::dense(size, size, (0..size).flat_map(|_| w.clone()).collect());
        mx::add(&mx::sub(&mx::eye(size), t), &w)
    };
    if mx::det(&m) == s::zero() {
        no_matrix();
    }
    mx::inv(&m)
}

/// `chain.absorbing_probabilities()`.
pub(crate) fn absorbing_probabilities(p: &Expr) -> Expr {
    let r = decompose(p).2;
    mx::mul(&fundamental_matrix(p), &r)
}

/// `chain.limiting_distribution()` of a `ContinuousMarkovChain`.
pub(crate) fn continuous_limiting_distribution(p: &Expr) -> Expr {
    let g = p.arg(2);
    if mx::is_matrix_symbol(g) {
        let wm = mx::matrix_symbol("wm", &int(1), &mx::shape(g).0);
        let relation = eq(&mx::mul(&wm, g), &wm);
        return functions::lambda::lambda(
            &crate::containers::tuple(vec![wm, g.clone()]),
            &relation,
        );
    }
    // w*G = 0 and sum(w) = 1, with the equations in that order
    let rows = mx::tolist(g);
    let size = rows.len();
    let mut system: Vec<Vec<Expr>> = (0..size)
        .map(|j| {
            let mut row: Vec<Expr> = rows.iter().map(|r| r[j].clone()).collect();
            row.push(s::zero());
            row
        })
        .collect();
    system.push(vec![s::one(); size + 1]);
    let w = |j, _| indexed(&symbol("w"), &int(j as i64));
    mx::dense(1, size, super::deps::linsolve_augmented(&system, &w))
}

/// `cls(*args)` for the classes of this module.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    let objs: Vec<Obj> = args.iter().cloned().map(Obj::Expr).collect();
    new_from(cls, &objs)
}

/// [`new`] with Python objects; `None` for another number of arguments too.
pub(crate) fn new_from(cls: C, args: &[Obj]) -> Option<Expr> {
    Some(match (cls, args) {
        (
            C::StochasticProcess
            | C::DiscreteTimeStochasticProcess
            | C::ContinuousTimeStochasticProcess
            | C::MarkovProcess
            | C::CountingProcess,
            [sym, states @ ..],
        ) if states.len() < 2 => base_process(cls, sym, states.first()),
        (C::RandomIndexedSymbol, [idx, ps @ ..]) if ps.len() < 2 => {
            let idx = sympify_expr(idx);
            if !(idx.is_cls(C::Indexed) || idx.is_a(Tag::Function)) {
                type_error("An Function or Indexed object is expected");
            }
            let ps = ps.first().map_or_else(rv::empty_pspace, sympify_expr);
            random_indexed_symbol(&idx, &ps)
        }
        (C::StochasticPSpace, [sym, process, d @ ..]) if d.len() < 2 => stochastic_pspace(
            &symbol_converter(sym),
            &sympify_expr(process),
            d.first().map(sympify_expr),
        ),
        (C::DiscreteMarkovChain | C::ContinuousMarkovChain, [sym, rest @ ..]) if rest.len() < 3 => {
            markov_chain(cls, sym, rest.first(), rest.get(1))
        }
        (C::BernoulliProcess, [sym, p, rest @ ..]) if rest.len() < 3 => {
            bernoulli_process(sym, p, rest.first(), rest.get(1))
        }
        (C::PoissonProcess, [sym, lamda]) => poisson_process(sym, lamda),
        (C::WienerProcess, [sym]) => wiener_process(sym),
        (C::GammaProcess, [sym, lamda, gamma]) => gamma_process(sym, lamda, gamma),
        (C::TransitionMatrixOf | C::GeneratorMatrixOf, [p, m]) => matrix_of(cls, p, m),
        (C::StochasticStateSpaceOf, [p, states]) => state_space_of(p, states),
        _ => return None,
    })
}
