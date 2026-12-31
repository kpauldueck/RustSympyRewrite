//! `sympy.solvers.ode.single`: the solvers of single ordinary differential
//! equations.
//!
//! SymPy has a class for each method. Here [`Solver`] is an object of any of
//! them: its [`Kind`] is the class, and its [`Attrs`] are the instance's
//! `__dict__`, in the order in which SymPy sets them (the recordings of
//! SymPy's tests compare that too). [`first`], [`nth`] and [`second`] hold
//! the `_matches` and `_get_general_solution` of the classes.

use std::cell::{Ref, RefCell};
use std::rc::Rc;

use rsympy_core::basic::{Pattern, SubsArgs, subs};
use rsympy_core::concrete::{self, Limit};
use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::py::PyDict;
use rsympy_core::symbol::{dummy, wild_with};
use rsympy_core::{ClassId as C, derivative, functions, linear, ops, relational, s};

use super::ode::{expand, iter_numbered_constants};
use crate::deutils::{_preprocess, Key, ode_order};

pub(crate) mod first;
pub(crate) mod nth;
mod objects;
mod second;

pub(crate) use objects::route;
pub use objects::{install, solver_obj};

// ---------------------------------------------------------------------------
// short names for what the ports below write all the time

/// `Wild(name, exclude=exclude)`.
pub(crate) fn wild(name: &str, exclude: &[&Expr]) -> Expr {
    let exclude = exclude.iter().map(|e| Pattern::Expr((*e).clone()));
    wild_with(name, exclude.collect(), vec![], &[])
}

/// `Dummy(name)`.
pub(crate) fn dummy_named(name: &str) -> Expr {
    dummy(Some(name), &[])
}

/// `e.diff((x, n))`.
pub(crate) fn diff_n(e: &Expr, x: &Expr, n: i64) -> Expr {
    derivative::diff(e, &[x.clone(), Expr::integer(n)])
}

/// `Integral(f, x)`.
pub(crate) fn integral(f: &Expr, x: &Expr) -> Expr {
    concrete::integral(f, &[Limit::Expr(x.clone())])
}

/// `Integral(f, (x, None, to))`.
pub(crate) fn integral_to(f: &Expr, x: &Expr, to: &Expr) -> Expr {
    let limit = Limit::Seq(vec![Some(x.clone()), None, Some(to.clone())]);
    concrete::integral(f, &[limit])
}

/// `Eq(lhs, rhs)`.
pub(crate) fn eq(lhs: &Expr, rhs: &Expr) -> Expr {
    relational::equality(lhs, rhs)
}

/// `exp(e)`.
pub(crate) fn exp(e: &Expr) -> Expr {
    functions::exp(e)
}

/// `log(e)`.
pub(crate) fn log(e: &Expr) -> Expr {
    functions::log(e)
}

/// `sqrt(e)`.
pub(crate) fn sqrt(e: &Expr) -> Expr {
    functions::misc::sqrt(e, None)
}

/// `1/e`.
pub(crate) fn inv(e: &Expr) -> Expr {
    s::one() / e
}

/// `e.subs([(old, new), ...])`.
pub(crate) fn subs_seq(e: &Expr, pairs: &[(&Expr, &Expr)]) -> Expr {
    subs(e, SubsArgs::Sequence(own(pairs)), false)
}

/// `e.subs({old: new, ...})`.
pub(crate) fn subs_dict(e: &Expr, pairs: &[(&Expr, &Expr)]) -> Expr {
    subs(e, SubsArgs::Unordered(own(pairs)), false)
}

fn own(pairs: &[(&Expr, &Expr)]) -> Vec<(Expr, Expr)> {
    let own = |(a, b): &(&Expr, &Expr)| ((*a).clone(), (*b).clone());
    pairs.iter().map(own).collect()
}

/// `e.coeff(x)`.
pub(crate) fn coeff(e: &Expr, x: &Expr) -> Expr {
    e.coeff(x, 1, false)
}

/// `match[key]`.
pub(crate) fn get(m: &PyDict<Expr, Expr>, key: &Expr) -> Expr {
    match m.get(key) {
        Some(v) => v.clone(),
        None => raise(ErrorKind::KeyError, key.to_string()),
    }
}

/// `None[...]`.
pub(crate) fn not_subscriptable() -> ! {
    raise(
        ErrorKind::TypeError,
        "'NoneType' object is not subscriptable",
    )
}

/// `bool(e)` of a comparison.
pub(crate) fn decided(e: &Expr) -> bool {
    match e.cls() {
        C::BooleanTrue => true,
        C::BooleanFalse => false,
        _ => raise(
            ErrorKind::TypeError,
            "cannot determine truth value of Relational",
        ),
    }
}

/// The function `func` applied, `func.args[0]`.
pub(crate) fn arg0(func: &Expr) -> Expr {
    func.arg(0).clone()
}

// ---------------------------------------------------------------------------
// attributes

/// `{order: coefficient}`, as `get_linear_coefficients` returns it.
pub type Coeffs = PyDict<i64, Expr>;

/// The value of an attribute.
#[derive(Clone, Debug)]
pub enum Attr {
    None,
    Bool(bool),
    Int(i64),
    Str(&'static str),
    Expr(Expr),
    List(Vec<Expr>),
    Set(Vec<Expr>),
    Coeffs(Coeffs),
    /// A dict from a match, with expressions as keys.
    Wilds(PyDict<Expr, Expr>),
    /// A dict of `separatevars`, with the key [`Symbol('coeff')`] for
    /// `'coeff'`.
    ///
    /// [`Symbol('coeff')`]: super::need_single::coeff_key
    Separated(PyDict<Expr, Expr>),
    /// A dict with some or all keys strings.
    Named(PyDict<Key, Attr>),
    /// A value whose text is not modelled.
    Opaque(&'static str),
}

impl Attr {
    fn opt(e: Option<Expr>) -> Attr {
        e.map_or(Attr::None, Attr::Expr)
    }

    /// The value as an expression (Python ints are Integers here).
    fn expr(&self) -> Expr {
        match self {
            Attr::Expr(e) => e.clone(),
            Attr::Int(i) => Expr::integer(*i),
            a => not_ported(format!("{a:?} as an expression")),
        }
    }
}

/// An instance's `__dict__`.
pub type Attrs = PyDict<&'static str, Attr>;

// ---------------------------------------------------------------------------
// SingleODEProblem

/// `SingleODEProblem(eq, func, sym, prep=True, **kwargs)`.
///
/// The cached properties are computed when they are first asked for.
pub struct SingleODEProblem {
    pub eq: Expr,
    pub func: Expr,
    pub sym: Expr,
    pub prep: bool,
    /// `params['xi']` and `params['eta']`, which are missing unless they
    /// were passed (`classify_ode` always does, if only as `None`).
    pub params: Option<(Option<Expr>, Option<Expr>)>,
    /// `__order`, `__eq_preprocessed`, ...
    cache: RefCell<Attrs>,
}

impl SingleODEProblem {
    /// `SingleODEProblem(eq, func, sym, prep=prep, xi=xi, eta=eta)`, the call
    /// in `classify_ode`.
    pub fn new(
        eq: &Expr,
        func: &Expr,
        sym: &Expr,
        prep: bool,
        xi: Option<&Expr>,
        eta: Option<&Expr>,
    ) -> SingleODEProblem {
        let params = Some((xi.cloned(), eta.cloned()));
        SingleODEProblem::with_params(eq, func, sym, prep, params)
    }

    /// `SingleODEProblem(eq, func, sym)`: without parameters, so the
    /// `lie_group` method never matches.
    pub fn plain(eq: &Expr, func: &Expr, sym: &Expr) -> SingleODEProblem {
        SingleODEProblem::with_params(eq, func, sym, true, None)
    }

    fn with_params(
        eq: &Expr,
        func: &Expr,
        sym: &Expr,
        prep: bool,
        params: Option<(Option<Expr>, Option<Expr>)>,
    ) -> SingleODEProblem {
        use rsympy_core::Tag;
        // assert isinstance(...)
        if !(eq.is_a(Tag::Expr) && func.is_a(Tag::AppliedUndef) && sym.is_a(Tag::Symbol)) {
            raise(ErrorKind::AssertionError, "SingleODEProblem");
        }
        SingleODEProblem {
            eq: eq.clone(),
            func: func.clone(),
            sym: sym.clone(),
            prep,
            params,
            cache: RefCell::default(),
        }
    }

    fn cached(&self, name: &'static str, f: impl FnOnce() -> Attr) -> Attr {
        if let Some(v) = self.cache.borrow().get(name) {
            return v.clone();
        }
        let v = f();
        self.cache.borrow_mut().insert(name, v.clone());
        v
    }

    /// `self.order`
    pub fn order(&self) -> i64 {
        match self.cached("__order", || Attr::Int(ode_order(&self.eq, &self.func))) {
            Attr::Int(n) => n,
            _ => unreachable!("an int"),
        }
    }

    /// `self.eq_preprocessed`
    pub fn eq_preprocessed(&self) -> Expr {
        let compute = || {
            if !self.prep {
                return Attr::Expr(self.eq.clone());
            }
            let (process_eq, process_func) =
                _preprocess(&self.eq, Some(&self.func), Some("_Integral"));
            if process_func != self.func {
                raise(ErrorKind::ValueError, "");
            }
            Attr::Expr(process_eq)
        };
        self.cached("__eq_preprocessed", compute).expr()
    }

    /// `self.eq_high_order_free`
    pub fn eq_high_order_free(&self) -> Expr {
        let compute = || {
            let a = wild("a", &[&self.func]);
            let c1 = wild("c1", &[&self.sym]);
            // Precondition to try remove f(x) from highest order derivative
            if self.eq.is_Add() {
                let d = diff_n(&self.func, &self.sym, self.order());
                let deriv_coef = coeff(&self.eq, &d);
                if deriv_coef != s::one() && deriv_coef != s::zero() {
                    let r = deriv_coef.match_(&(&a * self.func.pow(&c1)));
                    if let Some(c) = r.and_then(|r| r.get(&c1).cloned())
                        && c.truthy()
                    {
                        let den = self.func.pow(&c);
                        let args = self.eq.args().iter().map(|arg| arg / &den);
                        return Attr::Expr(rsympy_core::add::add(args.collect()));
                    }
                }
            }
            Attr::Expr(expand(&self.eq))
        };
        self.cached("__eq_high_order_free", compute).expr()
    }

    /// `self.eq_expanded`
    pub fn eq_expanded(&self) -> Expr {
        let compute = || Attr::Expr(expand(&self.eq_preprocessed()));
        self.cached("__eq_expanded", compute).expr()
    }

    /// `self.is_autonomous`
    pub fn is_autonomous(&self) -> bool {
        let compute = || {
            let u = dummy_named("u");
            let syms = self.eq.subs(&self.func, &u).free_symbols();
            Attr::Bool(!syms.contains(&self.sym))
        };
        matches!(self.cached("__is_autonomous", compute), Attr::Bool(true))
    }

    /// `self.get_numbered_constants(num=num)`
    pub fn get_numbered_constants(&self, num: usize) -> Vec<Expr> {
        iter_numbered_constants(std::slice::from_ref(&self.eq), 1, "C")
            .take(num)
            .collect()
    }

    /// `self.get_linear_coefficients(eq, func, order)`: the coefficients of
    /// `a_n(x)*y^(n) + ... + a_1(x)*y' + a_0(x)*y + B(x) = 0` by order, with
    /// `B(x)` under -1; `None` if the equation is not linear.
    pub fn get_linear_coefficients(&self, eq: &Expr, func: &Expr, order: i64) -> Option<Coeffs> {
        let x = arg0(func);
        let symset: Vec<Expr> = (0..=order).map(|i| diff_n(func, &x, i)).collect();
        let (rhs, lhs_terms) = linear::lin_eq2dict(eq, &symset)?;
        if rhs.has(func) || lhs_terms.values().any(|c| c.has(func)) {
            return None;
        }
        let term = |d: &Expr| lhs_terms.get(d).cloned().unwrap_or_else(s::zero);
        let mut terms: Coeffs = (0..=order).zip(symset.iter().map(term)).collect();
        terms.insert(-1, rhs);
        Some(terms)
    }
}

// ---------------------------------------------------------------------------
// the classes

/// The classes of `single.py`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// `SingleODESolver` itself, whose methods raise `NotImplementedError`.
    SingleODESolver,
    Factorable,
    NthLinearConstantCoeffHomogeneous,
    NthLinearEulerEqHomogeneous,
    NthLinearConstantCoeffUndeterminedCoefficients,
    NthLinearEulerEqNonhomogeneousUndeterminedCoefficients,
    Separable,
    FirstExact,
    FirstLinear,
    Bernoulli,
    RiccatiSpecial,
    RationalRiccati,
    HomogeneousCoeffBest,
    HomogeneousCoeffSubsIndepDivDep,
    HomogeneousCoeffSubsDepDivIndep,
    AlmostLinear,
    LinearCoefficients,
    SeparableReduced,
    NthLinearConstantCoeffVariationOfParameters,
    NthLinearEulerEqNonhomogeneousVariationOfParameters,
    Liouville,
    SecondLinearAiry,
    SecondLinearBessel,
    SecondHypergeometric,
    NthOrderReducible,
    SecondNonlinearAutonomousConserved,
    NthAlgebraic,
    LieGroup,
}

/// The class attributes: name, `hint`, `has_integral` and `order` (empty for
/// `None`, any order).
type ClassRow = (
    Kind,
    &'static str,
    &'static str,
    bool,
    &'static [usize],
    SolverClass,
);

macro_rules! classes {
    ($($kind:ident, $hint:literal, $integral:literal, $order:expr;)*) => {
        /// The rows of `solver_map`, in its order.
        const SOLVERS: &[ClassRow] = &[$((
            Kind::$kind,
            concat!("sympy.solvers.ode.single.", stringify!($kind)),
            $hint,
            $integral,
            &$order,
            |problem| Rc::new(RefCell::new(Solver::new(Kind::$kind, problem))),
        )),*];
    };
}

classes! {
    Factorable, "factorable", false, [];
    NthLinearConstantCoeffHomogeneous, "nth_linear_constant_coeff_homogeneous", false, [];
    NthLinearEulerEqHomogeneous, "nth_linear_euler_eq_homogeneous", false, [];
    NthLinearConstantCoeffUndeterminedCoefficients,
        "nth_linear_constant_coeff_undetermined_coefficients", false, [];
    NthLinearEulerEqNonhomogeneousUndeterminedCoefficients,
        "nth_linear_euler_eq_nonhomogeneous_undetermined_coefficients", false, [];
    Separable, "separable", true, [1];
    FirstExact, "1st_exact", true, [1];
    FirstLinear, "1st_linear", true, [1];
    Bernoulli, "Bernoulli", true, [1];
    RiccatiSpecial, "Riccati_special_minus2", false, [1];
    RationalRiccati, "1st_rational_riccati", false, [1];
    HomogeneousCoeffBest, "1st_homogeneous_coeff_best", false, [1];
    HomogeneousCoeffSubsIndepDivDep, "1st_homogeneous_coeff_subs_indep_div_dep", true, [1];
    HomogeneousCoeffSubsDepDivIndep, "1st_homogeneous_coeff_subs_dep_div_indep", true, [1];
    AlmostLinear, "almost_linear", true, [1];
    LinearCoefficients, "linear_coefficients", true, [1];
    SeparableReduced, "separable_reduced", true, [1];
    NthLinearConstantCoeffVariationOfParameters,
        "nth_linear_constant_coeff_variation_of_parameters", true, [];
    NthLinearEulerEqNonhomogeneousVariationOfParameters,
        "nth_linear_euler_eq_nonhomogeneous_variation_of_parameters", true, [];
    Liouville, "Liouville", true, [2];
    SecondLinearAiry, "2nd_linear_airy", false, [];
    SecondLinearBessel, "2nd_linear_bessel", false, [];
    SecondHypergeometric, "2nd_hypergeometric", true, [];
    NthOrderReducible, "nth_order_reducible", false, [];
    SecondNonlinearAutonomousConserved, "2nd_nonlinear_autonomous_conserved", true, [2];
    NthAlgebraic, "nth_algebraic", true, [];
    LieGroup, "lie_group", false, [];
}

const BASE: ClassRow = (
    Kind::SingleODESolver,
    "sympy.solvers.ode.single.SingleODESolver",
    "",
    false,
    &[],
    |problem| Rc::new(RefCell::new(Solver::new(Kind::SingleODESolver, problem))),
);

/// A class of `solver_map`, called with the problem.
pub type SolverClass = fn(Rc<SingleODEProblem>) -> Rc<RefCell<dyn SingleODESolver>>;

/// `solver_map`, in its order.
pub fn solver_map() -> Vec<(&'static str, SolverClass)> {
    SOLVERS.iter().map(|row| (row.2, row.5)).collect()
}

/// `SingleODESolver`.
pub trait SingleODESolver {
    /// `self.hint`
    fn hint(&self) -> &'static str;
    /// `self.has_integral`
    fn has_integral(&self) -> bool;
    /// `self.order`; empty for `None`, which is any order.
    fn order(&self) -> &'static [usize];
    /// `self.matches()`
    fn matches(&mut self) -> bool;
    /// `self.get_general_solution(simplify=simplify)`. SymPy's
    /// `HomogeneousCoeffBest` returns a bare equation for a single solution,
    /// the others always a list.
    fn get_general_solution(&mut self, simplify: bool) -> Vec<Expr>;
    /// The object itself, for its attributes and its text.
    fn solver(&mut self) -> &mut Solver;
}

/// An object of one of the classes.
pub struct Solver {
    pub kind: Kind,
    pub ode_problem: Rc<SingleODEProblem>,
    attrs: Attrs,
}

impl SingleODESolver for Solver {
    fn hint(&self) -> &'static str {
        self.row().2
    }

    fn has_integral(&self) -> bool {
        self.row().3
    }

    fn order(&self) -> &'static [usize] {
        self.row().4
    }

    fn matches(&mut self) -> bool {
        let order = self.order();
        if !order.is_empty() && !order.iter().any(|n| *n as i64 == self.ode_problem.order()) {
            self.set("_matched", Attr::Bool(false));
            return false;
        }
        if !matches!(self.attrs.get("_matched"), Some(Attr::Bool(_))) {
            let m = self._matches();
            self.set("_matched", m.map_or(Attr::None, Attr::Bool));
        }
        matches!(self.attrs.get("_matched"), Some(Attr::Bool(true)))
    }

    fn get_general_solution(&mut self, simplify: bool) -> Vec<Expr> {
        if !self.matches() {
            raise(
                ErrorKind::ODEMatchError,
                format!(
                    "{} solver cannot solve:\n{}",
                    self.hint(),
                    self.ode_problem.eq
                ),
            );
        }
        self._get_general_solution(simplify)
    }

    fn solver(&mut self) -> &mut Solver {
        self
    }
}

impl Solver {
    pub fn new(kind: Kind, ode_problem: Rc<SingleODEProblem>) -> Solver {
        Solver {
            kind,
            ode_problem,
            attrs: Attrs::new(),
        }
    }

    fn row(&self) -> &'static ClassRow {
        SOLVERS
            .iter()
            .find(|row| row.0 == self.kind)
            .unwrap_or(&BASE)
    }

    fn set(&mut self, name: &'static str, v: Attr) {
        self.attrs.insert(name, v);
    }

    fn set_expr(&mut self, name: &'static str, e: &Expr) {
        self.set(name, Attr::Expr(e.clone()));
    }

    /// `self.name`
    fn attr(&self, name: &'static str) -> &Attr {
        self.attrs.get(name).unwrap_or_else(|| {
            raise(
                ErrorKind::AttributeError,
                format!("'{:?}' object has no attribute '{name}'", self.kind),
            )
        })
    }

    fn expr(&self, name: &'static str) -> Expr {
        self.attr(name).expr()
    }

    fn list(&self, name: &'static str) -> Vec<Expr> {
        match self.attr(name) {
            Attr::List(v) | Attr::Set(v) => v.clone(),
            a => unreachable!("a list: {a:?}"),
        }
    }

    /// `self.r`, `{order: coefficient}`.
    fn coeffs(&self) -> &Coeffs {
        match self.attr("r") {
            Attr::Coeffs(r) => r,
            _ => not_subscriptable(),
        }
    }

    fn separated(&self, name: &'static str) -> &PyDict<Expr, Expr> {
        match self.attr(name) {
            Attr::Separated(d) => d,
            _ => not_subscriptable(),
        }
    }

    /// `self.name[key]` for a dict with strings as keys.
    fn named(&self, name: &'static str, key: &'static str) -> Expr {
        match self.attr(name) {
            Attr::Named(d) => match d.get(&Key::Str(key)) {
                Some(v) => v.expr(),
                None => raise(ErrorKind::KeyError, key),
            },
            _ => not_subscriptable(),
        }
    }

    /// `f(x)`, `x`: `func.func(sym)` is `func` for every problem that SymPy
    /// builds.
    fn fx(&self) -> (Expr, Expr) {
        (self.ode_problem.func.clone(), self.ode_problem.sym.clone())
    }

    /// `self._matches()`: `None` where SymPy's method ends without a
    /// `return`.
    fn _matches(&mut self) -> Option<bool> {
        use Kind as K;
        Some(match self.kind {
            K::SingleODESolver => raise(
                ErrorKind::NotImplementedError,
                "Subclasses of SingleODESolver should implement matches.",
            ),
            K::Factorable => self.factorable_matches(),
            K::NthLinearConstantCoeffHomogeneous => self.constant_coeff_matches(true),
            K::NthLinearConstantCoeffVariationOfParameters => self.constant_coeff_matches(false),
            K::NthLinearConstantCoeffUndeterminedCoefficients => self.undetermined_matches(),
            K::NthLinearEulerEqHomogeneous => self.euler_matches(true),
            K::NthLinearEulerEqNonhomogeneousVariationOfParameters => self.euler_matches(false),
            K::NthLinearEulerEqNonhomogeneousUndeterminedCoefficients => {
                self.euler_undetermined_matches()
            }
            K::SecondLinearAiry => self.airy_matches(),
            K::SecondLinearBessel => self.bessel_matches(),
            K::SecondHypergeometric => self.hypergeometric_matches(),
            K::NthOrderReducible => self.reducible_matches(),
            K::NthAlgebraic => self.algebraic_matches(),
            K::LieGroup => self.lie_group_matches(),
            K::RationalRiccati => self.rational_riccati_matches(),
            K::Separable
            | K::FirstExact
            | K::FirstLinear
            | K::Bernoulli
            | K::RiccatiSpecial
            | K::HomogeneousCoeffBest
            | K::HomogeneousCoeffSubsIndepDivDep
            | K::HomogeneousCoeffSubsDepDivIndep
            | K::AlmostLinear
            | K::LinearCoefficients
            | K::SeparableReduced
            | K::Liouville
            | K::SecondNonlinearAutonomousConserved => return self.pattern_matches(),
        })
    }

    /// `self._get_general_solution(simplify_flag=simplify_flag)`
    fn _get_general_solution(&mut self, simplify_flag: bool) -> Vec<Expr> {
        use Kind as K;
        match self.kind {
            K::SingleODESolver => raise(
                ErrorKind::NotImplementedError,
                "Subclasses of SingleODESolver should implement get_general_solution.",
            ),
            K::Factorable => self.factorable_solution(),
            K::NthLinearConstantCoeffHomogeneous => self.constant_coeff_solution(simplify_flag),
            K::NthLinearConstantCoeffVariationOfParameters => {
                self.variation_solution(simplify_flag)
            }
            K::NthLinearConstantCoeffUndeterminedCoefficients => {
                self.undetermined_solution(simplify_flag)
            }
            K::NthLinearEulerEqHomogeneous => self.euler_solution(),
            K::NthLinearEulerEqNonhomogeneousVariationOfParameters => {
                self.euler_variation_solution(simplify_flag)
            }
            K::NthLinearEulerEqNonhomogeneousUndeterminedCoefficients => {
                self.euler_undetermined_solution(simplify_flag)
            }
            K::SecondLinearAiry => self.airy_solution(),
            K::SecondLinearBessel => self.bessel_solution(),
            K::SecondHypergeometric => self.hypergeometric_solution(),
            K::NthOrderReducible => self.reducible_solution(),
            K::NthAlgebraic => self.list("solutions"),
            K::LieGroup => self.lie_group_solution(),
            K::RationalRiccati => self.rational_riccati_solution(),
            K::Separable | K::SeparableReduced => self.separable_solution(),
            K::FirstExact => self.exact_solution(),
            K::FirstLinear => self.linear_solution(),
            K::Bernoulli => self.bernoulli_solution(),
            K::RiccatiSpecial => self.riccati_special_solution(),
            K::HomogeneousCoeffBest | K::LinearCoefficients => self.best_solution(simplify_flag),
            K::HomogeneousCoeffSubsIndepDivDep => self.indep_div_dep_solution(),
            K::HomogeneousCoeffSubsDepDivIndep => self.dep_div_indep_solution(),
            K::AlmostLinear => self.almost_linear_solution(),
            K::Liouville => self.liouville_solution(),
            K::SecondNonlinearAutonomousConserved => self.conserved_solution(),
        }
    }
}

/// `problem.cache`, for [`objects`].
fn cache(p: &SingleODEProblem) -> Ref<'_, Attrs> {
    p.cache.borrow()
}

/// `negated = -e`, `a - b` and the like read better as operators; what is
/// left are Python's comparisons.
pub(crate) fn is_gt(a: &Expr, b: &Expr) -> bool {
    decided(&ops::gt(a, b))
}
