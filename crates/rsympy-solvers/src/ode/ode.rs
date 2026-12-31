//! `sympy.solvers.ode.ode`: `dsolve`, `classify_ode`, and what they share.
//!
//! Split over [`constants`] (naming, absorbing and renumbering the arbitrary
//! constants), [`series`] (the power series solvers) and [`sysode`]
//! (`classify_sysode` and the solvers of special systems).

use std::rc::Rc;

use rsympy_core::basic::{Pattern, SubsArgs, has, subs};
use rsympy_core::error::{ErrorKind, SympyError, catch, raise, reraise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::Hints as ExpandHints;
use rsympy_core::matching::Repl;
use rsympy_core::powsimp::powsimp_deep_exp;
use rsympy_core::py::PyDict;
use rsympy_core::relational::equality;
use rsympy_core::simplify::logcombine;
use rsympy_core::simptools::collect;
use rsympy_core::symbol::{dummy, symbol, wild_with};
use rsympy_core::traversal::{Keys, preorder_traversal};
use rsympy_core::{ClassId as C, Fact, Tag, add::add, containers, derivative, ops, s};

use crate::deutils::{
    _desolve, _preprocess, DesolveOptions, DesolveResult, Desolved, HintMatch, Hints, Key, Kind,
    MatchDict, applied_undefs, ode_order,
};
use crate::need::{self, SolveFlags};
use crate::ode::single::{SingleODEProblem, solver_map};
use crate::ode::systems::{DsolveSystemOptions, dsolve_system};
use crate::solvers::Syms;

mod alg;
pub mod constants;
mod routes;
pub mod series;
pub mod sysode;
#[cfg(test)]
mod tests;

pub use constants::{
    constant_renumber, constantsimp, get_numbered_constants, iter_numbered_constants,
    numbered_symbols,
};
pub(crate) use routes::{items, route};
pub use sysode::{SysodeMatch, classify_sysode};

use sysode::{FuncItem, SystemSolution};

/// `allhints`: the hints in the order in which they are preferred.
pub static ALLHINTS: [&str; 45] = [
    "factorable",
    "nth_algebraic",
    "separable",
    "1st_exact",
    "1st_linear",
    "Bernoulli",
    "1st_rational_riccati",
    "Riccati_special_minus2",
    "1st_homogeneous_coeff_best",
    "1st_homogeneous_coeff_subs_indep_div_dep",
    "1st_homogeneous_coeff_subs_dep_div_indep",
    "almost_linear",
    "linear_coefficients",
    "separable_reduced",
    "1st_power_series",
    "lie_group",
    "nth_linear_constant_coeff_homogeneous",
    "nth_linear_euler_eq_homogeneous",
    "nth_linear_constant_coeff_undetermined_coefficients",
    "nth_linear_euler_eq_nonhomogeneous_undetermined_coefficients",
    "nth_linear_constant_coeff_variation_of_parameters",
    "nth_linear_euler_eq_nonhomogeneous_variation_of_parameters",
    "Liouville",
    "2nd_linear_airy",
    "2nd_linear_bessel",
    "2nd_hypergeometric",
    "2nd_hypergeometric_Integral",
    "nth_order_reducible",
    "2nd_power_series_ordinary",
    "2nd_power_series_regular",
    "nth_algebraic_Integral",
    "separable_Integral",
    "1st_exact_Integral",
    "1st_linear_Integral",
    "Bernoulli_Integral",
    "1st_homogeneous_coeff_subs_indep_div_dep_Integral",
    "1st_homogeneous_coeff_subs_dep_div_indep_Integral",
    "almost_linear_Integral",
    "linear_coefficients_Integral",
    "separable_reduced_Integral",
    "nth_linear_constant_coeff_variation_of_parameters_Integral",
    "nth_linear_euler_eq_nonhomogeneous_variation_of_parameters_Integral",
    "Liouville_Integral",
    "2nd_nonlinear_autonomous_conserved",
    "2nd_nonlinear_autonomous_conserved_Integral",
];

/// `expand(e)`.
pub(crate) fn expand(e: &Expr) -> Expr {
    e.expand(true, &ExpandHints::default())
}

pub(crate) use crate::deutils::doit;

/// `e.has(oo) or e.has(-oo) or e.has(zoo) or e.has(nan)`.
pub(crate) fn has_infinite(e: &Expr) -> bool {
    [
        s::infinity(),
        s::complex_infinity(),
        s::nan(),
        s::negative_infinity(),
    ]
    .iter()
    .any(|i| e.has(i))
}

/// `r[key]` for the result `r` of a `match`.
fn get_wild(r: &Option<Repl>, key: &Expr) -> Expr {
    match r {
        None => raise(
            ErrorKind::TypeError,
            "'NoneType' object is not subscriptable",
        ),
        Some(r) => match r.get(key) {
            Some(e) => e.clone(),
            None => raise(ErrorKind::KeyError, key.to_string()),
        },
    }
}

/// `eq.lhs` and `eq.rhs`.
fn sides(eq: &Expr) -> (&Expr, &Expr) {
    if !eq.is_a(Tag::Relational) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'lhs'", eq.class_name()),
        );
    }
    (eq.arg(0), eq.arg(1))
}

fn dict_args(d: &PyDict<Expr, Expr>) -> SubsArgs {
    SubsArgs::Unordered(d.iter().map(|(k, v)| (k.clone(), v.clone())).collect())
}

// ---------------------------------------------------------------------------
// dsolve

/// One solution or a list of them.
#[derive(Clone, Debug, PartialEq)]
pub enum Sols {
    One(Expr),
    Many(Vec<Expr>),
}

impl Sols {
    /// `[sol]` for one solution, else the list.
    pub fn into_vec(self) -> Vec<Expr> {
        match self {
            Sols::One(e) => vec![e],
            Sols::Many(v) => v,
        }
    }

    pub fn as_slice(&self) -> &[Expr] {
        match self {
            Sols::One(e) => std::slice::from_ref(e),
            Sols::Many(v) => v,
        }
    }

    fn from_vec(mut v: Vec<Expr>) -> Sols {
        if v.len() == 1 {
            Sols::One(v.remove(0))
        } else {
            Sols::Many(v)
        }
    }
}

/// `sol.rhs`, for what `dsolve` returned.
pub fn solution_rhs(sol: &Sols) -> Expr {
    match sol {
        Sols::One(e) => sides(e).1.clone(),
        Sols::Many(_) => raise(
            ErrorKind::AttributeError,
            "'list' object has no attribute 'rhs'",
        ),
    }
}

/// The dict of `dsolve(hint='all')`.
pub struct AllSolutions {
    /// `(hint, solution)`, with the `NotImplementedError` of those that
    /// failed.
    pub hints: Vec<(String, Result<Sols, SympyError>)>,
    pub best: Sols,
    pub best_hint: Option<String>,
    pub default: Option<String>,
    pub order: i64,
}

/// What `dsolve` returns for one equation.
pub enum Dsolved {
    Sols(Sols),
    All(AllSolutions),
}

/// What `dsolve` returns for a system.
pub enum SystemSols {
    List(Vec<Expr>),
    Set(Vec<Expr>),
    /// Several solutions, or a solution whose items are lists.
    Nested(Vec<Sols>),
}

/// `classify_ode(..., dict=True)`, as `_desolve` calls it.
const ODE: Kind = Kind {
    classifier: |eq, func, hint, prep, options| classify(eq, Some(func), true, prep, hint, options),
    allhints: &ALLHINTS,
    string: "ODE ",
    dummy: "",
};

/// `dsolve(eq, func)`.
pub fn dsolve(eq: &Expr, func: Option<&Expr>) -> Sols {
    dsolve_hint(eq, func, "default")
}

/// `dsolve(eq, func, hint=hint)`, for one hint.
pub fn dsolve_hint(eq: &Expr, func: Option<&Expr>, hint: &str) -> Sols {
    match dsolve_with(eq, func, hint, true, &dsolve_options()) {
        Dsolved::Sols(sols) => sols,
        Dsolved::All(_) => unreachable!("dsolve_hint with the hint 'all'"),
    }
}

/// The defaults of `dsolve`'s keywords (`n=6`).
pub fn dsolve_options() -> DesolveOptions {
    DesolveOptions {
        n: Some(6),
        ..DesolveOptions::default()
    }
}

/// `dsolve(eq, func, hint, simplify, ics, xi, eta, x0, n)` for one equation.
pub fn dsolve_with(
    eq: &Expr,
    func: Option<&Expr>,
    hint: &str,
    simplify: bool,
    options: &DesolveOptions,
) -> Dsolved {
    let given_hint = hint;
    // See the docstring of _desolve for more details.
    let (eq, hints) = match _desolve(eq, func, hint, true, &ODE, options) {
        DesolveResult::One(d) => {
            // The key 'hint' stores the hint needed to be solved for.
            let ics = options.ics.as_deref();
            return Dsolved::Sols(_helper_simplify(&d, simplify, ics));
        }
        DesolveResult::All { eq, hints } => (eq, hints),
    };
    let all = DesolveOptions::default();
    let gethints = classify(&eq, None, true, true, "all", &all);
    let results: Vec<(String, Result<Sols, SympyError>)> = hints
        .iter()
        .map(|d| {
            let rv = match catch(|| _helper_simplify(d, simplify, None)) {
                Err(e) if !e.kind.is_subclass_of(ErrorKind::NotImplementedError) => reraise(e),
                rv => rv,
            };
            (d.hint.clone(), rv)
        })
        .collect();
    let Some(last) = hints.last() else {
        // hints[hint] with the hint the user gave
        raise(ErrorKind::KeyError, given_hint);
    };
    let func = &last.func;
    let mut best: Option<(i64, &Sols)> = None;
    for sols in results.iter().filter_map(|(_, r)| r.as_ref().ok()) {
        let key = ode_sol_simplicity(sols, func, !simplify);
        if best.is_none_or(|(k, _)| key < k) {
            best = Some((key, sols));
        }
    }
    let Some((_, best)) = best else {
        raise(ErrorKind::ValueError, "min() iterable argument is empty");
    };
    let best = best.clone();
    if given_hint == "best" {
        return Dsolved::Sols(best);
    }
    let solution = |h: &str| {
        let r = results.iter().find(|(hint, _)| hint == h);
        r.and_then(|(_, r)| r.as_ref().ok())
    };
    let best_hint = gethints
        .ordered_hints
        .iter()
        .find(|i| solution(i) == Some(&best))
        .cloned();
    Dsolved::All(AllSolutions {
        hints: results,
        best,
        best_hint,
        default: gethints.default,
        order: gethints.order,
    })
}

/// `dsolve(eq, func, ics=ics)` for a system.
pub fn dsolve_system_of(
    eq: &[Expr],
    func: Option<&[Expr]>,
    ics: Option<&[(Expr, Expr)]>,
) -> SystemSols {
    let system_options = DsolveSystemOptions {
        ics,
        doit: true,
        ..DsolveSystemOptions::default()
    };
    let sol = catch(|| dsolve_system(eq, func, None, &system_options));
    match sol {
        Ok(mut sol) => {
            return if sol.len() == 1 {
                SystemSols::List(sol.remove(0))
            } else {
                SystemSols::Nested(sol.into_iter().map(Sols::Many).collect())
            };
        }
        Err(e) if e.kind.is_subclass_of(ErrorKind::NotImplementedError) => {}
        Err(e) => reraise(e),
    }

    let mut m = classify_sysode(eq, func);
    let t = sysode::independent(&m.eq[0]);

    // keep highest order term coefficient positive
    for i in 0..m.eq.len() {
        for func_ in &m.func {
            if matches!(func_, FuncItem::Many(_)) {
                continue;
            }
            let Some(f) = m.func.get(i) else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            let f = f.func();
            let lead = sysode::diff_n(f, &t, ode_order(&m.eq[i], f));
            if m.eq[i].coeff(&lead, 1, false).is_negative() == Some(true) {
                m.eq[i] = ops::neg(&m.eq[i]);
            }
        }
    }
    let orders: Vec<i64> = m.order.values().copied().collect();
    if orders.iter().any(|o| *o != orders[0]) {
        raise(
            ErrorKind::ValueError,
            "It solves only those systems of equations whose orders are equal",
        );
    }
    if m.func.iter().map(FuncItem::len).sum::<usize>() != m.eq.len() {
        raise(
            ErrorKind::ValueError,
            "dsolve() and classify_sysode() work with number of functions being equal \
             to number of equations",
        );
    }
    if m.type_of_equation.is_none() {
        raise(ErrorKind::NotImplementedError, "");
    }
    // (a type is only found for first order systems of these sizes)
    let sols = match (m.is_linear, m.no_of_equation) {
        (true, _) => SystemSolution::List(sysode::sysode_linear_2eq_order1(&mut m)),
        (false, 2) => sysode::sysode_nonlinear_2eq_order1(&mut m),
        (false, _) => sysode::sysode_nonlinear_3eq_order1(&m),
    };
    let Some(ics) = ics.filter(|i| !i.is_empty()) else {
        return match sols {
            SystemSolution::List(v) => SystemSols::List(v),
            SystemSolution::Set(v) => SystemSols::Set(v),
            SystemSolution::Nested(v) => SystemSols::Nested(v),
        };
    };
    let sols = match sols {
        SystemSolution::List(v) | SystemSolution::Set(v) => v,
        SystemSolution::Nested(v) => v
            .into_iter()
            .map(|s| match s {
                Sols::One(e) => e,
                Sols::Many(_) => raise(ErrorKind::SympifyError, "a list"),
            })
            .collect(),
    };
    let free = containers::tuple(m.eq.clone()).free_symbols();
    let mut constants = containers::tuple(sols.clone()).free_symbols();
    constants.retain(|c| !free.contains(c));
    let funcs: Vec<Expr> = m.func.iter().map(|f| f.func().clone()).collect();
    let solved_constants = solve_ics(&sols, &funcs, &constants, ics);
    SystemSols::List(
        sols.iter()
            .map(|sol| subs(sol, dict_args(&solved_constants), false))
            .collect(),
    )
}

/// `_helper_simplify(eq, hint, match, simplify=True, ics=None)`.
fn _helper_simplify(d: &Desolved, simplify: bool, ics: Option<&[(Expr, Expr)]>) -> Sols {
    let Desolved {
        hint,
        func,
        order,
        eq,
        matched,
    } = d;
    let free = eq.free_symbols();
    let cons = |s: &Expr| -> Vec<Expr> {
        let mut v = s.free_symbols();
        v.retain(|c| !free.contains(c));
        v
    };
    let solve_series = |m: &MatchDict| -> Option<Expr> {
        match hint.strip_suffix("_Integral").unwrap_or(hint) {
            "1st_power_series" => Some(series::ode_1st_power_series(func, m)),
            "2nd_power_series_ordinary" => Some(series::ode_2nd_power_series_ordinary(eq, func, m)),
            "2nd_power_series_regular" => series::ode_2nd_power_series_regular(eq, func, m),
            h => raise(ErrorKind::KeyError, format!("ode_{h}")),
        }
    };
    let mut rv: Sols = match matched {
        HintMatch::Solver(solver) => {
            let sols = solver.borrow_mut().get_general_solution(simplify);
            Sols::Many(if simplify {
                sols.iter()
                    .flat_map(|s| odesimp(eq, s, func, hint).into_vec())
                    .collect()
            } else {
                sols.iter().map(|e| _handle_Integral(e, hint)).collect()
            })
        }
        HintMatch::Dict(m) => match solve_series(m) {
            Some(sols) if simplify => odesimp(eq, &sols, func, hint),
            Some(sols) => Sols::One(_handle_Integral(&sols, hint)),
            None if simplify => constants::not_iterable(),
            None => raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'doit'",
            ),
        },
    };

    if let Sols::Many(v) = &rv {
        if v.iter().any(|i| !i.is_cls(C::Equality)) {
            raise(ErrorKind::AssertionError, "not an Equality");
        }
        let v = if simplify {
            _remove_redundant_solutions(eq, v, *order, func.arg(0))
        } else {
            v.clone()
        };
        rv = Sols::from_vec(v);
    }
    let Some(ics) = ics.filter(|i| !i.is_empty() && !hint.contains("power_series")) else {
        return rv;
    };
    let solved = |s: &Expr| {
        let sols = std::slice::from_ref(s);
        solve_ics(sols, std::slice::from_ref(func), &cons(s), ics)
    };
    match &rv {
        Sols::One(s) => Sols::One(subs(s, dict_args(&solved(s)), false)),
        Sols::Many(v) => {
            let mut rv1 = Vec::new();
            for s in v {
                match catch(|| solved(s)) {
                    Ok(constants) => rv1.push(subs(s, dict_args(&constants), false)),
                    Err(e) if e.kind.is_subclass_of(ErrorKind::ValueError) => {}
                    Err(e) => reraise(e),
                }
            }
            Sols::from_vec(rv1)
        }
    }
}

/// `solve_ics(sols, funcs, constants, ics)`.
pub fn solve_ics(
    sols: &[Expr],
    funcs: &[Expr],
    constants: &[Expr],
    ics: &[(Expr, Expr)],
) -> PyDict<Expr, Expr> {
    // Assume ics are of the form f(x0): value or Subs(diff(f(x), x, n), (x,
    // x0)): value (currently checked by classify_ode). To solve, replace x
    // with x0, f(x0) with value, then solve for constants. For f^(n)(x0),
    // differentiate the solution n times, so that f^(n)(x) appears.
    let x = funcs[0].arg(0);
    let mut diff_sols: Vec<Expr> = Vec::new();
    let mut subs_sols: Vec<Expr> = Vec::new();
    let is_atom = |e: &Expr| e.is_a(Tag::BooleanAtom);
    // (deriv, x0, variables, matching_func), which Python keeps from one
    // condition to the next
    let mut previous: Option<(Expr, Expr, Vec<Expr>, Expr)> = None;
    for (funcarg, value) in ics {
        let mut funcarg = funcarg.clone();
        let matching_func;
        let x0;
        let sols_here = if funcarg.is_a(Tag::AppliedUndef) {
            x0 = funcarg.arg(0).clone();
            let class = funcarg.undef_data();
            let Some(f) = funcs.iter().find(|f| f.undef_data() == class) else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            matching_func = f.clone();
            sols
        } else if matches!(funcarg.cls(), C::Subs | C::Derivative) {
            if funcarg.is_cls(C::Subs) {
                // Make sure it stays a subs. Otherwise subs below will
                // produce a different looking term.
                funcarg = doit(&funcarg);
            }
            if funcarg.is_cls(C::Subs) {
                let deriv = funcarg.arg(0).clone();
                previous = Some((
                    deriv.clone(),
                    funcarg.arg(2).arg(0).clone(),
                    derivative::variables(&deriv),
                    deriv,
                ));
            } else if funcarg.is_cls(C::Derivative) {
                let variables = derivative::variables(&funcarg);
                let x0 = variables[0].clone();
                previous = Some((
                    funcarg.clone(),
                    x0.clone(),
                    vec![x.clone(); variables.len()],
                    funcarg.subs(&x0, x),
                ));
            }
            let Some((deriv, at, variables, matching)) = &previous else {
                raise(
                    ErrorKind::UnboundLocalError,
                    "cannot access local variable 'deriv'",
                );
            };
            for sol in sols {
                if has(sol, &[Pattern::type_of(deriv.arg(0))]) {
                    let (lhs, rhs) = sides(sol);
                    diff_sols.push(equality(
                        &derivative::diff(lhs, variables),
                        &derivative::diff(rhs, variables),
                    ));
                }
            }
            x0 = at.clone();
            matching_func = matching.clone();
            &diff_sols
        } else {
            raise(
                ErrorKind::NotImplementedError,
                "Unrecognized initial condition",
            );
        };

        for sol in sols_here {
            if sol.has(&matching_func) {
                let sol2 = sol.subs(x, &x0).subs(&funcarg, value);
                // This check is necessary because of issue #15724
                if !is_atom(&sol2) || subs_sols.is_empty() {
                    subs_sols.retain(|s| !is_atom(s));
                    subs_sols.push(sol2);
                }
            }
        }
    }

    let mut solved_constants =
        match catch(|| need::solve_dicts_for(&subs_sols, Syms::Set(constants.to_vec()))) {
            Ok(v) => v,
            Err(e) if e.kind.is_subclass_of(ErrorKind::NotImplementedError) => Vec::new(),
            Err(e) => reraise(e),
        };
    match solved_constants.len() {
        0 => raise(
            ErrorKind::ValueError,
            "Couldn't solve for initial conditions",
        ),
        1 => solved_constants.remove(0),
        _ => raise(
            ErrorKind::NotImplementedError,
            "Initial conditions produced too many solutions for constants",
        ),
    }
}

// ---------------------------------------------------------------------------
// classify_ode

/// `classify_ode(eq, func)`: the names of the matching hints, the preferred
/// ones first.
pub fn classify_ode(eq: &Expr, func: Option<&Expr>, options: &DesolveOptions) -> Vec<String> {
    classify(eq, func, false, true, "default", options).ordered_hints
}

/// `classify_ode(eq, func, dict=dict, prep=prep, hint=hint, ics, xi, eta,
/// x0, n)`, always as the dict.
pub fn classify(
    eq: &Expr,
    func: Option<&Expr>,
    dict: bool,
    prep: bool,
    hint: &str,
    options: &DesolveOptions,
) -> Hints {
    // if func and len(func.args) != 1
    if let Some(func) = func
        && (!func.is_a(Tag::Relational) || func.truthy())
        && func.args().len() != 1
    {
        raise(
            ErrorKind::ValueError,
            format!(
                "dsolve() and classify_ode() only work with functions of one variable, not {func}"
            ),
        );
    }
    let mut eq = eq.clone();
    if eq.is_cls(C::Equality) {
        eq = ops::sub(eq.arg(0), eq.arg(1));
    }
    // Some methods want the unprocessed equation
    let eq_orig = eq.clone();
    let fx = match func {
        Some(func) if !prep => func.clone(),
        func => {
            let (e, func_) = _preprocess(&eq, func, Some("_Integral"));
            eq = e;
            func.cloned().unwrap_or(func_)
        }
    };
    let Some(x) = fx.args().first() else {
        raise(ErrorKind::IndexError, "tuple index out of range");
    };
    let y = dummy(Some("y"), &[]);
    let terms = Expr::integer(options.n.unwrap_or(5));

    let order = ode_order(&eq, &fx);
    let mut hints = Hints {
        order,
        matches: PyDict::new(),
        default: None,
        ordered_hints: Vec::new(),
    };
    let df = fx.diff(x);
    let df2 = sysode::diff_n(&fx, x, 2);
    let w = |name: &str, exclude: &[&Expr]| {
        let exclude = exclude
            .iter()
            .map(|e| Pattern::Expr((*e).clone()))
            .collect();
        wild_with(name, exclude, vec![], &[])
    };
    // Preprocessing to get the initial conditions out
    let boundary = match &options.ics {
        Some(ics) => boundary_conditions(ics, &fx, x),
        None => None,
    };

    // Used when dsolve is called without an explicit hint.
    // We exit early to return the first valid match
    let early_exit = hint == "default";
    let user_hint = hint.strip_suffix("_Integral").unwrap_or(hint);
    #[cfg(not(test))]
    let mut user_map = solver_map();
    #[cfg(test)]
    let mut user_map = if tests::solver_map_is_empty() {
        Vec::new() // (as the generator of those vectors has it)
    } else {
        solver_map()
    };
    // An explicit hint has been given to dsolve
    // Skip matching code for other hints
    if !matches!(user_hint, "default" | "all" | "best")
        && user_map.iter().any(|(h, _)| *h == user_hint)
    {
        user_map.retain(|(h, _)| *h == user_hint);
    }
    // (the vectors hold what `ode.py` asks, not what `single.py` does)
    #[cfg(test)]
    let paused = crate::recorded::pause();
    // (made here, where the first solver needs it)
    let ode = std::cell::OnceCell::new();
    for (hint, class) in user_map {
        let ode = ode.get_or_init(|| {
            Rc::new(SingleODEProblem::new(
                &eq_orig,
                &fx,
                x,
                prep,
                options.xi.as_ref(),
                options.eta.as_ref(),
            ))
        });
        let solver = class(ode.clone());
        if solver.borrow_mut().matches() {
            let has_integral = solver.borrow().has_integral();
            let m = HintMatch::Solver(solver);
            hints.matches.insert(hint.to_string(), m.clone());
            if has_integral {
                hints.matches.insert(format!("{hint}_Integral"), m);
            }
            if dict && early_exit {
                hints.default = Some(hint.to_string());
                return hints;
            }
        }
    }

    #[cfg(test)]
    drop(paused);

    let eq = expand(&eq);
    // Precondition to try remove f(x) from highest order derivative
    let mut reduced_eq = None;
    if eq.is_Add() {
        let deriv_coef = eq.coeff(&sysode::diff_n(&fx, x, order), 1, false);
        if deriv_coef != s::one() && deriv_coef != s::zero() {
            let a = w("a", &[&fx]);
            let c1 = w("c1", &[x]);
            let r = deriv_coef.match_(&ops::mul(&a, &ops::pow(&fx, &c1)));
            if let Some(c1) = r.and_then(|r| r.get(&c1).cloned())
                && c1.truthy()
            {
                let den = ops::pow(&fx, &c1);
                let args = eq.args().iter().map(|arg| ops::div(arg, &den)).collect();
                reduced_eq = Some(add(args));
            }
        }
    }
    let reduced_eq = reduced_eq
        .filter(Expr::truthy)
        .unwrap_or_else(|| eq.clone());

    if order == 1 {
        // NON-REDUCED FORM OF EQUATION matches
        let d = w("d", &[&df, &df2]);
        let e = w("e", &[&df]);
        let r = collect(&eq, std::slice::from_ref(&df), None, true)
            .match_(&ops::add(&d, &ops::mul(&e, &df)));
        if let Some(r) = r {
            let rd = r.get(&d).expect("matched").subs(&fx, &y);
            let re = r.get(&e).expect("matched").subs(&fx, &y);
            // FIRST ORDER POWER SERIES WHICH NEEDS INITIAL CONDITIONS
            // For now, only d/e and (d/e).diff(arg) is checked for existence
            // at a given point.
            let (point, value) = boundary.unwrap_or_else(|| (s::zero(), symbol("C1")));
            let at_point = |e: &Expr| {
                let reps = vec![(x.clone(), point.clone()), (y.clone(), value.clone())];
                subs(e, SubsArgs::Unordered(reps), false)
            };
            let check1 = at_point(&need::cancel(&ops::div(&rd, &re)));
            if !has_infinite(&check1) && !has_infinite(&at_point(&check1.diff(x))) {
                let rseries: MatchDict = [
                    (Key::from(&d), rd),
                    (Key::from(&e), re),
                    (Key::Str("d"), d.clone()),
                    (Key::Str("e"), e.clone()),
                    (Key::Str("y"), y.clone()),
                    (Key::Str("terms"), terms),
                    (Key::Str("f0"), point),
                    (Key::Str("f0val"), value),
                ]
                .into_iter()
                .collect();
                let m = HintMatch::Dict(rseries);
                hints.matches.insert("1st_power_series".to_string(), m);
            }
        }
    } else if order == 2 {
        second_order_series(&mut hints, reduced_eq, &fx, [&df, &df2], options, terms);
    }

    // Order keys based on allhints.
    hints.ordered_hints = ALLHINTS
        .iter()
        .filter(|i| hints.matches.contains_key(**i))
        .map(|i| i.to_string())
        .collect();
    hints.default = hints.ordered_hints.first().cloned();
    hints
}

/// `classify_ode`'s part for homogeneous second order equations of the form
/// `a3*f(x).diff(x, 2) + b3*f(x).diff(x) + c3`. It has a definite power
/// series solution at point x0 if, b3/a3 and c3/a3 are analytic at x0.
fn second_order_series(
    hints: &mut Hints,
    reduced_eq: Expr,
    fx: &Expr,
    [df, df2]: [&Expr; 2],
    options: &DesolveOptions,
    terms: Expr,
) {
    let x = fx.arg(0);
    let [a3, b3, c3] = ["a3", "b3", "c3"].map(|n| {
        let exclude = [fx, df, df2].map(|e| Pattern::Expr(e.clone())).to_vec();
        wild_with(n, exclude, vec![], &[])
    });
    let deq = ops::add(
        &ops::add(&ops::mul(&a3, df2), &ops::mul(&b3, df)),
        &ops::mul(&c3, fx),
    );
    let syms = [df2.clone(), df.clone(), fx.clone()];
    let find = |e: &Expr| {
        let r = collect(e, &syms, None, false).match_(&deq);
        r.filter(|r| !r.is_empty())
    };
    let mut r = find(&reduced_eq);
    if let Some(m) = &r
        && m.values().any(|v| v.is_polynomial(&[]) != Some(true))
    {
        let (n, _d) = reduced_eq.as_numer_denom();
        r = find(&expand(&n));
    }
    let Some(r) = r else { return };
    let get = |k: &Expr| r.get(k).expect("matched").clone();
    if get(&a3) == s::zero() {
        return;
    }
    let p = need::cancel(&ops::div(&get(&b3), &get(&a3))); // Used below
    let q = need::cancel(&ops::div(&get(&c3), &get(&a3))); // Used below
    let point = &options.x0;
    let analytic = |e: &Expr| !has_infinite(&e.subs(x, point));
    if analytic(&p) && analytic(&q) {
        let mut m: MatchDict = r.iter().map(|(k, v)| (Key::from(k), v.clone())).collect();
        m.insert(Key::Str("a3"), a3);
        m.insert(Key::Str("b3"), b3);
        m.insert(Key::Str("c3"), c3);
        m.insert(Key::Str("x0"), point.clone());
        m.insert(Key::Str("terms"), terms);
        let name = "2nd_power_series_ordinary".to_string();
        hints.matches.insert(name, HintMatch::Dict(m));
        return;
    }
    // Checking if the differential equation has a regular singular point
    // at x0. It has a regular singular point at x0, if (b3/a3)*(x - x0)
    // and (c3/a3)*((x - x0)**2) are analytic at x0.
    let shifted = ops::sub(x, point);
    let p = need::cancel(&ops::mul(&shifted, &p));
    if !analytic(&p) {
        return;
    }
    let q = need::cancel(&ops::mul(&shifted.powi(2), &q));
    if !analytic(&q) {
        return;
    }
    let m: MatchDict = [
        (Key::Str("p"), p),
        (Key::Str("q"), q),
        (Key::Str("x0"), point.clone()),
        (Key::Str("terms"), terms),
    ]
    .into_iter()
    .collect();
    let name = "2nd_power_series_regular".to_string();
    hints.matches.insert(name, HintMatch::Dict(m));
}

/// `classify_ode`'s check of `ics`: `(boundary['f0'], boundary['f0val'])`,
/// the only conditions that are used later.
fn boundary_conditions(ics: &[(Expr, Expr)], fx: &Expr, x: &Expr) -> Option<(Expr, Expr)> {
    let mut boundary = None;
    let of_f = |e: &Expr| {
        e.is_a(Tag::AppliedUndef) && e.undef_data() == fx.undef_data() && e.args().len() == 1
    };
    for (funcarg, value) in ics {
        let free_of_x = !value.free_symbols().contains(x);
        // Separating derivatives
        if matches!(funcarg.cls(), C::Subs | C::Derivative) {
            // f(x).diff(x).subs(x, 0) is a Subs, but f(x).diff(x).subs(x,
            // y) is a Derivative
            let (deriv, old, new) = if funcarg.is_cls(C::Subs) {
                (
                    funcarg.arg(0),
                    funcarg.arg(1).arg(0).clone(),
                    funcarg.arg(2).arg(0).clone(),
                )
            } else {
                // No information on this. Just assume it was x
                let new = derivative::variables(funcarg)[0].clone();
                (funcarg, x.clone(), new)
            };
            let valid = deriv.is_cls(C::Derivative)
                && of_f(deriv.arg(0))
                && old == *x
                && !new.has(x)
                && {
                    let variables = derivative::variables(deriv);
                    variables.iter().all(|i| *i == variables[0])
                }
                && free_of_x;
            if !valid {
                raise(
                    ErrorKind::ValueError,
                    "Invalid boundary conditions for Derivatives",
                );
            }
        } else if funcarg.is_a(Tag::AppliedUndef) {
            // Separating functions
            if !(of_f(funcarg) && !funcarg.arg(0).has(x) && free_of_x) {
                raise(
                    ErrorKind::ValueError,
                    "Invalid boundary conditions for Function",
                );
            }
            boundary = Some((funcarg.arg(0).clone(), value.clone()));
        } else {
            raise(
                ErrorKind::ValueError,
                "Enter boundary conditions of the form ics={f(point): value, \
                 f(x).diff(x, order).subs(x, point): value}",
            );
        }
    }
    boundary
}

// ---------------------------------------------------------------------------
// simplifying solutions

/// `odesimp(ode, eq, func, hint)`.
pub fn odesimp(ode: &Expr, eq: &Expr, func: &Expr, hint: &str) -> Sols {
    let ode_free = ode.free_symbols();
    let c1 = get_numbered_constants(std::slice::from_ref(eq), 1, 1, "C").remove(0);
    let mut constants = eq.free_symbols();
    constants.retain(|c| !ode_free.contains(c));

    // First, integrate if the hint allows it.
    let mut eq = _handle_Integral(eq, hint);
    if hint.starts_with("nth_linear_euler_eq_nonhomogeneous") {
        eq = need::simplify(&eq);
    }
    if !eq.is_cls(C::Equality) {
        raise(ErrorKind::TypeError, "eq should be an instance of Equality");
    }

    // allow simplifications under assumption that symbols are nonzero
    let nonzero: Vec<(Expr, Expr)> = constants
        .iter()
        .map(|i| (i.clone(), dummy(None, &[(Fact::Nonzero, true)])))
        .collect();
    let back = nonzero
        .iter()
        .map(|(i, d)| (d.clone(), i.clone()))
        .collect();
    eq = eq.xreplace(&nonzero.into_iter().collect()).xreplace(&back);

    // Second, clean up the arbitrary constants.
    eq = constantsimp(&eq, &constants);

    // Lastly, now that we have cleaned up the expression, try solving for func.
    let (lhs, rhs) = sides(&eq);
    if rhs == func && !lhs.has(func) {
        // SymPy makes eq a list here, and then reads its lhs
        raise(
            ErrorKind::AttributeError,
            "'list' object has no attribute 'lhs'",
        );
    }
    let mut eqs = if lhs == func && !rhs.has(func) {
        // The solution is already solved
        vec![eq]
    } else {
        // The solution is not solved, so try to solve it
        let floats = rsympy_core::basic::atoms(&eq, &[Pattern::Tag(Tag::Number)])
            .iter()
            .any(|i| i.is_Float());
        let flags = SolveFlags {
            force: Some(true),
            rational: if floats { Some(false) } else { None },
        };
        let eqsol = match catch(|| need::solve_one(&eq, func, flags)) {
            Ok(v) => v,
            Err(e)
                if e.kind.is_subclass_of(ErrorKind::NotImplementedError)
                    || e.kind.is_subclass_of(ErrorKind::PolynomialError) =>
            {
                Vec::new()
            }
            Err(e) => reraise(e),
        };
        let _expand = |expr: &Expr| {
            let (_numer, denom) = expr.as_numer_denom();
            if denom.is_Add() {
                expr.clone()
            } else {
                powsimp_deep_exp(&expand(expr))
            }
        };
        let mut eqs: Vec<Expr> = if eqsol.is_empty() {
            vec![eq]
        } else {
            eqsol.iter().map(|t| equality(func, &_expand(t))).collect()
        };
        // special simplification of the lhs.
        if hint.starts_with("1st_homogeneous_coeff") {
            for eqi in &mut eqs {
                let mut newi = logcombine(eqi, true);
                let (lhs, rhs) = sides(&newi);
                if lhs.is_cls(C::Log) && *rhs == s::zero() {
                    newi = equality(&ops::div(lhs.arg(0), &c1), &c1);
                }
                *eqi = newi;
            }
        }
        eqs
    };

    // We cleaned up the constants before solving to help the solve engine
    // with a simpler expression, but the solved expression could have
    // introduced things like -C1, so rerun constantsimp() one last time
    // before returning.
    for eqi in &mut eqs {
        *eqi = constant_renumber(&constantsimp(eqi, &constants), Some(&ode_free), None);
    }
    Sols::from_vec(eqs)
}

/// `oo` as a result of [`ode_sol_simplicity`].
pub const NOT_SIMPLE: i64 = i64::MAX;

/// `ode_sol_simplicity(sol, func, trysolving=True)`; [`NOT_SIMPLE`] is `oo`.
pub fn ode_sol_simplicity(sol: &Sols, func: &Expr, trysolving: bool) -> i64 {
    let length = |e: &Expr| e.to_string().chars().count() as i64;
    let sol = match sol {
        Sols::One(e) => e,
        Sols::Many(v) => {
            // See if there are Integrals
            for i in v {
                if ode_sol_simplicity(&Sols::One(i.clone()), func, trysolving) == NOT_SIMPLE {
                    return NOT_SIMPLE;
                }
            }
            // len(str(sol)) of a list
            let separators = 2 * v.len().saturating_sub(1) as i64;
            return v.iter().map(length).sum::<i64>() + separators + 2;
        }
    };
    if sol.has_cls(C::Integral) {
        return NOT_SIMPLE;
    }
    // First, see if they are already solved
    let (lhs, rhs) = sides(sol);
    if lhs == func && !rhs.has(func) || rhs == func && !lhs.has(func) {
        return -2;
    }
    // We are not so lucky, try solving manually
    if trysolving {
        match catch(|| need::solve_one(sol, func, SolveFlags::default())) {
            Ok(v) if v.is_empty() => {}
            Ok(_) => return -1,
            Err(e) if e.kind.is_subclass_of(ErrorKind::NotImplementedError) => {}
            Err(e) => reraise(e),
        }
    }
    // Finally, a naive computation based on the length of the string version
    // of the expression.
    length(sol)
}

/// `_extract_funcs(eqs)`.
pub fn _extract_funcs(eqs: &[Expr]) -> Vec<Expr> {
    let mut funcs: Vec<Expr> = Vec::new();
    for eq in eqs {
        for d in preorder_traversal(eq, Keys::None).filter(|n| n.is_cls(C::Derivative)) {
            for f in applied_undefs(&d) {
                if !funcs.contains(&f) {
                    funcs.push(f);
                }
            }
        }
    }
    funcs
}

/// `_handle_Integral(expr, func, hint)`.
#[allow(non_snake_case)]
pub fn _handle_Integral(expr: &Expr, hint: &str) -> Expr {
    if hint == "nth_linear_constant_coeff_homogeneous" || hint.ends_with("_Integral") {
        expr.clone()
    } else {
        doit(expr)
    }
}

/// `_remove_redundant_solutions(eq, solns, order, var)`.
pub fn _remove_redundant_solutions(eq: &Expr, solns: &[Expr], order: i64, var: &Expr) -> Vec<Expr> {
    let mut unique_solns: Vec<Expr> = Vec::new();
    'solns: for soln1 in solns {
        for soln2 in unique_solns.clone() {
            if _is_special_case_of(soln1, &soln2, eq, order, var) {
                continue 'solns;
            } else if _is_special_case_of(&soln2, soln1, eq, order, var)
                && let Some(i) = unique_solns.iter().position(|s| *s == soln2)
            {
                unique_solns.remove(i);
            }
        }
        unique_solns.push(soln1.clone());
    }
    unique_solns
}

/// `expr.getO()`
pub(crate) fn get_o(e: &Expr) -> Option<Expr> {
    if e.is_Order() {
        return Some(e.clone());
    }
    let args: Vec<Expr> = e.args().iter().filter(|a| a.is_Order()).cloned().collect();
    (e.is_Add() && !args.is_empty()).then(|| rsympy_core::add::new_rawargs(e, args))
}

/// `expr.removeO()`
pub(crate) fn remove_o(e: &Expr) -> Expr {
    if e.is_Order() {
        return s::zero();
    }
    if !e.is_Add() {
        return e.clone();
    }
    let args = e.args().iter().filter(|a| !a.is_Order()).cloned().collect();
    rsympy_core::add::new_rawargs(e, args)
}

/// `_is_special_case_of(soln1, soln2, eq, order, var)`.
fn _is_special_case_of(soln1: &Expr, soln2: &Expr, eq: &Expr, order: i64, var: &Expr) -> bool {
    // In case the solution is in implicit form we subtract the sides
    let minus = |e: &Expr| {
        let (lhs, rhs) = sides(e);
        ops::sub(rhs, lhs)
    };
    let mut soln1 = minus(soln1);
    let mut soln2 = minus(soln2);

    // Work for the series solution
    match (soln1.has_cls(C::Order), soln2.has_cls(C::Order)) {
        (true, true) => {
            if get_o(&soln1) != get_o(&soln2) {
                return false;
            }
            soln1 = remove_o(&soln1);
            soln2 = remove_o(&soln2);
        }
        (false, false) => {}
        _ => return false,
    }

    let free = eq.free_symbols();
    let constants = |e: &Expr| {
        let mut v = e.free_symbols();
        v.retain(|c| !free.contains(c));
        v
    };
    let constants1 = constants(&soln1);
    let constants2 = constants(&soln2);
    let new = get_numbered_constants(&[soln1.clone(), soln2.clone()], constants1.len(), 1, "C");
    for (c_old, c_new) in constants1.iter().zip(&new) {
        soln1 = soln1.subs(c_old, c_new);
    }

    // n equations for sol1 = sol2, sol1'=sol2', ...
    let mut lhs = soln1;
    let mut rhs = soln2;
    let mut eqns = vec![equality(&lhs, &rhs)];
    for _ in 1..order {
        lhs = lhs.diff(var);
        rhs = rhs.diff(var);
        eqns.push(equality(&lhs, &rhs));
    }

    // BooleanTrue/False awkwardly show up for trivial equations
    if eqns.iter().any(|eq| eq.is_cls(C::BooleanFalse)) {
        return false;
    }
    eqns.retain(|eq| !eq.is_cls(C::BooleanTrue));

    // (solve(eqns, set()) is [], while without symbols it would take all)
    if constants2.is_empty() {
        return false;
    }
    let constant_solns = match catch(|| need::solve_dicts(&eqns, &constants2)) {
        Ok(v) => v,
        Err(e) if e.kind.is_subclass_of(ErrorKind::NotImplementedError) => return false,
        Err(e) => reraise(e),
    };
    for constant_soln in &constant_solns {
        for eq in &eqns {
            if need::checksol(&minus(eq), constant_soln) != Some(true) {
                return false;
            }
        }
    }

    // If any solution gives all constants as expressions that don't depend on
    // x then there exists constants for soln2 that give soln1
    constant_solns
        .iter()
        .any(|soln| !soln.values().any(|c| c.has(var)))
}

/// `checkinfsol(eq, infinitesimals, func=None, order=None)`; each item of
/// `infinitesimals` holds the values of `xi(x, f(x))` and `eta(x, f(x))`.
pub fn checkinfsol(
    eq: &Expr,
    infinitesimals: &[PyDict<Expr, Expr>],
    func: Option<&Expr>,
    order: Option<i64>,
) -> Vec<(bool, Expr)> {
    use alg::X;
    use rsympy_core::functions::{call_undefined, undefined_function};
    let mut eq = eq.clone();
    if eq.is_cls(C::Equality) {
        eq = ops::sub(eq.arg(0), eq.arg(1));
    }
    let func = match func {
        Some(f) => f.clone(),
        None => {
            let (e, f) = _preprocess(&eq, None, Some("_Integral"));
            eq = e;
            f
        }
    };
    let [x] = func.args() else {
        raise(
            ErrorKind::ValueError,
            "ODE's have only one independent variable",
        );
    };
    let order = order
        .filter(|o| *o != 0)
        .unwrap_or_else(|| ode_order(&eq, &func));
    if order != 1 {
        raise(
            ErrorKind::NotImplementedError,
            "Lie groups solver has been implemented only for first order differential equations",
        );
    }
    let df = func.diff(x);
    let w = |n: &str| X(wild_with(n, vec![Pattern::Expr(df.clone())], vec![], &[]));
    let (a, b) = (w("a"), w("b"));
    let r = collect(&expand(&eq), std::slice::from_ref(&df), None, false)
        .match_(&(&a * X::from(&df) + &b));
    let h = if r.is_some() {
        let ratio = X(get_wild(&r, &b)) / X(get_wild(&r, &a));
        -X(need::simplify(&ratio))
    } else {
        match catch(|| need::solve_one(&eq, &df, SolveFlags::default())) {
            // Find infinitesimals for one solution
            Ok(sol) => match sol.first() {
                Some(h) => X::from(h),
                None => raise(ErrorKind::IndexError, "list index out of range"),
            },
            Err(e) if e.kind.is_subclass_of(ErrorKind::NotImplementedError) => raise(
                ErrorKind::NotImplementedError,
                "Infinitesimals for the first order ODE could not be found",
            ),
            Err(e) => reraise(e),
        }
    };
    let y = &dummy(Some("y"), &[]);
    let h = h.sub_s(&func, y);
    let of = |name: &str, second: &Expr| {
        let f = undefined_function(name, &[]);
        X(call_undefined(&f, vec![x.clone(), second.clone()]))
    };
    let (xi, eta) = (of("xi", y), of("eta", y));
    let (dxi, deta) = (of("xi", &func), of("eta", &func));
    let two = &Expr::integer(2);
    let pde =
        eta.d(x) + (eta.d(y) - xi.d(x)) * &h - xi.d(y) * h.pw(two) - &xi * h.d(x) - &eta * h.d(y);
    infinitesimals
        .iter()
        .map(|sol| {
            let value = |k: &X| match sol.get(&k.0) {
                Some(e) => e.subs(&func, y),
                None => raise(ErrorKind::KeyError, k.to_string()),
            };
            let tsol = vec![(xi.0.clone(), value(&dxi)), (eta.0.clone(), value(&deta))];
            let sol = need::simplify(&doit(&subs(&pde, SubsArgs::Unordered(tsol), false)));
            if sol.truthy() {
                (false, sol.subs(y, &func))
            } else {
                (true, s::zero())
            }
        })
        .collect()
}

/// `homogeneous_order(eq, *symbols)`; `None` when it is not homogeneous.
pub fn homogeneous_order(eq: &Expr, symbols: &[Expr]) -> Option<Expr> {
    if symbols.is_empty() {
        raise(
            ErrorKind::ValueError,
            "homogeneous_order: no symbols were given.",
        );
    }
    let mut symset: Vec<Expr> = Vec::new();
    for i in symbols {
        if !symset.contains(i) {
            symset.push(i.clone());
        }
    }
    let mut eq = eq.clone();

    // The following are not supported
    if has(
        &eq,
        &[Pattern::Class(C::Order), Pattern::Class(C::Derivative)],
    ) {
        return None;
    }
    // These are all constants
    if eq.is_Number() || eq.is_NumberSymbol() || eq.is_number() {
        return Some(s::zero());
    }

    // Replace all functions with dummy variables
    let mut newsyms: Vec<Expr> = Vec::new();
    let functions: Vec<Expr> = symset.iter().filter(|j| j.is_Function()).cloned().collect();
    for i in functions {
        if i.args().iter().any(|a| !symset.contains(a)) {
            return None;
        }
        let dummyvar = dummy(Some(&format!("d{}", newsyms.len())), &[]);
        eq = eq.subs(&i, &dummyvar);
        symset.retain(|s| *s != i);
        newsyms.push(dummyvar);
    }
    symset.extend(newsyms);

    if !eq.free_symbols().iter().any(|s| symset.contains(s)) {
        return None;
    }

    // assuming order of a nested function can only be equal to zero
    if eq.is_a(Tag::Function) {
        let order = homogeneous_order(eq.arg(0), &symset);
        return (order == Some(s::zero())).then(s::zero);
    }

    // make the replacement of x with x*t and see if t can be factored out
    let t = dummy(Some("t"), &[(Fact::Positive, true)]); // It is sufficient that t > 0
    let reps = symset
        .iter()
        .map(|i| (i.clone(), ops::mul(&t, i)))
        .collect();
    let eq = subs(&eq, SubsArgs::Sequence(reps), false);
    let Some(eqs) = need::separatevars(&eq, std::slice::from_ref(&t), true, false) else {
        raise(
            ErrorKind::TypeError,
            "'NoneType' object is not subscriptable",
        );
    };
    let eqs = eqs.get(&t).expect("separatevars has a key for each symbol");
    if eqs.is_cls(C::One) {
        return Some(s::zero()); // there was no term with only t
    }
    let (_i, d) = eqs.as_independent(&[Pattern::Expr(t.clone())], Some(false));
    let (b, e) = d.as_base_exp();
    (b == t).then_some(e)
}
