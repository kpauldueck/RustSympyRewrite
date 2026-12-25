//! `sympy.solvers.pde`: `pdsolve`, `classify_pde`, `checkpdesol` and
//! `pde_separate`.

use std::rc::Rc;
use std::sync::Arc;

use rsympy_core::add::add;
use rsympy_core::basic::{Pattern, SubsArgs, atoms, has, subs};
use rsympy_core::concrete::{Limit, integral};
use rsympy_core::derivative::diff;
use rsympy_core::error::{ErrorKind, catch, catch_kind, not_ported, raise, reraise};
use rsympy_core::expr::{Expr, UndefData};
use rsympy_core::functions::Hints as DoitHints;
use rsympy_core::functions::application::{FunctionClass, undefined_function};
use rsympy_core::matching::Repl;
use rsympy_core::numbers::s;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, new_set, py_eq, sympify_expr, type_name};
use rsympy_core::py::PyDict;
use rsympy_core::relational::{equality, lhs, reversed, rhs};
use rsympy_core::simptools::collect;
use rsympy_core::subs_node::subs_seq;
use rsympy_core::symbol::{symbol, wild_with};
use rsympy_core::{ClassId as C, Tag};

use crate::deutils::{
    _desolve, _preprocess, DesolveOptions, DesolveResult, Desolved, HintMatch, Hints, Key, Kind,
    MatchDict, checked_equation_arg, equation_arg, item, ode_order,
};
use crate::need::{self, SolveFlags};
use crate::ode::ode::{Sols, dsolve, dsolve_hint};

/// `allhints`.
pub const ALLHINTS: [&str; 4] = [
    "1st_linear_constant_coeff_homogeneous",
    "1st_linear_constant_coeff",
    "1st_linear_constant_coeff_Integral",
    "1st_linear_variable_coeff",
];

/// `match[match['b']]` and so on.
fn wild_value(m: &MatchDict, name: &'static str) -> Expr {
    item(m, &item(m, name))
}

/// `r.update({'b': b, ...})`
fn match_dict(r: &Repl, wilds: &[(&'static str, &Expr)]) -> HintMatch {
    let mut m: MatchDict = r.iter().map(|(k, v)| (Key::from(k), v.clone())).collect();
    for &(name, w) in wilds {
        m.insert(name.into(), w.clone());
    }
    HintMatch::Dict(m)
}

/// `e == 0` for a SymPy object `e` and the Python int.
fn is_zero(e: &Expr) -> bool {
    py_eq(&Obj::Expr(e.clone()), &Obj::Int(0.into()))
}

fn expand(e: &Expr) -> Expr {
    e.expand(true, &DoitHints::default())
}

/// `e.has(*others)`.
fn has_any(e: &Expr, others: &[Expr]) -> bool {
    let p: Vec<Pattern> = others.iter().cloned().map(Pattern::Expr).collect();
    has(e, &p)
}

/// `set.add(item)`.
fn set_add(set: &mut Vec<Expr>, item: Expr) {
    if !set.contains(&item) {
        set.push(item);
    }
}

/// `func.func`.
fn func_of(func: &Expr) -> FunctionClass {
    FunctionClass::of(func).unwrap_or_else(|| not_ported("a PDE for something that is no function"))
}

/// `func.args[0]` and `func.args[1]`.
fn xy(func: &Expr) -> (Expr, Expr) {
    match func.args() {
        [x, y, ..] => (x.clone(), y.clone()),
        _ => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

/// `seq[0]`.
fn first(seq: &[Expr]) -> Expr {
    match seq.first() {
        Some(e) => e.clone(),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    }
}

// ---------------------------------------------------------------------------
// pdsolve

/// What `pdsolve` returns.
#[derive(Clone, Debug)]
pub enum PdsolveResult {
    /// The solution, an equation.
    Sol(Expr),
    /// The dict for the meta-hints `"all"`, `"all_Integral"`, `"best"`.
    All {
        order: i64,
        default: Option<String>,
        sols: Vec<(String, Expr)>,
    },
}

/// `_desolve`'s `type='pde'`.
const KIND: Kind = Kind {
    classifier: |eq, func, _, prep, _| {
        classify_pde_dict(eq, Some(func), prep)
            .expect("_desolve has made an expression of an Equality, so dict=True is not lost")
    },
    allhints: &ALLHINTS,
    string: "PDE ",
    dummy: "p",
};

/// `pdsolve(eq, func, hint, solvefun=solvefun)`. `solvefun` defaults to
/// `Function('F')`.
pub fn pdsolve(
    eq: &Expr,
    func: Option<&Expr>,
    hint: &str,
    solvefun: Option<&FunctionClass>,
) -> PdsolveResult {
    let default_fun;
    let solvefun = match solvefun {
        Some(f) => f,
        None => {
            default_fun = FunctionClass::Undefined(undefined_function("F", &[], None));
            &default_fun
        }
    };
    // See the docstring of _desolve for more details.
    let hints = _desolve(eq, func, hint, true, &KIND, &DesolveOptions::default());
    let (eq, hints) = match hints {
        DesolveResult::One(h) => return PdsolveResult::Sol(helper_simplify(&h, solvefun)),
        DesolveResult::All { eq, hints } => (eq, hints),
    };
    // TODO : 'best' hint should be implemented when adequate
    // number of hints are added.
    let gethints = classify_pde_dict(&eq, None, true).expect("eq is no Equality");
    let mut sols = Vec::new();
    for h in &hints {
        match catch(|| helper_simplify(h, solvefun)) {
            Ok(rv) => sols.push((h.hint.clone(), rv)),
            // failed_hints[hint] = detail
            Err(e) if e.kind == ErrorKind::NotImplementedError => {
                not_ported("pdsolve(hint='all') with an exception among the values")
            }
            Err(e) => reraise(e),
        }
    }
    PdsolveResult::All {
        order: gethints.order,
        default: gethints.default,
        sols,
    }
}

/// `_helper_simplify(eq, hint, func, order, match, solvefun)`.
fn helper_simplify(h: &Desolved, solvefun: &FunctionClass) -> Expr {
    let HintMatch::Dict(m) = &h.matched else {
        unreachable!("classify_pde stores dicts")
    };
    let hint = h.hint.as_str();
    let sol = match hint.strip_suffix("_Integral").unwrap_or(hint) {
        "1st_linear_constant_coeff_homogeneous" => {
            pde_1st_linear_constant_coeff_homogeneous(&h.func, m, solvefun)
        }
        "1st_linear_constant_coeff" => pde_1st_linear_constant_coeff(&h.func, m, solvefun),
        "1st_linear_variable_coeff" => pde_1st_linear_variable_coeff(&h.func, m, solvefun),
        _ => raise(ErrorKind::KeyError, format!("pde_{hint}")),
    };
    handle_integral(&sol, hint)
}

/// `_handle_Integral(expr, func, order, hint)`.
fn handle_integral(expr: &Expr, hint: &str) -> Expr {
    if hint.ends_with("_Integral") {
        expr.clone()
    } else if hint == "1st_linear_constant_coeff" {
        need::simplify(&expr.doit(&DoitHints::default()))
    } else {
        expr.clone()
    }
}

// ---------------------------------------------------------------------------
// classify_pde

/// `classify_pde(eq, func, prep=prep)`: the hints that apply, the default
/// one first.
pub fn classify_pde(eq: &Expr, func: Option<&Expr>, prep: bool) -> Vec<String> {
    match classify_pde_dict(eq, func, prep) {
        Ok(h) => h.ordered_hints,
        Err(t) => t,
    }
}

/// `classify_pde(eq, func, dict=True, prep=prep)`. As in SymPy, `dict` is
/// forgotten for an Equality whose right side is not 0: `Err` has the
/// tuple it returns then.
pub fn classify_pde_dict(eq: &Expr, func: Option<&Expr>, prep: bool) -> Result<Hints, Vec<String>> {
    if let Some(func) = func
        && func.args().len() != 2
    {
        raise(
            ErrorKind::NotImplementedError,
            "Right now only partial differential equations of two variables are supported",
        );
    }
    let mut func = func.cloned();
    if prep || func.is_none() {
        let (_, func_) = _preprocess(eq, func.as_ref(), Some("_Integral"));
        func.get_or_insert(func_);
    }
    let func = func.expect("set above");
    let mut eq = eq.clone();
    if eq.is_cls(C::Equality) {
        if !is_zero(&rhs(&eq)) {
            return Err(classify_pde(&(lhs(&eq) - rhs(&eq)), Some(&func), true));
        }
        eq = lhs(&eq);
    }

    let (x, y) = xy(&func);
    let fxy = func_of(&func).call(vec![x.clone(), y.clone()]);
    let fx = fxy.diff(&x);
    let fy = fxy.diff(&y);

    // TODO : For now pde.py uses support offered by the ode_order function
    // to find the order with respect to a multi-variable function. An
    // improvement could be to classify the order of the PDE on the basis of
    // individual variables.
    let order = ode_order(&eq, &fxy);
    let mut hints = Hints {
        order,
        default: None,
        ordered_hints: Vec::new(),
        matches: PyDict::new(),
    };
    if order == 0 {
        return Ok(hints);
    }

    let eq = expand(&eq);
    let wild = |name: &str, exclude: &[&Expr]| {
        let exclude = exclude.iter().map(|e| Pattern::Expr((*e).clone()));
        wild_with(name, exclude.collect(), vec![], &[])
    };
    let a = wild("a", &[&fxy]);
    let b = wild("b", &[&fxy, &fx, &fy, &x, &y]);
    let c = wild("c", &[&fxy, &fx, &fy, &x, &y]);
    let d = wild("d", &[&fxy, &fx, &fy, &x, &y]);
    let e = wild("e", &[&fxy, &fx, &fy]);
    let n = wild("n", &[&x, &y]);
    // Try removing the smallest power of f(x,y)
    // from the highest partial derivatives of f(x,y)
    let mut reduced_eq = eq.clone();
    if eq.is_Add() {
        let mut power: Option<Expr> = None;
        // set(combinations_with_replacement((x,y), order)): the smallest
        // power is the same in any order
        for ny in 0..=order {
            let mut i = vec![x.clone(); (order - ny) as usize];
            i.resize(order as usize, y.clone());
            let coeff = eq.coeff(&diff(&fxy, &i), 1, false);
            if coeff == s::one() {
                continue;
            }
            if let Some(m) = coeff.match_(&(&a * fxy.pow(&n)))
                && !m.is_empty()
                && m.get(&a).expect("a is matched").truthy()
            {
                let mn = m.get(&n).expect("n is matched");
                if power
                    .as_ref()
                    .is_none_or(|p| rsympy_core::ops::lt(mn, p).truthy())
                {
                    power = Some(mn.clone());
                }
            }
        }
        if let Some(power) = power
            && power.truthy()
        {
            let den = fxy.pow(&power);
            reduced_eq = add(eq.args().iter().map(|arg| arg / &den).collect());
        }
    }

    if order == 1 {
        reduced_eq = collect(&reduced_eq, std::slice::from_ref(&fxy), None, false);
        let pattern = |b: &Expr, c: &Expr, d: &Expr| b * &fx + c * &fy + d * &fxy + &e;
        let r = reduced_eq.match_(&pattern(&b, &c, &d));
        if let Some(r) = r.filter(|r| !r.is_empty()) {
            let get = |w: &Expr| r.get(w).expect("the wild is matched").clone();
            if !get(&e).truthy() {
                // Linear first-order homogeneous partial-differential
                // equation with constant coefficients
                hints.matches.insert(
                    "1st_linear_constant_coeff_homogeneous".to_string(),
                    match_dict(&r, &[("b", &b), ("c", &c), ("d", &d)]),
                );
            } else if !is_zero(&(get(&b).powi(2) + get(&c).powi(2))) {
                // Linear first-order general partial-differential
                // equation with constant coefficients
                let m = match_dict(&r, &[("b", &b), ("c", &c), ("d", &d), ("e", &e)]);
                for hint in &ALLHINTS[1..3] {
                    hints.matches.insert(hint.to_string(), m.clone());
                }
            }
        } else {
            let b = wild("b", &[&fxy, &fx, &fy]);
            let c = wild("c", &[&fxy, &fx, &fy]);
            let d = wild("d", &[&fxy, &fx, &fy]);
            let r = reduced_eq.match_(&pattern(&b, &c, &d));
            if let Some(r) = r.filter(|r| !r.is_empty()) {
                hints.matches.insert(
                    "1st_linear_variable_coeff".to_string(),
                    match_dict(&r, &[("b", &b), ("c", &c), ("d", &d), ("e", &e)]),
                );
            }
        }
    }

    // Order keys based on allhints.
    hints.ordered_hints = ALLHINTS
        .into_iter()
        .filter(|i| hints.matches.contains_key(*i))
        .map(str::to_string)
        .collect();
    hints.default = hints.ordered_hints.first().cloned();
    Ok(hints)
}

// ---------------------------------------------------------------------------
// checkpdesol

/// `checkpdesol(pde, sol, func, solve_for_func)` for a single solution:
/// `(True, 0)`, or `(False, what is left over)`. (A solution whose function
/// `solve` finds in several forms gives a list.)
#[derive(Clone, Debug)]
pub enum CheckResult {
    One(bool, Expr),
    Many(Vec<CheckResult>),
}

/// The function a PDE is about, when `checkpdesol` was not given one.
fn check_func(pde: &Expr, sols: &[Expr]) -> Expr {
    let found = catch_kind(ErrorKind::ValueError, || {
        _preprocess(&lhs(pde), None, Some("_Integral")).1
    });
    if let Some(func) = found {
        return func;
    }
    let mut funcs = Vec::new();
    for s in sols {
        for f in atoms(s, &[Pattern::Tag(Tag::AppliedUndef)]) {
            set_add(&mut funcs, f);
        }
    }
    match <[Expr; 1]>::try_from(funcs) {
        Ok([f]) => f,
        Err(_) => raise(
            ErrorKind::ValueError,
            "must pass func arg to checkpdesol for this case.",
        ),
    }
}

/// `pde if isinstance(pde, Equality) else Eq(pde, 0)`.
fn as_equation(pde: &Expr) -> Expr {
    if pde.is_cls(C::Equality) {
        pde.clone()
    } else {
        equality(pde, &s::zero())
    }
}

/// `checkpdesol(pde, sol, func, solve_for_func)`.
pub fn checkpdesol(
    pde: &Expr,
    sol: &Expr,
    func: Option<&Expr>,
    solve_for_func: bool,
) -> CheckResult {
    // Converting the pde into an equation
    let pde = as_equation(pde);
    // If no function is given, try finding the function present.
    let func = match func {
        Some(f) => f.clone(),
        None => check_func(&pde, std::slice::from_ref(sol)),
    };
    // Convert solution into an equation
    let mut sol = sol.clone();
    if !sol.is_cls(C::Equality) {
        sol = equality(&func, &sol);
    } else if rhs(&sol) == func {
        sol = reversed(&sol);
    }
    // Try solving for the function
    let solved = lhs(&sol) == func && !rhs(&sol).has(&func);
    if solve_for_func && !solved {
        let solved = need::solve_one(&sol, &func, SolveFlags::default());
        match &solved[..] {
            [] => {}
            [one] => return checkpdesol(&pde, &equality(&func, one), Some(&func), false),
            many => {
                return CheckResult::Many(
                    many.iter()
                        .map(|t| checkpdesol(&pde, &equality(&func, t), Some(&func), false))
                        .collect(),
                );
            }
        }
    }
    // try direct substitution of the solution into the PDE and simplify
    if lhs(&sol) == func {
        let pde = lhs(&pde) - rhs(&pde);
        let r = need::simplify(&pde.subs(&func, &rhs(&sol)).doit(&DoitHints::default()));
        return CheckResult::One(r.is_cls(C::Zero), r);
    }
    raise(
        ErrorKind::NotImplementedError,
        format!("Unable to test if {sol} is a solution to {pde}."),
    )
}

// ---------------------------------------------------------------------------
// the solvers

/// `pde_1st_linear_constant_coeff_homogeneous(eq, func, order, match,
/// solvefun)`.
pub fn pde_1st_linear_constant_coeff_homogeneous(
    func: &Expr,
    m: &MatchDict,
    solvefun: &FunctionClass,
) -> Expr {
    let (x, y) = &xy(func);
    let fxy = func_of(func).call(vec![x.clone(), y.clone()]);
    let b = &wild_value(m, "b");
    let c = &wild_value(m, "c");
    let d = &wild_value(m, "d");
    let arg = -d / (b.powi(2) + c.powi(2)) * (b * x + c * y);
    equality(&fxy, &(exp(&arg) * solvefun.call(vec![c * x - b * y])))
}

fn exp(e: &Expr) -> Expr {
    rsympy_core::functions::call(C::Exp, vec![e.clone()])
}

/// `pde_1st_linear_constant_coeff(eq, func, order, match, solvefun)`.
pub fn pde_1st_linear_constant_coeff(func: &Expr, m: &MatchDict, solvefun: &FunctionClass) -> Expr {
    let xi = &symbol("xi");
    let eta = &symbol("eta");
    let (x, y) = &xy(func);
    let fxy = func_of(func).call(vec![x.clone(), y.clone()]);
    let b = &wild_value(m, "b");
    let c = &wild_value(m, "c");
    let d = &wild_value(m, "d");
    let e = -wild_value(m, "e");
    let expterm = exp(&(-d / (b.powi(2) + c.powi(2)) * xi));
    let functerm = solvefun.call(vec![eta.clone()]);
    // (one dict, or an empty list, for a linear system)
    let solvedict = need::solve_dicts(
        &[b * x + c * y - xi, c * x - b * y - eta],
        &[x.clone(), y.clone()],
    );
    // Integral should remain as it is in terms of xi,
    // doit() should be done in _handle_Integral.
    let integrand = subs(
        &(s::one() / &expterm * e),
        SubsArgs::Unordered(
            solvedict
                .iter()
                .flat_map(PyDict::iter)
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect(),
        ),
        false,
    );
    let limit = Limit::Seq(vec![Some(xi.clone()), Some(b * x + c * y)]);
    let genterm = s::one() / (b.powi(2) + c.powi(2)) * integral(&integrand, &[limit]);
    equality(
        &fxy,
        &subs_seq(
            &(expterm * (functerm + genterm)),
            vec![eta.clone(), xi.clone()],
            vec![c * x - b * y, b * x + c * y],
        ),
    )
}

/// `sol.free_symbols - eq.free_symbols - {x, y}`.
fn new_symbols(sol: &Expr, eq: &Expr, x: &Expr, y: &Expr) -> Vec<Expr> {
    let old = eq.free_symbols();
    let mut syms = sol.free_symbols();
    syms.retain(|s| !old.contains(s) && s != x && s != y);
    syms
}

/// `pde_1st_linear_variable_coeff(eq, func, order, match, solvefun)`.
pub fn pde_1st_linear_variable_coeff(func: &Expr, m: &MatchDict, solvefun: &FunctionClass) -> Expr {
    let eta = symbol("eta");
    let f = func_of(func);
    let (x, y) = &xy(func);
    let fxy = f.call(vec![x.clone(), y.clone()]);
    let b = &wild_value(m, "b");
    let c = &wild_value(m, "c");
    let d = &wild_value(m, "d");
    let e = &-wild_value(m, "e");

    if !d.truthy() {
        // To deal with cases like b*ux = e or c*uy = e
        if !(b.truthy() && c.truthy()) {
            // (a NotImplementedError of integrate is raised again as one)
            if c.truthy() {
                let tsol = need::integrate(&(e / c), y);
                return equality(&fxy, &(solvefun.call(vec![x.clone()]) + tsol));
            }
            if b.truthy() {
                let tsol = need::integrate(&(e / b), x);
                return equality(&fxy, &(solvefun.call(vec![y.clone()]) + tsol));
            }
        }
    }

    // To deal with cases when c (or b) is 0, a simpler method is used.
    // The PDE reduces to b*(u.diff(x)) + d*u = e, which is a linear ODE in x
    let linear = |b: &Expr, x: &Expr, other: &Expr| {
        let fx = f.call(vec![x.clone()]);
        let plode = fx.diff(x) * b + d * &fx - e;
        let sol = one_solution(dsolve(&plode, Some(&fx)));
        let syms = new_symbols(&sol, &plode, x, other);
        equality(
            &fxy,
            &simplify_variable_coeff(&rhs(&sol), &syms, solvefun, other),
        )
    };
    if !c.truthy() {
        return linear(b, x, y);
    }
    if !b.truthy() {
        return linear(c, y, x);
    }

    let dummy = FunctionClass::Undefined(undefined_function("d", &[], None));
    let dx = &dummy.call(vec![x.clone()]);
    let h = (c / b).subs(y, dx);
    let sol = match dsolve(&(dx.diff(x) - &h), Some(dx)) {
        Sols::One(sol) => sol,
        Sols::Many(sols) => first(&sols),
    };
    let solsym = new_symbols(&sol, &h, x, y);
    let [solsym] = &solsym[..] else {
        raise(
            ErrorKind::NotImplementedError,
            "Cannot solve the partial differential equation due to inability of constantsimp",
        )
    };
    let etat = first(&need::solve_one(&sol, solsym, SolveFlags::default())).subs(dx, y);
    let ysub = first(&need::solve_one(&(eta - &etat), y, SolveFlags::default()));
    let fx = &f.call(vec![x.clone()]);
    let deq = (b * fx.diff(x) + d * fx - e).subs(y, &ysub);
    let fin = rhs(&one_solution(dsolve_hint(&deq, Some(fx), "1st_linear")));
    let finsyms = new_symbols(&fin, &deq, x, y);
    let r = simplify_variable_coeff(&fin, &finsyms, solvefun, &etat);
    equality(&fxy, &r)
}

/// `dsolve(...)` where SymPy goes on to use an attribute of its answer.
fn one_solution(sol: Sols) -> Expr {
    match sol {
        Sols::One(sol) => sol,
        Sols::Many(_) => raise(
            ErrorKind::AttributeError,
            "'list' object has no attribute 'free_symbols'",
        ),
    }
}

/// `_simplify_variable_coeff(sol, syms, func, funcarg)`.
fn simplify_variable_coeff(
    sol: &Expr,
    syms: &[Expr],
    func: &FunctionClass,
    funcarg: &Expr,
) -> Expr {
    let eta = symbol("eta");
    let fin = match syms {
        [sym] => sol.subs(sym, &func.call(vec![funcarg.clone()])),
        [] => raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'final' where it is not associated with a value",
        ),
        // (SymPy keeps the substitution for the last symbol of the set)
        _ => not_ported("_simplify_variable_coeff with several constants: depends on set order"),
    };
    need::simplify(&fin.subs(&eta, funcarg))
}

// ---------------------------------------------------------------------------
// separation of variables

/// `pde_separate(eq, fun, sep, strategy)`: `None` when the variables do not
/// separate.
pub fn pde_separate(eq: &Expr, fun: &Expr, sep: &[Expr], strategy: &str) -> Option<[Expr; 2]> {
    let do_add = match strategy {
        "add" => true,
        "mul" => false,
        _ => raise(
            ErrorKind::ValueError,
            format!("Unknown strategy: {strategy}"),
        ),
    };
    if eq.is_cls(C::Equality) {
        if !is_zero(&rhs(eq)) {
            let eq = equality(&(lhs(eq) - rhs(eq)), &s::zero());
            return pde_separate_again(&eq, fun, sep, strategy);
        }
    } else {
        return pde_separate_again(&equality(eq, &s::zero()), fun, sep, strategy);
    }

    // Handle arguments
    let orig_args = fun.args();
    let subs_args: Vec<Expr> = sep.iter().flat_map(|s| s.args().to_vec()).collect();

    let functions = sep
        .iter()
        .cloned()
        .reduce(|a, b| if do_add { a + b } else { a * b })
        .unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "reduce() of empty iterable with no initial value",
            )
        });

    // Check whether variables match
    if subs_args.len() != orig_args.len() {
        raise(ErrorKind::ValueError, "Variable counts do not match");
    }
    // Check for duplicate arguments like  [X(x), u(x, y)]
    if (1..subs_args.len()).any(|i| subs_args[..i].contains(&subs_args[i])) {
        raise(
            ErrorKind::ValueError,
            "Duplicate substitution arguments detected",
        );
    }
    // Check whether the variables match
    if orig_args.iter().any(|a| !subs_args.contains(a))
        || subs_args.iter().any(|a| !orig_args.contains(a))
    {
        raise(ErrorKind::ValueError, "Arguments do not match");
    }

    // Substitute original function with separated...
    let mut result = lhs(eq).subs(fun, &functions).doit(&DoitHints::default());

    // Divide by terms when doing multiplicative separation
    if !do_add {
        if result.args().is_empty() {
            raise(
                ErrorKind::AttributeError,
                "'int' object has no attribute 'args'",
            );
        }
        result = result
            .args()
            .iter()
            .fold(s::zero(), |eq, i| eq + i / &functions);
    }

    let Some((svar, dvar)) = subs_args.split_first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    separate(&result, svar, dvar)
}

/// The recursive call of `pde_separate`, whose `Eq(..., 0)` may have
/// evaluated to a truth value: then `Eq(true, 0)`, which is false, is formed
/// again and again until Python gives up.
fn pde_separate_again(eq: &Expr, fun: &Expr, sep: &[Expr], strategy: &str) -> Option<[Expr; 2]> {
    if !eq.is_cls(C::Equality) {
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded",
        );
    }
    pde_separate(eq, fun, sep, strategy)
}

/// `_separate(eq, dep, others)`.
fn separate(eq: &Expr, dep: &Expr, others: &[Expr]) -> Option<[Expr; 2]> {
    let deps = [Pattern::Expr(dep.clone())];
    // FIRST PASS
    // Extract derivatives depending our separable variable...
    let mut terms = Vec::new();
    for term in eq.args() {
        if term.is_Mul() {
            for i in term.args() {
                if i.is_Derivative() && !has_any(i, others) {
                    set_add(&mut terms, term.clone());
                }
            }
        } else if term.is_Derivative() && !has_any(term, others) {
            set_add(&mut terms, term.clone());
        }
    }
    // Find the factor that we need to divide by
    let mut div = Vec::new();
    for term in &terms {
        let (ext, sep) = expand(term).as_independent(&deps, None);
        // Failed?
        if has_any(&sep, others) {
            return None;
        }
        set_add(&mut div, ext);
    }
    // FIXME: Find lcm() of all the divisors and divide with it, instead of
    // current hack :(
    // https://github.com/sympy/sympy/issues/4597
    let mut eq = eq.clone();
    if !div.is_empty() {
        // double sum required or some tests will fail
        eq = add(eq
            .args()
            .iter()
            .map(|term| need::simplify(&add(div.iter().map(|i| term / i).collect())))
            .collect());
    }
    // SECOND PASS - separate the derivatives
    let mut div = Vec::new();
    let mut lhs = s::zero();
    let mut rhs = s::zero();
    for term in eq.args() {
        // Check, whether we have already term with independent variable...
        if !has_any(term, others) {
            lhs = lhs + term;
            continue;
        }
        // ...otherwise, try to separate
        let (_, sep) = expand(term).as_independent(&deps, None);
        // Failed?
        if has_any(&sep, others) {
            return None;
        }
        // Extract the divisors
        set_add(&mut div, sep);
        rhs = rhs - expand(term);
    }
    // Do the division
    let fulldiv = div.into_iter().reduce(|a, b| a + b).unwrap_or_else(|| {
        raise(
            ErrorKind::TypeError,
            "reduce() of empty iterable with no initial value",
        )
    });
    let lhs = expand(&need::simplify(&(lhs / &fulldiv)));
    let rhs = expand(&need::simplify(&(rhs / &fulldiv)));
    // ...and check whether we were successful :)
    if has_any(&lhs, others) || rhs.has(dep) {
        return None;
    }
    Some([lhs, rhs])
}

// ---------------------------------------------------------------------------
// Python's names

fn str_obj(t: &str) -> Obj {
    Obj::str(t)
}

fn expr_arg(o: Option<Obj>) -> Expr {
    match o.expect("required") {
        Obj::Expr(e) => e,
        o => not_ported(format!("a PDE function with a {}", type_name(&o))),
    }
}

/// `func=None`.
fn func_arg(o: Option<Obj>) -> Option<Expr> {
    match o {
        None | Some(Obj::None) => None,
        o => Some(expr_arg(o)),
    }
}

fn string_arg(o: Option<Obj>, default: &str) -> String {
    match o {
        None => default.to_string(),
        Some(Obj::Str(t)) => t.to_string(),
        Some(o) => not_ported(format!("a PDE hint that is a {}", type_name(&o))),
    }
}

fn list_arg(o: Option<Obj>) -> Vec<Expr> {
    match o.expect("required") {
        Obj::List(l) => l.borrow().iter().map(sympify_expr).collect(),
        Obj::Tuple(t) => t.iter().map(sympify_expr).collect(),
        o => not_ported(format!("pde_separate with a {}", type_name(&o))),
    }
}

fn dict_obj(items: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(std::cell::RefCell::new(items.into())))
}

fn hints_obj(h: Hints) -> Obj {
    let mut items = vec![(str_obj("order"), Obj::Int(h.order.into()))];
    for (hint, m) in h.matches.iter() {
        let HintMatch::Dict(m) = m else {
            unreachable!("classify_pde stores dicts")
        };
        let d = m.iter().map(|(k, v)| {
            let k = match k {
                Key::Str(k) => str_obj(k),
                Key::Expr(k) => Obj::Expr(k.clone()),
            };
            (k, Obj::Expr(v.clone()))
        });
        items.push((str_obj(hint), dict_obj(d.collect())));
    }
    let default = h.default.as_deref().map_or(Obj::None, str_obj);
    items.push((str_obj("default"), default));
    if h.order != 0 {
        items.push((str_obj("ordered_hints"), strs_obj(&h.ordered_hints)));
    }
    dict_obj(items)
}

fn strs_obj(v: &[String]) -> Obj {
    Obj::tuple(v.iter().map(|t| str_obj(t)).collect())
}

fn check_obj(r: CheckResult) -> Obj {
    match r {
        CheckResult::One(ok, e) => Obj::tuple(vec![Obj::Bool(ok), Obj::Expr(e)]),
        CheckResult::Many(v) => Obj::list(v.into_iter().map(check_obj).collect()),
    }
}

fn solvefun_arg(o: Option<Obj>) -> Option<FunctionClass> {
    match o {
        None | Some(Obj::None) => None,
        Some(Obj::UndefFunction(f)) => Some(FunctionClass::Undefined(Arc::<UndefData>::clone(&f))),
        Some(o) => not_ported(format!("pdsolve with the solvefun {o:?}")),
    }
}

/// `checkpdesol` with Python's containers of solutions.
fn check_route(args: &mut Args) -> Obj {
    let [pde, sol, func, solve_for_func] = args.bind(["pde", "sol", "func", "solve_for_func"], 2);
    let pde = as_equation(&checked_equation_arg(pde, "checkpdesol"));
    let mut func = func_arg(func);
    let solve_for_func = solve_for_func.is_none_or(|v| v.truthy());
    let sol = sol.expect("required");
    let items: Vec<Expr> = match &sol {
        Obj::List(l) => l.borrow().iter().map(sympify_expr).collect(),
        Obj::Tuple(t) => t.iter().map(sympify_expr).collect(),
        Obj::Set(t) => t.iter().map(sympify_expr).collect(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().to_vec(),
        Obj::Expr(e) => return check_obj(checkpdesol(&pde, e, func.as_ref(), solve_for_func)),
        o => not_ported(format!("checkpdesol with a {}", type_name(o))),
    };
    if func.is_none() {
        func = Some(check_func(&pde, &items));
    }
    let checked: Vec<Obj> = items
        .iter()
        .map(|i| check_obj(checkpdesol(&pde, i, func.as_ref(), solve_for_func)))
        .collect();
    match sol {
        Obj::List(_) => Obj::list(checked),
        Obj::Tuple(_) => Obj::tuple(checked),
        Obj::Set(_) => new_set(checked),
        _ => sympify_expr(&Obj::tuple(checked)).into_obj(),
    }
}

trait IntoObj {
    fn into_obj(self) -> Obj;
}

impl IntoObj for Expr {
    fn into_obj(self) -> Obj {
        Obj::Expr(self)
    }
}

/// The functions of this module, by the name after `sympy.solvers.pde.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "pde_1st_linear_constant_coeff_homogeneous"
        | "pde_1st_linear_constant_coeff"
        | "pde_1st_linear_variable_coeff" => {
            let names = ["eq", "func", "order", "match", "solvefun"];
            let [_, func, _, given, solvefun] = args.bind(names, 5);
            let func = expr_arg(func);
            let m = crate::deutils::match_arg(given, name);
            let Some(solvefun) = solvefun_arg(solvefun) else {
                rsympy_core::parsing::eval::type_error("'NoneType' object is not callable");
            };
            let solve = match name {
                "pde_1st_linear_constant_coeff_homogeneous" => {
                    pde_1st_linear_constant_coeff_homogeneous
                }
                "pde_1st_linear_constant_coeff" => pde_1st_linear_constant_coeff,
                _ => pde_1st_linear_variable_coeff,
            };
            Obj::Expr(solve(&func, &m, &solvefun))
        }
        "pdsolve" => {
            const NAMES: [&str; 5] = ["eq", "func", "hint", "dict", "solvefun"];
            if let Some((k, _)) = args.kw.iter().find(|(k, _)| !NAMES.contains(&k.as_str())) {
                not_ported(format!("pdsolve with {k}"));
            }
            let [eq, func, hint, _, solvefun] = args.bind(NAMES, 1);
            let hint = string_arg(hint, "default");
            let solvefun = solvefun_arg(solvefun);
            match pdsolve(
                &equation_arg(eq, name),
                func_arg(func).as_ref(),
                &hint,
                solvefun.as_ref(),
            ) {
                PdsolveResult::Sol(e) => Obj::Expr(e),
                PdsolveResult::All {
                    order,
                    default,
                    sols,
                } => {
                    let mut items = vec![
                        (str_obj("order"), Obj::Int(order.into())),
                        (
                            str_obj("default"),
                            default.as_deref().map_or(Obj::None, str_obj),
                        ),
                    ];
                    items.extend(sols.into_iter().map(|(h, e)| (str_obj(&h), Obj::Expr(e))));
                    dict_obj(items)
                }
            }
        }
        "classify_pde" => {
            let prep = args.take("prep").is_none_or(|v| v.truthy());
            // (**kwargs are ignored)
            args.kw
                .retain(|(k, _)| matches!(k.as_str(), "eq" | "func" | "dict"));
            let [eq, func, dict] = args.bind(["eq", "func", "dict"], 1);
            let (eq, func) = (equation_arg(eq, name), func_arg(func));
            match classify_pde_dict(&eq, func.as_ref(), prep) {
                Ok(h) if dict.is_some_and(|d| d.truthy()) => hints_obj(h),
                Ok(h) => strs_obj(&h.ordered_hints),
                Err(t) => strs_obj(&t),
            }
        }
        "checkpdesol" => check_route(&mut args),
        "pde_separate" | "pde_separate_add" | "pde_separate_mul" => {
            let (parts, strategy) = if name == "pde_separate" {
                let [eq, fun, sep, strategy] = args.bind(["eq", "fun", "sep", "strategy"], 3);
                ([eq, fun, sep], string_arg(strategy, "mul"))
            } else {
                let strategy = name.rsplit('_').next().expect("add or mul");
                (args.bind(["eq", "fun", "sep"], 3), strategy.to_string())
            };
            let [eq, fun, sep] = parts;
            match pde_separate(&expr_arg(eq), &expr_arg(fun), &list_arg(sep), &strategy) {
                Some(v) => Obj::list(v.into_iter().map(Obj::Expr).collect()),
                None => Obj::None,
            }
        }
        _ => return Err(args),
    })
}
