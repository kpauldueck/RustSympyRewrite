//! `sympy.solvers.ode.nonhomogeneous`: the characteristic equations, and
//! the methods of undetermined coefficients and variation of parameters.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::compare::{SortKey, default_sort_key, key_lt, py_sort_by};
use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expand::expand_mul;
use rsympy_core::expr::Expr;
use rsympy_core::functions;
use rsympy_core::linear::lin_eq2dict;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, sympify_expr};
use rsympy_core::powsimp::{Combine, powsimp};
use rsympy_core::py::PyDict;
use rsympy_core::simptools::collect;
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, s};

use super::need_single::{
    Poly, coeff_key, is_rootof, separatevars_dict, simplify, solve_linear, sub_func_doit,
    trigsimp_deep, wronskian,
};
use super::ode::{expand, get_numbered_constants};
use super::single::first::mexpand;
use super::single::nth::euler_chareq;
use super::single::{
    Coeffs, arg0, dummy_named, eq, exp, get, integral, log, not_subscriptable, subs_dict, wild,
};
use crate::deutils::expr_arg;

/// `(i, reroot, imroot)` of a term `x**i*exp(reroot*x)*sin(imroot*x)`.
pub(crate) type Term = (i64, Expr, Expr);

/// `_test_term(coeff, func, order)`: whether `coeff*f(x).diff(x, order)` is
/// a term of an Euler equation, so whether `coeff` is a constant times
/// `x**order`. (As in SymPy, products need the factor `x**order` itself.)
pub(crate) fn _test_term(coeff: &Expr, func: &Expr, order: i64) -> bool {
    let x = arg0(func);
    if order < 0 {
        raise(ErrorKind::ValueError, "order should be greater than 0");
    }
    if *coeff == s::zero() {
        return true;
    }
    if order == 0 {
        return !coeff.free_symbols().contains(&x);
    }
    if coeff.is_Mul() {
        !coeff.has(func) && coeff.args().contains(&x.powi(order))
    } else if coeff.is_Pow() {
        coeff.as_base_exp() == (x, Expr::integer(order))
    } else {
        order == 1 && x == *coeff
    }
}

/// `collections.Counter(roots)`
fn counter(roots: &[Expr]) -> PyDict<Expr, i64> {
    let mut d = PyDict::new();
    for r in roots {
        *d.setdefault_with(r.clone(), || 0) += 1;
    }
    d
}

/// `_get_euler_characteristic_eq_sols(eq, func, match_obj)`: the solution of
/// the homogeneous Euler equation, and its terms.
pub(crate) fn _get_euler_characteristic_eq_sols(
    eqn: &Expr,
    func: &Expr,
    match_obj: &Coeffs,
) -> (Expr, Vec<Expr>) {
    let x = arg0(func);
    let zero = s::zero();

    // First, set up characteristic equation.
    let symbol = dummy_named("x");
    let chareq = Poly::new(&euler_chareq(match_obj, &x, &symbol), &symbol);
    let chareqroots = chareq.rootofs();
    let mut collectterms: Vec<Term> = Vec::new();

    // A generator of constants
    let num = usize::try_from(chareq.degree().unwrap_or(0)).expect("a degree") * 2;
    let mut constants = get_numbered_constants(std::slice::from_ref(eqn), num, 1, "C");
    constants.reverse();
    let mut pop = || {
        constants
            .pop()
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "pop from empty list"))
    };

    // Create a dict root: multiplicity or charroots
    let charroots = counter(&chareqroots);
    let mut gsol = s::zero();
    let ln = log(&x);
    for (root, &multiplicity) in charroots.iter() {
        for i in 0..multiplicity {
            if is_rootof(root) {
                gsol = gsol + x.pow(root) * pop();
                if multiplicity != 1 {
                    raise(ErrorKind::ValueError, "Value should be 1");
                }
                collectterms.insert(0, (0, root.clone(), zero.clone()));
            } else if root.is_real() == Some(true) {
                gsol = gsol + ln.powi(i) * x.pow(root) * pop();
                collectterms.insert(0, (i, root.clone(), zero.clone()));
            } else {
                let (reroot, imroot) = (functions::re(root), functions::im(root));
                let sin = pop() * functions::sin(&(functions::abs(&imroot) * &ln));
                let cos = pop() * functions::cos(&(&imroot * &ln));
                gsol = gsol + ln.powi(i) * x.pow(&reroot) * (sin + cos);
                collectterms.insert(0, (i, reroot, imroot));
            }
        }
    }

    let gsol = eq(func, &gsol);

    let mut gensols: Vec<Expr> = Vec::new();
    // Keep track of when to use sin or cos for nonzero imroot
    for (i, reroot, imroot) in &collectterms {
        let power = ln.powi(*i) * x.pow(reroot);
        if *imroot == zero {
            gensols.push(power);
        } else {
            let sin_form = &power * functions::sin(&(functions::abs(imroot) * &ln));
            if gensols.contains(&sin_form) {
                gensols.push(power * functions::cos(&(imroot * &ln)));
            } else {
                gensols.push(sin_form);
            }
        }
    }
    (gsol, gensols)
}

/// `_solve_variation_of_parameters(eq, func, roots, homogen_sol, order,
/// match_obj, simplify_flag)`.
pub(crate) fn _solve_variation_of_parameters(
    eqn: &Expr,
    func: &Expr,
    roots: &[Expr],
    homogen_sol: &Expr,
    order: i64,
    match_obj: &Coeffs,
    simplify_flag: bool,
) -> Expr {
    let x = arg0(func);
    let r = |i: i64| match_obj.get(&i).expect("a coefficient");
    let mut psol = s::zero();
    let mut wr = wronskian(roots, &x);

    if simplify_flag {
        // We need much better simplification for
        // some ODEs. See issue 4662, for example.
        wr = simplify(&wr);
        // To reduce commonly occurring sin(x)**2 + cos(x)**2 to 1
        wr = trigsimp_deep(&wr, true);
    }
    let cannot = |why: &str| -> ! {
        raise(
            ErrorKind::NotImplementedError,
            format!(
                "Cannot find {order} solutions to the homogeneous equation necessary to apply \
                 variation of parameters to {eqn} ({why})"
            ),
        )
    };
    if !wr.truthy() {
        // The wronskian will be 0 iff the solutions are not linearly
        // independent.
        cannot("Wronskian == 0");
    }
    if roots.len() as i64 != order {
        cannot("number of terms != order");
    }
    let mut negoneterm = s::negative_one().powi(order);
    for i in roots {
        let others: Vec<Expr> = roots.iter().filter(|sol| *sol != i).cloned().collect();
        let f = wronskian(&others, &x) * r(-1) / &wr;
        psol = psol + &negoneterm * integral(&f, &x) * i / r(order);
        negoneterm = -negoneterm;
    }

    if simplify_flag {
        psol = simplify(&psol);
        psol = trigsimp_deep(&psol, false);
    }
    eq(func, &(homogen_sol.arg(1) + psol))
}

/// `_get_const_characteristic_eq_sols(r, func, order)`: the terms of the
/// solution of the homogeneous equation with constant coefficients `r`, and
/// what [`_get_simplified_sol`] collects by.
pub(crate) fn _get_const_characteristic_eq_sols(
    r: &Coeffs,
    func: &Expr,
    order: i64,
) -> (Vec<Expr>, Vec<Term>) {
    let x = arg0(func);
    let zero = s::zero();
    // First, set up characteristic equation.
    let symbol = dummy_named("x");
    let mut chareq = s::zero();
    for (i, c) in r.iter().filter(|(i, _)| **i >= 0) {
        chareq = chareq + c * symbol.powi(*i);
    }

    let chareq = Poly::new(&chareq, &symbol);
    // Can't just call roots because it doesn't return rootof for unsolveable
    // polynomials.
    let mut chareqroots = chareq.roots_multiple();
    if chareqroots.len() as i64 != order {
        chareqroots = chareq.rootofs();
    }

    let chareq_is_complex = !chareq
        .all_coeffs()
        .iter()
        .all(|i| i.is_real() == Some(true));

    // Create a dict root: multiplicity or charroots
    let mut charroots = counter(&chareqroots);
    // We need to keep track of terms so we can run collect() at the end.
    // This is necessary for constantsimp to work properly.
    let mut collectterms: Vec<Term> = Vec::new();
    let mut gensols: Vec<Expr> = Vec::new();
    let mut conjugate_roots: Vec<Expr> = Vec::new(); // used to prevent double-use of conjugate roots
    // Loop over roots in theorder provided by roots/rootof...
    for root in &chareqroots {
        // but don't repoeat multiple roots.
        let Some(multiplicity) = charroots.remove(root) else {
            continue;
        };
        for i in 0..multiplicity {
            let whole = || x.powi(i) * exp(&(root * &x));
            if chareq_is_complex {
                gensols.push(whole());
                collectterms.insert(0, (i, root.clone(), zero.clone()));
                continue;
            }
            let (reroot, imroot) = (functions::re(root), functions::im(root));
            if imroot.has_cls(C::Atan2) && reroot.has_cls(C::Atan2) {
                // Remove this condition when re and im stop returning
                // circular atan2 usages.
                gensols.push(whole());
                collectterms.insert(0, (i, root.clone(), zero.clone()));
                continue;
            }
            if conjugate_roots.contains(root) {
                collectterms.insert(0, (i, reroot, imroot));
                continue;
            }
            let growth = x.powi(i) * exp(&(&reroot * &x));
            if imroot == zero {
                gensols.push(growth);
                collectterms.insert(0, (i, reroot, zero.clone()));
                continue;
            }
            conjugate_roots.push(root.conjugate());
            gensols.push(&growth * functions::sin(&(functions::abs(&imroot) * &x)));
            gensols.push(growth * functions::cos(&(&imroot * &x)));

            // This ordering is important
            collectterms.insert(0, (i, reroot, imroot));
        }
    }
    (gensols, collectterms)
}

/// `_get_simplified_sol([sol], func, collectterms)`: collects the solution
/// `sol` (an equation) on the terms of the general solution.
pub(crate) fn _get_simplified_sol(sol: &Expr, func: &Expr, mut collectterms: Vec<Term>) -> Expr {
    let x = arg0(func);
    // collectterms.sort(key=default_sort_key): of tuples of the same length,
    // so by the keys of their items
    let key = |(i, re, im): &Term| {
        let item = |e: &Expr| default_sort_key(e, None);
        SortKey::tuple(vec![item(&Expr::integer(*i)), item(re), item(im)])
    };
    let mut keyed: Vec<(SortKey, Term)> = collectterms.drain(..).map(|t| (key(&t), t)).collect();
    py_sort_by(&mut keyed, |a, b| key_lt(&a.0, &b.0));
    keyed.reverse();
    if sol.args().first() != Some(func) {
        raise(ErrorKind::AssertionError, "sol[0].lhs == f(x)");
    }
    let on = |e: &Expr, t: Expr| collect(e, &[t], None, false);
    let mut sol = expand_mul(sol.arg(1), true);
    for (_, (i, reroot, imroot)) in &keyed {
        let growth = x.powi(*i) * exp(&(reroot * &x));
        let sin = functions::sin(&(functions::abs(imroot) * &x));
        sol = on(&sol, &growth * sin);
        sol = on(&sol, growth * functions::cos(&(imroot * &x)));
    }
    for (_, (i, reroot, _)) in &keyed {
        sol = on(&sol, x.powi(*i) * exp(&(reroot * &x)));
    }
    eq(func, &powsimp(&sol, Combine::All))
}

/// A Python `set` that is changed in place. Its items are in the order in
/// which they came; no answer depends on it.
type Set = Rc<RefCell<Vec<Expr>>>;

fn put(set: &mut Vec<Expr>, e: Expr) {
    if !set.contains(&e) {
        set.push(e);
    }
}

fn union(a: &[Expr], b: &[Expr]) -> Vec<Expr> {
    let mut v = a.to_vec();
    b.iter().for_each(|e| put(&mut v, e.clone()));
    v
}

/// `_undetermined_coefficients_match(expr, x, func, eq_homogeneous)`: the
/// trial functions of the method of undetermined coefficients (`'trialset'`)
/// if `expr` has a form it works for (`'test'`), else `None`.
pub(crate) fn _undetermined_coefficients_match(
    expr: &Expr,
    x: &Expr,
    func: Option<&Expr>,
    eq_homogeneous: &Expr,
) -> Option<Vec<Expr>> {
    let line = wild("a", &[x]) * x + wild("b", &[x]);
    // exp(x)*exp(2*x + 1) => exp(3*x + 1)
    let expr = powsimp(expr, Combine::Exp);

    let is_homogeneous_solution = |term: &Expr| {
        // This function checks whether the given trialset contains any root
        // of homogeneous equation
        let Some(func) = func else {
            not_ported("_undetermined_coefficients_match with eq_homogeneous but no func");
        };
        expand(&sub_func_doit(eq_homogeneous, func, term)).is_zero() == Some(true)
    };

    if !test_term(&expr, x, &line) {
        return None;
    }
    // Try to generate a list of trial solutions that will have the
    // undetermined coefficients. Note that if any of these are not linearly
    // independent with any of the solutions to the homogeneous equation,
    // then they will need to be multiplied by sufficient x to make them so.
    let mut temp_set: Vec<Expr> = Vec::new();
    // the default of the parameter `exprs`, which all the calls share
    let default: Set = Rc::default();
    for i in expr.add_args() {
        let mut act = trial_set(&i, x, &default);
        if *eq_homogeneous != s::zero() {
            while act.iter().any(is_homogeneous_solution) {
                act = act.iter().map(|ts| x * ts).collect();
            }
        }
        temp_set = union(&temp_set, &act);
    }
    Some(temp_set)
}

fn is_sin_or_cos(e: &Expr) -> bool {
    e.has_cls(C::Sin) || e.has_cls(C::Cos)
}

/// `_test_term(expr, x)` in `_undetermined_coefficients_match`: whether
/// `expr` is a sum of products of polynomials, exponentials and at most one
/// sine or cosine, all of them of `a*x + b` (`line`).
fn test_term(expr: &Expr, x: &Expr, line: &Expr) -> bool {
    let is_line = |e: &Expr| e.match_(line).is_some_and(|m| !m.is_empty());
    if !expr.has(x) {
        return true;
    }
    if expr.is_Add() {
        return expr.args().iter().all(|i| test_term(i, x, line));
    }
    if expr.is_Mul() {
        // Make sure that there is only one trig function in the args.
        if expr.args().iter().filter(|i| is_sin_or_cos(i)).count() > 1 {
            return false;
        }
        return expr.args().iter().all(|i| test_term(i, x, line));
    }
    if expr.is_Function() {
        let known = [C::Sin, C::Cos, C::Exp, C::Sinh, C::Cosh];
        return known.contains(&expr.cls()) && is_line(expr.arg(0));
    }
    if expr.is_Pow()
        && expr.arg(0).is_Symbol()
        && expr.arg(1).is_Integer()
        && expr.arg(1).is_nonnegative() == Some(true)
    {
        return true;
    }
    if expr.is_Pow() && expr.arg(0).is_number() {
        return is_line(expr.arg(1));
    }
    expr.is_Symbol() || expr.is_number()
}

/// `_remove_coefficient(expr, x)`: `expr` without its factors free of `x`.
fn remove_coefficient(expr: &Expr, x: &Expr) -> Expr {
    let mut term = s::one();
    if expr.is_Mul() {
        for i in expr.args().iter().filter(|i| i.has(x)) {
            term = term * i;
        }
    } else if expr.has(x) {
        term = expr.clone();
    }
    term
}

/// `_get_trial_set(expr, x, exprs)`: the terms that `expr` and its
/// derivatives are made of. `exprs` is changed in place, as in SymPy.
fn trial_set(expr: &Expr, x: &Expr, exprs: &Set) -> Vec<Expr> {
    let mut expr = expand_mul(expr, true);
    if expr.is_Add() {
        let mut exprs = exprs.clone();
        for term in expr.args() {
            let t = remove_coefficient(term, x);
            if exprs.borrow().contains(&t) {
                continue;
            }
            exprs.borrow_mut().push(t);
            let more = trial_set(term, x, &exprs);
            // exprs = exprs.union(...): a new set
            let new = union(&exprs.borrow(), &more);
            exprs = Rc::new(RefCell::new(new));
        }
        return exprs.borrow().clone();
    }
    let term = remove_coefficient(&expr, x);
    let mut tmpset: Set = Rc::new(RefCell::new(union(&exprs.borrow(), &[term])));
    let mut oldset: Vec<Expr> = Vec::new();
    loop {
        // tmpset != oldset (it only grows)
        if tmpset.borrow().len() == oldset.len() {
            break;
        }
        // If you get stuck in this loop, then _test_term is probably
        // broken
        oldset.clone_from(&tmpset.borrow());
        expr = expr.diff(x);
        let term = remove_coefficient(&expr, x);
        if term.is_Add() {
            let more = trial_set(&term, x, &tmpset);
            let new = union(&tmpset.borrow(), &more);
            tmpset = Rc::new(RefCell::new(new));
        } else {
            put(&mut tmpset.borrow_mut(), term);
        }
    }
    tmpset.borrow().clone()
}

/// `_solve_undetermined_coefficients(eq, func, order, match, trialset)`,
/// with `match['list']` (`gensols`) and `match['sol']` (`gsol`).
pub(crate) fn _solve_undetermined_coefficients(
    eqn: &Expr,
    func: &Expr,
    order: i64,
    gensols: &[Expr],
    gsol: &Expr,
    trialset: &[Expr],
) -> Expr {
    let x = arg0(func);

    if gensols.len() as i64 != order {
        raise(
            ErrorKind::NotImplementedError,
            format!(
                "Cannot find {order} solutions to the homogeneous equation necessary to apply \
                 undetermined coefficients to {eqn} (number of terms != order)"
            ),
        );
    }

    // coeffs = numbered_symbols('a', cls=Dummy)
    let coefflist: Vec<Expr> = (0..trialset.len())
        .map(|i| dummy(Some(&format!("a{i}")), &[]))
        .collect();
    let mut trialfunc = s::zero();
    for (c, i) in coefflist.iter().zip(trialset) {
        trialfunc = trialfunc + c * i;
    }

    let eqs = mexpand(&sub_func_doit(eqn, func, &trialfunc));

    let mut coeffsdict: PyDict<Expr, Expr> =
        trialset.iter().map(|t| (t.clone(), s::zero())).collect();

    for i in eqs.add_args() {
        let Some(sep) = separatevars_dict(&i, std::slice::from_ref(&x)) else {
            not_subscriptable()
        };
        let (key, c) = (get(&sep, &x), get(&sep, &coeff_key()));
        let new = match coeffsdict.get(&key) {
            Some(old) if old.truthy() => old + &c,
            _ => c,
        };
        coeffsdict.insert(key, new);
    }

    let values: Vec<Expr> = coeffsdict.values().cloned().collect();
    let coeffvals = solve_linear(&values, &coefflist);

    if coeffvals.is_empty() {
        raise(
            ErrorKind::NotImplementedError,
            format!(
                "Could not solve `{eqn}` using the method of undetermined coefficients \
                 (unable to solve for coefficients)."
            ),
        );
    }

    // For equations that are not linear, solve gives a list of tuples, which
    // subs takes for (old, new) pairs.
    if values.iter().any(|v| lin_eq2dict(v, &coefflist).is_none()) {
        if coefflist.len() == 2 {
            not_ported("undetermined coefficients of an equation that is not linear");
        }
        let msg = if coefflist.len() < 2 {
            "not enough values to unpack (expected 2, got 1)"
        } else {
            "too many values to unpack (expected 2)"
        };
        raise(ErrorKind::ValueError, msg);
    }

    let pairs: Vec<(&Expr, &Expr)> = coeffvals.iter().collect();
    let psol = subs_dict(&trialfunc, &pairs);
    eq(func, &(gsol.arg(1) + psol))
}

/// The functions of this module, by the name after `sympy.solvers.ode.nonhomogeneous.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    if name != "_undetermined_coefficients_match" {
        return Err(args);
    }
    let [e, x, func, eq_homogeneous] = args.bind(["expr", "x", "func", "eq_homogeneous"], 2);
    let func = func.filter(|o| !matches!(o, Obj::None));
    let func = func.map(|o| expr_arg(Some(o), name));
    let eq_homogeneous = eq_homogeneous.map_or_else(s::zero, |o| sympify_expr(&o));
    let found = _undetermined_coefficients_match(
        &expr_arg(e, name),
        &expr_arg(x, name),
        func.as_ref(),
        &eq_homogeneous,
    );
    let mut d = vec![(Obj::str("test"), Obj::Bool(found.is_some()))];
    if let Some(set) = found {
        let set = set.into_iter().map(Obj::Expr).collect();
        d.push((Obj::str("trialset"), Obj::Set(Rc::new(set))));
    }
    Ok(Obj::Dict(Rc::new(RefCell::new(d.into()))))
}
