//! `sympy.solvers.ode.subscheck`: checking solutions by substitution.

use rsympy_core::error::{ErrorKind, catch, not_ported, raise, reraise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::{Hints, rewrite};
use rsympy_core::order::order as big_o;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, sympify_expr};
use rsympy_core::py::PyDict;
use rsympy_core::relational::{equality, reversed};
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, Tag, derivative, ops, s};
use rsympy_num::Int;

use super::ode::{expand, get_o, items, remove_o};
use crate::deutils::{
    _preprocess, applied_undefs, applied_undefs_of, checked_equation_arg, derivatives, doit,
    expr_arg, ode_order, optional_expr,
};
use crate::need::{self, SolveFlags};

/// `sub_func_doit(eq, func, new)`.
pub fn sub_func_doit(eq: &Expr, func: &Expr, new: &Expr) -> Expr {
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    reps.insert(func.clone(), new.clone());
    let one = reps.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    for d in derivatives(eq) {
        let value = if d.arg(0) == func {
            derivative::diff(new, &d.args()[1..])
        } else {
            let shallow = Hints::flags(&[("deep", false)]);
            d.xreplace(&one).doit(&shallow)
        };
        reps.insert(d, value);
    }
    eq.xreplace(&reps)
}

/// What a check leaves: SymPy's Python `0`, or an expression.
#[derive(Clone, Debug, PartialEq)]
pub enum Residual {
    PythonZero,
    Expr(Expr),
}

impl Residual {
    fn is_zero(&self) -> bool {
        match self {
            Residual::PythonZero => true,
            Residual::Expr(e) => *e == s::zero(),
        }
    }

    fn truthy(&self) -> bool {
        match self {
            Residual::PythonZero => false,
            Residual::Expr(e) => e.truthy(),
        }
    }

    fn into_obj(self) -> Obj {
        match self {
            Residual::PythonZero => Obj::Int(Int::from(0)),
            Residual::Expr(e) => Obj::Expr(e),
        }
    }
}

/// The result of [`checkodesol`]: `(whether it is a solution, what is left)`,
/// or a list of them for a list of solutions.
#[derive(Clone, Debug)]
pub enum Check {
    One(bool, Residual),
    Many(Vec<Check>),
}

impl Check {
    fn into_obj(self) -> Obj {
        match self {
            Check::One(ok, s) => Obj::tuple(vec![Obj::Bool(ok), s.into_obj()]),
            Check::Many(v) => Obj::list(v.into_iter().map(Check::into_obj).collect()),
        }
    }
}

/// `rel.lhs` and `rel.rhs`
fn sides(rel: &Expr) -> (Expr, Expr) {
    if !rel.is_a(Tag::Relational) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'lhs'", rel.class_name()),
        );
    }
    (rel.arg(0).clone(), rel.arg(1).clone())
}

fn expand_force(e: &Expr) -> Expr {
    e.expand(true, &Hints::flags(&[("force", true)]))
}

fn assert(holds: bool) {
    if !holds {
        raise(ErrorKind::AssertionError, "checkodesol");
    }
}

/// The start of `checkodesol`: `ode` as an Equality, and `func`, found in
/// `ode` or `sols` if not given.
fn prepare(ode: &Expr, sols: &[Expr], func: Option<&Expr>) -> (Expr, Expr) {
    let ode = if ode.is_cls(C::Equality) {
        ode.clone()
    } else {
        equality(ode, &s::zero())
    };
    let func = match func {
        Some(f) => f.clone(),
        None => match catch(|| _preprocess(&sides(&ode).0, None, Some("_Integral"))) {
            Ok((_, func)) => func,
            Err(e) if e.kind.is_subclass_of(ErrorKind::ValueError) => {
                let mut funcs = applied_undefs_of(sols);
                if funcs.len() != 1 {
                    raise(
                        ErrorKind::ValueError,
                        "must pass func arg to checkodesol for this case.",
                    );
                }
                funcs.remove(0)
            }
            Err(e) => reraise(e),
        },
    };
    if !func.is_a(Tag::AppliedUndef) || func.args().len() != 1 {
        raise(
            ErrorKind::ValueError,
            format!("func must be a function of one variable, not {func}"),
        );
    }
    (ode, func)
}

/// `checkodesol(ode, sols, func, order, solve_for_func)` for a sequence of
/// solutions; `order: None` is `'auto'`.
pub fn checkodesol_each(
    ode: &Expr,
    sols: &[Expr],
    func: Option<&Expr>,
    order: Option<i64>,
    solve_for_func: bool,
) -> Vec<Check> {
    let (ode, _) = prepare(ode, sols, func);
    // (SymPy does not pass func on)
    sols.iter()
        .map(|i| checkodesol(&ode, i, None, order, solve_for_func))
        .collect()
}

/// `checkodesol(ode, sol, func=None, order='auto', solve_for_func=True)` for
/// one equation and one solution.
pub fn checkodesol(
    ode: &Expr,
    sol: &Expr,
    func: Option<&Expr>,
    order: Option<i64>,
    solve_for_func: bool,
) -> Check {
    let (ode, func) = prepare(ode, std::slice::from_ref(sol), func);
    let func = &func;
    let mut sol = sol.clone();
    if !sol.is_cls(C::Equality) {
        sol = equality(func, &sol);
    } else if sol.arg(1) == func {
        sol = reversed(&sol);
    }
    let order = order.unwrap_or_else(|| ode_order(&ode, func));
    let (sol_lhs, sol_rhs) = sides(&sol);
    let solved = sol_lhs == *func && !sol_rhs.has(func);
    if solve_for_func && !solved {
        let rhs = need::solve_one(&sol, func, SolveFlags::default());
        if !rhs.is_empty() {
            let eqs: Vec<Expr> = rhs.iter().map(|t| equality(func, t)).collect();
            return if let [eq] = eqs.as_slice() {
                checkodesol(&ode, eq, None, Some(order), false)
            } else {
                Check::Many(checkodesol_each(&ode, &eqs, None, Some(order), false))
            };
        }
    }

    let x = func.arg(0);
    let (ode_lhs, ode_rhs) = sides(&ode);

    // Handle series solutions here
    if sol.has_cls(C::Order) {
        assert(sol_lhs == *func);
        let Some(oterm) = get_o(&sol_rhs) else {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'expr'",
            );
        };
        let solrhs = remove_o(&sol_rhs);
        if !oterm.is_Order() {
            not_ported("checkodesol with several Order terms");
        }
        let oexpr = oterm.arg(0);
        assert(oexpr.is_Pow());
        let sorder = oexpr.arg(1);
        assert(oterm == big_o(&ops::pow(x, sorder), &[]));

        let odesubs = ops::sub(&ode_lhs, &ode_rhs).subs(func, &solrhs);
        let odesubs = expand(&doit(&odesubs));
        let exponent = ops::sub(sorder, &Expr::integer(order));
        let neworder = big_o(&ops::pow(x, &exponent), &[]);
        let odesubs = ops::add(&odesubs, &neworder);
        assert(get_o(&odesubs) == Some(neworder));
        let residual = Residual::Expr(remove_o(&odesubs));
        return Check::One(residual.is_zero(), residual);
    }

    let s = match first_pass(&ode_lhs, &ode_rhs, func, &sol_lhs, &sol_rhs) {
        Some(s) if !s.truthy() => return Check::One(true, s),
        _ => {
            // Second pass. If we cannot substitute f, try seeing if the nth
            // derivative is equal, this will only work for odes that are
            // exact, by definition.
            let nth = |e: &Expr| derivative::diff(e, &[x.clone(), Expr::integer(order)]);
            let s = need::simplify(&ops::add(
                &ops::sub(
                    &need::trigsimp(&ops::sub(&nth(&sol_lhs), &nth(&sol_rhs))),
                    &need::trigsimp(&ode_lhs),
                ),
                &need::trigsimp(&ode_rhs),
            ));
            Residual::Expr(s)
        }
    };
    if !s.truthy() {
        return Check::One(true, s);
    }
    let s = third_pass([&ode_lhs, &ode_rhs], func, [&sol_lhs, &sol_rhs], order).unwrap_or(s);
    Check::One(!s.truthy(), s)
}

/// First pass, try substituting a solved solution directly into the ODE.
/// This has the highest chance of succeeding. `None` when `sol` is not
/// solved for `func`.
fn first_pass(
    ode_lhs: &Expr,
    ode_rhs: &Expr,
    func: &Expr,
    sol_lhs: &Expr,
    sol_rhs: &Expr,
) -> Option<Residual> {
    let ode_diff = ops::sub(ode_lhs, ode_rhs);
    if sol_lhs != func {
        return None;
    }
    let s = need::besselsimp(&sub_func_doit(&ode_diff, func, sol_rhs));
    let ss = need::simplify(&rewrite(&s, "exp", true, &Hints::default()));
    Some(if ss.truthy() {
        // with the new numer_denom in power.py, if we do a simple
        // expansion then testnum == 0 verifies all solutions.
        Residual::Expr(expand_force(&ss))
    } else {
        Residual::PythonZero
    })
}

/// Third pass. Try solving for df/dx and substituting that into the ODE:
///
/// - Take each of 1..n derivatives of the solution.
/// - Solve each nth derivative for `d^(n)f/dx^(n)` (the differential of that
///   order)
/// - Back substitute into the ODE in decreasing order (i.e., n, n-1, ...)
/// - Check the result for zero equivalence
///
/// `None` when the first derivative cannot be solved for.
fn third_pass(
    ode: [&Expr; 2],
    func: &Expr,
    [sol_lhs, sol_rhs]: [&Expr; 2],
    order: i64,
) -> Option<Residual> {
    let x = func.arg(0);
    // diffsols[i] for i = 0, 1, ..., order
    let zeroth = if sol_lhs == func && !sol_rhs.has(func) {
        Some(sol_rhs)
    } else if sol_rhs == func && !sol_lhs.has(func) {
        Some(sol_lhs)
    } else {
        None
    };
    let mut diffsols: Vec<Option<Expr>> = vec![zeroth.cloned()];
    let nth = |i: i64| derivative::diff(func, &[x.clone(), Expr::integer(i)]);
    let sol = ops::sub(sol_lhs, sol_rhs);
    for i in 1..=order {
        // Differentiation is a linear operator, so there should always
        // be 1 solution. Nonetheless, we test just to make sure.
        // We only need to solve once.  After that, we automatically
        // have the solution to the differential in the order we want.
        let next = if i == 1 {
            let ds = sol.diff(x);
            let sdf = catch(|| need::solve_one(&ds, &nth(1), SolveFlags::default()));
            match sdf {
                Ok(sdf) => sdf.into_iter().next()?,
                Err(e) if e.kind.is_subclass_of(ErrorKind::NotImplementedError) => return None,
                Err(e) => reraise(e),
            }
        } else {
            // This is what the solution says df/dx should be.
            let last = diffsols.last().cloned().flatten();
            last.expect("set in the step before").diff(x)
        };
        diffsols.push(Some(next));
    }

    // Substitute it into ODE to check for self consistency.
    let [mut lhs, mut rhs] = ode.map(Clone::clone);
    for i in (0..=order).rev() {
        // We can only substitute f(x) if the solution was solved for f(x).
        let Some(new) = &diffsols[i as usize] else {
            break;
        };
        lhs = sub_func_doit(&lhs, &nth(i), new);
        rhs = sub_func_doit(&rhs, &nth(i), new);
        let ode_or_bool = need::simplify(&equality(&lhs, &rhs));
        if ode_or_bool.is_a(Tag::BooleanAtom) {
            if ode_or_bool.truthy() {
                (lhs, rhs) = (s::zero(), s::zero());
            }
        } else {
            (lhs, rhs) = sides(&ode_or_bool);
        }
    }
    // No sense in overworking simplify -- just prove that the
    // numerator goes to zero
    let num = need::trigsimp(&ops::sub(&lhs, &rhs).as_numer_denom().0);
    // since solutions are obtained using force=True we test
    // using the same level of assumptions
    // replace function with dummy so assumptions will work
    let _func = dummy(Some("func"), &[]);
    let num = num.subs(func, &_func);
    // posify the expression
    let (num, reps) = need::posify(&num);
    let back = [(_func, func.clone())].into_iter().collect();
    let s = need::simplify(&num).xreplace(&reps).xreplace(&back);
    Some(Residual::Expr(s))
}

/// `checksysodesol(eqs, sols)`.
pub fn checksysodesol(eqs: &[Expr], sols: &[Expr]) -> (bool, Vec<Residual>) {
    let eqs: Vec<Expr> = eqs
        .iter()
        .map(|e| {
            if e.is_cls(C::Equality) {
                ops::sub(e.arg(0), e.arg(1))
            } else {
                e.clone()
            }
        })
        .collect();
    let mut funcs: Vec<Expr> = Vec::new();
    for eq in &eqs {
        for f in applied_undefs_of(&derivatives(eq)) {
            if !funcs.contains(&f) {
                funcs.push(f);
            }
        }
    }
    // (the functions are AppliedUndefs already)
    if funcs.iter().any(|f| f.args().len() != 1)
        && funcs.iter().any(|f| f.args() != funcs[0].args())
    {
        raise(
            ErrorKind::ValueError,
            "func must be a function of one variable",
        );
    }
    for sol in sols {
        if applied_undefs(sol).len() != 1 {
            raise(
                ErrorKind::ValueError,
                "solutions should have one function only",
            );
        }
    }
    let mut lhs: Vec<Expr> = Vec::new();
    for sol in sols {
        let l = sides(sol).0;
        if !lhs.contains(&l) {
            lhs.push(l);
        }
    }
    if funcs.len() != lhs.len() {
        raise(
            ErrorKind::ValueError,
            "number of solutions provided does not match the number of equations",
        );
    }
    // a solution, or `None` for the list that solve returned
    let mut dictsol: PyDict<Expr, Option<Expr>> = PyDict::new();
    for sol in sols {
        let func = applied_undefs(sol).remove(0);
        let mut sol = sol.clone();
        if *sol.arg(1) == func {
            sol = reversed(&sol);
        }
        let (lhs, rhs) = sides(&sol);
        let solved = lhs == func && !rhs.has(&func);
        let rhs = if solved {
            Some(rhs)
        } else {
            if need::solve_one(&sol, &func, SolveFlags::default()).is_empty() {
                raise(ErrorKind::NotImplementedError, "");
            }
            None
        };
        dictsol.insert(func, rhs);
    }
    let mut checkeq = Vec::new();
    for eq in &eqs {
        let mut eq = eq.clone();
        for func in &funcs {
            eq = match dictsol.get(func) {
                Some(Some(new)) => sub_func_doit(&eq, func, new),
                Some(None) if derivatives(&eq).iter().any(|d| d.arg(0) == func) => raise(
                    ErrorKind::AttributeError,
                    "'list' object has no attribute 'diff'",
                ),
                Some(None) => not_ported("checksysodesol with a list for a function"),
                None => raise(ErrorKind::KeyError, func.to_string()),
            };
        }
        let ss = need::simplify(&eq);
        checkeq.push(if ss != s::zero() {
            let mut eq = expand_force(&ss);
            if eq != s::zero() {
                eq = need::simplify(&need::sqrtdenest(&eq));
            }
            Residual::Expr(eq)
        } else {
            Residual::PythonZero
        });
    }
    let ok = !checkeq.is_empty() && checkeq.iter().all(Residual::is_zero);
    (ok, checkeq)
}

fn exprs(o: &[Obj]) -> Vec<Expr> {
    o.iter().map(sympify_expr).collect()
}

fn system_route(eqs: &Obj, sols: &Obj, func: Option<Obj>) -> Obj {
    if func.is_some_and(|f| !matches!(f, Obj::None)) {
        // SymPy only sets `funcs` when func is None
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'funcs'",
        );
    }
    let eqs = items(eqs).unwrap_or_else(|| vec![eqs.clone()]);
    let Some(sols) = items(sols) else {
        not_ported("checksysodesol with solutions that are no list");
    };
    let (ok, left) = checksysodesol(&exprs(&eqs), &exprs(&sols));
    let left = left.into_iter().map(Residual::into_obj).collect();
    Obj::tuple(vec![Obj::Bool(ok), Obj::list(left)])
}

/// The functions of this module, by the name after `sympy.solvers.ode.subscheck.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "sub_func_doit" => {
            let [eq, func, new] = args.bind(["eq", "func", "new"], 3);
            Obj::Expr(sub_func_doit(
                &expr_arg(eq, name),
                &expr_arg(func, name),
                &expr_arg(new, name),
            ))
        }
        "checkodesol" => {
            let [ode, sol, func, order, solve_for_func] =
                args.bind(["ode", "sol", "func", "order", "solve_for_func"], 2);
            let (ode, sol) = (ode.expect("required"), sol.expect("required"));
            if items(&ode).is_some() {
                return Ok(system_route(&ode, &sol, func));
            }
            let ode = checked_equation_arg(Some(ode), name);
            let func = optional_expr(func);
            let order = match order {
                None => None,
                Some(Obj::Str(t)) if &*t == "auto" => None,
                Some(o) => Some(
                    rsympy_core::parsing::eval::index(&o)
                        .and_then(|i| i.as_i64())
                        .unwrap_or_else(|| not_ported("checkodesol with this order")),
                ),
            };
            let solve = solve_for_func.is_none_or(|o| o.truthy());
            match items(&sol) {
                None => {
                    let sol = sympify_expr(&sol);
                    checkodesol(&ode, &sol, func.as_ref(), order, solve).into_obj()
                }
                Some(v) => {
                    let checks = checkodesol_each(&ode, &exprs(&v), func.as_ref(), order, solve);
                    let checks: Vec<Obj> = checks.into_iter().map(Check::into_obj).collect();
                    match &sol {
                        Obj::List(_) => Obj::list(checks),
                        Obj::Tuple(_) => Obj::tuple(checks),
                        Obj::Set(_) => rsympy_core::parsing::eval::new_set(checks),
                        _ => not_ported("checkodesol with this sequence"),
                    }
                }
            }
        }
        "checksysodesol" => {
            let [eqs, sols, func] = args.bind(["eqs", "sols", "func"], 2);
            system_route(&eqs.expect("required"), &sols.expect("required"), func)
        }
        _ => return Err(args),
    })
}
