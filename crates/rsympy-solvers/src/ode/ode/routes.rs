//! The Python calls of the functions of `sympy.solvers.ode.ode`.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, sympify_expr, type_name};
use rsympy_core::py::PyDict;
use rsympy_core::{ClassId as C, Tag, containers, s};
use rsympy_num::Int;

use super::sysode::FuncItem;
use super::*;
use crate::deutils::{HintMatch, Hints, Key, MatchDict, equation_arg, expr_arg, optional_expr};
use crate::ode::single::solver_obj;

/// The items of a list, tuple or set of SymPy objects.
pub(crate) fn items(o: &Obj) -> Option<Vec<Obj>> {
    Some(match o {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::Set(t) => t.to_vec(),
        Obj::Dict(d) => d.borrow().iter().map(|(k, _)| k.clone()).collect(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => e.args().iter().cloned().map(Obj::Expr).collect(),
        _ => return None,
    })
}

fn exprs(o: &Obj, what: &str) -> Vec<Expr> {
    match items(o) {
        Some(v) => v.iter().map(sympify_expr).collect(),
        None => not_ported(format!("{what} with a {}", type_name(o))),
    }
}

/// The same kind of container as `like`.
fn container(like: &Obj, v: Vec<Obj>) -> Obj {
    match like {
        Obj::Tuple(_) => Obj::tuple(v),
        Obj::Set(_) => rsympy_core::parsing::eval::new_set(v),
        _ => Obj::list(v),
    }
}

/// `@vectorize(0)`: maps `f` over the items of nested lists and tuples.
fn vectorized(o: &Obj, f: &dyn Fn(&Expr) -> Obj) -> Obj {
    match o {
        Obj::Expr(e) if !e.is_cls(C::Tuple) => f(e),
        Obj::List(l) => Obj::list(l.borrow().iter().map(|i| vectorized(i, f)).collect()),
        _ => not_ported(format!("a vectorized function of a {}", type_name(o))),
    }
}

fn int(o: &Obj, what: &str) -> i64 {
    rsympy_core::parsing::eval::index(o)
        .and_then(|i| i.as_i64())
        .unwrap_or_else(|| not_ported(format!("{what} with this number")))
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn hint_arg(o: Option<Obj>) -> String {
    match o {
        None => "default".to_string(),
        Some(Obj::Str(h)) => h.to_string(),
        Some(_) => not_ported("a hint that is no string"),
    }
}

/// `ics`, as pairs.
pub(crate) fn pairs(o: &Obj, what: &str) -> Vec<(Expr, Expr)> {
    match o {
        Obj::Dict(d) => {
            let d = d.borrow();
            let pair = |(k, v): &(Obj, Obj)| (sympify_expr(k), sympify_expr(v));
            d.iter().map(pair).collect()
        }
        Obj::Expr(e) if e.is_cls(C::Dict) => containers::dict_items(e),
        o => not_ported(format!("{what} with a {}", type_name(o))),
    }
}

fn dict(items: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(items.into())))
}

fn list(v: Vec<Expr>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Expr).collect())
}

fn sols_obj(sols: Sols) -> Obj {
    match sols {
        Sols::One(e) => Obj::Expr(e),
        Sols::Many(v) => list(v),
    }
}

fn str_or_none(o: Option<&str>) -> Obj {
    o.map_or(Obj::None, Obj::str)
}

fn func_item(f: &FuncItem) -> Obj {
    match f {
        FuncItem::One(f) => Obj::Expr(f.clone()),
        FuncItem::Many(v) => Obj::list(v.iter().map(func_item).collect()),
    }
}

fn sysode_match(m: SysodeMatch) -> Obj {
    let int = |i: i64| Obj::Int(Int::from(i));
    // SymPy fills this dict from `list(set(funcs))`: its order follows the hash
    // seed, and every order is one of SymPy's. The recorded runs have the last
    // function first, so this does too; nothing reads the order.
    let mut order: Vec<_> = m.order.iter().collect();
    order.reverse();
    let order = order.into_iter();
    let coeffs = m.func_coeff.iter().map(|((j, f, k), v)| {
        let key = vec![int(*j as i64), Obj::Expr(f.clone()), int(*k)];
        (Obj::tuple(key), Obj::Expr(v.clone()))
    });
    let items = vec![
        ("no_of_equation", int(m.no_of_equation as i64)),
        ("eq", list(m.eq.clone())),
        ("func", Obj::list(m.func.iter().map(func_item).collect())),
        (
            "order",
            dict(
                order
                    .map(|(f, o)| (Obj::Expr(f.clone()), int(*o)))
                    .collect(),
            ),
        ),
        ("func_coeff", dict(coeffs.collect())),
        ("is_linear", Obj::Bool(m.is_linear)),
        ("type_of_equation", str_or_none(m.type_of_equation)),
    ];
    dict(items.into_iter().map(|(k, v)| (Obj::str(k), v)).collect())
}

/// `dsolve(...)`.
fn dsolve_route(mut args: Args) -> Obj {
    const NAMES: [&str; 9] = [
        "eq", "func", "hint", "simplify", "ics", "xi", "eta", "x0", "n",
    ];
    // (for a system SymPy reads none of `**kwargs`)
    let first = args.pos.first().cloned();
    if first
        .or_else(|| {
            args.kw
                .iter()
                .find(|(k, _)| k == "eq")
                .map(|(_, o)| o.clone())
        })
        .is_some_and(|eq| items(&eq).is_some())
    {
        args.kw.retain(|(k, _)| NAMES.contains(&k.as_str()));
    } else if let Some((k, _)) = args.kw.iter().find(|(k, _)| !NAMES.contains(&k.as_str())) {
        not_ported(format!("dsolve with {k}"));
    }
    let [eq, func, hint, simplify, ics, xi, eta, x0, n] = args.bind(NAMES, 1);
    let eq = eq.expect("required");
    let ics = given(ics).map(|o| pairs(&o, "ics"));
    if let Some(eqs) = items(&eq) {
        let eqs: Vec<Expr> = eqs.iter().map(sympify_expr).collect();
        let funcs: Option<Vec<Expr>> = given(func).map(|f| match f {
            Obj::List(v) => v.borrow().iter().map(sympify_expr).collect(),
            _ => raise(
                ErrorKind::ValueError,
                "Input to the funcs should be a list of functions.",
            ),
        });
        return match dsolve_system_of(&eqs, funcs.as_deref(), ics.as_deref()) {
            SystemSols::List(v) => list(v),
            SystemSols::Set(v) => {
                rsympy_core::parsing::eval::new_set(v.into_iter().map(Obj::Expr).collect())
            }
            SystemSols::Nested(v) => Obj::list(v.into_iter().map(sols_obj).collect()),
        };
    }
    let options = DesolveOptions {
        ics,
        xi: optional_expr(xi),
        eta: optional_expr(eta),
        x0: x0.map_or_else(s::zero, |o| sympify_expr(&o)),
        n: match n {
            None => Some(6),
            Some(o) => given(Some(o)).map(|o| int(&o, "dsolve")),
        },
    };
    let simplify = simplify.is_none_or(|o| o.truthy());
    let sol = dsolve_with(
        &equation_arg(Some(eq), "dsolve"),
        optional_expr(func).as_ref(),
        &hint_arg(hint),
        simplify,
        &options,
    );
    match sol {
        Dsolved::Sols(sols) => sols_obj(sols),
        Dsolved::All(all) => {
            let mut out: Vec<(Obj, Obj)> = Vec::new();
            let mut failed = false;
            for (hint, sols) in all.hints {
                match sols {
                    Ok(sols) => out.push((Obj::str(&hint), sols_obj(sols))),
                    Err(_) => failed = true,
                }
            }
            if failed {
                not_ported("dsolve: an exception as a value of the dict");
            }
            out.push((Obj::str("best"), sols_obj(all.best)));
            if let Some(h) = &all.best_hint {
                out.push((Obj::str("best_hint"), Obj::str(h)));
            }
            out.push((Obj::str("default"), str_or_none(all.default.as_deref())));
            out.push((Obj::str("order"), Obj::Int(Int::from(all.order))));
            dict(out)
        }
    }
}

/// The dict of `classify_ode(dict=True)`. `x0` is the object it was given,
/// and a Python 0 without one.
fn hints_obj(hints: Hints, x0: &Obj, has_f0: bool) -> Obj {
    let match_dict = |m: &MatchDict| {
        let items = m.iter().map(|(k, v)| match k {
            Key::Expr(k) => (Obj::Expr(k.clone()), Obj::Expr(v.clone())),
            Key::Str(k) => {
                let v = match *k {
                    "terms" => Obj::Int(v.as_int().expect("a number of terms").clone()),
                    "x0" => x0.clone(),
                    "f0" if !has_f0 => Obj::Int(Int::ZERO),
                    _ => Obj::Expr(v.clone()),
                };
                (Obj::str(k), v)
            }
        });
        dict(items.collect())
    };
    let mut out: Vec<(Obj, Obj)> = vec![(Obj::str("order"), Obj::Int(Int::from(hints.order)))];
    for (hint, m) in hints.matches.iter() {
        let m = match m {
            HintMatch::Solver(solver) => solver_obj(solver),
            HintMatch::Dict(m) => match_dict(m),
        };
        out.push((Obj::str(hint), m));
    }
    let default = str_or_none(hints.default.as_deref());
    out.push((Obj::str("default"), default));
    // (missing when the classifier stopped at the first match)
    let ordered = hints.ordered_hints;
    if hints.default.is_none() || !ordered.is_empty() {
        let ordered = ordered.iter().map(|h| Obj::str(h)).collect();
        out.push((Obj::str("ordered_hints"), Obj::tuple(ordered)));
    }
    dict(out)
}

/// `classify_ode(...)`.
fn classify_route(mut args: Args) -> Obj {
    let as_dict = args.take("dict").is_some_and(|o| o.truthy());
    let prep = args.take("prep").is_none_or(|o| o.truthy());
    let hint = hint_arg(args.take("hint"));
    let x0_given = args.take("x0");
    let x0 = x0_given.as_ref().map_or_else(s::zero, sympify_expr);
    let [xi, eta, n] = ["xi", "eta", "n"].map(|k| given(args.take(k)));
    if args.pos.len() > 2 {
        not_ported("classify_ode with these positional arguments");
    }
    let [eq, func, ics] = args.bind(["eq", "func", "ics"], 1);
    let options = DesolveOptions {
        ics: given(ics).map(|o| pairs(&o, "ics")),
        xi: optional_expr(xi),
        eta: optional_expr(eta),
        x0,
        n: n.map(|o| int(&o, "classify_ode")),
    };
    let hints = classify(
        &equation_arg(eq, "classify_ode"),
        optional_expr(func).as_ref(),
        as_dict,
        prep,
        &hint,
        &options,
    );
    if as_dict {
        let x0 = x0_given.unwrap_or(Obj::Int(Int::ZERO));
        let ics = options.ics.iter().flatten();
        let has_f0 = ics.into_iter().any(|(k, _)| k.is_a(Tag::AppliedUndef));
        return hints_obj(hints, &x0, has_f0);
    }
    Obj::tuple(hints.ordered_hints.iter().map(|h| Obj::str(h)).collect())
}

/// The functions of this module, by the name after `sympy.solvers.ode.ode.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "get_numbered_constants" => {
            let [eq, num, start, prefix] = args.bind(["eq", "num", "start", "prefix"], 1);
            let eq = eq.expect("required");
            let eqs = match (&eq, items(&eq)) {
                (_, Some(v)) => v.iter().map(sympify_expr).collect(),
                (Obj::Expr(e), _) if e.is_a(Tag::Expr) || e.is_cls(C::Equality) => {
                    vec![e.clone()]
                }
                (Obj::Expr(_) | Obj::Str(_) | Obj::Py(_), _) => {
                    not_ported("get_numbered_constants of this type")
                }
                _ => constants::not_iterable(),
            };
            let small = |o: Option<Obj>| match o {
                None => 1,
                Some(o) => usize::try_from(int(&o, name))
                    .unwrap_or_else(|_| not_ported("a negative number of constants")),
            };
            let (num, start) = (small(num), small(start));
            let prefix = match prefix {
                None => "C".to_string(),
                Some(Obj::Str(p)) => p.to_string(),
                Some(_) => not_ported("a prefix that is no string"),
            };
            let mut cs = get_numbered_constants(&eqs, num, start, &prefix);
            if num == 1 {
                Obj::Expr(cs.remove(0))
            } else {
                Obj::tuple(cs.into_iter().map(Obj::Expr).collect())
            }
        }
        "constantsimp" => {
            let [expr, constants] = args.bind(["expr", "constants"], 2);
            let constants = constants.expect("required");
            if let Obj::Expr(_) | Obj::Int(_) | Obj::Float(_) | Obj::None = &constants
                && items(&constants).is_none()
            {
                raise(
                    ErrorKind::TypeError,
                    format!("'{}' object is not iterable", type_name(&constants)),
                );
            }
            let cs = exprs(&constants, name);
            vectorized(&expr.expect("required"), &|e| {
                Obj::Expr(constantsimp(e, &cs))
            })
        }
        "constant_renumber" => {
            let [expr, variables, new] = args.bind(["expr", "variables", "newconstants"], 1);
            let expr = expr.expect("required");
            let list = |o: Option<Obj>| {
                o.filter(|o| !matches!(o, Obj::None))
                    .map(|o| exprs(&o, name))
            };
            let (variables, new) = (list(variables), list(new));
            let one = |e: &Expr| constant_renumber(e, variables.as_deref(), new.as_deref());
            match &expr {
                Obj::Expr(e) => Obj::Expr(one(e)),
                // System of expressions
                o => {
                    let system = rsympy_core::containers::tuple(exprs(o, name));
                    let args = one(&system).args().to_vec();
                    container(o, args.into_iter().map(Obj::Expr).collect())
                }
            }
        }
        "homogeneous_order" => {
            if args.pos.is_empty() {
                args.bind::<1>(["eq"], 1);
            }
            args.no_more_keywords();
            let symbols: Vec<Expr> = args.pos[1..]
                .iter()
                .map(|o| expr_arg(Some(o.clone()), name))
                .collect();
            match homogeneous_order(&sympify_expr(&args.pos[0]), &symbols) {
                Some(e) => Obj::Expr(e),
                None => Obj::None,
            }
        }
        "dsolve" => dsolve_route(args),
        "classify_ode" => classify_route(args),
        "classify_sysode" => {
            let [eq, funcs] = args.bind(["eq", "funcs"], 1);
            let eq = eq.expect("required");
            let eqs: Vec<Expr> = match items(&eq) {
                Some(v) => v.iter().map(sympify_expr).collect(),
                None => vec![sympify_expr(&eq)],
            };
            let funcs: Option<Vec<Expr>> = given(funcs).map(|f| match items(&f) {
                Some(v) => v.iter().map(sympify_expr).collect(),
                None => vec![sympify_expr(&f)],
            });
            sysode_match(classify_sysode(&eqs, funcs.as_deref()))
        }
        "solve_ics" => {
            let [sols, funcs, constants, ics] = args.bind(["sols", "funcs", "constants", "ics"], 4);
            let list = |o: Option<Obj>| exprs(&o.expect("required"), name);
            let solved = solve_ics(
                &list(sols),
                &list(funcs),
                &list(constants),
                &pairs(&ics.expect("required"), name),
            );
            dict(
                solved
                    .into_iter()
                    .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
                    .collect(),
            )
        }
        "odesimp" => {
            let [ode, eq, func, hint] = args.bind(["ode", "eq", "func", "hint"], 4);
            let (eq, func) = (expr_arg(eq, name), expr_arg(func, name));
            let hint = hint_arg(hint);
            vectorized(&ode.expect("required"), &|ode| {
                sols_obj(odesimp(ode, &eq, &func, &hint))
            })
        }
        "ode_sol_simplicity" => {
            let [sol, func, trysolving] = args.bind(["sol", "func", "trysolving"], 2);
            let sol = sol.expect("required");
            let sols = match items(&sol) {
                Some(_) if !matches!(sol, Obj::List(_)) => {
                    not_ported("ode_sol_simplicity of this container")
                }
                Some(v) => Sols::Many(v.iter().map(sympify_expr).collect()),
                None => Sols::One(expr_arg(Some(sol), name)),
            };
            let trysolving = trysolving.is_none_or(|o| o.truthy());
            match ode_sol_simplicity(&sols, &expr_arg(func, name), trysolving) {
                NOT_SIMPLE => Obj::Expr(s::infinity()),
                n => Obj::Int(Int::from(n)),
            }
        }
        "_extract_funcs" => {
            let [eqs] = args.bind(["eqs"], 1);
            list(_extract_funcs(&exprs(&eqs.expect("required"), name)))
        }
        "_remove_redundant_solutions" => {
            let [eq, solns, order, var] = args.bind(["eq", "solns", "order", "var"], 4);
            list(_remove_redundant_solutions(
                &expr_arg(eq, name),
                &exprs(&solns.expect("required"), name),
                int(&order.expect("required"), name),
                &expr_arg(var, name),
            ))
        }
        "checkinfsol" => {
            let [eq, infinitesimals, func, order] =
                args.bind(["eq", "infinitesimals", "func", "order"], 2);
            let Some(inf) = items(&infinitesimals.expect("required")) else {
                not_ported("checkinfsol with these infinitesimals");
            };
            let inf: Vec<PyDict<Expr, Expr>> = inf
                .iter()
                .map(|d| pairs(d, name).into_iter().collect())
                .collect();
            let result = checkinfsol(
                &expr_arg(eq, name),
                &inf,
                optional_expr(func).as_ref(),
                given(order).map(|o| int(&o, name)),
            );
            let item = |(ok, sol): (bool, Expr)| {
                let sol = if ok {
                    Obj::Int(Int::from(0))
                } else {
                    Obj::Expr(sol)
                };
                Obj::tuple(vec![Obj::Bool(ok), sol])
            };
            Obj::list(result.into_iter().map(item).collect())
        }
        "iter_numbered_constants" => {
            let [eq, start, prefix] = args.bind(["eq", "start", "prefix"], 1);
            let eq = eq.expect("required");
            let eqs: Vec<Expr> = match items(&eq) {
                Some(v) => v.iter().map(sympify_expr).collect(),
                None => vec![expr_arg(Some(eq), name)],
            };
            let start = start.map_or(1, |o| int(&o, name));
            let start = usize::try_from(start)
                .unwrap_or_else(|_| not_ported("a negative number of a constant"));
            let prefix = match prefix {
                None => "C".to_string(),
                Some(Obj::Str(p)) => p.to_string(),
                Some(_) => not_ported("a prefix that is no string"),
            };
            Obj::iter(constants::iter_numbered_constants(&eqs, start, &prefix).map(Obj::Expr))
        }
        "ode_1st_power_series"
        | "ode_2nd_power_series_ordinary"
        | "ode_2nd_power_series_regular" => {
            let [eq, func, _, given] = args.bind(["eq", "func", "order", "match"], 4);
            let (eq, func) = (expr_arg(eq, name), expr_arg(func, name));
            let m = crate::deutils::match_arg(given, name);
            match name {
                "ode_1st_power_series" => Obj::Expr(series::ode_1st_power_series(&func, &m)),
                "ode_2nd_power_series_ordinary" => {
                    Obj::Expr(series::ode_2nd_power_series_ordinary(&eq, &func, &m))
                }
                _ => series::ode_2nd_power_series_regular(&eq, &func, &m)
                    .map_or(Obj::None, Obj::Expr),
            }
        }
        "check_nonlinear_2eq_order2" | "check_nonlinear_3eq_order2" => {
            args.bind(["eq", "func", "func_coef"], 3);
            Obj::None
        }
        _ => return Err(args),
    })
}
