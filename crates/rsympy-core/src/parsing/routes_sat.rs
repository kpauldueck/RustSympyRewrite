//! Routes for the SAT solvers and what uses them (see [`super::routes`]):
//! `sympy.logic.inference`, `sympy.logic.algorithms`,
//! `sympy.logic.utilities.dimacs`, and `satask`, `lra_satask`, `sathandlers`
//! and `refine` of `sympy.assumptions`.

use std::rc::Rc;

use super::areas::Area;
use super::dispatch::iterate;
use super::eval::{Args, index, sympify_expr, type_name};
use super::pyobj::Obj;
use crate::assumptions::assume::global_assumptions;
use crate::assumptions::{lra_satask, refine, satask, sathandlers};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::logic::algorithms::dpll;
use crate::logic::boolalg::in_true_false;
use crate::logic::dimacs;
use crate::logic::inference::{self, PlTrue};
use crate::numbers::s;
use crate::py::PyDict;
use crate::pyhash::PySet;

pub(super) static AREA: Area = Area {
    call: |target, args| {
        if let Some(name) = target.strip_prefix("sympy.assumptions.") {
            call_assumptions(name, args)
        } else if let Some(name) = target.strip_prefix("sympy.logic.")
            && !name.starts_with("boolalg.")
        {
            call_logic(name, args)
        } else {
            Err(args)
        }
    },
    ..Area::NONE
};

fn fuzzy(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

fn dict(items: impl Iterator<Item = (Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(std::cell::RefCell::new(items.collect())))
}

fn required(o: Option<Obj>) -> Expr {
    sympify_expr(&o.expect("required"))
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn truthy(o: Option<Obj>) -> bool {
    o.is_some_and(|o| o.truthy())
}

fn exprs(o: &Obj) -> Vec<Expr> {
    match o {
        Obj::Set(v) => v.iter().map(sympify_expr).collect(),
        o => iterate(o).iter().map(sympify_expr).collect(),
    }
}

fn int(o: &Obj) -> i64 {
    match index(o).and_then(|i| i.as_i64()) {
        Some(i) => i,
        None => not_ported(format!("a literal that is a {}", type_name(o))),
    }
}

/// A set of ints, from how its items are written down.
fn int_set(o: &Obj) -> PySet<i64> {
    match o {
        Obj::Set(v) => v.iter().map(int).collect(),
        o => not_ported(format!("a clause that is a {}", type_name(o))),
    }
}

fn int_sets(o: Option<Obj>) -> Vec<PySet<i64>> {
    iterate(&o.expect("required")).iter().map(int_set).collect()
}

/// A model given as a dict.
fn model<K: std::hash::Hash + Eq + Clone, V>(
    o: Option<Obj>,
    key: impl Fn(&Obj) -> K,
    value: impl Fn(&Obj) -> V,
) -> PyDict<K, V> {
    match given(o) {
        None => PyDict::new(),
        Some(Obj::Dict(d)) => d.borrow().iter().map(|(k, v)| (key(k), value(v))).collect(),
        Some(o) => not_ported(format!("a model that is a {}", type_name(&o))),
    }
}

fn bool(o: &Obj) -> bool {
    match o {
        Obj::Bool(b) => *b,
        o => not_ported(format!("a truth value that is a {}", type_name(o))),
    }
}

/// `(P, value)` or `(None, None)`.
fn found(o: Option<(Obj, bool)>) -> Obj {
    match o {
        Some((p, value)) => Obj::tuple(vec![p, Obj::Bool(value)]),
        None => Obj::tuple(vec![Obj::None, Obj::None]),
    }
}

fn int_obj(i: i64) -> Obj {
    Obj::Int(i.into())
}

/// `expr` of a solver, and how to write a model of it. (A proposition that is
/// Python's `True` is so in the model too.)
fn solved(o: Option<Obj>) -> (Expr, impl Fn(PyDict<Expr, bool>) -> Obj) {
    let o = o.expect("required");
    let plain = matches!(o, Obj::Bool(_));
    let write = move |m: PyDict<Expr, bool>| {
        dict(m.into_iter().map(|(k, v)| {
            let k = if plain && in_true_false(&k) {
                Obj::Bool(k.truthy())
            } else {
                Obj::Expr(k)
            };
            (k, Obj::Bool(v))
        }))
    };
    (sympify_expr(&o), write)
}

/// `sympy.logic.<name>(*args)` for everything but `boolalg`.
fn call_logic(name: &str, mut args: Args) -> Result<Obj, Args> {
    let or_false = |o: Option<Obj>| o.unwrap_or(Obj::Bool(false));
    Ok(match name {
        "utilities.dimacs.load" => {
            let [text] = args.bind(["s"], 1);
            match text.expect("required") {
                Obj::Str(text) => Obj::Expr(dimacs::load(&text)),
                o => not_ported(format!("dimacs.load of a {}", type_name(&o))),
            }
        }
        "inference.literal_symbol" => {
            let [literal] = args.bind(["literal"], 1);
            match literal.expect("required") {
                Obj::Bool(b) => Obj::Bool(b),
                Obj::Expr(e) => Obj::Expr(inference::literal_symbol(&e)),
                o => raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'is_Symbol'", type_name(&o)),
                ),
            }
        }
        "inference.satisfiable" | "algorithms.dpll2.dpll_satisfiable" => {
            let (expr, algorithm, all_models, lra) = if name.starts_with("inference") {
                let [expr, algorithm, all_models, _minimal, lra] = args.bind(
                    [
                        "expr",
                        "algorithm",
                        "all_models",
                        "minimal",
                        "use_lra_theory",
                    ],
                    1,
                );
                (expr, given(algorithm), all_models, lra)
            } else {
                let [expr, all_models, lra] =
                    args.bind(["expr", "all_models", "use_lra_theory"], 1);
                (expr, None, all_models, lra)
            };
            let algorithm = algorithm.map(|a| match a {
                Obj::Str(a) => a.to_string(),
                o => not_ported(format!("an algorithm that is a {}", type_name(&o))),
            });
            let (expr, write) = solved(expr);
            let (algorithm, lra) = (algorithm.as_deref(), truthy(lra));
            let models = inference::satisfiable_models(&expr, algorithm, lra);
            if truthy(all_models) && algorithm != Some("dpll") {
                let models: Vec<Obj> = models.map(write).collect();
                Obj::list(if models.is_empty() {
                    vec![Obj::Bool(false)]
                } else {
                    models
                })
            } else {
                let mut models = models;
                or_false(models.next().map(write))
            }
        }
        "algorithms.dpll.dpll_satisfiable" => {
            let [expr] = args.bind(["expr"], 1);
            let (expr, write) = solved(expr);
            or_false(dpll::dpll_satisfiable(&expr).map(write))
        }
        "algorithms.dpll.dpll" => {
            let [clauses, symbols, m] = args.bind(["clauses", "symbols", "model"], 3);
            let result = dpll::dpll(
                exprs(&clauses.expect("required")),
                exprs(&symbols.expect("required")),
                model(m, sympify_expr, bool),
            );
            let items = |m: PyDict<Expr, bool>| {
                dict(m.into_iter().map(|(k, v)| (Obj::Expr(k), Obj::Bool(v))))
            };
            or_false(result.map(items))
        }
        "algorithms.dpll.dpll_int_repr" => {
            let [clauses, symbols, m] = args.bind(["clauses", "symbols", "model"], 3);
            let result = dpll::dpll_int_repr(
                int_sets(clauses),
                int_set(&symbols.expect("required")),
                model(m, int, bool),
            );
            let items =
                |m: PyDict<i64, bool>| dict(m.into_iter().map(|(k, v)| (int_obj(k), Obj::Bool(v))));
            or_false(result.map(items))
        }
        "algorithms.dpll.pl_true_int_repr" => {
            let [clause, m] = args.bind(["clause", "model"], 1);
            let clause = int_set(&clause.expect("required"));
            let clause: Vec<i64> = clause.iter().copied().collect();
            fuzzy(dpll::pl_true_int_repr(clause, &model(m, int, bool)))
        }
        "algorithms.dpll.unit_propagate" => {
            let [clauses, symbol] = args.bind(["clauses", "symbol"], 2);
            let clauses = exprs(&clauses.expect("required"));
            let out = dpll::unit_propagate(&clauses, &required(symbol));
            Obj::list(out.into_iter().map(Obj::Expr).collect())
        }
        "algorithms.dpll.unit_propagate_int_repr" => {
            let [clauses, s] = args.bind(["clauses", "s"], 2);
            let out = dpll::unit_propagate_int_repr(&int_sets(clauses), int(&s.expect("required")));
            let set = |c: &PySet<i64>| Obj::Set(Rc::new(c.iter().map(|i| int_obj(*i)).collect()));
            Obj::list(out.iter().map(set).collect())
        }
        "algorithms.dpll.find_pure_symbol" => {
            let [symbols, clauses] = args.bind(["symbols", "unknown_clauses"], 2);
            let out = dpll::find_pure_symbol(
                &exprs(&symbols.expect("required")),
                &exprs(&clauses.expect("required")),
            );
            found(out.map(|(p, v)| (Obj::Expr(p), v)))
        }
        "algorithms.dpll.find_pure_symbol_int_repr" => {
            let [symbols, clauses] = args.bind(["symbols", "unknown_clauses"], 2);
            let symbols: Vec<i64> = match symbols.expect("required") {
                o @ Obj::Set(_) => int_set(&o).iter().copied().collect(),
                o => iterate(&o).iter().map(int).collect(),
            };
            let out = dpll::find_pure_symbol_int_repr(&symbols, &int_sets(clauses));
            found(out.map(|(p, v)| (int_obj(p), v)))
        }
        "algorithms.dpll.find_unit_clause" => {
            let [clauses, m] = args.bind(["clauses", "model"], 2);
            let clauses = exprs(&clauses.expect("required"));
            let m = model(m, sympify_expr, |_| true);
            found(dpll::find_unit_clause(&clauses, &m).map(|(p, v)| (Obj::Expr(p), v)))
        }
        "algorithms.dpll.find_unit_clause_int_repr" => {
            let [clauses, m] = args.bind(["clauses", "model"], 2);
            let m = model(m, int, |_| true);
            found(
                dpll::find_unit_clause_int_repr(&int_sets(clauses), &m)
                    .map(|(p, v)| (int_obj(p), v)),
            )
        }
        "inference.valid" => {
            let [expr] = args.bind(["expr"], 1);
            Obj::Bool(inference::valid(&required(expr)))
        }
        "inference.pl_true" => {
            let [expr, m, deep] = args.bind(["expr", "model", "deep"], 1);
            let expr = expr.expect("required");
            // `if expr in boolean: return expr`, for Python's own numbers
            if let Obj::Bool(_) = expr {
                return Ok(expr);
            }
            if index(&expr)
                .and_then(|i| i.as_i64())
                .is_some_and(|i| i == 0 || i == 1)
            {
                return Ok(expr);
            }
            let m = model(m, sympify_expr, |v| match v {
                Obj::None => None,
                v => Some(bool(v)),
            });
            match inference::pl_true(&sympify_expr(&expr), &m, truthy(deep)) {
                PlTrue::Expr => expr,
                PlTrue::Bool(b) => fuzzy(b),
            }
        }
        "inference.entails" => {
            let [expr, formula_set] = args.bind(["expr", "formula_set"], 1);
            let formula_set = given(formula_set).map_or(vec![], |f| exprs(&f));
            Obj::Bool(inference::entails(&required(expr), &formula_set))
        }
        _ => return Err(args),
    })
}

/// The members of the `context` argument.
fn context(o: Option<Obj>) -> Vec<Expr> {
    match o {
        None => global_assumptions(),
        Some(Obj::None) => vec![],
        Some(o) => exprs(&o),
    }
}

/// `sympy.assumptions.<name>(*args)`.
fn call_assumptions(name: &str, mut args: Args) -> Result<Obj, Args> {
    let assumed = |o: Option<Obj>| o.map_or_else(s::true_, |o| sympify_expr(&o));
    Ok(match name {
        "satask.satask" => {
            let [prop, assumptions, ctx, known, iterations] = args.bind(
                [
                    "proposition",
                    "assumptions",
                    "context",
                    "use_known_facts",
                    "iterations",
                ],
                1,
            );
            let iterations =
                iterations.filter(|o| !matches!(o, Obj::Expr(e) if *e == s::infinity()));
            fuzzy(satask::satask(
                &required(prop),
                &assumed(assumptions),
                &context(ctx),
                known.is_none_or(|k| k.truthy()),
                iterations.map(|i| int(&i)),
            ))
        }
        "lra_satask.lra_satask" => {
            let [prop, assumptions, ctx] = args.bind(["proposition", "assumptions", "context"], 1);
            fuzzy(lra_satask::lra_satask(
                &required(prop),
                &assumed(assumptions),
                &context(ctx),
            ))
        }
        "sathandlers.allargs" | "sathandlers.anyarg" | "sathandlers.exactlyonearg" => {
            let [symbol, fact, expr] = args.bind(["symbol", "fact", "expr"], 3);
            let f = match name {
                "sathandlers.allargs" => sathandlers::allargs,
                "sathandlers.anyarg" => sathandlers::anyarg,
                _ => sathandlers::exactlyonearg,
            };
            Obj::Expr(f(&required(symbol), &required(fact), &required(expr)))
        }
        "refine.refine" => {
            let [expr, assumptions] = args.bind(["expr", "assumptions"], 1);
            match expr.expect("required") {
                Obj::Expr(e) if e.is_a(Tag::Basic) => {
                    Obj::Expr(refine::refine(&e, &assumed(assumptions)))
                }
                // not a Basic
                o => o,
            }
        }
        _ => return Err(args),
    })
}
