//! Differential tests against SymPy: replays `oracle/diff/core_sat.json`
//! (`sympy.logic.algorithms`, `satisfiable`, `satask`, `lra_satask`,
//! `refine` and the order of Python's sets; see `oracle/gen_diff_sat.py`).

mod common;

use common::{Value, Vector, run};
use rsympy_core::assumptions::cnf::{Clause, Cnf};
use rsympy_core::assumptions::{lra_satask::lra_satask_in, refine::refine, satask::satask_in};
use rsympy_core::error::not_ported;
use rsympy_core::functions::undefined_function;
use rsympy_core::logic::inference::{Model, entails, models, satisfiable_dpll, valid};
use rsympy_core::logic::{dpll::dpll_int_repr, dpll2::SatSolver};
use rsympy_core::parsing::{Obj, parse_expr_with};
use rsympy_core::printing::str::sstr;
use rsympy_core::py::{PyDict, PyIntSet};
use rsympy_core::testing::parse;
use rsympy_core::{Expr, numbers::s};
use serde_json::{Value as Json, json};

/// Python source over the generator's `LOCALS`.
fn ev(text: &str) -> Expr {
    let mut locals = PyDict::new();
    for name in ["a", "b", "c", "d", "e", "x", "y", "z"] {
        locals.insert(name.to_string(), format!("Symbol('{name}')"));
    }
    for (name, fact) in [
        ("r", "real"),
        ("s", "real"),
        ("p", "positive"),
        ("k", "integer"),
    ] {
        locals.insert(name.to_string(), format!("Symbol('{name}', {fact}=True)"));
    }
    let mut locals: PyDict<String, Obj> = locals
        .into_iter()
        .map(|(name, text)| (name, Obj::Expr(parse(&text))))
        .collect();
    let f = undefined_function("f", &[]);
    locals.insert("f".to_string(), Obj::UndefFunction(f));
    match parse_expr_with(text, Some(locals), &[], None, true) {
        Obj::Expr(e) => e,
        Obj::Bool(true) => s::true_(),
        Obj::Bool(false) => s::false_(),
        other => not_ported(format!("{other:?}")),
    }
}

fn text(j: Json) -> Value {
    Value::Str(j.to_string())
}

fn list(set: &PyIntSet) -> Vec<i64> {
    set.iter().map(|i| i.as_i64().expect("small")).collect()
}

/// `set_trace` in the generator.
fn set_trace(trace: &Json) -> Json {
    let (mut s, mut t) = (PyIntSet::new(), PyIntSet::new());
    let mut out = Vec::new();
    for step in trace.as_array().expect("a list") {
        let n = step[1].as_i64().expect("an int").into();
        match step[0].as_str().expect("an operation") {
            "add" => s.add(n),
            "discard" => {
                s.discard(&n);
            }
            "pop" => out.push(s.pop().iter().map(|i| i.as_i64().expect("small")).collect()),
            "other" => t.add(n),
            "update" => s.merge(&t),
            "copy" => s = s.copy(),
            "or" => {
                s = s.copy();
                s.merge(&t);
            }
            "and" => s = s.intersection(&t),
            "sub" => s = s.difference(&t),
            op => panic!("{op}"),
        }
        out.push(list(&s));
    }
    json!(out)
}

fn clause_sets(v: &Vector) -> Vec<PyIntSet> {
    let clauses: Vec<Vec<i64>> = serde_json::from_str(v.str(0)).expect("clauses");
    let set = |c: Vec<i64>| c.into_iter().map(Into::into).collect();
    clauses.into_iter().map(set).collect()
}

fn sorted_model(m: Model) -> Vec<(String, bool)> {
    let mut m: Vec<_> = m.iter().map(|(k, v)| (sstr(k), *v)).collect();
    m.sort();
    m
}

#[test]
fn matches_sympy() {
    run("sat", |v| {
        let expr = |i: usize| ev(v.str(i));
        let variables = || v.int(1).as_i64().expect("a small int");
        match v.op.as_str() {
            "set" => text(set_trace(&serde_json::from_str(v.str(0)).expect("a trace"))),
            "int_models" => {
                let clauses = clause_sets(v);
                let literals = |c: &PyIntSet| list(c).into_iter().map(|i| i as i32).collect();
                let clauses = clauses.iter().map(literals).collect();
                let mut solver = SatSolver::new(clauses, variables() as usize, None);
                let models = std::iter::from_fn(|| solver.next_model()).take(40);
                text(json!(models.collect::<Vec<_>>()))
            }
            "dpll_int" => {
                let symbols = (1..=variables()).map(Into::into).collect();
                match dpll_int_repr(clause_sets(v), symbols, Vec::new()) {
                    Some(m) => text(json!(m)),
                    None => Value::Bool(false),
                }
            }
            "models" => {
                let mut models: Vec<_> = models(&expr(0), false).map(sorted_model).collect();
                models.sort();
                text(json!(models))
            }
            "dpll" => Value::Bool(satisfiable_dpll(&expr(0)).is_some()),
            "cnf" => {
                let clause = |c: &Clause| {
                    let literals = c.literals().iter();
                    let mut c: Vec<_> = literals.map(|l| (sstr(&l.lit), l.is_not)).collect();
                    c.sort();
                    c
                };
                let cnf = Cnf::from_prop(&expr(0));
                let mut clauses: Vec<_> = cnf.clauses().iter().map(clause).collect();
                clauses.sort();
                text(json!(clauses))
            }
            "valid" => Value::Bool(valid(&expr(0))),
            "entails" => Value::Bool(entails(&expr(0), &[expr(1)])),
            "lra_models" => Value::Bool(models(&expr(0), true).next().is_some()),
            "lra_satask" => Value::fuzzy(lra_satask_in(&expr(0), &expr(1), &[])),
            "satask" => Value::fuzzy(satask_in(&expr(0), &expr(1), &[], true, None)),
            "refine" => Value::Str(sstr(&refine(&expr(0), &expr(1)))),
            _ => v.unknown_op(),
        }
    });
}
