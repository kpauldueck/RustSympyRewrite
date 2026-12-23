//! Differential tests against SymPy: replays `oracle/diff/core_sat.json`
//! (`sympy.logic.algorithms`, `satisfiable`, `satask`, `lra_satask`,
//! `refine` and the order of Python's sets; see `oracle/gen_diff_sat.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::assumptions::cnf::CNF;
use rsympy_core::assumptions::{lra_satask::lra_satask, refine::refine, satask::satask};
use rsympy_core::error::not_ported;
use rsympy_core::functions::undefined_function;
use rsympy_core::logic::algorithms::{dpll, dpll2::SATSolver};
use rsympy_core::logic::inference::{entails, satisfiable_models, valid};
use rsympy_core::parsing::{Obj, parse_expr_with};
use rsympy_core::printing::str::sstr;
use rsympy_core::py::PyDict;
use rsympy_core::pyhash::{PySet, expr_hash, frozenset_hash};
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

fn ints(set: &PySet<i64>) -> Json {
    json!(set.iter().collect::<Vec<_>>())
}

/// `set_trace` in the generator.
fn set_trace(trace: &Json) -> Json {
    let (mut s, mut t) = (PySet::<i64>::new(), PySet::new());
    let mut out = Vec::new();
    for step in trace.as_array().expect("a list") {
        let n = step[1].as_i64().expect("an int");
        match step[0].as_str().expect("an operation") {
            "add" => s.add(n),
            "discard" => {
                s.discard(&n);
            }
            "pop" => out.push(json!(s.pop().into_iter().collect::<Vec<_>>())),
            "other" => t.add(n),
            "update" => s.update(&t),
            "copy" => s = s.copy(),
            "or" => s = s.union(&t),
            "and" => s = s.intersection(&t),
            "sub" => s = s.difference(&t),
            "isub" => s.difference_update(&t),
            "frozen" => out.push(json!([frozenset_hash(s.iter().copied().map(int_hash))])),
            op => panic!("{op}"),
        }
        out.push(ints(&s));
    }
    Json::Array(out)
}

fn int_hash(i: i64) -> i64 {
    rsympy_core::pyhash::int_hash(&i.into())
}

fn clause_sets(v: &Vector) -> Vec<PySet<i64>> {
    let clauses: Vec<Vec<i64>> = serde_json::from_str(v.str(0)).expect("clauses");
    let set = |c: Vec<i64>| c.into_iter().collect();
    clauses.into_iter().map(set).collect()
}

fn model(m: PyDict<Expr, bool>) -> Json {
    if m.is_empty() {
        return json!(false);
    }
    json!(m.iter().map(|(k, v)| (sstr(k), *v)).collect::<Vec<_>>())
}

#[test]
fn matches_sympy() {
    // (4 models depend on how an And or Or was made)
    run_partial("sat", 4, |v| {
        let expr = |i: usize| ev(v.str(i));
        let variables = || v.int(1).as_i64().expect("a small int");
        match v.op.as_str() {
            "hash" => match expr_hash(&expr(0)) {
                Some(h) => Value::Int(h.into()),
                None => not_ported("the hash of this class"),
            },
            "set" => text(set_trace(&serde_json::from_str(v.str(0)).expect("a trace"))),
            "int_models" => {
                let clauses = clause_sets(v);
                let clauses = clauses.iter().map(|c| c.iter().copied().collect());
                let solver = SATSolver::new(clauses.collect(), variables() as usize, None);
                text(json!(solver.take(40).collect::<Vec<_>>()))
            }
            "dpll_int" => {
                let symbols = (1..=variables()).collect();
                match dpll::dpll_int_repr(clause_sets(v), symbols, PyDict::new()) {
                    Some(m) => text(json!(m.iter().collect::<Vec<_>>())),
                    None => Value::Bool(false),
                }
            }
            "models" => {
                let models = satisfiable_models(&expr(0), None, false).take(40);
                let mut models: Vec<Json> = models.map(model).collect();
                if models.is_empty() {
                    models.push(json!(false));
                }
                text(json!(models))
            }
            "dpll" => match dpll::dpll_satisfiable(&expr(0)).map(model) {
                None | Some(Json::Bool(_)) => Value::Bool(false),
                Some(m) => text(m),
            },
            "cnf" => {
                let clause = |c: &rsympy_core::assumptions::cnf::Clause| {
                    let mut c: Vec<_> = c.iter().map(|l| (sstr(&l.lit), l.is_not)).collect();
                    c.sort();
                    c
                };
                let cnf = CNF::from_prop(&expr(0));
                let mut clauses: Vec<_> = cnf.clauses.iter().map(clause).collect();
                clauses.sort();
                text(json!(clauses))
            }
            "valid" => Value::Bool(valid(&expr(0))),
            "entails" => Value::Bool(entails(&expr(0), &[expr(1)])),
            "lra_models" => Value::Bool(satisfiable_models(&expr(0), None, true).next().is_some()),
            "lra_satask" => Value::fuzzy(lra_satask(&expr(0), &expr(1), &[])),
            "satask" => Value::fuzzy(satask(&expr(0), &expr(1), &[], true, None)),
            "refine" => Value::Str(sstr(&refine(&expr(0), &expr(1)))),
            _ => v.unknown_op(),
        }
    });
}
