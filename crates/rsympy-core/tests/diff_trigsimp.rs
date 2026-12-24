//! Differential tests against SymPy: replays `oracle/diff/core_trigsimp.json`
//! (`trigsimp` with every method, `exptrigsimp`, `futrig`, `trigsimp_old` and
//! `trigsimp_groebner`; see `oracle/gen_diff_trigsimp.py`). The calls of
//! `groebner` and `ratsimpmodprime` give the answers recorded there.

mod common;

use common::{Value, Vector, load_answers, run};
use rsympy_core::polyhooks::with_answers;
use rsympy_core::trigsimp::{
    GroebnerOptions, Hint, OldOptions, TrigsimpMethod, TrigsimpOptions, exptrigsimp, futrig,
    trigsimp_groebner, trigsimp_old, trigsimp_with,
};
use rsympy_core::{ClassId, Expr, testing};
use serde_json::Value as Json;

fn flag(v: &Vector, key: &str) -> Option<bool> {
    v.params["opts"][key].as_bool()
}

fn method(v: &Vector) -> Option<TrigsimpMethod> {
    Some(match v.params["opts"]["method"].as_str()? {
        "matching" => TrigsimpMethod::Matching,
        "groebner" => TrigsimpMethod::Groebner,
        "combined" => TrigsimpMethod::Combined,
        "fu" => TrigsimpMethod::Fu,
        "old" => TrigsimpMethod::Old,
        m => panic!("no method {m}"),
    })
}

fn class(name: &Json) -> ClassId {
    let name = name["str"].as_str().expect("a function's name");
    testing::class_by_name(name).expect("a function")
}

fn expr(j: &Json) -> Expr {
    testing::parse(j["expr"].as_str().expect("an expression"))
}

/// The generator's `json_hints`.
fn hint(j: &Json) -> Hint {
    if let Some(n) = j["int"].as_str() {
        Hint::Multiples(n.parse().expect("an int"))
    } else if j["str"].is_string() {
        Hint::Function(class(j))
    } else if let Some(items) = j["list"].as_array() {
        Hint::Sum(class(&items[0]), items[1..].iter().map(expr).collect())
    } else {
        Hint::Generator(expr(j))
    }
}

fn groebner(v: &Vector) -> GroebnerOptions {
    let opts = &v.params["opts"];
    GroebnerOptions {
        hints: opts["hints"]
            .as_array()
            .map(|h| h.iter().map(hint).collect()),
        quick: flag(v, "quick"),
        order: opts["order"].as_str().map(str::to_string),
        polynomial: flag(v, "polynomial"),
    }
}

fn dispatch(v: &Vector) -> Value {
    let e = v.expr(0);
    Value::Expr(match v.op.as_str() {
        "trigsimp" => trigsimp_with(
            &e,
            &TrigsimpOptions {
                inverse: flag(v, "inverse").unwrap_or(false),
                old: flag(v, "old").unwrap_or(false),
                method: method(v),
                deep: flag(v, "deep"),
                recursive: flag(v, "recursive"),
                compare: flag(v, "compare"),
                first: flag(v, "first"),
                measure: None,
                groebner: groebner(v),
                ..TrigsimpOptions::default()
            },
        ),
        "exptrigsimp" => exptrigsimp(&e),
        "futrig" => futrig(&e, flag(v, "hyper").unwrap_or(true)),
        "trigsimp_old" => trigsimp_old(
            &e,
            &OldOptions {
                first: flag(v, "first").unwrap_or(true),
                deep: flag(v, "deep"),
                ..OldOptions::default()
            },
        ),
        "trigsimp_groebner" => trigsimp_groebner(&e, &groebner(v)),
        _ => return v.unknown_op(),
    })
}

#[test]
fn trigsimp_matches_sympy() {
    let answers = load_answers("trigsimp");
    with_answers(answers, || run("trigsimp", dispatch));
}
