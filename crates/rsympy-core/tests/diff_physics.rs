//! Differential tests against SymPy: replays `oracle/diff/core_physics.json`
//! (short programs over `sympy.physics`, run by `parsing::pyrun`; see
//! `oracle/gen_diff_physics.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::pyrun::function;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::testing::parse_object;
use serde_json::Value as Json;

/// What a name of the program is: a class or function, or a value.
fn named(what: &Json) -> Obj {
    if let Some(path) = what.get("path") {
        let class = what["class"].as_bool().expect("a flag");
        return dispatch::object(path.as_str().expect("a path"), class);
    }
    if let Some(path) = what.get("global") {
        return dispatch::object(path.as_str().expect("a path"), false);
    }
    let text = what.get("expr").or_else(|| Some(&what["obj"][1]));
    match text.and_then(Json::as_str) {
        Some(text) => parse_object(text),
        None => panic!("the name {what}"),
    }
}

fn text(o: &Obj) -> Value {
    let str_ = dispatch::object("builtins.str", true);
    match dispatch::call(&str_, vec![o.clone()], vec![]) {
        Obj::Str(s) => Value::Str(s.to_string()),
        o => panic!("str() gave {o:?}"),
    }
}

/// The generator's `show`; `want` says of an expression whether it goes by
/// its text.
fn show(o: &Obj, want: &Json) -> Value {
    let items = |key: &str, items: &[Obj]| -> Vec<Value> {
        let want = want.get(key).and_then(Json::as_array);
        let at = |i: usize| want.and_then(|w| w.get(i)).unwrap_or(&Json::Null);
        (items.iter().enumerate())
            .map(|(i, o)| show(o, at(i)))
            .collect()
    };
    match o {
        Obj::Expr(e) if want.get("str").is_none() => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(float_repr(*x)),
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(t) => Value::Tuple(items("tuple", t)),
        Obj::List(l) => Value::List(items("list", &l.borrow())),
        Obj::Dict(d) => {
            let pairs = d.borrow();
            let pairs = pairs
                .iter()
                .map(|(k, v)| Obj::list(vec![k.clone(), v.clone()]));
            Value::List(items("list", &pairs.collect::<Vec<_>>()))
        }
        o => text(o),
    }
}

fn program(v: &Vector) -> Value {
    let names = v.params["names"].as_object().expect("the names");
    let names = names.iter().map(|(k, x)| (k.clone(), named(x))).collect();
    let lines: Vec<String> = (v.str(0).split('\n'))
        .map(|line| format!("    {line}"))
        .collect();
    let f = Obj::Lambda(function(&format!("def f():\n{}", lines.join("\n")), names));
    show(&dispatch::call(&f, vec![], vec![]), &v.out)
}

#[test]
fn physics_matches_sympy() {
    run_partial("physics", 0, |v| match v.op.as_str() {
        "run" => program(v),
        _ => v.unknown_op(),
    });
}
