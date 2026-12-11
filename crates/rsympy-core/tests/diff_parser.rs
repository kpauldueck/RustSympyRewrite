//! Differential tests against SymPy: replays `oracle/diff/core_parser.json`
//! (`sympy.parsing.sympy_parser`; see `oracle/gen_diff_parser.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::functions::undefined_function;
use rsympy_core::parsing::namespace::{Globals, Namespace, default_global_obj};
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{
    self, Obj, Transformation as T, evaluate_false_dump, stringify_expr, tokenize,
};
use rsympy_core::py::PyDict;
use rsympy_core::testing;
use serde_json::Value as Json;

/// The transformations a vector names by their short codes (see
/// `CODES` in the generator).
fn transformations(v: &Vector) -> Vec<T> {
    v.param_str("t")
        .chars()
        .map(|c| match c {
            's' => T::SplitSymbols,
            'c' => T::SplitSymbolsCustom(&["unsplittable", "names"]),
            _ => parsing::TRANSFORMATIONS[c.to_digit(12).expect("a code") as usize],
        })
        .collect()
}

/// A local/global dict value (`spec` in the generator).
fn obj(j: &Json) -> Obj {
    let (tag, v) = j.as_object().expect("tagged").iter().next().expect("tag");
    match tag.as_str() {
        "expr" => Obj::Expr(testing::parse(v.as_str().expect("text"))),
        "function" => Obj::UndefFunction(undefined_function(v.as_str().expect("name"), &[])),
        "entry" => default_global_obj(v.as_str().expect("name")).expect("a default name"),
        "null" => Obj::str(""),
        "none" => Obj::None,
        "int" => Obj::Int(v.as_str().expect("int").parse().expect("int")),
        "str" => Obj::str(v.as_str().expect("str")),
        "bool" => Obj::Bool(v.as_bool().expect("bool")),
        other => panic!("unknown dict value tag {other}"),
    }
}

fn dict(v: &Vector, key: &str) -> Option<PyDict<String, Obj>> {
    let pairs = v.params.get(key)?.as_array().expect("pairs");
    let mut d = PyDict::new();
    for kv in pairs {
        d.insert(kv[0].as_str().expect("name").to_string(), obj(&kv[1]));
    }
    Some(d)
}

/// `stringify_expr`'s dicts: `{}` and the default globals unless given.
fn namespace(v: &Vector) -> Namespace {
    let mut ns = Namespace::new();
    if let Some(local) = dict(v, "local") {
        ns.local = local;
    }
    if let Some(global) = dict(v, "global") {
        ns.global = Globals::Custom(global);
    }
    ns
}

fn value(o: Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Expr(e),
        Obj::Bool(b) => Value::Bool(b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i),
        Obj::Float(x) => Value::Float(float_repr(x)),
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(t) => Value::Tuple(t.iter().cloned().map(value).collect()),
        Obj::List(l) => Value::List(l.borrow().iter().cloned().map(value).collect()),
        other => panic!("parse_expr returned {other:?}, which the oracle cannot encode"),
    }
}

// Unported: `ast.parse` (the PEG parser: oracle/pegen_rs/gen_rs.py
// generates it from CPython's Grammar/python.gram, but the pegen runtime
// helpers in parsing/parser.rs are not written yet), so every
// `evaluate_false` vector and every `parse_expr` vector (which needs
// `eval`) waits. The tokenizer and `stringify_expr` vectors all pass.
#[test]
fn parser_matches_sympy() {
    run_partial("parser", 12839, |v| match v.op.as_str() {
        "tokens" => {
            let toks = tokenize::generate_tokens(v.str(0));
            let parts: Vec<String> = toks.iter().map(|(t, s)| format!("{t} {s}")).collect();
            Value::Str(parts.join("\0"))
        }
        "stringify" => {
            let mut ns = namespace(v);
            Value::Str(stringify_expr(v.str(0), &mut ns, &transformations(v)))
        }
        "evaluate_false" => Value::Str(evaluate_false_dump(v.str(0))),
        "parse_expr" => {
            let evaluate = v.params["evaluate"].as_bool().expect("evaluate");
            value(parsing::parse_expr_with(
                v.str(0),
                dict(v, "local"),
                &transformations(v),
                dict(v, "global"),
                evaluate,
            ))
        }
        _ => v.unknown_op(),
    });
}
