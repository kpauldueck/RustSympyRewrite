//! Differential tests against SymPy: replays
//! `oracle/diff/core_printing2.json` (`pretty`, `str` and `srepr` on nested
//! objects, printer objects and classes derived from them; see
//! `oracle/gen_diff_printing2.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, run_partial};
use route::{to_obj, to_value};
use rsympy_core::parsing::pyrun::function;
use rsympy_core::parsing::{Obj, dispatch, namespace, parse_expr_with};

/// The pairs of strings of a list.
fn pairs(v: &Value) -> Vec<(&str, &str)> {
    let Value::List(v) = v else {
        panic!("a list expected");
    };
    let pair = |x| match x {
        &Value::Tuple(ref p) => match &p[..] {
            [Value::Str(a), Value::Str(b)] => (a.as_str(), b.as_str()),
            _ => panic!("two strings expected"),
        },
        _ => panic!("a pair expected"),
    };
    v.iter().map(pair).collect()
}

/// What the code returns, run as the body of a function.
fn run(code: &str, names: &Value, symbols: &Value) -> Obj {
    let mut known: Vec<(String, Obj)> = Vec::new();
    for (name, path) in pairs(names) {
        let o = match path {
            "" => namespace::default_global_obj(name).expect("a name of SymPy"),
            // (a class starts with a capital)
            path => dispatch::object(path, name.starts_with(|c: char| c.is_uppercase())),
        };
        known.push((name.to_string(), o));
    }
    for (name, text) in pairs(symbols) {
        // (`n` is a size of a matrix)
        let text = text.replace(
            "n, n)",
            "Symbol('n', integer=True), Symbol('n', integer=True))",
        );
        known.push((
            name.to_string(),
            parse_expr_with(&text, None, &[], None, true),
        ));
    }
    let lines: Vec<String> = code.split('\n').map(|l| format!("    {l}")).collect();
    let f = function(&format!("def f_():\n{}", lines.join("\n")), known);
    dispatch::call(&Obj::Lambda(f), vec![], vec![])
}

#[test]
fn printing_more_matches_sympy() {
    run_partial("printing2", 11, |v| {
        let o = run(v.str(0), &v.args[1], &v.args[2]);
        if v.op == "run" {
            return to_value(&o);
        }
        let Value::Dict(kwargs) = &v.args[3] else {
            panic!("the keyword arguments are a dict");
        };
        let kwargs = kwargs.iter().map(|(k, x)| match k {
            Value::Str(k) => (k.clone(), to_obj(x)),
            k => panic!("{k:?} as a keyword"),
        });
        let f = dispatch::object(&v.op, false);
        to_value(&dispatch::call(&f, vec![o], kwargs.collect()))
    });
}
