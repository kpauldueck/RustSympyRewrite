//! Differential tests against SymPy: replays
//! `oracle/diff/core_evaluator.json` (the Python evaluator behind
//! `parse_expr`; see `oracle/gen_diff_evaluator.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::expand::expand_log;
use rsympy_core::functions::undefined_function;
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, parse_expr_with};
use rsympy_core::powsimp::powdenest;
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::obj_from_py;
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use rsympy_core::py::PyDict;
use rsympy_core::simplify::logcombine;
use rsympy_core::sympify::{SympifyOptions, sympify_str_with};
use rsympy_core::testing::{encode, parse};

/// `LOCALS` in the generator.
fn locals() -> PyDict<String, Obj> {
    let mut d = PyDict::new();
    for (name, text) in [
        ("x", "Symbol('x')"),
        ("y", "Symbol('y')"),
        ("p", "Symbol('p', positive=True)"),
        ("n", "Symbol('n', integer=True)"),
        ("b", "StrictGreaterThan(Symbol('x'), Symbol('y'))"),
    ] {
        d.insert(name.to_string(), Obj::Expr(parse(text)));
    }
    d.insert(
        "f".to_string(),
        Obj::UndefFunction(undefined_function("f", &[])),
    );
    d
}

/// The generator's `result`.
fn value(o: &Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(float_repr(*x)),
        Obj::Complex(re, im) => {
            Value::Str(format!("complex {} {}", float_repr(*re), float_repr(*im)))
        }
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(t) => Value::Tuple(t.iter().map(value).collect()),
        Obj::List(l) => Value::List(l.borrow().iter().map(value).collect()),
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (value(k), value(v)))
                .collect(),
        ),
        Obj::Set(v) => {
            // str() of the items' JSON, sorted
            let mut items: Vec<String> = v
                .iter()
                .map(|o| match o {
                    Obj::Expr(e) => {
                        format!("{{'expr': {}}}", rsympy_core::py::repr_str(&encode(e)))
                    }
                    Obj::Int(i) => format!("{{'int': '{i}'}}"),
                    Obj::Tuple(_) => format!("{{'tuple': {o:?}}}"),
                    o => panic!("a set of {o:?}"),
                })
                .collect();
            items.sort();
            Value::Str(format!("set {}", items.join("; ")))
        }
        other => panic!("{other:?}, which the oracle cannot encode"),
    }
}

fn sympify_options(v: &Vector) -> SympifyOptions {
    let flag = |k: &str| v.params[k].as_bool();
    SympifyOptions {
        locals: None,
        convert_xor: flag("convert_xor").unwrap_or(true),
        rational: flag("rational").unwrap_or(false),
        evaluate: flag("evaluate"),
    }
}

#[test]
fn evaluator_matches_sympy() {
    run_partial("evaluator", 3, |v| {
        let force = || v.params["force"].as_bool().expect("force");
        match v.op.as_str() {
            "eval" => value(&parse_expr_with(v.str(0), Some(locals()), &[], None, true)),
            "text" => {
                let o = obj_from_py(&sympify_str_with(v.str(0), sympify_options(v)));
                Value::List(vec![
                    Value::Str(srepr_obj(&o, ReprSettings::default())),
                    Value::Str(sstr_obj(&o, StrSettings::default())),
                    Value::Str(latex_obj(&o, LatexSettings::default())),
                ])
            }
            "powdenest" => Value::Expr(powdenest(&v.expr(0))),
            "logcombine" => Value::Expr(logcombine(&v.expr(0), force())),
            "expand_log" => Value::Expr(expand_log(&v.expr(0), true, force(), false)),
            _ => v.unknown_op(),
        }
    });
}
