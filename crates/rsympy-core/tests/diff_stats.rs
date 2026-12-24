//! Differential tests against SymPy: replays `oracle/diff/core_stats.json`
//! (`sympy.stats` on finite spaces; see `oracle/gen_diff_stats.py`).
//!
//! A vector is a Python expression for the evaluator.

mod common;

use std::cell::RefCell;

use common::{Value, Vector, run_partial};
use rsympy_core::parsing::eval::{compile_eval_str, eval_expr};
use rsympy_core::parsing::namespace::Namespace;
use rsympy_core::parsing::pyobj::Obj;
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{dispatch, parse_expr};
use rsympy_core::printing::str::sstr;
use rsympy_core::py::PyDict;
use rsympy_core::{Expr, basic, symbol};

/// `answer(v)` in the generator.
fn answer(o: &Obj) -> Value {
    let all = |v: &[Obj]| Value::List(v.iter().map(answer).collect());
    match o {
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::Float(f) => Value::Float(float_repr(*f)),
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(v) => all(v),
        Obj::List(v) => all(&v.borrow()),
        Obj::Set(v) => {
            let mut v: Vec<String> = v
                .iter()
                .map(|i| match answer(i) {
                    Value::Expr(e) => sstr(&e),
                    Value::Int(i) => i.to_string(),
                    Value::Str(s) => s,
                    other => panic!("in a set: {other:?}"),
                })
                .collect();
            v.sort();
            Value::List(v.into_iter().map(Value::Str).collect())
        }
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (answer(k), answer(v)))
                .collect(),
        ),
        Obj::Expr(e) => {
            if of_stats(e) {
                return Value::Str(sstr(e));
            }
            let mut rule = PyDict::new();
            for d in e.atoms_where(Expr::is_Dummy) {
                let name = format!("{}_dummy", d.name().expect("a Dummy has a name"));
                rule.insert(d, symbol::symbol(&name));
            }
            Value::Expr(basic::xreplace(e, &rule))
        }
        o => panic!("no value: {o:?}"),
    }
}

/// Whether a class of `sympy.stats` is in `e`.
fn of_stats(e: &Expr) -> bool {
    rsympy_core::testing::encode(e).contains("sympy.stats.")
}

#[test]
fn stats() {
    let names: RefCell<Vec<(String, String)>> = RefCell::default();
    run_partial("stats", 0, |v: &Vector| {
        if v.op == "names" {
            let Value::Dict(d) = &v.args[0] else {
                panic!("the names")
            };
            *names.borrow_mut() = d
                .iter()
                .map(|(k, v)| match (k, v) {
                    (Value::Str(k), Value::Str(v)) => (k.clone(), v.clone()),
                    _ => panic!("the names"),
                })
                .collect();
            return Value::None;
        }
        let Value::Str(code) = &v.args[0] else {
            panic!("the code")
        };
        let mut ns = Namespace::new();
        for (name, target) in names.borrow().iter() {
            let class = target
                .rsplit('.')
                .next()
                .is_some_and(|n| n.ends_with("Distribution") || n.contains("Domain"));
            ns.local_set(name, dispatch::object(target, class));
        }
        for s in ["a", "b", "c", "x", "y", "z"] {
            ns.local_set(s, Obj::Expr(symbol::symbol(s)));
        }
        for (s, code) in [
            ("p", "Symbol('p', positive=True)"),
            ("n", "Symbol('n', positive=True, integer=True)"),
            ("k", "Symbol('k', integer=True)"),
        ] {
            ns.local_set(s, Obj::Expr(parse_expr(code, &[], true)));
        }
        match answer(&eval_expr(&compile_eval_str(code), &mut ns)) {
            Value::Dict(mut d) if code.ends_with(".dict") => {
                // made from a Python set, whose order is the hash seed's
                d.sort_by_key(|(k, _)| match k {
                    Value::Expr(e) => sstr(e),
                    Value::Int(i) => i.to_string(),
                    other => panic!("a key: {other:?}"),
                });
                Value::Dict(d)
            }
            v => v,
        }
    });
}
