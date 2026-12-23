//! Differential tests against SymPy: replays `oracle/diff/core_powrad.json`
//! (`powsimp`, `powdenest`, `radsimp` with the `collect` functions, and
//! `sqrtdenest`; see `oracle/gen_diff_powrad.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::functions::Hints;
use rsympy_core::ops;
use rsympy_core::powsimp::{Combine, PowsimpOptions, powdenest_with, powsimp_with};
use rsympy_core::radsimp::{self, CollectOptions, Collected, Exact};
use rsympy_core::sqrtdenest;
use rsympy_core::{Expr, py::PyDict};
use rsympy_num::Int;

fn flag(v: &Vector, key: &str) -> bool {
    v.params[key].as_bool().expect("a bool param")
}

fn exprs(v: &Value) -> Vec<Expr> {
    let (Value::List(items) | Value::Tuple(items)) = v else {
        panic!("not a sequence: {v:?}")
    };
    let expr = |v: &Value| match v {
        Value::Expr(e) => e.clone(),
        Value::Int(i) => Expr::integer(i.clone()),
        v => panic!("not an expression: {v:?}"),
    };
    items.iter().map(expr).collect()
}

fn list(v: Vec<Expr>) -> Vec<Value> {
    v.into_iter().map(Value::Expr).collect()
}

fn pair((a, b): (Expr, Expr)) -> Value {
    Value::Tuple(list(vec![a, b]))
}

fn dict(d: PyDict<Expr, Expr>) -> Value {
    let items = d.into_iter();
    Value::Dict(
        items
            .map(|(k, v)| (Value::Expr(k), Value::Expr(v)))
            .collect(),
    )
}

fn collect(v: &Vector) -> Value {
    let square = |e: &Expr| ops::pow(e, &Expr::integer(2));
    let options = CollectOptions {
        func: flag(v, "func").then_some(&square as &dyn Fn(&Expr) -> Expr),
        evaluate: Some(flag(v, "evaluate")),
        exact: v.params["exact"]
            .as_bool()
            .map_or(Exact::Containing, Exact::from),
        distribute_order_term: flag(v, "order"),
    };
    match radsimp::collect_with(&v.expr(0), &exprs(&v.args[1]), &options) {
        Collected::Expr(e) => Value::Expr(e),
        Collected::Dict(d) => dict(d),
    }
}

fn dispatch(v: &Vector) -> Value {
    let e = || v.expr(0);
    let no_hints = Hints::default();
    match v.op.as_str() {
        "powsimp" => {
            let options = PowsimpOptions {
                deep: flag(v, "deep"),
                combine: match v.params["combine"].as_str() {
                    Some("all") => Combine::All,
                    Some("exp") => Combine::Exp,
                    _ => Combine::Base,
                },
                force: flag(v, "force"),
                measure: None,
            };
            Value::Expr(powsimp_with(&e(), options))
        }
        "powdenest" => Value::Expr(powdenest_with(&e(), flag(v, "force"), flag(v, "polar"))),
        "collect" => collect(v),
        "rcollect" => Value::Expr(radsimp::rcollect(&e(), &exprs(&v.args[1]))),
        "collect_const" => {
            let vars = exprs(&v.args[1]);
            Value::Expr(radsimp::collect_const(&e(), &vars, flag(v, "numbers")))
        }
        "collect_sqrt" => Value::Expr(radsimp::collect_sqrt(&e())),
        "collect_sqrt_terms" => {
            let (terms, count) = radsimp::collect_sqrt_terms(&e());
            let count = Value::Int(Int::from(count as u64));
            Value::Tuple(vec![Value::Tuple(list(terms)), count])
        }
        "collect_abs" => Value::Expr(radsimp::collect_abs(&e())),
        "radsimp" => {
            let terms = v.params["max_terms"].as_u64().expect("a number") as usize;
            Value::Expr(radsimp::radsimp(&e(), flag(v, "symbolic"), terms))
        }
        "rad_rationalize" => pair(radsimp::rad_rationalize(&e(), &v.expr(1))),
        "split_surds" => {
            let (g, a, b) = radsimp::split_surds(&e());
            Value::Tuple(list(vec![g, a, b]))
        }
        "fraction_expand" => Value::Expr(radsimp::fraction_expand(&e(), true, &no_hints)),
        "numer_expand" => Value::Expr(radsimp::numer_expand(&e(), true, &no_hints)),
        "denom_expand" => Value::Expr(radsimp::denom_expand(&e(), true, &no_hints)),
        "sqrtdenest" => Value::Expr(sqrtdenest::sqrtdenest(&e(), 3)),
        "sqrt_depth" => Value::Int(Int::from(sqrtdenest::sqrt_depth(&e()))),
        "is_algebraic" => Value::Bool(sqrtdenest::is_algebraic(&e())),
        "_sqrt_match" => {
            let found = sqrtdenest::sqrt_match(&e());
            Value::List(found.map_or(vec![], |m| list(vec![m.a, m.b, m.r])))
        }
        "_subsets" => {
            let n = v.int(0).as_i64().expect("small") as usize;
            let row = |f: Vec<bool>| {
                let bits = f.into_iter().map(|b| Value::Int(Int::from(i64::from(b))));
                Value::List(bits.collect())
            };
            Value::List(sqrtdenest::subsets(n).into_iter().map(row).collect())
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn powrad_matches_sympy() {
    run_partial("powrad", 3, dispatch);
}
