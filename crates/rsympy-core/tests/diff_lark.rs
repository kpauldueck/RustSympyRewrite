//! Differential tests against SymPy: replays `oracle/diff/core_lark.json`
//! (`sympy.parsing.latex.lark`; see `oracle/gen_diff_lark.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::ctx;
use rsympy_core::parsing::frontends::lark::{self, Value as Parsed};
use rsympy_core::testing;

fn value(v: &Parsed) -> Value {
    match v {
        Parsed::Obj(o) => Value::Str(testing::encode_object(o)),
        Parsed::Tuple(items) => Value::Tuple(items.iter().map(value).collect()),
        Parsed::Tree(data, items) => {
            let head = ["Tree", data].map(|s| Value::Str(s.to_string()));
            Value::Tuple(head.into_iter().chain(items.iter().map(value)).collect())
        }
        Parsed::Token(t) => panic!("the result is the token {t:?}"),
    }
}

#[test]
fn lark() {
    run_partial("lark", 0, |v| {
        let s = v.str(0);
        eprintln!("{} {} {s}", chrono(), v.op);
        if v.op == "tree" {
            return Value::Str(format!("{:?}", lark::parse_tree(s)));
        }
        let evaluate = v.params["evaluate"].as_bool().expect("a bool");
        ctx::with_evaluate(evaluate, || {
            if v.op == "check" {
                lark::check_matrix_delimiters(s);
            }
            value(&lark::parse_latex_lark(s))
        })
    });
}

fn chrono() -> u128 { std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_millis() }
