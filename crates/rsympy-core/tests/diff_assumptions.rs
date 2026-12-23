//! Differential tests against SymPy: replays
//! `oracle/diff/core_assumptions.json` (`ask` and the handlers of
//! `sympy.assumptions`; see `oracle/gen_diff_assumptions.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::assumptions::ask::ask;
use rsympy_core::ctx::with_exp_is_pow;
use rsympy_core::expr::Expr;
use rsympy_core::numbers::s;
use rsympy_core::parsing::{Obj, parse_expr_with};
use rsympy_core::power::pow;
use rsympy_core::py::PyDict;
use rsympy_core::testing::parse;

/// `ev` in the generator.
fn ev(text: &str) -> Expr {
    let mut locals = PyDict::new();
    for (name, fact) in [
        ("x", ""),
        ("y", ""),
        ("z", ""),
        ("r", ", real=True"),
        ("p", ", positive=True"),
        ("k", ", integer=True"),
    ] {
        let symbol = parse(&format!("Symbol('{name}'{fact})"));
        locals.insert(name.to_string(), Obj::Expr(symbol));
    }
    match parse_expr_with(text, Some(locals), &[], None, true) {
        Obj::Expr(e) => e,
        o => panic!("{o:?} is no expression"),
    }
}

#[test]
fn assumptions_match_sympy() {
    run_partial("assumptions", 0, |v| match v.op.as_str() {
        "ask" => match ask(&ev(v.str(0)), &ev(v.str(1))) {
            Some(b) => Value::Bool(b),
            None => Value::None,
        },
        "exp_is_pow" => {
            let arg = ev(v.str(0));
            Value::Expr(with_exp_is_pow(true, || pow(&s::exp1(), &arg)))
        }
        _ => v.unknown_op(),
    });
}
