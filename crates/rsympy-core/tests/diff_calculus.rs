//! Differential tests against SymPy: replays `oracle/diff/core_calculus.json`
//! (`sympy.calculus`; see `oracle/gen_diff_calculus.py`).

mod common;

use common::{Value, Vector, run};
use rsympy_core::calculus::{euler, util};
use rsympy_core::{Expr, accumbounds, ctx, functions, power, s, testing};

/// The items of a list argument.
fn items(v: &Vector, i: usize) -> Vec<Expr> {
    let Value::List(items) = &v.args[i] else {
        panic!("argument {i} of {} is no list", v.op)
    };
    items
        .iter()
        .map(|e| match e {
            Value::Expr(e) => e.clone(),
            other => panic!("no expression: {other:?}"),
        })
        .collect()
}

fn dispatch(v: &Vector) -> Value {
    match v.op.as_str() {
        "function" => {
            let bounds = accumbounds::new(&v.expr(0), &v.expr(1));
            let name = v.param_str("name");
            let cls = testing::class_by_name(name).unwrap_or_else(|| panic!("no class {name}"));
            Value::Expr(functions::call(cls, vec![bounds]))
        }
        "euler_equations" => {
            let eqns = euler::euler_equations(&v.expr(0), &items(v, 1), &items(v, 2));
            Value::List(eqns.into_iter().map(Value::Expr).collect())
        }
        "lcim" => util::lcim(&items(v, 0)).map_or(Value::None, Value::Expr),
        "exp_is_pow" => {
            ctx::with_exp_is_pow(true, || Value::Expr(power::pow(&s::exp1(), &v.expr(0))))
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn matches_sympy() {
    run("calculus", dispatch);
}
