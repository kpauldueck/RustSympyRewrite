//! Differential tests against SymPy: replays `oracle/diff/core_calculus.json`
//! (`sympy.calculus`; see `oracle/gen_diff_calculus.py`).

mod common;

use common::{Value, Vector, run};
use rsympy_core::calculus::{euler, finite_diff, util};
use rsympy_core::derivative::Points;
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

/// An argument that may be `None`.
fn optional(v: &Vector, i: usize) -> Option<Expr> {
    (!matches!(v.args[i], Value::None)).then(|| v.expr(i))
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
        "finite_diff_weights" => {
            let order = v.param_i64("order") as usize;
            let weights = finite_diff::finite_diff_weights(order, &items(v, 0), &v.expr(1));
            let row = |r: Vec<Expr>| Value::List(r.into_iter().map(Value::Expr).collect());
            let rows = |m: Vec<Vec<Expr>>| Value::List(m.into_iter().map(row).collect());
            Value::List(weights.into_iter().map(rows).collect())
        }
        "apply_finite_diff" => Value::Expr(finite_diff::apply_finite_diff(
            v.param_i64("order") as usize,
            &items(v, 0),
            &items(v, 1),
            &v.expr(2),
        )),
        "differentiate_finite" => {
            let points = match &v.args[2] {
                Value::List(_) => Points::List(items(v, 2)),
                _ => Points::Step(v.expr(2)),
            };
            Value::Expr(finite_diff::differentiate_finite(
                &v.expr(0),
                &items(v, 1),
                &points,
                optional(v, 3).as_ref(),
                optional(v, 4).as_ref(),
                v.args[5] == Value::Bool(true),
            ))
        }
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
