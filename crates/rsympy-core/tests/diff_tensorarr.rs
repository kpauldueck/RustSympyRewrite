//! Replays oracle/diff/core_tensorarr.json: `replace_with_arrays` of
//! `sympy.tensor.tensor` (see `oracle/gen_diff_tensorarr.py`).

mod common;

use common::{Value, Vector, run};
use rsympy_core::expr::Expr;
use rsympy_core::parsing::pyobj::Obj;
use rsympy_core::tensor::array::NDimArray;
use rsympy_core::tensor::components::replace_with_arrays;

fn expr(v: &Value) -> Expr {
    match v {
        Value::Expr(e) => e.clone(),
        v => panic!("not an expression: {v:?}"),
    }
}

fn items(v: &Value) -> &[Value] {
    match v {
        Value::List(v) | Value::Tuple(v) => v,
        v => panic!("not a list: {v:?}"),
    }
}

fn components(v: &Vector) -> Value {
    rsympy_core::tensor::tensor::manager_clear();
    let pairs: Vec<(Expr, Obj)> = items(&v.args[1])
        .iter()
        .map(|p| (expr(&items(p)[0]), Obj::Expr(expr(&items(p)[1]))))
        .collect();
    let indices: Vec<Expr> = match &v.args[2] {
        Value::None => vec![],
        l => items(l).iter().map(expr).collect(),
    };
    let out = replace_with_arrays(&expr(&v.args[0]), &pairs, &indices);
    Value::Expr(match NDimArray::of(&out) {
        Some(a) => a.to_expr(),
        None => match out {
            Obj::Expr(e) => e,
            o => panic!("no expression: {o:?}"),
        },
    })
}

#[test]
fn components_match_sympy() {
    run("tensorarr", components);
}
