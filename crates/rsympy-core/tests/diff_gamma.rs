//! Differential tests against SymPy: replays `oracle/diff/core_gamma.json`
//! (`sympy.physics.hep.gamma_matrices`; see `oracle/gen_diff_gamma.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run};
use route::{to_obj, to_value};
use rsympy_core::parsing::{Obj, dispatch};

/// The answer, a matrix as (class, rows, columns, *entries).
fn show(o: &Obj) -> Value {
    match o {
        Obj::Matrix(_) => {
            let class = dispatch::attribute(&dispatch::attribute(o, "__class__"), "__name__");
            let shape = dispatch::iterate(&dispatch::attribute(o, "shape"));
            let all = std::iter::once(class).chain(shape);
            let all = all.chain(dispatch::iterate(o));
            Value::Tuple(all.map(|x| to_value(&x)).collect())
        }
        Obj::Tuple(v) => Value::Tuple(v.iter().map(show).collect()),
        o => to_value(o),
    }
}

fn gamma(v: &Vector) -> Value {
    rsympy_core::tensor::tensor::manager_clear();
    let path = format!("sympy.physics.hep.gamma_matrices.{}", v.op);
    let args = v.args.iter().map(to_obj).collect();
    show(&dispatch::call(
        &dispatch::object(&path, false),
        args,
        vec![],
    ))
}

#[test]
fn gamma_matrices_match_sympy() {
    run("gamma", gamma);
}
