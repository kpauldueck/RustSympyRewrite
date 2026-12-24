//! Differential tests against SymPy: replays `oracle/diff/core_vector.json`
//! (the classes of `sympy.vector`; see `oracle/gen_diff_vector.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::printing::Obj;
use rsympy_core::printing::latex::latex;
use rsympy_core::printing::pretty::{PrettySettings, pretty};
use rsympy_core::py::PyDict;
use rsympy_core::vector::{basisdependent as bd, coordsys, dyadic, express, vector};
use rsympy_core::{Expr, ops, trigsimp};

fn list(v: Vec<Expr>) -> Value {
    Value::List(v.into_iter().map(Value::Expr).collect())
}

/// `values(d)` of the generator.
fn values(d: &PyDict<Expr, Expr>) -> Value {
    let mut items: Vec<(String, Expr)> =
        d.iter().map(|(k, v)| (k.to_string(), v.clone())).collect();
    items.sort_by(|a, b| a.0.cmp(&b.0));
    list(items.into_iter().map(|(_, v)| v).collect())
}

fn dispatch(v: &Vector) -> Value {
    let e = |i: usize| v.expr(i);
    let of_dyadic = || dyadic::is_dyadic(&e(0));
    Value::Expr(match v.op.as_str() {
        "str" => return Value::Str(e(0).to_string()),
        "latex" => return Value::Str(latex(&e(0))),
        "pretty" => {
            let settings = PrettySettings {
                use_unicode: Some(true),
                wrap_line: false,
                ..PrettySettings::default()
            };
            return Value::Str(pretty(&Obj::Expr(e(0)), settings));
        }
        "neg" => ops::neg(&e(0)),
        "add" => ops::add(&e(0), &e(1)),
        "sub" => ops::sub(&e(0), &e(1)),
        "mul" => ops::mul(&e(0), &e(1)),
        "div" => ops::div(&e(0), &e(1)),
        "components" => return values(&bd::components(&e(0))),
        "dot" if of_dyadic() => dyadic::dot(&e(0), &e(1)),
        "dot" => vector::dot(&e(0), &e(1)),
        "cross" if of_dyadic() => dyadic::cross(&e(0), &e(1)),
        "cross" => vector::cross(&e(0), &e(1)),
        "outer" => vector::outer(&e(0), &e(1)),
        "magnitude" => vector::magnitude(&e(0)),
        "normalize" => vector::normalize(&e(0)),
        "projection" => vector::projection(&e(0), &e(1), false),
        "to_matrix" if of_dyadic() => dyadic::to_matrix(&e(0), &e(1), None),
        "to_matrix" => vector::to_matrix(&e(0), &e(1)),
        "diff" => bd::diff(&e(0), &[e(1)], rsympy_core::derivative::EVALUATED),
        "subs" => e(0).subs(&e(1), &e(2)),
        "lame" => return list(coordsys::lame_coefficients(&e(0)).to_vec()),
        "position_wrt" => coordsys::position_wrt(&e(0), &e(1)),
        "rotation_matrix" => coordsys::rotation_matrix(&e(0), &e(1)),
        "scalar_map" => return values(&coordsys::scalar_map(&e(0), &e(1))),
        "express" => express::express(&e(0), &e(1), None, false),
        "express_variables" => express::express(&e(0), &e(1), None, true),
        "trigsimp" => trigsimp::trigsimp(&e(0)),
        "matrix_to_vector" => express::matrix_to_vector(&e(0), &e(1)),
        _ => return v.unknown_op(),
    })
}

#[test]
fn vector_matches_sympy() {
    run_partial("vector", 10, dispatch);
}
