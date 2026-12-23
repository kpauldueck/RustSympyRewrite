//! Differential tests against SymPy: replays `oracle/diff/core_regions.json`
//! (the regions of `sympy.vector`; see `oracle/gen_diff_regions.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::Expr;
use rsympy_core::vector::parametricregion::Param;
use rsympy_core::vector::{implicitregion, integrals, parametricregion};

fn tuple(v: Vec<Expr>) -> Value {
    Value::Tuple(v.into_iter().map(Value::Expr).collect())
}

fn int(n: i64) -> Value {
    Value::Int(n.into())
}

fn dispatch(v: &Vector) -> Value {
    let e = |i: usize| v.expr(i);
    match v.op.as_str() {
        "ParametricRegion" => {
            let bounds: Vec<Expr> = (1..v.args.len()).map(e).collect();
            Value::Expr(parametricregion::new(&e(0), &bounds))
        }
        "definition" => Value::Expr(parametricregion::definition(&e(0)).clone()),
        "parameters" => tuple(parametricregion::parameters(&e(0))),
        "limits" => {
            let limits = parametricregion::limits(&e(0));
            let pair = |(a, b): &(Expr, Expr)| tuple(vec![a.clone(), b.clone()]);
            let items = limits.iter();
            Value::Dict(
                items
                    .map(|(k, v)| (Value::Expr(k.clone()), pair(v)))
                    .collect(),
            )
        }
        "dimensions" => int(parametricregion::dimensions(&e(0)) as i64),
        "bounds_case" => {
            let parameters = parametricregion::parameters(&e(0));
            let limits = parametricregion::limits(&e(0));
            tuple(integrals::bounds_case(&parameters, &limits))
        }
        "ImplicitRegion" => Value::Expr(implicitregion::new(&e(0), &e(1))),
        "degree" => Value::Expr(Expr::integer(implicitregion::degree(&e(0)))),
        "multiplicity" => {
            let m = implicitregion::multiplicity(&e(0), e(1).args());
            Value::Expr(Expr::integer(m))
        }
        "conic_coeff" => tuple(implicitregion::conic_coeff(e(0).args(), &e(1)).to_vec()),
        "regular_point" => tuple(implicitregion::regular_point(&e(0))),
        "rational_parametrization" => tuple(implicitregion::rational_parametrization(
            &e(0),
            &[Param::name("t"), Param::name("s")],
            None,
        )),
        _ => v.unknown_op(),
    }
}

#[test]
fn regions_match_sympy() {
    run_partial("regions", 20, dispatch);
}
