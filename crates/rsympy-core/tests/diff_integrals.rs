//! Differential tests against SymPy: replays `oracle/diff/core_integrals.json`
//! (`integrate` and its helpers, `transform`, `as_sum`, `trigintegrate`,
//! `deltaintegrate`, the evaluation of integrals and the Chebyshev rules; see
//! `oracle/gen_diff_integrals.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::Expr;
use rsympy_core::concrete::Limit;
use rsympy_core::evalf::evalf;
use rsympy_core::functions::Hints;
use rsympy_core::integrals::engine::{IntegrateHints, integrate};
use rsympy_core::integrals::interval::piecewise_integrate;
use rsympy_core::integrals::quadrature::{Rule, gauss_chebyshev_t, gauss_chebyshev_u};
use rsympy_core::integrals::{deltafunctions, methods, singularityfunctions, trigonometry};

fn opt(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn small(v: &Vector, i: usize) -> i64 {
    v.int(i).as_i64().expect("a small int")
}

fn rule((x, w): Rule) -> Value {
    let list = |v: Vec<Expr>| Value::List(v.into_iter().map(Value::Expr).collect());
    Value::Tuple(vec![list(x), list(w)])
}

#[test]
fn integrals_match_sympy() {
    let hints = IntegrateHints::default();
    run_partial("integrals", 10, |v| match v.op.as_str() {
        "integrate" => {
            let limits: Vec<Limit> = (1..v.args.len()).map(|i| v.expr(i).into()).collect();
            Value::Expr(integrate(&v.expr(0), &limits, &hints))
        }
        "doit" => Value::Expr(v.expr(0).doit(&Hints::default())),
        "piecewise_integrate" => Value::Expr(piecewise_integrate(&v.expr(0), &v.expr(1), &hints)),
        "solve_inequality" => Value::Expr(rsympy_solvers::inequalities::solve_inequality(
            &v.expr(0),
            &v.expr(1),
            false,
        )),
        "transform" => Value::Expr(methods::transform(&v.expr(0), &v.expr(1), &v.expr(2), None)),
        "transform_to" => Value::Expr(methods::transform(
            &v.expr(0),
            &v.expr(1),
            &v.expr(2),
            Some(&v.expr(3)),
        )),
        "as_sum" => {
            // evaluate=False goes with the counts given as SymPy numbers
            let evaluate = matches!(v.args[1], Value::Int(_));
            Value::Expr(methods::as_sum(
                &v.expr(0),
                Some(&v.expr(1)),
                v.str(2),
                evaluate,
            ))
        }
        "trigintegrate" => opt(trigonometry::trigintegrate(
            &v.expr(0),
            &v.expr(1),
            v.str(2),
        )),
        "change_mul" => {
            let (a, b) = deltafunctions::change_mul(&v.expr(0), &v.expr(1));
            Value::Tuple(vec![opt(a), opt(b)])
        }
        "deltaintegrate" => opt(deltafunctions::deltaintegrate(&v.expr(0), &v.expr(1))),
        "rewrite_singularity" => Value::Expr(v.expr(0).rewrite("SingularityFunction")),
        "singularityintegrate" => opt(singularityfunctions::singularityintegrate(
            &v.expr(0),
            &v.expr(1),
        )),
        "evalf" => Value::Expr(evalf(&v.expr(0), small(v, 1))),
        "chebyshev_t" => rule(gauss_chebyshev_t(small(v, 0), small(v, 1))),
        "chebyshev_u" => rule(gauss_chebyshev_u(small(v, 0), small(v, 1))),
        _ => v.unknown_op(),
    });
}
