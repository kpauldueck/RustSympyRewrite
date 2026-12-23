//! Differential tests against SymPy: replays
//! `oracle/diff/core_transforms.json` (the rules of the Laplace transforms,
//! and what the other integral transforms do without integrating; see
//! `oracle/gen_diff_transforms.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::integrals::laplace;
use rsympy_core::integrals::transforms::{Answer, as_integral, gammas, none_sentinel};
use rsympy_core::printing::latex::latex;
use rsympy_core::{ClassId, Expr, testing};

fn e(e: &Expr) -> Value {
    Value::Expr(e.clone())
}

fn tuple(v: &[Expr]) -> Value {
    Value::Tuple(v.iter().map(e).collect())
}

/// `e` with the Symbol NONE for the Dummy that stands for None.
fn named(e: &Expr) -> Expr {
    let sentinel = none_sentinel(ClassId::InverseLaplaceTransform);
    e.subs(&sentinel, &testing::parse("Symbol('NONE')"))
}

fn eval(v: &Vector) -> Value {
    let a = |i| v.expr(i);
    let function =
        |name: &str| testing::parse_function(&format!("Function('{name}')")).expect("a function");
    match v.op.as_str() {
        "laplace" => match laplace::laplace_transform(&a(0), &a(1), &a(2), false, false) {
            Answer::Plane(f, p, c) => tuple(&[f, p, c]),
            other => panic!("{other:?}"),
        },
        "inverse_laplace" => {
            let plane = Some(a(3)).filter(|p| p.to_string() != "NONE");
            let plane = plane.as_ref();
            match laplace::inverse_laplace_transform(&a(0), &a(1), &a(2), plane, false, false) {
                Answer::Cond(f, c) => tuple(&[named(&f), c]),
                other => panic!("{other:?}"),
            }
        }
        "deep_collect" => e(&laplace::laplace_deep_collect(&a(0), &a(1))),
        "fast_inverse" => e(&laplace::fast_inverse_laplace(&a(0), &a(1), &a(2))),
        "correspondence" => {
            let pairs = [(function("y"), function("Y"))];
            e(&laplace::laplace_correspondence(&a(0), &pairs))
        }
        "initial_conds" => {
            let Value::Tuple(values) = &v.args[2] else {
                panic!("no tuple")
            };
            let values = values
                .iter()
                .map(|x| match x {
                    Value::Expr(t) => t.clone(),
                    Value::Int(n) => Expr::integer(n.clone()),
                    other => panic!("{other:?}"),
                })
                .collect();
            let given = [(function("y"), values)];
            e(&laplace::laplace_initial_conds(&a(0), &a(1), &given))
        }
        "as_integral" => e(&as_integral(&a(0))),
        "latex" => Value::Str(latex(&a(0))),
        "sstr" => Value::Str(a(0).to_string()),
        "rewrite_sin" => {
            let (x, y, z) = gammas::rewrite_sin((&a(0), &a(1)), &a(2), &a(3));
            tuple(&[x, y, z])
        }
        "rewrite_gamma" => {
            let g = gammas::rewrite_gamma(&a(0), &a(1), Some(&a(2)), Some(&a(3)));
            let parts = [&g.a.0, &g.a.1, &g.b.0, &g.b.1].map(|p| tuple(p));
            let mut out = parts.to_vec();
            out.extend([&g.arg, &g.exponent, &g.fac].map(e));
            Value::Tuple(out)
        }
        _ => v.unknown_op(),
    }
}

/// The vectors that are not ported yet need error functions, Bessel
/// functions, exponential integrals, `lowergamma`, or roots of a polynomial.
#[test]
fn transforms() {
    run_partial("transforms", 45, eval);
}
