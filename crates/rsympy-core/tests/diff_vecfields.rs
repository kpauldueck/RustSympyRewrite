//! Differential tests against SymPy: replays `oracle/diff/core_vecfields.json`
//! (gradient, curl, divergence and what is made of them; see
//! `oracle/gen_diff_vecfields.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::vector::coordsys::{self, Options, base_scalars, base_vectors};
use rsympy_core::vector::{basisdependent, functions, operators, vector};
use rsympy_core::{Expr, basic, ops, symbol, testing};

fn tuple(v: Vec<Expr>) -> Value {
    Value::Tuple(v.into_iter().map(Value::Expr).collect())
}

/// `curvilinear(op)` of the generator.
fn curvilinear(v: &Vector, op: impl Fn(&Expr) -> Expr) -> Value {
    let Value::Str(kind) = &v.args[0] else {
        panic!("{:?}", v.args[0])
    };
    let kind = testing::parse(&format!("Str('{kind}')"));
    let c = coordsys::new(&Options {
        transformation: Some(&kind),
        ..Options::named("S")
    });
    let names = ["u1", "u2", "u3"].map(|n| symbol::symbol(n));
    let to = names.iter().cloned().zip(base_scalars(&c)).collect();
    let back = base_scalars(&c).into_iter().zip(names.clone()).collect();
    let mut given: Vec<Expr> = (1..v.args.len())
        .map(|i| basic::xreplace(&v.expr(i), &to))
        .collect();
    if given.len() == 3 {
        let mut sum = vector::zero();
        for (e, w) in given.iter().zip(base_vectors(&c)) {
            sum = ops::add(&sum, &ops::mul(e, &w));
        }
        given = vec![sum];
    }
    let out = op(&given[0]);
    if !vector::is_vector(&out) {
        return Value::Expr(basic::xreplace(&out, &back));
    }
    let components = basisdependent::components(&out);
    let of = |w: &Expr| {
        let e = components.get(w).cloned();
        basic::xreplace(&e.unwrap_or_else(|| Expr::integer(0)), &back)
    };
    tuple(base_vectors(&c).iter().map(of).collect())
}

fn dispatch(v: &Vector) -> Value {
    let e = |i: usize| v.expr(i);
    let flag = |i: usize| v.args[i] == Value::Bool(true);
    Value::Expr(match v.op.as_str() {
        "gradient" => operators::gradient(&e(0), flag(1)),
        "curl" => operators::curl(&e(0), flag(1)),
        "divergence" => operators::divergence(&e(0), flag(1)),
        "laplacian" => functions::laplacian(&e(0)),
        "directional_derivative" => functions::directional_derivative(&e(0), &e(1)),
        "doit" => operators::operator_doit(&e(0)),
        "potential_difference" => {
            functions::scalar_potential_difference(&e(0), &e(1), &e(2), &e(3))
        }
        "is_conservative" => return Value::Bool(functions::is_conservative(&e(0))),
        "is_solenoidal" => return Value::Bool(functions::is_solenoidal(&e(0))),
        "split" => {
            let parts = operators::split_mul_args_wrt_coordsys(&e(0));
            return Value::List(parts.into_iter().map(Value::Expr).collect());
        }
        "orthogonalize" => {
            let vectors: Vec<Expr> = (1..v.args.len()).map(e).collect();
            return tuple(functions::orthogonalize(&vectors, flag(0)));
        }
        "curvilinear gradient" => return curvilinear(v, |f| operators::gradient(f, true)),
        "curvilinear laplacian" => return curvilinear(v, functions::laplacian),
        "curvilinear curl" => return curvilinear(v, |f| operators::curl(f, true)),
        "curvilinear divergence" => return curvilinear(v, |f| operators::divergence(f, true)),
        _ => return v.unknown_op(),
    })
}

#[test]
fn vector_fields_match_sympy() {
    run_partial("vecfields", 0, dispatch);
}
