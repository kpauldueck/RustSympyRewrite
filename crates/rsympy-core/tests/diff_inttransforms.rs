//! Differential tests against SymPy: replays
//! `oracle/diff/core_inttransforms.json` (the integral transforms that
//! integrate, and the rational inverse Laplace transforms; see
//! `oracle/gen_diff_inttransforms.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::integrals::laplace;
use rsympy_core::integrals::transforms::{
    Answer, TransformHints, doit, inverse_mellin, none_sentinel,
};
use rsympy_core::{ClassId, Expr, functions, testing};

/// `e` with the Symbol NONE for the Dummies that stand for None.
fn named(e: &Expr) -> Value {
    let none = testing::parse("Symbol('NONE')");
    let of = |c| (none_sentinel(c), none.clone());
    let rule = [
        of(ClassId::InverseLaplaceTransform),
        of(ClassId::InverseMellinTransform),
    ];
    Value::Expr(e.xreplace(&rule.into_iter().collect()))
}

fn flat(a: Answer) -> Value {
    let v = match a {
        Answer::Value(f) => return named(&f),
        Answer::Cond(f, c) => vec![f, c],
        Answer::Plane(f, p, c) => vec![f, p, c],
        Answer::Strip(f, (a, b), c) => vec![f, a, b, c],
    };
    Value::Tuple(v.iter().map(named).collect())
}

fn eval(v: &Vector) -> Value {
    let a = |i| v.expr(i);
    let hints = |as_meijerg: Option<bool>, simplify: Option<bool>| TransformHints {
        noconds: Some(false),
        simplify,
        as_meijerg,
        ..TransformHints::default()
    };
    flat(match v.op.as_str() {
        "mellin" => {
            let e = functions::call(ClassId::MellinTransform, vec![a(0), a(1), a(2)]);
            doit(&e, hints(None, Some(false)))
        }
        "inverse_mellin" | "inverse_mellin_g" => {
            let end = |i| Some(a(i)).filter(|p| p.to_string() != "NONE");
            let e = inverse_mellin(&a(0), &a(1), &a(2), (end(3).as_ref(), end(4).as_ref()));
            doit(
                &e,
                hints((v.op == "inverse_mellin_g").then_some(true), None),
            )
        }
        "laplace" => laplace::laplace_transform(&a(0), &a(1), &a(2), false, false),
        "inverse_laplace" => {
            laplace::inverse_laplace_transform(&a(0), &a(1), &a(2), None, false, false)
        }
        "transform" => doit(&a(0), hints(None, Some(false))),
        _ => return v.unknown_op(),
    })
}

#[test]
fn inttransforms_match_sympy() {
    run_partial("inttransforms", 55, eval);
}
