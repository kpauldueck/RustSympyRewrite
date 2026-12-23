//! Differential tests against SymPy: replays `oracle/diff/core_rational.json`
//! (`ratint` and its parts, `heurisch` with its options and
//! `heurisch_wrapper`; see `oracle/gen_diff_rational.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::Expr;
use rsympy_core::compare::ordered;
use rsympy_core::integrals::heurisch::{
    HeurischOptions, components, heurisch_with, heurisch_wrapper_with,
};
use rsympy_core::integrals::rationaltools::{
    Quotient, ratint, ratint_logpart, ratint_ratpart, ratint_with,
};

fn opt(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn flag(v: &Vector, i: usize) -> bool {
    matches!(v.args[i], Value::Bool(true))
}

fn small(v: &Vector, i: usize) -> i64 {
    v.int(i).as_i64().expect("a small int")
}

/// The call with `hints=[]`, which is not the call without hints.
fn figure_out() -> HeurischOptions {
    HeurischOptions {
        hints: Some(vec![]),
        ..HeurischOptions::default()
    }
}

fn options(v: &Vector) -> HeurischOptions {
    let hints = match &v.args[5] {
        Value::List(l) => Some(
            l.iter()
                .map(|h| match h {
                    Value::Expr(e) => e.clone(),
                    other => panic!("not a hint: {other:?}"),
                })
                .collect(),
        ),
        _ => None,
    };
    HeurischOptions {
        rewrite: flag(v, 2),
        retries: small(v, 3),
        degree_offset: small(v, 4),
        hints,
        try_heurisch: flag(v, 6),
        ..HeurischOptions::default()
    }
}

#[test]
fn rational_and_heurisch_match_sympy() {
    let plain = HeurischOptions::default();
    run_partial("rational", 0, |v| match v.op.as_str() {
        "ratint" => Value::Expr(ratint(&v.expr(0), &v.expr(1), None)),
        "ratint_pair" => Value::Expr(ratint_with(
            &Quotient::Pair(v.expr(0), v.expr(1)),
            &v.expr(2),
            None,
        )),
        "ratint_real" => Value::Expr(ratint(&v.expr(0), &v.expr(1), Some(flag(v, 2)))),
        "ratint_ratpart" => {
            let (a, b) = ratint_ratpart(&v.expr(0), &v.expr(1), &v.expr(2));
            Value::Tuple(vec![Value::Expr(a), Value::Expr(b)])
        }
        "ratint_logpart" => {
            let parts = ratint_logpart(&v.expr(0), &v.expr(1), &v.expr(2), Some(&v.expr(3)));
            let pair = |(h, q): (_, _)| {
                let e = |p: rsympy_core::polys::Poly| Value::Expr(p.as_expr());
                Value::Tuple(vec![e(h), e(q)])
            };
            Value::List(parts.into_iter().map(pair).collect())
        }
        "components" => {
            let found = ordered(components(&v.expr(0), &v.expr(1)));
            Value::List(found.into_iter().map(Value::Expr).collect())
        }
        "heurisch" => opt(heurisch_with(&v.expr(0), &v.expr(1), &plain)),
        "heurisch_hints" => opt(heurisch_with(&v.expr(0), &v.expr(1), &figure_out())),
        "wrapper" => opt(heurisch_wrapper_with(&v.expr(0), &v.expr(1), &plain)),
        "wrapper_hints" => opt(heurisch_wrapper_with(
            &v.expr(0),
            &v.expr(1),
            &figure_out(),
        )),
        "options" => opt(heurisch_with(&v.expr(0), &v.expr(1), &options(v))),
        _ => v.unknown_op(),
    });
}
