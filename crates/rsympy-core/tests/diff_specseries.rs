//! Differential tests against SymPy: replays
//! `oracle/diff/core_specseries.json`, the series methods of the special
//! functions and `besselsimp` (see `oracle/gen_diff_specseries.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::functions::{HintValue, Hints, head};
use rsympy_core::rewrite::rewrite;
use rsympy_core::series::{meromorphic::is_meromorphic, protocol};
use rsympy_core::{Expr, limit, simplify, symbol, testing};

fn small(v: &Vector, i: usize) -> i64 {
    v.int(i).as_i64().expect("a small int")
}

/// `logx`: None or a symbol.
fn optional(v: &Vector, i: usize) -> Option<Expr> {
    (v.args[i] != Value::None).then(|| v.expr(i))
}

#[test]
fn special_series() {
    let x = symbol::symbol("x");
    run_partial("specseries", 0, |v| {
        Value::Expr(match v.op.as_str() {
            "taylor_term" => {
                let previous: Vec<Expr> = (2..v.args.len()).map(|i| v.expr(i)).collect();
                head(testing::class_by_name(v.param_str("cls")).expect("a class")).taylor_term(
                    small(v, 0),
                    &v.expr(1),
                    &previous,
                )
            }
            "as_leading_term" => {
                protocol::as_leading_term(&v.expr(0), &x, optional(v, 1).as_ref(), &v.expr(2))
            }
            "nseries" => {
                let (logx, cdir) = (optional(v, 2), v.expr(3));
                protocol::eval_nseries(&v.expr(0), &x, small(v, 1), logx.as_ref(), &cdir)
            }
            "is_meromorphic" => return Value::fuzzy(is_meromorphic(&v.expr(0), &x, &v.expr(1))),
            op @ ("tractable" | "tractable_at") => {
                let mut hints = Hints::default();
                if op == "tractable_at" {
                    hints.set("limitvar", HintValue::Expr(x.clone()));
                }
                rewrite(&v.expr(0), &[], "tractable", true, &hints)
            }
            "limit" => limit::compute_limit(&v.expr(0), &x, &v.expr(1), v.param_str("dir")),
            "besselsimp" => simplify::bessel::besselsimp(&v.expr(0)),
            _ => return v.unknown_op(),
        })
    });
}
