//! Differential tests against SymPy: replays `oracle/diff/core_hooks.json`,
//! the series hooks of the function classes (see
//! `oracle/gen_diff_hooks.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::facts::Fact;
use rsympy_core::functions::{call, head};
use rsympy_core::polyhooks::together;
use rsympy_core::series::{meromorphic::is_meromorphic, protocol};
use rsympy_core::{Expr, ops, relational, symbol, testing};

fn small(v: &Vector, i: usize) -> i64 {
    v.int(i).as_i64().expect("a small int")
}

/// `logx`: None or a symbol.
fn optional(v: &Vector, i: usize) -> Option<Expr> {
    (v.args[i] != Value::None).then(|| v.expr(i))
}

#[test]
fn hooks() {
    let x = symbol::symbol("x");
    run_partial("hooks", 105, |v| {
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
            "diff" => v.expr(0).diff(&v.expr(1)),
            "dir" => protocol::dir(&v.expr(0), &x, &v.expr(1)),
            "frac" => call(
                testing::class_by_name("frac").expect("a class"),
                vec![v.expr(0)],
            ),
            "rewrite" => v.expr(0).rewrite(v.param_str("target")),
            "is" => {
                return Value::fuzzy(
                    v.expr(0)
                        .is(Fact::from_name(v.param_str("fact")).expect("a fact")),
                );
            }
            "compare" => {
                let (a, b) = (v.expr(0), v.expr(1));
                match v.param_str("sign") {
                    "<" => ops::lt(&a, &b),
                    "<=" => ops::le(&a, &b),
                    ">" => ops::gt(&a, &b),
                    _ => ops::ge(&a, &b),
                }
            }
            "Eq" => relational::equality(&v.expr(0), &v.expr(1)),
            "together" => together(&v.expr(0)),
            _ => return v.unknown_op(),
        })
    });
}
