//! Differential tests against SymPy: replays `oracle/diff/core_limits.json`
//! (`limit`, `gruntz`, `Order`, `residue`, `limit_seq`, `approximants` and
//! their relatives; see `oracle/gen_diff_limits.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::functions::Hints;
use rsympy_core::series::gruntz::{self, Sign};
use rsympy_core::series::{acceleration, approximants, kauers, limitseq, residues};
use rsympy_core::{Expr, limit, ops, order};

fn opt(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn text(v: &Vector, key: &str) -> String {
    v.params[key].as_str().expect("a text param").to_string()
}

fn size(v: &Vector, key: &str) -> usize {
    usize::try_from(v.param_i64(key)).expect("a size")
}

#[test]
fn limits_match_sympy() {
    // the 238: cancel (152), factor, simplify, ratsimp, gammasimp, trigsimp
    // and solveset (28)
    run_partial("limits", 204, |v| {
        let e = v.expr(0);
        Value::Expr(match v.op.as_str() {
            "limit" => limit::compute_limit(&e, &v.expr(1), &v.expr(2), &text(v, "dir")),
            "heuristics" => return opt(limit::heuristics(&e, &v.expr(1), &v.expr(2), "+")),
            "compare" => {
                let growth = gruntz::compare(&e, &v.expr(1), &v.expr(2));
                return Value::Str(growth.symbol().into());
            }
            "sign" => {
                return match gruntz::sign(&e, &v.expr(1)) {
                    Sign::Int(i) => Value::Int(i.into()),
                    Sign::Expr(e) => Value::Expr(e),
                };
            }
            "limitinf" => gruntz::limitinf(&e, &v.expr(1)),
            "mrv" => {
                let (set, _) = gruntz::mrv(&e, &v.expr(1));
                let mut keys: Vec<Expr> = set.vars.iter().map(|(k, _)| k.clone()).collect();
                rsympy_core::compare::sorted_default(&mut keys);
                return Value::List(keys.into_iter().map(Value::Expr).collect());
            }
            "gruntz" => gruntz::gruntz(&e, &v.expr(1), &v.expr(2), "+"),
            "Order" => order::order_at(&e, vec![(v.expr(1), v.expr(2))]),
            "Order2" => {
                let at = v.expr(3);
                order::order_at(&e, vec![(v.expr(1), at.clone()), (v.expr(2), at)])
            }
            "contains" => {
                return order::contains(&e, &v.expr(1)).map_or(Value::None, Value::Bool);
            }
            "add" => ops::add(&v.expr(1), &e),
            "mul" => ops::mul(&v.expr(1), &e),
            "pow" => ops::pow(&e, &v.expr(1)),
            "subs" => e.subs(&v.expr(1), &v.expr(2)),
            "expand_pow" => ops::pow(&e, &v.expr(1)).expand(true, &Hints::default()),
            "residue" => residues::residue(&e, &v.expr(1), &v.expr(2)),
            "difference_delta" => {
                limitseq::difference_delta(&e, Some(&v.expr(1)), &Expr::integer(1))
            }
            "difference_delta_step" => limitseq::difference_delta(&e, Some(&v.expr(1)), &v.expr(2)),
            "dominant" => return opt(limitseq::dominant(&e, &v.expr(1))),
            "limit_seq" => return opt(limitseq::limit_seq(&e, Some(&v.expr(1)), 5)),
            "finite_diff" => kauers::finite_diff(&e, &v.expr(1), &Expr::integer(1)),
            "finite_diff_step" => kauers::finite_diff(&e, &v.expr(1), &v.expr(2)),
            "approximants" => {
                let row: Vec<Expr> = (1..v.args.len()).map(|i| v.expr(i)).collect();
                let simplify = v.params["simplify"].as_bool().expect("a bool param");
                let out = approximants::approximants(&row, &e, simplify);
                return Value::List(out.into_iter().map(Value::Expr).collect());
            }
            "richardson" => {
                acceleration::richardson(&e, &v.expr(1), v.param_i64("n"), v.param_i64("N"))
            }
            "shanks" => acceleration::shanks(&e, &v.expr(1), size(v, "n"), size(v, "m")),
            op => panic!("unknown op {op}"),
        })
    });
}
