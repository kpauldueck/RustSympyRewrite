//! Series methods of `Expr` and arithmetic with `Order` terms against SymPy
//! (vectors from oracle/gen_diff_series.py).

mod common;

use common::{Value, Vector};
use rsympy_core::Expr;
use rsympy_core::functions::Hints;
use rsympy_core::series::protocol as sp;
use rsympy_core::{ops, power};

/// How many vectors wait for code of another area (`cancel` and `degree` of
/// `sympy.polys`, mostly).
const NOT_PORTED: usize = 0;

fn opt(v: &Vector, i: usize) -> Option<Expr> {
    (v.args[i] != Value::None).then(|| v.expr(i))
}

fn small(v: &Vector, i: usize) -> i64 {
    v.int(i).to_string().parse().expect("a small int")
}

fn or_none(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn pair((a, b): (Expr, Expr)) -> Value {
    Value::Tuple(vec![Value::Expr(a), Value::Expr(b)])
}

#[test]
fn series() {
    common::run_partial("series", NOT_PORTED, |v| {
        let e = v.expr(0);
        let zero = Expr::integer(0);
        Value::Expr(match v.op.as_str() {
            "add" => ops::add(&e, &v.expr(1)),
            "mul" => ops::mul(&e, &v.expr(1)),
            "pow" => power::pow(&e, &v.expr(1)),
            "expand" => e.expand(true, &Hints::default()),
            "removeO" => sp::remove_o(&e),
            "getO" => return or_none(sp::get_o(&e)),
            "getn" => return or_none(sp::getn(&e)),
            "as_leading_term" => {
                let logx = if v.args.len() > 2 { opt(v, 2) } else { None };
                sp::as_leading_term(&e, &v.expr(1), logx.as_ref(), &zero)
            }
            "as_leading_term_cdir" => sp::as_leading_term(&e, &v.expr(1), None, &v.expr(2)),
            "leadterm" => return pair(sp::leadterm(&e, &v.expr(1), None, &zero)),
            "nseries" => sp::nseries(&e, &v.expr(1), small(v, 2), opt(v, 3).as_ref(), &zero),
            "nseries_to" => sp::nseries_to(&e, &v.expr(1), &v.expr(2), None, &zero),
            "dir" => sp::dir(&e, &v.expr(1), &v.expr(2)),
            "taylor_term" => sp::taylor_term(&e, small(v, 1), &v.expr(2), &[]),
            "series" => {
                let (x0, n) = (v.expr(2), small(v, 3));
                let dir = v.param_str("dir");
                sp::series(&e, Some(&v.expr(1)), &x0, n, dir, None, &zero)
            }
            "lseries" => {
                let terms = sp::lseries(&e, Some(&v.expr(1)), &zero, "+", None, &zero);
                return Value::List(terms.take(3).map(Value::Expr).collect());
            }
            "aseries" => sp::aseries(&e, Some(&v.expr(1)), small(v, 2), 0, false),
            "aseries_hir" => sp::aseries(&e, Some(&v.expr(1)), small(v, 2), 0, true),
            "aseries_bound" => sp::aseries(&e, Some(&v.expr(1)), small(v, 2), 2, false),
            "extract_leading_order" => {
                let terms = sp::extract_leading_order(&e, &[v.expr(1)], None);
                return Value::Tuple(terms.into_iter().map(pair).collect());
            }
            _ => return v.unknown_op(),
        })
    });
}
