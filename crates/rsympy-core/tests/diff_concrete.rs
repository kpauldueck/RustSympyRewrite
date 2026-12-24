//! Differential tests against SymPy: replays
//! `oracle/diff/core_concrete.json` (`Sum`, `Product`, `KroneckerDelta`
//! sums, guessing, `evalf` of sums; see `oracle/gen_diff_concrete.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::concrete::with_int_limits::{self, LimitRef};
use rsympy_core::concrete::{self, Limit, delta, gosper, guess, products, summations};
use rsympy_core::functions::{HintValue, Hints, undefined_function};
use rsympy_core::simplify::sums;
use rsympy_core::symbol::symbol;
use rsympy_core::{ClassId as C, Expr, basic, evalf};
use rsympy_num::Rational;

fn opt(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn small(v: &Vector, i: usize) -> i64 {
    v.int(i).as_i64().expect("a small int")
}

fn limit_ref(v: &Vector, i: usize) -> LimitRef {
    match &v.args[i] {
        Value::Int(n) => LimitRef::Position(n.as_i64().expect("a small int")),
        _ => LimitRef::Var(v.expr(i)),
    }
}

fn numbers_of(v: &Vector) -> Vec<Rational> {
    (0..v.args.len())
        .map(|i| v.expr(i).as_rational().expect("a rational"))
        .collect()
}

fn dispatch(v: &Vector) -> Value {
    let e = || v.expr(0);
    let is_sum = || e().is_cls(C::Sum);
    let x = || symbol("x");
    Value::Expr(match v.op.as_str() {
        "doit" => {
            let mut hints = Hints::default();
            for (k, b) in v.params["hints"].as_object().expect("hints") {
                hints.set(k, HintValue::Bool(b.as_bool().expect("a bool")));
            }
            e().doit(&hints)
        }
        "summation" => {
            let limits: Vec<Limit> = (1..v.args.len()).map(|i| Limit::Expr(v.expr(i))).collect();
            summations::summation(&e(), &limits)
        }
        "extract_delta" => {
            let (delta, rest) = delta::extract_delta(&e(), &v.expr(1));
            return Value::Tuple(vec![opt(delta), Value::Expr(rest)]);
        }
        "deltasummation" => delta::deltasummation(&e(), &v.expr(1), v.args[2] == Value::Bool(true)),
        "deltaproduct" => delta::deltaproduct(&e(), &v.expr(1)),
        "telescopic" => return opt(summations::telescopic(&e(), &v.expr(1), &v.expr(2))),
        "change_index" => {
            let new = (v.args.len() > 3).then(|| v.expr(3));
            with_int_limits::change_index(&e(), &v.expr(1), &v.expr(2), new.as_ref())
        }
        "reverse_order" => {
            let refs: Vec<LimitRef> = (1..v.args.len()).map(|i| limit_ref(v, i)).collect();
            if is_sum() {
                summations::reverse_order(&e(), &refs)
            } else {
                products::reverse_order(&e(), &refs)
            }
        }
        "index" => {
            let i = with_int_limits::index(&e(), &v.expr(1));
            return Value::Int((i as i64).into());
        }
        "reorder" => with_int_limits::reorder(&e(), &[(limit_ref(v, 1), limit_ref(v, 2))]),
        "reorder_limit" => with_int_limits::reorder_limit(&e(), small(v, 1), small(v, 2)),
        "subs" => basic::subs(
            &e(),
            basic::SubsArgs::Sequence(vec![(v.expr(1), v.expr(2))]),
            false,
        ),
        "rewrite" => e().rewrite(v.str(1)),
        "factor" => concrete::eval_factor(&e()),
        "is_convergent" if is_sum() => summations::is_convergent(&e()),
        "is_convergent" => products::product_is_convergent(&e()),
        "is_absolutely_convergent" => summations::is_absolutely_convergent(&e()),
        "eval_sum_residue" => return opt(summations::eval_sum_residue(&e(), &v.expr(1))),
        "euler_maclaurin" => {
            let eps = v.expr(3);
            let (s, err) = summations::euler_maclaurin(&e(), small(v, 1), small(v, 2), &eps, false);
            return Value::Tuple(vec![Value::Expr(s), Value::Expr(err)]);
        }
        "gosper_term" => return opt(gosper::gosper_term(&e(), &v.expr(1))),
        "gosper_sum" => return opt(gosper::gosper_sum(&e(), &v.expr(1))),
        "gosper_normal" => {
            let (a, b, c) = gosper::gosper_normal(&e(), &v.expr(1), &v.expr(2));
            return Value::Tuple([a, b, c].map(Value::Expr).to_vec());
        }
        "evalf" => evalf::evalf(&e(), small(v, 1)),
        "find_simple_recurrence_vector" => {
            let q = guess::find_simple_recurrence_vector(&numbers_of(v));
            return Value::Tuple(q.into_iter().map(Value::Int).collect());
        }
        "find_simple_recurrence" => {
            let a = undefined_function("a", &[]);
            guess::find_simple_recurrence(
                &numbers_of(v),
                &|e| rsympy_core::functions::call_undefined(&a, vec![e]),
                &symbol("n"),
            )
        }
        "guess_generating_function_rational" => {
            return opt(guess::guess_generating_function_rational(
                &numbers_of(v),
                &x(),
            ));
        }
        "guess_generating_function" => {
            let found = guess::guess_generating_function(
                &numbers_of(v),
                &x(),
                &[v.param_str("type").to_string()],
                v.param_i64("root"),
            );
            let flat = found
                .iter()
                .flat_map(|(k, e)| [Value::Str(k.clone()), Value::Expr(e.clone())]);
            return Value::Tuple(flat.collect());
        }
        "combsimp" => rsympy_core::simplify::combsimp::combsimp(&e()),
        "factor_sum" => sums::factor_sum(&e()),
        "sum_add" => {
            let by = if small(v, 2) == 0 {
                sums::CombineBy::Limits
            } else {
                sums::CombineBy::Functions
            };
            sums::sum_add(&e(), &v.expr(1), by)
        }
        "sum_combine" => {
            let s_t: Vec<Expr> = (0..v.args.len()).map(|i| v.expr(i)).collect();
            sums::sum_combine(s_t)
        }
        "guess" => {
            let flags = &v.params["flags"];
            let flag = |k: &str, default| flags[k].as_bool().unwrap_or(default);
            let found = guess::guess(
                &numbers_of(v),
                flag("all", false),
                flag("evaluate", true),
                flags["niter"].as_i64().unwrap_or(2),
                None,
            );
            return Value::Tuple(found.into_iter().map(Value::Expr).collect());
        }
        "rational_interpolate" => {
            let xs: Vec<Expr> = (1..v.args.len()).map(|i| Expr::integer(i as i64)).collect();
            let ys: Vec<Expr> = (1..v.args.len()).map(|i| v.expr(i)).collect();
            let degree = small(v, 0) as usize;
            rsympy_core::polys::polyfuncs::rational_interpolate(&xs, &ys, degree, &x())
        }
        "rationalize" => guess::rationalize(&e(), &v.expr(1)),
        _ => return v.unknown_op(),
    })
}

#[test]
fn concrete_matches_sympy() {
    run_partial("concrete", 0, dispatch);
}
