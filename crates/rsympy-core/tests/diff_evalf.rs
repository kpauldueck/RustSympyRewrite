//! Differential tests against SymPy: replays `oracle/diff/core_evalf.json`
//! (numerical evaluation, number conversions, `expand` and
//! `as_real_imag`; see `oracle/gen_diff_evalf.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::evalf::{Chop, EvalfOptions, Mpm};
use rsympy_core::{Expr, evalf, expand, ops, relational, rounding};
use rsympy_mpf::Mpf;
use rsympy_num::Int;

fn options(v: &Vector) -> EvalfOptions {
    let mut opts = EvalfOptions::default();
    if v.params.get("subs").is_some() {
        let n = v.args.len();
        let pairs = (1..n).step_by(2).map(|i| (v.expr(i), v.expr(i + 1)));
        opts.subs = Some(pairs.collect());
    }
    if let Some(m) = v.params.get("maxn") {
        opts.maxn = m.as_i64().expect("maxn");
    }
    if let Some(s) = v.params.get("strict") {
        opts.strict = s.as_bool().expect("strict");
    }
    match v.params.get("chop") {
        None => {}
        Some(serde_json::Value::Bool(b)) => opts.chop = if *b { Chop::Yes } else { Chop::No },
        Some(c) => {
            opts.chop = Chop::Tol(c.as_str().expect("a repr").parse().expect("a float"));
        }
    }
    opts
}

fn opt(e: Option<Expr>) -> Value {
    e.map_or(Value::None, Value::Expr)
}

fn pair((a, b): (Expr, Expr)) -> Value {
    Value::Tuple(vec![Value::Expr(a), Value::Expr(b)])
}

fn mpm(m: Mpm) -> Value {
    let part = |m: &Mpf| Value::Str(format!("({}, {}, {}, {})", m.sign, m.man, m.exp, m.bc));
    match m {
        Mpm::Int(i) => Value::Int(i),
        Mpm::Mpf(m) => Value::List(vec![part(&m)]),
        Mpm::Mpc(re, im) => Value::List(vec![part(&re), part(&im)]),
    }
}

/// `int(e)`: `None` from `py_int` is the TypeError.
fn int(e: &Expr) -> Value {
    match rsympy_core::functions::core_mod::py_int(e) {
        Some(i) => Value::Int(i),
        None => Value::Error("TypeError".into()),
    }
}

fn float(x: f64) -> Value {
    Value::Float(rsympy_core::parsing::pyrepr::float_repr(x))
}

fn dispatch(v: &Vector) -> Value {
    let e = || v.expr(0);
    let deep = || v.params["deep"].as_bool().expect("deep");
    match v.op.as_str() {
        "evalf" => Value::Expr(evalf::evalf_with(&e(), v.param_i64("n"), &options(v))),
        "n" => Value::Expr(evalf::n_with(&e(), v.param_i64("n"), &options(v))),
        "eval_evalf" => opt(rsympy_core::functions::eval_evalf_of(
            &e(),
            v.param_i64("prec"),
        )),
        "to_mpmath" => mpm(evalf::to_mpmath(
            &e(),
            v.param_i64("prec"),
            v.params["allow_ints"].as_bool().expect("allow_ints"),
        )),
        "int" => int(&e()),
        "float" => float(rounding::py_float(&e())),
        "complex" => {
            let (re, im) = rounding::py_complex(&e());
            Value::Tuple(vec![float(re), float(im)])
        }
        "round" => {
            let n = v.params.get("n").map(|n| n.as_i64().expect("n"));
            Value::Expr(rounding::round(&e(), n))
        }
        "mag" => Value::Int(Int::from(rounding::mag(&e()))),
        "is_comparable" => Value::Bool(e().is_comparable()),
        "n2" => opt(relational::n2(&e(), &v.expr(1))),
        "expand" => Value::Expr(e().expand(true, &Default::default())),
        "expand_mul" => Value::Expr(expand::expand_mul(&e(), deep())),
        "expand_multinomial" => Value::Expr(expand::expand_multinomial(&e(), deep())),
        "as_real_imag" => pair(e().as_real_imag()),
        "multinomial" => {
            let m = v.int(0).as_usize().expect("m");
            let n = v.int(1).as_i64().expect("n");
            let item = |(k, c): (Vec<i64>, Int)| {
                let k = k.into_iter().map(|i| Value::Int(Int::from(i))).collect();
                Value::Tuple(vec![Value::List(k), Value::Int(c)])
            };
            let d = expand::multinomial_coefficients(m, n);
            Value::List(d.into_iter().map(item).collect())
        }
        "pow" => Value::Expr(ops::pow(&e(), &v.expr(1))),
        _ => v.unknown_op(),
    }
}

#[test]
fn evalf_matches_sympy() {
    run_partial("evalf", 1312, dispatch);
}
