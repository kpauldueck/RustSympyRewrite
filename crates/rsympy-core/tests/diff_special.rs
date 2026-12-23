//! Differential tests against SymPy: replays `oracle/diff/core_special.json`
//! (the classes of `sympy.functions.special`; see
//! `oracle/gen_diff_special.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::functions::special::{bessel, bsplines, hyper, taylor};
use rsympy_core::functions::{self, FunctionClass, HintValue, Hints, head_of};
use rsympy_core::numerically::{self, Answer, Rect, Tol};
use rsympy_core::{ClassId, Expr, Fact, containers, derivative, evalf, expand, ops, testing};

/// `text` of the generator: an expression with Dummies in it as its
/// encoding, in which these are numbered by appearance.
fn text(e: Expr) -> Value {
    match e.cls() {
        ClassId::BooleanTrue => return Value::Bool(true), // (a Python bool)
        ClassId::BooleanFalse => return Value::Bool(false),
        _ => {}
    }
    let encoded = testing::encode(&e);
    if !encoded.contains("dummy_index=") {
        return Value::Expr(e);
    }
    let mut seen: Vec<String> = Vec::new();
    let mut parts = encoded.split("dummy_index=");
    let mut out = parts.next().expect("a first part").to_string();
    for part in parts {
        let end = part.find([',', ')']).expect("the end of a Dummy");
        let index = &part[..end];
        let at = seen.iter().position(|s| s == index).unwrap_or_else(|| {
            seen.push(index.to_string());
            seen.len() - 1
        });
        out.push_str(&format!("dummy_index={}{}", at + 1, &part[end..]));
    }
    Value::Str(out)
}

/// The default tolerance of the numerical checks.
fn tol() -> Tol {
    Tol::Number(testing::parse("Float('1.0e-6', precision=53)"))
}

/// Python's booleans and SymPy's differ in the vectors.
fn answer(a: Answer) -> Value {
    match a {
        Answer::Python(b) => Value::Bool(b),
        a => Value::Expr(a.into()),
    }
}

fn dispatch(v: &Vector) -> Value {
    let e = || v.expr(0);
    let flag = |name: &str| v.params.get(name).and_then(|b| b.as_bool());
    let small = |i: usize| v.int(i).as_i64().expect("a small int");
    match v.op.as_str() {
        "call" => {
            let name = v.param_str("cls");
            let cls = testing::class_by_name(name).unwrap_or_else(|| panic!("no class {name}"));
            let args = (0..v.args.len()).map(|i| v.expr(i)).collect();
            text(functions::call_with(cls, args, flag("evaluate")))
        }
        "conjugate" => text(functions::conjugate(&e())),
        "as_real_imag" => {
            let (a, b) = e().as_real_imag();
            Value::Tuple(vec![text(a), text(b)])
        }
        "fdiff" => {
            let e = e();
            text(head_of(&e).fdiff(&e, small(1) as usize))
        }
        "diff" => text(e().diff(&v.expr(1))),
        "doit" => text(e().doit(&Hints::default())),
        "inverse" => {
            let e = e();
            match head_of(&e).inverse(&e, 1) {
                FunctionClass::Defined(c) => Value::Str(functions::head(c).name().to_string()),
                other => panic!("inverse returned {other:?}"),
            }
        }
        "pow" => Value::Expr(ops::pow(&e(), &v.expr(1))),
        "subs" => Value::Expr(e().subs(&v.expr(1), &v.expr(2))),
        "rewrite" => {
            let e = e();
            let target = v.param_str("target");
            let rv = functions::eval_rewrite_as_of(&e, target, e.args(), &Hints::default());
            rv.flatten().map_or(Value::None, text)
        }
        "expand_func" => text(expand::expand_func(&e(), true)),
        "expand" => {
            let mut hints = Hints::default();
            for (k, b) in v.params.as_object().expect("settings") {
                if k != "how" && k != "deep" {
                    hints.set(k, HintValue::Bool(b.as_bool().expect("a bool")));
                }
            }
            text(e().expand(flag("deep").unwrap_or(true), &hints))
        }
        "evalf" => Value::Expr(evalf::evalf_with(
            &e(),
            v.param_i64("n"),
            &evalf::EvalfOptions::default(),
        )),
        "property" => {
            let e = e();
            text(match v.param_str("name") {
                "eta" => hyper::eta(&e),
                "radius_of_convergence" => hyper::radius_of_convergence(&e),
                "convergence_statement" => hyper::convergence_statement(&e),
                "nu" => hyper::nu(&e),
                _ => hyper::delta(&e),
            })
        }
        "get_period" => Value::Expr(hyper::get_period(&e())),
        "integrand" => Value::Expr(hyper::integrand(&e(), &v.expr(1))),
        "bspline" => Value::Expr(bsplines::bspline_basis(
            small(2),
            e().args(),
            small(3),
            &v.expr(1),
        )),
        "spline" => Value::Expr(bsplines::interpolating_spline(
            &v.expr(3),
            &v.expr(2),
            e().args(),
            v.expr(1).args(),
        )),
        "random_complex_number" => {
            Value::Expr(numerically::random_complex_number(&Rect::default()))
        }
        "verify_numerically" => answer(numerically::verify_numerically(
            &e(),
            &v.expr(1),
            None,
            &tol(),
            &Rect::default(),
        )),
        "test_derivative_numerically" => answer(numerically::test_derivative_numerically(
            &e(),
            &v.expr(1),
            &tol(),
            &Rect::default(),
        )),
        "doit_numerically" => Value::Expr(numerically::doit_numerically(
            &derivative::derivative(&e(), &[v.expr(1)]),
            &v.expr(2),
        )),
        "taylor_term" => {
            let name = v.param_str("cls");
            let cls = testing::class_by_name(name).unwrap_or_else(|| panic!("no class {name}"));
            let previous: Vec<Expr> = (1..v.args.len()).map(|i| v.expr(i)).collect();
            let n = v.params["n"].as_i64().expect("a small int");
            Value::Expr(taylor::taylor_term(cls, n, &e(), &previous))
        }
        "comp" => answer(numerically::comp(&e(), &v.expr(1), &Tol::Precision)),
        "jn_zeros" => Value::Expr(containers::tuple(bessel::jn_zeros(&e(), small(1), 15))),
        "is" => {
            let fact = Fact::from_name(v.str(1)).expect("a fact name");
            Value::fuzzy(e().is(fact))
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn special_matches_sympy() {
    run_partial("special", 15, dispatch);
}
