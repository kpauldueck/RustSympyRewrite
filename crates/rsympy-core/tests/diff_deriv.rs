//! Differential tests against SymPy: replays `oracle/diff/core_deriv.json`
//! (`diff`, `Derivative`, `fdiff`, `Subs`, and the unevaluated `Integral`,
//! `Sum`, `Product`, `Limit` and `Order`; see `oracle/gen_diff_deriv.py`).
//!
//! Expressions travel as `enc` text. In results the Dummies are numbered
//! in the order they appear, since SymPy gives them random indices.

mod common;

use std::collections::HashMap;

use common::{Value, Vector, run_partial};
use rsympy_core::basic::{self, SubsArgs};
use rsympy_core::compare::sorted_default;
use rsympy_core::concrete::{self, Limit};
use rsympy_core::derivative::{self, Options, Points};
use rsympy_core::functions::{HintValue, Hints, head_of};
use rsympy_core::parsing::{self, STANDARD_TRANSFORMATIONS};
use rsympy_core::{
    ClassId as C, Expr, Fact, binding, construct, limit, ops, order, subs_node, testing,
};

fn to_expr(a: &Value) -> Expr {
    match a {
        Value::Str(s) => testing::parse(s),
        Value::Int(n) => Expr::integer(n.clone()),
        other => panic!("not an expression argument: {other:?}"),
    }
}

/// `None` or an expression.
fn opt(a: &Value) -> Option<Expr> {
    match a {
        Value::None => None,
        a => Some(to_expr(a)),
    }
}

fn items(a: &Value) -> &[Value] {
    match a {
        Value::List(items) => items,
        other => panic!("not a list: {other:?}"),
    }
}

/// `norm(enc(e))` of the generator.
fn text(e: &Expr) -> Value {
    const KEY: &str = "dummy_index=";
    const UNNAMED: &str = "Dummy('Dummy_";
    let raw = testing::encode(e);
    let mut full = String::new();
    for (i, part) in raw.split(UNNAMED).enumerate() {
        if i == 0 {
            full += part;
        } else {
            full += UNNAMED;
            full.push('0');
            full += part.trim_start_matches(|c: char| c.is_ascii_digit());
        }
    }
    let mut seen = HashMap::new();
    let mut parts = full.split(KEY);
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let end = part
            .find(|c: char| !(c.is_ascii_digit() || c == '-'))
            .unwrap_or(part.len());
        let next = seen.len() + 1;
        // every xi is bound by its own Subs
        let index = if out.ends_with("Dummy('xi', ") {
            0
        } else {
            *seen.entry(&part[..end]).or_insert(next)
        };
        out += &format!("{KEY}{index}{}", &part[end..]);
    }
    Value::Str(out)
}

fn list(es: Vec<Expr>) -> Value {
    Value::List(es.iter().map(text).collect())
}

fn class(name: &str) -> C {
    match name {
        "Integral" => C::Integral,
        "Sum" => C::Sum,
        "Product" => C::Product,
        _ => panic!("no container {name}"),
    }
}

fn hints(v: &Vector) -> Hints {
    let mut hints = Hints::default();
    for (k, b) in v.params["hints"].as_object().expect("hints") {
        hints.set(k, HintValue::Bool(b.as_bool().expect("a bool")));
    }
    hints
}

fn dispatch(v: &Vector) -> Value {
    let ex = |i: usize| to_expr(&v.args[i]);
    let exprs = |i: usize| -> Vec<Expr> { items(&v.args[i]).iter().map(to_expr).collect() };
    let e = || ex(0);
    // a `(x, 0, 1)` argument is a Python tuple; SymPy sympifies it
    let tuples = |i: usize| -> Vec<Expr> {
        items(&v.args[i])
            .iter()
            .map(|a| match a {
                Value::List(vs) => {
                    let vs = vs.iter().map(to_expr).collect();
                    construct::rebuild(&testing::parse("Tuple(Integer(1))"), vs)
                }
                a => to_expr(a),
            })
            .collect()
    };
    match v.op.as_str() {
        "diff" => text(&derivative::diff_function(
            &e(),
            &tuples(1),
            derivative::EVALUATED,
        )),
        "derivative" => {
            let flag = |k: &str| v.params[k].as_bool().expect("a bool");
            let options = Options {
                evaluate: flag("evaluate"),
                simplify: flag("simplify"),
            };
            text(&derivative::derivative_with(&e(), &tuples(1), options))
        }
        "fdiff" => {
            let index = v.int(1).to_string().parse().expect("a small index");
            let e = e();
            text(&head_of(&e).fdiff(&e, index))
        }
        "subs" => text(&e().subs(&ex(1), &ex(2))),
        "simultaneous" => {
            let e = e();
            let pairs = exprs(1).into_iter().zip(exprs(2)).collect();
            text(&basic::subs(&e, SubsArgs::Sequence(pairs), true))
        }
        "doit" => text(&e().doit(&hints(v))),
        "new" => {
            let f = ex(1);
            let limits: Vec<Limit> = items(&v.args[2])
                .iter()
                .map(|a| match a {
                    Value::List(vs) => Limit::Seq(vs.iter().map(opt).collect()),
                    a => Limit::Expr(to_expr(a)),
                })
                .collect();
            text(&concrete::new(class(v.str(0)), &f, &limits))
        }
        "Subs" => text(&subs_node::subs_seq(&e(), exprs(1), exprs(2))),
        "Limit" => text(&limit::limit(&e(), &ex(1), &ex(2), v.str(3))),
        "Order" => text(&order::order(&e(), &tuples(1))),
        "contains" => Value::fuzzy(order::contains(&e(), &ex(1))),
        "eq" => Value::Bool(e() == ex(1)),
        "add" => text(&ops::add(&e(), &ex(1))),
        "mul" => text(&ops::mul(&ops::mul(&Expr::integer(2), &e()), &ex(1))),
        "pow" => text(&ops::pow(&e(), &ex(1))),
        "is" => Value::fuzzy(e().is(Fact::from_name(v.str(1)).expect("a fact name"))),
        "canonical" => text(&derivative::canonical(&e())),
        "variables" => list(derivative::variables(&e())),
        "derivative_count" => text(&derivative::derivative_count(&e())),
        "func" => {
            let e = e();
            text(&construct::rebuild(&e, e.args().to_vec()))
        }
        "free_symbols" => {
            let mut free = e().free_symbols();
            sorted_default(&mut free);
            list(free)
        }
        "bound_symbols" => list(binding::bound_symbols(&e()).expect("bound symbols")),
        "has_finite_limits" => Value::fuzzy(concrete::has_finite_limits(&e())),
        "has_reversed_limits" => Value::fuzzy(concrete::has_reversed_limits(&e())),
        "has_empty_sequence" => Value::fuzzy(concrete::has_empty_sequence(&e())),
        "diff_wrt" => Value::Bool(derivative::diff_wrt(&e())),
        "conjugate" => text(&e().conjugate()),
        "adjoint" => text(&e().adjoint()),
        "transpose" => text(&e().transpose()),
        "expand" => text(&e().expand(true, &Hints::default())),
        "is_number" => Value::Bool(e().is_number()),
        "as_dummy" => text(&binding::as_dummy(&e())),
        "finite_difference" => {
            let points = match &v.args[1] {
                Value::List(vs) => Points::List(vs.iter().map(to_expr).collect()),
                a => Points::Step(to_expr(a)),
            };
            let (x0, wrt) = (opt(&v.args[2]), opt(&v.args[3]));
            text(&derivative::as_finite_difference(
                &e(),
                &points,
                x0.as_ref(),
                wrt.as_ref(),
            ))
        }
        "parse" => text(&parsing::parse_expr(
            v.str(0),
            &STANDARD_TRANSFORMATIONS,
            true,
        )),
        _ => v.unknown_op(),
    }
}

/// A Subs compares equal to one with other bound variables, and where both
/// occur SymPy's cache may give either; so texts that differ are compared
/// as expressions.
fn checked(v: &Vector) -> Value {
    let got = dispatch(v);
    let expected = v.expected();
    if let (Value::Str(a), Value::Str(b)) = (&got, &expected)
        && a != b
        && a.contains("Subs(")
        && testing::parse(a) == testing::parse(b)
    {
        return expected;
    }
    got
}

#[test]
fn deriv_matches_sympy() {
    run_partial("deriv", 175, checked);
}
