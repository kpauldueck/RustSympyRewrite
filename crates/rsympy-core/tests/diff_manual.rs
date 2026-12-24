//! Differential tests against SymPy: replays `oracle/diff/core_manual.json`
//! (`integral_steps`, `manualintegrate`, `find_substitutions` and
//! `manual_diff`; see `oracle/gen_diff_manual.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::integrals::manual;
use rsympy_core::parsing::{Obj, dispatch, instance};
use rsympy_core::testing::number_objects;

/// Numbers the Dummies of a rule's text 1000000, 1000001, ... in the order
/// they appear, as the generator does.
fn number_dummies(text: &str) -> String {
    const KEY: &str = "dummy_index=";
    let mut seen: Vec<&str> = Vec::new();
    let mut parts = text.split(KEY);
    let mut out = parts.next().expect("a first part").to_string();
    for part in parts {
        let end = part.find(')').expect("the end of a Dummy");
        let i = seen.iter().position(|s| *s == &part[..end]);
        let i = i.unwrap_or_else(|| {
            seen.push(&part[..end]);
            seen.len() - 1
        });
        out += &format!("{KEY}{}{}", 1_000_000 + i, &part[end..]);
    }
    out
}

fn dispatch(v: &Vector) -> Value {
    let (f, x) = (v.expr(0), v.expr(1));
    match v.op.as_str() {
        "steps" => {
            let steps = dispatch::object("sympy.integrals.manualintegrate.integral_steps", false);
            let rule = dispatch::call(&steps, vec![Obj::Expr(f), Obj::Expr(x)], vec![]);
            let text = number_objects(&instance::encode(&rule));
            instance::forget();
            assert_eq!(
                number_objects(&instance::encode(&rsympy_core::testing::parse_object(
                    &text
                ))),
                text
            );
            instance::forget();
            Value::Str(number_dummies(&text))
        }
        "manualintegrate" => Value::Expr(manual::manualintegrate(&f, &x)),
        "find_substitutions" => Value::List(
            manual::find_substitutions(&f, &x, &v.expr(2))
                .into_iter()
                .map(|(u, c, g)| Value::Tuple([u, c, g].map(Value::Expr).to_vec()))
                .collect(),
        ),
        "manual_diff" => Value::Expr(manual::manual_diff(&f, &x)),
        _ => v.unknown_op(),
    }
}

/// The unported vectors wait for `cancel`, `simplify` and the other
/// functions of `manual/deps.rs`.
#[test]
fn manual() {
    run_partial("manual", 0, dispatch);
}
