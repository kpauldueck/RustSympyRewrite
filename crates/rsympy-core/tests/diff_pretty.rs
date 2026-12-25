//! Differential tests against SymPy: replays `oracle/diff/core_pretty.json`
//! (`sympy.pretty`; see `oracle/gen_diff_pretty.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::error::{ErrorKind, catch, reraise};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::testing;

/// The first argument: `kind` says when it is a set or a class.
fn first(v: &Vector) -> Obj {
    match v.params["kind"].as_str() {
        None => to_obj(&v.args[0]),
        Some("set") => match to_obj(&v.args[0]) {
            Obj::Tuple(items) => Obj::set(items.to_vec()),
            other => panic!("{other:?} as a set"),
        },
        Some("undef") => Obj::UndefFunction(
            testing::parse_function(&format!("Function({:?})", v.str(0))).expect("a function"),
        ),
        Some("class") => dispatch::object(v.str(0), true),
        Some(kind) => panic!("kind {kind}"),
    }
}

/// `target(args[0], **args[1])`.
fn call_with_settings(target: &str, v: &Vector) -> Value {
    let Value::Dict(settings) = &v.args[1] else {
        panic!("settings are a dict")
    };
    let settings = settings
        .iter()
        .map(|(k, x)| match k {
            Value::Str(k) => (k.clone(), to_obj(x)),
            k => panic!("{k:?} as a setting"),
        })
        .collect();
    let f = dispatch::object(target, false);
    to_value(&dispatch::call(&f, vec![first(v)], settings))
}

/// One entry of a `report`: the answer, or `!TypeError`.
fn entry(target: &str, e: &Obj, settings: &[(&str, Obj)]) -> Value {
    let settings = settings
        .iter()
        .map(|(k, x)| (k.to_string(), x.clone()))
        .collect();
    let f = dispatch::object(target, false);
    match catch(|| to_value(&dispatch::call(&f, vec![e.clone()], settings))) {
        Ok(v) => v,
        Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
        Err(e) => Value::Str(format!("!{}", e.kind.python_name())),
    }
}

fn replay(v: &Vector) -> Value {
    const PRETTY: &str = "sympy.pretty";
    match v.op.as_str() {
        "pretty" => call_with_settings(PRETTY, v),
        "report" => {
            let e = Obj::Expr(v.expr(0));
            let entry = |u| entry(PRETTY, &e, &[("use_unicode", Obj::Bool(u))]);
            Value::Tuple(vec![entry(false), entry(true)])
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn pretty_matches_sympy() {
    run_partial("pretty", 7, replay);
}
