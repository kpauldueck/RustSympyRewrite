//! Differential tests against SymPy: replays `oracle/diff/core_gaps.json`
//! (radsimp, sqrtdenest, cse, fu, sums and products, ordinals, AccumBounds;
//! see `oracle/gen_diff_gaps.py`) through the routes by name.

mod common;

use common::{Value, run_partial};
use rsympy_core::parsing::dispatch;
use rsympy_core::parsing::pyobj::Obj;

fn obj(v: &Value) -> Obj {
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Bool(b) => Obj::Bool(*b),
        Value::None => Obj::None,
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Float(t) => Obj::Float(t.parse().expect("a float")),
        Value::Str(t) => Obj::str(t),
        Value::Tuple(v) => Obj::tuple(v.iter().map(obj).collect()),
        Value::List(v) => Obj::list(v.iter().map(obj).collect()),
        Value::Dict(_) | Value::Error(_) => panic!("not an argument"),
    }
}

fn value(o: &Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Str(t) => Value::Str(t.to_string()),
        Obj::Tuple(v) => Value::Tuple(v.iter().map(value).collect()),
        Obj::List(v) => Value::List(v.borrow().iter().map(value).collect()),
        o => panic!("no value for {o:?}"),
    }
}

#[test]
fn gaps_match_sympy() {
    run_partial("gaps", 35, |v| {
        let args: Vec<Obj> = v.args.iter().map(obj).collect();
        let (kind, name) = v.op.split_once(' ').expect("two words");
        value(&match kind {
            "call" => dispatch::call(&dispatch::object(name, false), args, vec![]),
            "method" => dispatch::method(&args[0], name, args[1..].to_vec(), vec![]),
            "op" => dispatch::binary(name, &args[0], &args[1]),
            _ => return v.unknown_op(),
        })
    });
}
