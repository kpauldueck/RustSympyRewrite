//! The arguments and answers of a vector as the Python objects
//! `parsing::dispatch` calls rsympy with.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::parsing::{Obj, pyrepr};
use rsympy_core::testing;

use super::common::Value;

#[allow(dead_code)]
pub fn to_obj(v: &Value) -> Obj {
    let all = |v: &[Value]| v.iter().map(to_obj).collect();
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::None => Obj::None,
        Value::Bool(b) => Obj::Bool(*b),
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Float(f) => Obj::Float(f.parse().expect("a float")),
        Value::Str(s) => Obj::str(s),
        Value::Tuple(v) => Obj::tuple(all(v)),
        Value::List(v) => Obj::list(all(v)),
        Value::Dict(v) => Obj::Dict(Rc::new(RefCell::new(
            v.iter().map(|(k, x)| (to_obj(k), to_obj(x))).collect(),
        ))),
        Value::Error(e) => panic!("{e} as an argument"),
    }
}

/// The answer as a vector has it: a set is a sorted list.
pub fn to_value(o: &Obj) -> Value {
    let all = |v: &[Obj]| v.iter().map(to_value).collect();
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::None => Value::None,
        Obj::Bool(b) => Value::Bool(*b),
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(pyrepr::float_repr(*x)),
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(v) => Value::Tuple(all(v)),
        Obj::List(v) => Value::List(all(&v.borrow())),
        Obj::Set(v) => {
            let mut v: Vec<Value> = all(v);
            v.sort_by_key(|x| match x {
                Value::Expr(e) => testing::encode(e),
                x => format!("{x:?}"),
            });
            Value::List(v)
        }
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, x)| (to_value(k), to_value(x)))
                .collect(),
        ),
        // (what a class holds that nothing is known of: not ported)
        Obj::Py(p) if p.class() == "builtins.object" => Value::Str(p.text()),
        o => panic!("the answer {o:?}"),
    }
}
