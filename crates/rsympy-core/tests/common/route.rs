//! Calls of rsympy by SymPy's names, the way the evaluator and the replay of
//! SymPy's tests make them (`parsing::dispatch`).

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::error::{ErrorKind, catch, reraise};
use rsympy_core::parsing::{Obj, dispatch, pyrepr};
use rsympy_core::testing;

use super::common::{Value, Vector};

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
        o => panic!("the answer {o:?}"),
    }
}

/// The first argument: `kind` says when it is a set or a class.
fn first(v: &Vector) -> Obj {
    match v.params["kind"].as_str() {
        None => to_obj(&v.args[0]),
        Some("set") => match to_obj(&v.args[0]) {
            Obj::Tuple(items) => Obj::Set(items),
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
pub fn call_with_settings(target: &str, v: &Vector) -> Value {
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
pub fn entry(target: &str, e: &Obj, settings: &[(&str, Obj)]) -> Value {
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
