//! `oracle/gen_diff_systems.py`: calls of the functions of
//! `sympy.solvers`' simplex, inequalities, polysys and recurr.

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;

use std::cell::RefCell;
use std::rc::Rc;

use common::{Value, Vector};
use rsympy_core::ClassId;
use rsympy_core::basic::{Pattern, atoms};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::symbol::symbol;

fn obj(v: &Value) -> Obj {
    let all = |v: &[Value]| v.iter().map(obj).collect();
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Bool(b) => Obj::Bool(*b),
        Value::None => Obj::None,
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Float(f) => Obj::Float(f.parse().expect("a float")),
        Value::Str(s) => Obj::Str(s.as_str().into()),
        Value::Tuple(v) => Obj::tuple(all(v)),
        Value::List(v) => Obj::list(all(v)),
        Value::Dict(v) => {
            let pairs = v.iter().map(|(k, v)| (obj(k), obj(v))).collect();
            Obj::Dict(Rc::new(RefCell::new(pairs)))
        }
        Value::Error(e) => panic!("the error {e} as an argument"),
    }
}

fn value(o: &Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Tuple(v) => Value::Tuple(v.iter().map(value).collect()),
        Obj::List(v) => Value::List(v.borrow().iter().map(value).collect()),
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (value(k), value(v)))
                .collect(),
        ),
        _ => panic!("no vector has an answer of this type"),
    }
}

/// A Symbol for each Dummy, as `names` in the generator.
fn names(v: Value) -> Value {
    let all = |v: Vec<Value>| v.into_iter().map(names).collect();
    match v {
        Value::Expr(e) => {
            let rule = atoms(&e, &[Pattern::Class(ClassId::Dummy)])
                .iter()
                .map(|d| (d.clone(), symbol(&d.to_string()[1..])))
                .collect();
            Value::Expr(e.xreplace(&rule))
        }
        Value::Tuple(v) => Value::Tuple(all(v)),
        Value::List(v) => Value::List(all(v)),
        Value::Dict(v) => Value::Dict(v.into_iter().map(|(k, v)| (k, names(v))).collect()),
        v => v,
    }
}

fn call(v: &Vector) -> Value {
    let [Value::Tuple(args), Value::Dict(kwargs)] = &v.args[..] else {
        panic!("a tuple and a dict");
    };
    let kwargs = kwargs
        .iter()
        .map(|(k, v)| match k {
            Value::Str(k) => (k.clone(), obj(v)),
            _ => panic!("the name of an argument"),
        })
        .collect();
    let f = dispatch::object(&v.op, false);
    let answer = value(&dispatch::call(&f, args.iter().map(obj).collect(), kwargs));
    if v.op.ends_with("_rel_as_nonpos") {
        return names(answer);
    }
    answer
}

#[test]
fn simplex() {
    rsympy_solvers::install();
    common::run_partial("simplex", 0, call);
}

#[test]
fn systems() {
    rsympy_solvers::install();
    common::run_partial("systems", 126, call);
}

#[test]
fn combsimp() {
    rsympy_solvers::install();
    common::run_partial("combsimp", 0, call);
}
