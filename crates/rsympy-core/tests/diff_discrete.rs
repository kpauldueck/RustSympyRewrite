//! Differential tests against SymPy: replays `oracle/diff/core_discrete.json`
//! (`sympy.discrete`, primitive roots) and `oracle/diff/core_crypto.json`
//! (`sympy.crypto.crypto`); see `oracle/gen_diff_discrete.py` and
//! `oracle/gen_diff_crypto.py`. Both call the functions by name, as SymPy's
//! own tests do, so that the routes are tested too.

mod common;

use std::cell::RefCell;
use std::rc::Rc;

use common::{Value, Vector, run};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_num::Int;
use rsympy_poly::{Dom, El};

/// A tuple that stands for another object (see `oracle/gen_diff_crypto.py`).
fn tagged(v: &[Value], tag: &str) -> bool {
    matches!(v.first(), Some(Value::Str(s)) if s == tag)
}

fn obj(v: &Value) -> Obj {
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Bool(b) => Obj::Bool(*b),
        Value::None => Obj::None,
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Float(x) => Obj::Float(x.parse().expect("a float")),
        Value::Str(s) => Obj::str(s),
        Value::Tuple(v) if tagged(v, "=Matrix") => dispatch::call(
            &dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true),
            v[1..].iter().map(obj).collect(),
            vec![],
        ),
        Value::Tuple(v) if tagged(v, "=FF") => {
            let (Value::Int(x), Value::Int(p)) = (&v[1], &v[2]) else {
                panic!("a field element is two ints")
            };
            Obj::Elem(Rc::new((Dom::gf(p.clone(), true), El::Ff(x.clone()))))
        }
        Value::Tuple(v) => Obj::tuple(v.iter().map(obj).collect()),
        Value::List(v) => Obj::list(v.iter().map(obj).collect()),
        Value::Dict(d) => {
            let d = d.iter().map(|(k, v)| (obj(k), obj(v))).collect();
            Obj::Dict(Rc::new(RefCell::new(d)))
        }
        Value::Error(e) => panic!("an exception as an argument: {e}"),
    }
}

fn value(o: &Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(v) => Value::Tuple(v.iter().map(value).collect()),
        Obj::List(v) => Value::List(v.borrow().iter().map(value).collect()),
        Obj::Matrix(m) => {
            let m = m.borrow();
            let size = |n: usize| Value::Int(Int::from(n));
            Value::Tuple(vec![
                Value::Str("=Matrix".into()),
                size(m.rows()),
                size(m.cols()),
                Value::List(m.flat().into_iter().map(Value::Expr).collect()),
            ])
        }
        Obj::Elem(e) => match &**e {
            (Dom::FF(f), El::Ff(x)) => Value::Tuple(vec![
                Value::Str("=FF".into()),
                Value::Int(x.clone()),
                Value::Int(f.modulus.clone()),
            ]),
            _ => panic!("no such answer in the vectors: {o:?}"),
        },
        o => panic!("no such answer in the vectors: {o:?}"),
    }
}

/// `target(*args)`; a last dict with keys like "=index" is `**kwargs`.
fn call(target: &str, v: &Vector) -> Value {
    let mut args = &v.args[..];
    let mut kwargs = vec![];
    if let Some((Value::Dict(d), rest)) = args.split_last()
        && let Some((Value::Str(k), _)) = d.first()
        && k.starts_with('=')
    {
        args = rest;
        for (k, x) in d {
            let Value::Str(k) = k else {
                panic!("a keyword that is no string")
            };
            kwargs.push((k[1..].to_string(), obj(x)));
        }
    }
    let f = dispatch::object(target, false);
    value(&dispatch::call(&f, args.iter().map(obj).collect(), kwargs))
}

#[test]
fn discrete() {
    run("discrete", |v| call(&v.op, v));
}

#[test]
fn crypto() {
    run("crypto", |v| {
        call(&format!("sympy.crypto.crypto.{}", v.op), v)
    });
}
