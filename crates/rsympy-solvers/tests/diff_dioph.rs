//! `sympy.solvers.diophantine.diophantine` against
//! `oracle/diff/core_dioph.json` (see `oracle/gen_diff_dioph.py`).

#![allow(clippy::mutable_key_type)]

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;

use common::{Value, Vector};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::{catch, containers, testing};
use rsympy_ntheory::NtCtx;
use rsympy_solvers::diophantine::solution_set::SolutionSet;
use rsympy_solvers::diophantine::value::nt;
use rsympy_solvers::diophantine::{given, transform};

fn obj(v: &Value) -> Obj {
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Bool(b) => Obj::Bool(*b),
        Value::None => Obj::None,
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Str(s) => Obj::str(s),
        Value::Tuple(v) => Obj::tuple(v.iter().map(obj).collect()),
        Value::List(v) => Obj::list(v.iter().map(obj).collect()),
        v => panic!("no object for {v:?}"),
    }
}

fn text(t: &str) -> Value {
    Value::Str(t.to_string())
}

/// `in_order(s)` in the generator.
fn in_order(s: &[Obj], exact: bool) -> Value {
    let int = |o: &Obj| match o {
        Obj::Int(_) => true,
        o => o.as_expr().is_some_and(|e| e.is_Integer()),
    };
    let mut s: Vec<(String, &Obj)> = s
        .iter()
        .map(|t| {
            let items = dispatch::iterate(t);
            let items = items.iter().map(rsympy_core::parsing::eval::sympify_expr);
            (testing::encode(&containers::tuple(items.collect())), t)
        })
        .collect();
    if !exact || !s.iter().all(|(_, t)| dispatch::iterate(t).iter().all(int)) {
        s.sort_by(|a, b| a.0.cmp(&b.0));
    }
    let items = s.iter().map(|(_, o)| plain(o));
    Value::List([text("set")].into_iter().chain(items).collect())
}

/// `plain(v)` in the generator.
fn plain(o: &Obj) -> Value {
    let all = |v: &[Obj]| v.iter().map(plain).collect::<Vec<_>>();
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Str(s) => text(s),
        Obj::Tuple(v) => Value::Tuple(all(v)),
        Obj::List(v) => Value::List(all(&v.borrow())),
        Obj::Set(v) => in_order(v, true),
        Obj::Dict(d) => {
            let d = d.borrow();
            Value::Dict(d.iter().map(|(k, v)| (plain(k), plain(v))).collect())
        }
        Obj::Py(p) => {
            let s = p.as_any().downcast_ref::<SolutionSet>().expect("one");
            let list = |v: &[rsympy_solvers::diophantine::value::V]| {
                Value::List(v.iter().map(|v| plain(&v.0)).collect())
            };
            Value::List(vec![
                text("solutions"),
                in_order(&s.solutions(), true),
                list(&s.symbols),
                list(&s.parameters),
            ])
        }
        o => panic!("no value for {o:?}"),
    }
}

fn function(name: &str, args: &Value, kwargs: Vec<(String, Obj)>) -> Value {
    let (Value::Tuple(args) | Value::List(args)) = args else {
        panic!("no arguments: {args:?}")
    };
    let int = |i: usize| match &args[i] {
        Value::Int(n) => n.clone(),
        v => panic!("no int: {v:?}"),
    };
    let ints = |v: Vec<_>| Value::List(v.into_iter().map(Value::Int).collect());
    match name {
        "sqrt_mod" => {
            let r = nt(rsympy_ntheory::residue::sqrt_mod(
                &mut NtCtx::default(),
                &int(0),
                &int(1),
            ));
            return r.map_or(Value::None, Value::Int);
        }
        "sqrt_mod_iter" => {
            let r = rsympy_ntheory::residue::sqrt_mod_iter(&mut NtCtx::default(), &int(0), &int(1));
            return ints(nt(r).map(nt).collect());
        }
        _ => {}
    }
    let module = match name {
        "signed_permutations" | "permute_signs" => "sympy.utilities.iterables",
        _ => "sympy.solvers.diophantine.diophantine",
    };
    let f = dispatch::object(&format!("{module}.{name}"), false);
    let permute = !kwargs.is_empty();
    match dispatch::call(&f, args.iter().map(obj).collect(), kwargs) {
        Obj::Set(v) if permute => in_order(&v, false),
        o => plain(&o),
    }
}

fn replay(v: &Vector) -> Value {
    let name = v.str(0);
    if v.op == "grid" {
        let Value::List(rows) = &v.args[1] else {
            panic!("no rows")
        };
        let row = |r: &Value| match catch(|| function(name, r, vec![])) {
            Ok(v) => v,
            Err(e) => text(e.kind.python_name()),
        };
        let got: Vec<Value> = rows.iter().map(row).collect();
        // (the message of a failure would show the whole grid)
        if let Value::List(want) = v.expected() {
            for ((r, g), w) in rows.iter().zip(&got).zip(&want) {
                if g != w {
                    println!("{name}{r:?}: expected {w:?}, got {g:?}");
                }
            }
        }
        return Value::List(got);
    }
    let answers = v.params["given"].as_array().expect("a list").iter();
    given::set(
        answers
            .map(|a| {
                let part = |i: usize| a[i].as_str().expect("text").to_string();
                (part(0), testing::encode(&testing::parse(&part(1))), part(2))
            })
            .collect(),
    );
    if v.op == "transform" {
        let entries =
            |m: &transform::Mat| Value::List(m.entries.iter().cloned().map(Value::Expr).collect());
        let e = v.expr(1);
        return match name {
            "transformation_to_DN" => transform::transformation_to_DN_of(&e)
                .map_or(Value::None, |(a, b)| {
                    Value::Tuple(vec![entries(&a), entries(&b)])
                }),
            "transformation_to_normal" => {
                transform::transformation_to_normal_of(&e).map_or(Value::None, |t| entries(&t))
            }
            _ => v.unknown_op(),
        };
    }
    let kwargs = v.params["kwargs"].as_object().expect("a dict").iter();
    let kwargs = kwargs
        .map(|(k, v)| (k.clone(), Obj::Bool(v.as_bool().expect("a bool"))))
        .collect();
    function(name, &Value::List(v.args[1..].to_vec()), kwargs)
}

#[test]
fn dioph() {
    rsympy_solvers::install();
    common::run_partial("dioph", 0, replay);
}
