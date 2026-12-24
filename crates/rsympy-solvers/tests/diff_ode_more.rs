//! `oracle/gen_diff_ode_more.py`: dsolve, classify_ode, checkodesol, pdsolve,
//! classify_pde, checkpdesol and the rsolve functions on problems that
//! SymPy's own tests don't contain.
//!
//! By default it asks the quick problems and every fortieth of the others, about
//! a tenth of the time; `ODE_MORE_ALL=1` asks all.
//!
//! `ODE_MORE_DUMP=file` appends each vector's number, time and answer there;
//! `ODE_MORE_ONLY=text` runs the vectors whose problem contains the text, and
//! `ODE_MORE_SHARD=i/n` every n-th.

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;

use std::io::Write;

use common::{Value, Vector};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::testing;

const KEY: &str = "dummy_index=";

/// Dummies numbered in the order they appear.
fn numbered(text: &str) -> String {
    let mut parts = text.split(KEY);
    let mut out = parts.next().unwrap_or("").to_string();
    let mut seen: Vec<&str> = Vec::new();
    for part in parts {
        let end = part.find(|c: char| !c.is_ascii_digit());
        let (index, rest) = part.split_at(end.unwrap_or(part.len()));
        let at = seen.iter().position(|i| *i == index).unwrap_or_else(|| {
            seen.push(index);
            seen.len() - 1
        });
        out.push_str(&format!("{KEY}{at}{rest}"));
    }
    out
}

fn obj(v: &Value) -> Obj {
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Bool(b) => Obj::Bool(*b),
        Value::None => Obj::None,
        Value::Int(n) => Obj::Int(n.clone()),
        Value::Str(s) => Obj::Str(s.as_str().into()),
        Value::Tuple(v) => Obj::Tuple(std::rc::Rc::new(v.iter().map(obj).collect())),
        Value::List(v) => Obj::list(v.iter().map(obj).collect()),
        Value::Dict(d) => {
            let d = d.iter().map(|(k, v)| (obj(k), obj(v))).collect();
            Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(d)))
        }
        Value::Float(x) => Obj::Float(x.parse().expect("a float")),
        Value::Error(_) => panic!("unexpected {v:?}"),
    }
}

/// The generator's `text_of`.
fn text(o: &Obj) -> String {
    let join = |v: &[Obj]| v.iter().map(text).collect::<Vec<_>>().join(", ");
    match o {
        Obj::None => "None".to_string(),
        Obj::Bool(true) => "True".to_string(),
        Obj::Bool(false) => "False".to_string(),
        Obj::Int(n) => n.to_string(),
        Obj::Str(s) => format!("'{s}'"),
        Obj::Expr(e) => testing::encode(e),
        Obj::List(v) => format!("[{}]", join(&v.borrow())),
        Obj::Tuple(v) => format!("({})", v.iter().map(|x| text(x) + ", ").collect::<String>()),
        Obj::Dict(d) => {
            let mut d = d.borrow().clone();
            if d.iter().all(|(k, _)| matches!(k, Obj::Str(_))) {
                d.sort_by_key(|(k, _)| text(k)); // (dsolve(hint="all") goes through a set)
            }
            let items: Vec<_> = d
                .iter()
                .map(|(k, v)| format!("{}: {}", text(k), text(v)))
                .collect();
            format!("{{{}}}", items.join(", "))
        }
        o => format!("unexpected {o:?}"),
    }
}

fn ask(v: &Vector) -> Value {
    let Obj::Tuple(args) = obj(&v.args[0]) else {
        panic!("the arguments")
    };
    let Value::Dict(kw) = &v.args[1] else {
        panic!("the keyword arguments")
    };
    let kw = kw.iter().map(|(k, v)| match k {
        Value::Str(k) => (k.clone(), obj(v)),
        k => panic!("a keyword {k:?}"),
    });
    let f = dispatch::object(&v.op, false);
    let answer = dispatch::call(&f, args.to_vec(), kw.collect());
    Value::Str(numbered(&text(&answer)))
}

#[test]
fn ode_more() {
    rsympy_solvers::install();
    let var = |name: &str| std::env::var(name).ok();
    let only = var("ODE_MORE_ONLY");
    let shard = var("ODE_MORE_SHARD").map(|s| {
        let (i, n) = s.split_once('/').expect("i/n");
        let n: usize = n.parse().expect("a number");
        (i.parse::<usize>().expect("a number"), n)
    });
    let dump = var("ODE_MORE_DUMP");
    let all = var("ODE_MORE_ALL").is_some() || only.is_some() || shard.is_some();
    let log = |line: String| {
        if let Some(path) = &dump {
            let mut f = std::fs::File::options()
                .append(true)
                .create(true)
                .open(path)
                .expect("a file");
            writeln!(f, "{line}").expect("written");
        }
    };
    let at = std::cell::Cell::new(0);
    let waiting = match (&dump, all) {
        (Some(_), _) => usize::MAX - 1,
        (None, true) => 13,
        (None, false) => 0,
    };
    common::run_partial("ode_more", waiting, |v| {
        let n = at.replace(at.get() + 1);
        if only
            .as_ref()
            .is_some_and(|t| !v.param_str("text").contains(t.as_str()))
            || shard.is_some_and(|(k, of)| n % of != k)
            || !(all || n.is_multiple_of(40) || v.params["quick"] == true)
        {
            return v.expected();
        }
        let name = v.op.rsplit('.').next().unwrap_or("");
        let i = format!("{name}\t{}\t", v.param_str("text"));
        let start = std::time::Instant::now();
        log(format!("{i}start"));
        let run = || rsympy_core::catch(|| ask(v));
        let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(run));
        let ms = start.elapsed().as_millis();
        match got {
            Ok(Ok(got)) => {
                let Value::Str(text) = &got else {
                    unreachable!("a text")
                };
                log(format!("{i}{ms}\t{text}"));
                got
            }
            Ok(Err(e)) => {
                log(format!(
                    "{i}{ms}\t{}: {}",
                    e.kind.python_name(),
                    e.message.replace('\n', " ")
                ));
                rsympy_core::error::raise(e.kind, e.message)
            }
            Err(payload) => {
                log(format!("{i}{ms}\tPANIC"));
                std::panic::resume_unwind(payload)
            }
        }
    });
}
