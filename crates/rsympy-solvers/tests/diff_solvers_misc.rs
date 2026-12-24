//! `oracle/gen_diff_solvers_misc.py`: solver problems that SymPy's own tests
//! don't contain.
//!
//! `RSYMPY_DIFF_ALL=1` prints every difference instead of the first 30, and
//! `RSYMPY_DIFF_TEXT=...` replays only the problems that contain the text and
//! prints how long each took.

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;
use std::time::Instant;

use common::{Value, Vector};
use rsympy_core::parsing::ext::DefaultDict;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::polys::domains::algebraic_field;
use rsympy_core::testing;
use rsympy_solvers::diophantine::solution_set::SolutionSet;

/// How many problems reach code that is not ported yet.
const NOT_PORTED: usize = 0;

/// The generator's `tagged`, backwards.
fn obj(v: &Value) -> Obj {
    let all = |v: &[Value]| v.iter().map(obj).collect::<Vec<_>>();
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Bool(b) => Obj::Bool(*b),
        Value::None => Obj::None,
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Float(f) => Obj::Float(f.parse().expect("a float")),
        Value::Str(s) => Obj::str(s),
        Value::List(v) => Obj::list(all(v)),
        Value::Tuple(v) => match v.split_first() {
            Some((Value::Str(tag), rest)) => match (tag.as_str(), rest) {
                ("Poly", _) => {
                    let poly = dispatch::object("sympy.polys.polytools.Poly", true);
                    dispatch::call(&poly, all(rest), vec![])
                }
                ("set", _) => Obj::Set(Rc::new(all(rest))),
                ("class", [Value::Str(path)]) => dispatch::object(path, true),
                ("QQ<>", [Value::Expr(e)]) => Obj::Domain(algebraic_field(std::slice::from_ref(e))),
                _ => Obj::tuple(all(v)),
            },
            _ => Obj::tuple(all(v)),
        },
        Value::Dict(v) => {
            let pairs = v.iter().map(|(k, v)| (obj(k), obj(v))).collect();
            Obj::Dict(Rc::new(RefCell::new(pairs)))
        }
        Value::Error(e) => panic!("the error {e} as an argument"),
    }
}

/// The generator's `text(v)`.
fn text(o: &Obj) -> String {
    let join = |v: &[Obj]| v.iter().map(text).collect::<Vec<_>>().join(", ");
    let set = |v: &[Obj]| {
        let mut v: Vec<String> = v.iter().map(text).collect();
        v.sort();
        format!("{{{}}}", v.join(", "))
    };
    let dict = |v: &[(Obj, Obj)]| {
        let pair = |(k, v): &(Obj, Obj)| format!("({}, {})", text(k), text(v));
        let pairs: Vec<String> = v.iter().map(pair).collect();
        format!("dict({})", pairs.join(", "))
    };
    match o {
        Obj::Expr(e) => testing::encode(e),
        Obj::Int(i) => format!("Integer({i})"),
        Obj::Tuple(v) => format!("({})", join(v)),
        Obj::List(v) => format!("({})", join(&v.borrow())),
        Obj::Set(v) => set(v),
        Obj::Dict(d) => dict(&d.borrow()),
        Obj::None => "None".to_string(),
        Obj::Bool(b) => if *b { "True" } else { "False" }.to_string(),
        Obj::Str(s) => format!("'{s}'"),
        Obj::Py(p) => match p.as_any().downcast_ref::<SolutionSet>() {
            Some(s) => {
                let list = |v: &[rsympy_solvers::diophantine::value::V]| {
                    join(&v.iter().map(|v| v.0.clone()).collect::<Vec<_>>())
                };
                let (symbols, parameters) = (list(&s.symbols), list(&s.parameters));
                format!(
                    "solutions({}, ({symbols}), ({parameters}))",
                    set(&s.solutions())
                )
            }
            None => match p.as_any().downcast_ref::<DefaultDict>() {
                Some(d) => dict(&d.0.borrow()),
                None => format!("{o:?}"),
            },
        },
        o => format!("{o:?}"),
    }
}

/// The generator's `numbered(text)`.
fn numbered(text: &str) -> String {
    const KEY: &str = "dummy_index=";
    let mut seen = HashMap::new();
    let mut parts = text.split(KEY);
    let mut out = parts.next().unwrap_or_default().to_string();
    for part in parts {
        let end = part
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(part.len());
        let next = seen.len();
        let n = *seen.entry(&part[..end]).or_insert(next);
        out += &format!("{KEY}{n}{}", &part[end..]);
    }
    out
}

fn answer(v: &Vector) -> Value {
    let [Value::Tuple(args), Value::Dict(kwargs)] = &v.args[..] else {
        panic!("a tuple and a dict");
    };
    let kwargs = kwargs.iter().map(|(k, v)| match k {
        Value::Str(k) => (k.clone(), obj(v)),
        _ => panic!("the name of an argument"),
    });
    let kwargs = kwargs.collect();
    let mut args: Vec<Obj> = args.iter().map(obj).collect();
    if let Some(name) = v.op.strip_prefix("method:") {
        let this = args.remove(0);
        return Value::Str(numbered(&text(&dispatch::method(
            &this, name, args, kwargs,
        ))));
    }
    let f = dispatch::object(&v.op, false);
    Value::Str(numbered(&text(&dispatch::call(&f, args, kwargs))))
}

#[test]
fn solvers_misc() {
    // (the solvers call each other more deeply than a test's thread allows)
    let big = std::thread::Builder::new().stack_size(256 << 20);
    let run = big.spawn(replay).expect("a thread");
    if let Err(e) = run.join() {
        std::panic::resume_unwind(e);
    }
}

fn replay() {
    rsympy_solvers::install();
    let only = std::env::var("RSYMPY_DIFF_TEXT").ok();
    let not_ported = if only.is_some() {
        usize::MAX
    } else {
        NOT_PORTED
    };
    let run = if only.is_some() {
        common::run_waiting
    } else {
        common::run_partial
    };
    run("solvers_misc", not_ported, |v: &Vector| {
        let problem = v.param_str("text");
        if only.as_ref().is_some_and(|t| !problem.contains(t.as_str())) {
            return v.expected();
        }
        if std::env::var_os("RSYMPY_DIFF_TRACE").is_some() {
            eprintln!("{problem}");
        }
        let start = Instant::now();
        let got = answer(v);
        if only.is_some() {
            println!("{:8.3} s  {problem}", start.elapsed().as_secs_f64());
        }
        got
    });
}
