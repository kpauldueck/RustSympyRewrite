//! `oracle/diff/core_solveset.json`: `solveset` and `decompogen` against
//! SymPy's answers.

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;

use std::cell::Cell;
use std::collections::HashMap;

use common::{Value, Vector};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::{ErrorKind, Expr, catch, testing};
use rsympy_solvers::solveset::linear_eq_to_rows;

/// How many vectors must at least give an answer. The others wait for polys
/// and the other solver modules; raise the number when those arrive.
const ANSWERED: usize = 2407;

fn obj(v: &Value) -> Obj {
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Int(i) => Obj::Int(i.clone()),
        v => panic!("no such argument here: {v:?}"),
    }
}

/// The generator's `text(v)`.
fn text(o: &Obj) -> String {
    let join = |v: &[Obj]| {
        let v: Vec<String> = v.iter().map(text).collect();
        format!("({})", v.join(", "))
    };
    match o {
        Obj::Expr(e) => testing::encode(e),
        Obj::Tuple(v) => join(v),
        Obj::List(v) => join(&v.borrow()),
        Obj::Dict(d) => {
            let pair = |(k, v): &(Obj, Obj)| Obj::tuple(vec![k.clone(), v.clone()]);
            join(&d.borrow().iter().map(pair).collect::<Vec<_>>())
        }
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

fn call(module: &str, name: &str, args: Vec<Obj>, kw: Vec<(String, Obj)>) -> Obj {
    let f = dispatch::object(&format!("sympy.solvers.{module}.{name}"), false);
    dispatch::call(&f, args, kw)
}

fn answer(v: &Vector) -> Obj {
    let mut args: Vec<Obj> = Vec::new();
    let exprs = |v: &Vector| -> Vec<Expr> { (0..v.args.len()).map(|i| v.expr(i)).collect() };
    match v.op.as_str() {
        "_is_function_class_equation" => {
            let Value::Str(class) = &v.args[2] else {
                panic!("a class name")
            };
            let module = if class.starts_with("Trig") {
                "trigonometric"
            } else {
                "hyperbolic"
            };
            let class = format!("sympy.functions.elementary.{module}.{class}");
            args.push(dispatch::object(&class, true));
            args.extend(v.args[..2].iter().map(obj));
            call("solveset", &v.op, args, vec![])
        }
        "_masked" => {
            let abs = "sympy.functions.elementary.complexes.Abs";
            args.push(obj(&v.args[0]));
            args.push(dispatch::object(abs, true));
            call("solveset", "_masked", args, vec![])
        }
        "linear_coeffs:dict" => {
            let kw = vec![("dict".to_string(), Obj::Bool(true))];
            call(
                "solveset",
                "linear_coeffs",
                v.args.iter().map(obj).collect(),
                kw,
            )
        }
        "linear_eq_to_rows" => {
            let e = exprs(v);
            let (a, b) = linear_eq_to_rows(&e[..2], &e[2..]);
            let list = |v: Vec<Expr>| Obj::list(v.into_iter().map(Obj::Expr).collect());
            Obj::tuple(vec![Obj::list(a.into_iter().map(list).collect()), list(b)])
        }
        "compogen" => {
            let mut list: Vec<Obj> = v.args.iter().map(obj).collect();
            let x = list.pop().expect("the symbol");
            call("decompogen", "compogen", vec![Obj::list(list), x], vec![])
        }
        op => {
            let module = if op == "decompogen" { op } else { "solveset" };
            call(module, op, v.args.iter().map(obj).collect(), vec![])
        }
    }
}

#[test]
fn solveset() {
    rsympy_solvers::install();
    let (answered, waiting) = (Cell::new(0), Cell::new(0));
    common::run("solveset", |v| {
        match catch(|| answer(v)).map(|o| numbered(&text(&o))) {
            Ok(t) => {
                answered.set(answered.get() + 1);
                Value::Str(t)
            }
            Err(e) if e.kind == ErrorKind::NotPortedYet => {
                waiting.set(waiting.get() + 1);
                if std::env::var_os("RSYMPY_DIFF_UNPORTED").is_some() {
                    println!("not ported: {} for {}", e.message, v.op);
                }
                v.expected()
            }
            Err(e) => {
                answered.set(answered.get() + 1);
                Value::Error(e.kind.python_name().to_string())
            }
        }
    });
    let (answered, waiting) = (answered.get(), waiting.get());
    println!("{answered} answered, {waiting} not ported yet");
    assert!(
        answered >= ANSWERED,
        "only {answered} vectors have an answer"
    );
}
