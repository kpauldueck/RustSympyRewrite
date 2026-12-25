//! `oracle/diff/core_solveset.json`: `solveset` and `decompogen` against
//! SymPy's answers.

#[path = "../../rsympy-core/tests/common/mod.rs"]
mod common;

use std::cell::Cell;
use std::collections::HashMap;

use common::{Value, Vector};
use rsympy_core::matrices::{Mat, MatClass};
use rsympy_core::parsing::{Obj, dispatch, matobj};
use rsympy_core::polys::poly::Poly;
use rsympy_core::{ErrorKind, Expr, catch, testing};
use rsympy_solvers::solveset::linear_eq_to_rows;

/// How many vectors must at least give an answer. The others wait for polys
/// and the other solver modules; raise the number when those arrive.
const ANSWERED: usize = 2959;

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
        Obj::None => "None".to_string(),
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
        "linsolve:augmented" | "linsolve:pair" | "linear_eq_to_matrix:matrix" => {
            let rows = v.expr(0);
            let cols = rows.arg(0).args().len();
            let part = |from: usize, to: usize| {
                let flat = rows.args().iter().flat_map(|r| r.args()[from..to].to_vec());
                Mat::new(
                    MatClass::Dense,
                    rows.args().len(),
                    to - from,
                    flat.collect(),
                )
            };
            let (left, right) = (part(0, cols - 1), part(cols - 1, cols));
            let (name, _) = v.op.split_once(':').expect("two parts");
            args.push(match v.op.as_str() {
                "linsolve:augmented" => matobj::wrap(part(0, cols)),
                "linsolve:pair" => Obj::tuple(vec![matobj::wrap(left), matobj::wrap(right)]),
                _ => {
                    let syms = Mat::new(MatClass::Dense, cols - 1, 1, exprs(v)[1..].to_vec());
                    matobj::wrap(left.matmul(&syms).sub(&right))
                }
            });
            args.extend(v.args[1..].iter().map(obj));
            let o = call("solveset", name, args, vec![]);
            if name == "linsolve" {
                return o;
            }
            let lists = dispatch::iterate(&o);
            let lists = lists.iter().map(|m| Obj::list(dispatch::iterate(m)));
            Obj::list(lists.collect())
        }
        "nroots" | "roots" => {
            let p = Poly::with_gens(&v.expr(0), &[v.expr(1)]).into_expr();
            if v.op == "nroots" {
                let n = v.expr(2).as_rational().expect("a number of digits");
                let kw = vec![("n".to_string(), Obj::Int(n.numer().clone()))];
                return dispatch::method(&Obj::Expr(p), "nroots", vec![], kw);
            }
            let f = dispatch::object("sympy.polys.polyroots.roots", false);
            dispatch::call(&f, vec![obj(&v.args[0]), obj(&v.args[1])], vec![])
        }
        "intersect" | "contains" | "as_set" => {
            let rest = v.args[1..].iter().map(obj).collect();
            dispatch::method(&obj(&v.args[0]), &v.op, rest, vec![])
        }
        "imageset" | "periodicity" => {
            let module = if v.op == "imageset" {
                "sets.sets"
            } else {
                "calculus.util"
            };
            let f = dispatch::object(&format!("sympy.{module}.{}", v.op), false);
            dispatch::call(&f, v.args.iter().map(obj).collect(), vec![])
        }
        op => {
            let module = if op == "decompogen" { op } else { "solveset" };
            call(module, op, v.args.iter().map(obj).collect(), vec![])
        }
    }
}

#[test]
fn solveset() {
    // (the solvers call each other more deeply than a test's thread allows)
    let big = std::thread::Builder::new().stack_size(256 << 20);
    let run = big.spawn(replay).expect("a thread");
    if let Err(e) = run.join() {
        std::panic::resume_unwind(e);
    }
}

fn replay() {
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
