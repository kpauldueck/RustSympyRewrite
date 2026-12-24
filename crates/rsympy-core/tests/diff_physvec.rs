//! Differential tests against SymPy: replays `oracle/diff/core_physvec.json`
//! (`sympy.physics.vector`; see `oracle/gen_diff_physvec.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::Expr;
use rsympy_core::parsing::{Obj, dispatch};

fn class(path: &str) -> Obj {
    dispatch::object(&format!("sympy.physics.vector.{path}"), true)
}

fn method(o: &Obj, name: &str, args: Vec<Obj>) -> Obj {
    dispatch::method(o, name, args, vec![])
}

fn axis(frame: &Obj, i: usize) -> Obj {
    dispatch::attribute(frame, ["x", "y", "z"][i])
}

/// The frames N, A and B of the generator.
fn frames() -> [Obj; 3] {
    let frames = ["N", "A", "B"]
        .map(|n| dispatch::call(&class("frame.ReferenceFrame"), vec![Obj::str(n)], vec![]));
    let [n, a, b] = &frames;
    let q = dispatch::object("sympy.physics.vector.functions.dynamicsymbols", false);
    let q = dispatch::call(&q, vec![Obj::str("q")], vec![]);
    let r = Obj::Expr(rsympy_core::symbol::symbol("r"));
    method(a, "orient_axis", vec![n.clone(), axis(n, 2), q]);
    method(b, "orient_axis", vec![a.clone(), axis(a, 0), r]);
    frames
}

/// The object that an argument stands for.
fn read(v: &Value, frames: &[Obj; 3]) -> Obj {
    let index = |v: &Value| match v {
        Value::Int(i) => i.as_i64().expect("an index") as usize,
        v => panic!("not an index: {v:?}"),
    };
    let Value::Tuple(items) = v else {
        return to_obj(v);
    };
    let Some(Value::Str(tag)) = items.first() else {
        return to_obj(v);
    };
    let rows = |of: &dyn Fn(&[Value]) -> Vec<Obj>| {
        let row = |v: &Value| match v {
            Value::List(v) => Obj::tuple(of(v)),
            v => panic!("not a part: {v:?}"),
        };
        Obj::list(items[1..].iter().map(row).collect())
    };
    let make = |path: &str, parts: Obj| dispatch::call(&class(path), vec![parts], vec![]);
    match tag.as_str() {
        "F" => frames[index(&items[1])].clone(),
        "V" => make(
            "vector.Vector",
            rows(&|v| {
                let numbers = Obj::list(v[1..].iter().map(to_obj).collect());
                let matrix =
                    dispatch::object("sympy.matrices.immutable.ImmutableDenseMatrix", true);
                let matrix = dispatch::call(&matrix, vec![numbers], vec![]);
                vec![matrix, frames[index(&v[0])].clone()]
            }),
        ),
        "D" => make(
            "dyadic.Dyadic",
            rows(&|v| {
                let at = |i: usize| axis(&frames[index(&v[i])], index(&v[i + 1]));
                vec![to_obj(&v[0]), at(1), at(3)]
            }),
        ),
        _ => to_obj(v),
    }
}

fn text(o: &Obj) -> Value {
    to_value(&method(o, "__str__", vec![]))
}

/// The answer as plain values.
fn show(o: &Obj) -> Value {
    let class = match o {
        Obj::Inst(i) => i.class_name().to_string(),
        _ => String::new(),
    };
    let parts = |of: &dyn Fn(&[Obj]) -> Vec<Value>| -> Vec<Value> {
        let args = dispatch::iterate(&dispatch::attribute(o, "args"));
        let one = |p: &Obj| Value::List(of(&dispatch::iterate(p)));
        args.iter().map(one).collect()
    };
    let tagged = |tag: &str, parts: Vec<Value>| {
        let tag = Value::Str(tag.to_string());
        Value::Tuple(std::iter::once(tag).chain(parts).collect())
    };
    let is_matrix = |e: &Expr| e.as_mat().is_some();
    match (class.as_str(), o) {
        ("Vector", _) => tagged(
            "V",
            parts(&|p| {
                let name = to_value(&dispatch::attribute(&p[1], "name"));
                let numbers = dispatch::iterate(&p[0]);
                std::iter::once(name)
                    .chain(numbers.iter().map(to_value))
                    .collect()
            }),
        ),
        ("Dyadic", _) => tagged(
            "D",
            parts(&|p| vec![to_value(&p[0]), text(&p[1]), text(&p[2])]),
        ),
        (_, Obj::Matrix(_)) => Value::List(dispatch::iterate(o).iter().map(show).collect()),
        (_, Obj::Expr(e)) if is_matrix(e) => {
            Value::List(dispatch::iterate(o).iter().map(show).collect())
        }
        (_, Obj::Tuple(v)) => Value::Tuple(v.iter().map(show).collect()),
        (_, Obj::List(v)) => Value::List(v.borrow().iter().map(show).collect()),
        (_, Obj::Set(v)) => {
            let mut v: Vec<(String, Value)> = v
                .iter()
                .map(|x| (rsympy_core::printing::obj_from_py(x).to_string(), show(x)))
                .collect();
            v.sort_by(|x, y| x.0.cmp(&y.0));
            Value::List(v.into_iter().map(|x| x.1).collect())
        }
        _ => to_value(o),
    }
}

fn replay(v: &Vector) -> Value {
    let frames = frames();
    let mut args: Vec<Obj> = v.args.iter().map(|x| read(x, &frames)).collect();
    if v.op == "method" {
        let o = args.remove(0);
        // `a == b` and `a + b` are the methods here, not the operators
        return show(&method(&o, v.param_str("name"), args));
    }
    let kw = v.params["kw"].as_object().expect("keywords");
    let kw = kw.iter().map(|(k, x)| {
        let x = match x {
            serde_json::Value::Bool(b) => Obj::Bool(*b),
            serde_json::Value::String(s) => Obj::str(s),
            x => panic!("the keyword {x}"),
        };
        (k.clone(), x)
    });
    let f = dispatch::object(v.param_str("path"), false);
    show(&dispatch::call(&f, args, kw.collect()))
}

#[test]
fn physvec_matches_sympy() {
    run_partial("physvec", 0, replay);
}
