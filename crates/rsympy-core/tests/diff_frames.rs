//! Differential tests against SymPy: replays `oracle/diff/core_frames.json`
//! (`ReferenceFrame` and `Point` of `sympy.physics.vector`; see
//! `oracle/gen_diff_frames.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::error::{ErrorKind, catch, reraise};
use rsympy_core::parsing::{Obj, dispatch};

const FRAMES: [&str; 4] = ["N", "A", "B", "C"];
const POINTS: [&str; 3] = ["O", "P", "Q"];

/// The frames and points by name.
type Objects = Vec<(String, Obj)>;

fn new(path: &str, args: Vec<Obj>) -> Obj {
    let class = dispatch::object(&format!("sympy.{path}"), true);
    dispatch::call(&class, args, vec![])
}

fn get(objects: &Objects, name: &Value) -> Obj {
    let Value::Str(name) = name else {
        panic!("not a name: {name:?}");
    };
    let found = objects.iter().find(|(n, _)| n == name);
    found
        .unwrap_or_else(|| panic!("no object {name}"))
        .1
        .clone()
}

/// The object that an argument stands for.
fn read(v: &Value, objects: &Objects) -> Obj {
    let all = |v: &[Value]| -> Vec<Obj> { v.iter().map(|x| read(x, objects)).collect() };
    let items = match v {
        Value::List(v) => return Obj::list(all(v)),
        Value::Tuple(v) => v,
        v => return to_obj(v),
    };
    let tag = match items.first() {
        Some(Value::Str(s)) => s.as_str(),
        _ => "",
    };
    match tag {
        "R" => get(objects, &items[1]),
        "X" => {
            let axis = match &items[2] {
                Value::Int(i) => ["x", "y", "z"][i.as_i64().expect("an axis") as usize],
                v => panic!("not an axis: {v:?}"),
            };
            dispatch::attribute(&get(objects, &items[1]), axis)
        }
        "M" => {
            let entries = Obj::list(items[3..].iter().map(to_obj).collect());
            let args = vec![to_obj(&items[1]), to_obj(&items[2]), entries];
            new("matrices.dense.MutableDenseMatrix", args)
        }
        "V" => {
            let part = |v: &Value| {
                let Value::List(v) = v else {
                    panic!("not a part: {v:?}");
                };
                let numbers = Obj::list(v[1..].iter().map(to_obj).collect());
                let matrix = new("matrices.immutable.ImmutableDenseMatrix", vec![numbers]);
                Obj::tuple(vec![matrix, get(objects, &v[0])])
            };
            let parts = Obj::list(items[1..].iter().map(part).collect());
            new("physics.vector.vector.Vector", vec![parts])
        }
        _ => to_obj(v),
    }
}

fn tagged(tag: &str, rest: impl IntoIterator<Item = Value>) -> Value {
    let tag = Value::Str(tag.to_string());
    Value::Tuple(std::iter::once(tag).chain(rest).collect())
}

fn name(o: &Obj) -> Value {
    to_value(&dispatch::attribute(o, "name"))
}

/// The answer as plain values.
fn show(o: &Obj) -> Value {
    let matrix = |immutable| {
        let entries = dispatch::iterate(o);
        let entries = entries.iter().map(to_value);
        tagged("M", std::iter::once(Value::Bool(immutable)).chain(entries))
    };
    match o {
        Obj::Inst(i) if i.class_name() == "Vector" => {
            let args = dispatch::iterate(&dispatch::attribute(o, "args"));
            let part = |p: &Obj| {
                let p = dispatch::iterate(p);
                let numbers = dispatch::iterate(&p[0]);
                let numbers = numbers.iter().map(to_value);
                Value::List(std::iter::once(name(&p[1])).chain(numbers).collect())
            };
            tagged("V", args.iter().map(part))
        }
        Obj::Inst(_) => tagged("R", [name(o)]),
        Obj::Matrix(_) => matrix(false),
        Obj::Expr(e) if e.as_mat().is_some() => matrix(true),
        Obj::Dict(d) => tagged("var", [Value::Int(d.borrow().len().into())]),
        Obj::Tuple(_) | Obj::List(_) => {
            Value::List(dispatch::iterate(o).iter().map(show).collect())
        }
        o => to_value(o),
    }
}

/// The items of the dicts of a frame or a point.
fn state((n, o): &(String, Obj)) -> Value {
    let frame = matches!(o, Obj::Inst(i) if i.class_name() == "ReferenceFrame");
    let dicts: &[&str] = match frame {
        true => &[
            "_dcm_dict",
            "_dcm_cache",
            "_ang_vel_dict",
            "_ang_acc_dict",
            "_var_dict",
        ],
        false => &["_pos_dict", "_vel_dict", "_acc_dict"],
    };
    let items = |d: &&str| {
        let Obj::Dict(d) = dispatch::attribute(o, d) else {
            panic!("{d} is no dict");
        };
        let item = |(k, v): &(Obj, Obj)| {
            let k = match k {
                Obj::Tuple(k) => name(&k[0]),
                k => name(k),
            };
            Value::List(vec![k, show(v)])
        };
        Value::List(d.borrow().iter().map(item).collect())
    };
    let n = Value::Str(n.clone());
    Value::List(std::iter::once(n).chain(dicts.iter().map(items)).collect())
}

fn replay(v: &Vector) -> Value {
    let make = |class: &str, n: &str| {
        let path = format!("physics.vector.{class}");
        (n.to_string(), new(&path, vec![Obj::str(n)]))
    };
    let frames = FRAMES.iter().map(|n| make("frame.ReferenceFrame", n));
    let mut objects: Objects = frames
        .chain(POINTS.iter().map(|n| make("point.Point", n)))
        .collect();
    let mut out = vec![];
    for step in &v.args {
        let Value::Tuple(step) = step else {
            panic!("not a step: {step:?}");
        };
        let object = get(&objects, &step[0]);
        let Value::Str(method) = &step[1] else {
            panic!("not a method: {step:?}");
        };
        let args = step[2..].iter().map(|x| read(x, &objects)).collect();
        match catch(|| dispatch::method(&object, method, args, vec![])) {
            Ok(o) => {
                out.push(show(&o));
                if matches!(method.as_str(), "orientnew" | "locatenew")
                    && let Value::Str(n) = name(&o)
                {
                    objects.push((n, o));
                }
            }
            Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
            Err(e) => out.push(tagged("error", [Value::Str(e.kind.python_name().into())])),
        }
    }
    let states = objects.iter().map(state).collect();
    Value::List(vec![Value::List(out), Value::List(states)])
}

#[test]
fn core_frames() {
    run_partial("frames", 0, replay);
}
