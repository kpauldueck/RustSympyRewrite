//! Differential tests against SymPy: replays
//! `oracle/diff/core_geometry_b.json` (`sympy.geometry`'s polygon.py,
//! ellipse.py, parabola.py and curve.py; see
//! `oracle/gen_diff_geometry_b.py`).

mod common;

use std::hash::{BuildHasher, RandomState};

use common::{Value, run_partial};
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, dispatch, parse_expr_with};
use rsympy_core::py::PyDict;
use rsympy_core::testing::{encode, parse};

/// `LOCALS` in the generator.
fn locals() -> PyDict<String, Obj> {
    let mut d = PyDict::new();
    for (name, text) in [
        ("x", "Symbol('x')"),
        ("y", "Symbol('y')"),
        ("t", "Symbol('t', real=True)"),
        ("a", "Symbol('a')"),
        ("b", "Symbol('b')"),
        ("r", "Symbol('r', real=True)"),
        ("u", "Symbol('u', real=True)"),
        ("p", "Symbol('p', positive=True)"),
        ("q", "Symbol('q', positive=True)"),
        ("n", "Symbol('n', integer=True)"),
    ] {
        d.insert(name.to_string(), Obj::Expr(parse(text)));
    }
    for name in ["rad", "deg"] {
        let f = dispatch::object(&format!("sympy.geometry.polygon.{name}"), false);
        d.insert(name.to_string(), f);
    }
    d
}

/// The generator's `val`.
fn value(o: &Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Str(encode(e)),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(float_repr(*x)),
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(t) => Value::Tuple(t.iter().map(value).collect()),
        Obj::List(l) => Value::List(l.borrow().iter().map(value).collect()),
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (value(k), value(v)))
                .collect(),
        ),
        Obj::Set(v) => {
            let mut items: Vec<String> = v.iter().map(repr).collect();
            items.sort();
            let items = items.into_iter().map(Value::Str);
            Value::List(
                std::iter::once(Value::Str("set".into()))
                    .chain(items)
                    .collect(),
            )
        }
        other => panic!("{other:?}, which the oracle cannot encode"),
    }
}

/// `repr(val(o))` in the generator.
fn repr(o: &Obj) -> String {
    match o {
        Obj::Expr(e) => rsympy_core::py::repr_str(&encode(e)),
        Obj::Tuple(t) => {
            let items: Vec<String> = t.iter().map(repr).collect();
            format!("({})", items.join(", "))
        }
        other => format!("{other:?}"),
    }
}

/// Whether the two are equal, as `==` and as nodes, both ways; if so they
/// must have one hash.
fn equal(a: &Obj, b: &Obj) -> bool {
    let py = |a: &Obj, b: &Obj| match dispatch::binary("==", a, b) {
        Obj::Bool(b) => b,
        other => panic!("== gives {other:?}"),
    };
    let v = py(a, b);
    assert_eq!(v, py(b, a), "== is not symmetric");
    if let (Obj::Expr(a), Obj::Expr(b)) = (a, b) {
        let (ab, ba) = (a == b, b == a);
        assert_eq!(ab, ba);
        if ab {
            assert!(v);
            let s = RandomState::new();
            assert_eq!(s.hash_one(a), s.hash_one(b), "the hashes differ");
        }
    }
    v
}

#[test]
fn geometry_b_matches_sympy() {
    run_partial("geometry_b", 89, |v| {
        let eval = |i| parse_expr_with(v.str(i), Some(locals()), &[], None, true);
        match v.op.as_str() {
            "eval" => value(&eval(0)),
            "eq" => Value::Bool(equal(&eval(0), &eval(1))),
            _ => v.unknown_op(),
        }
    });
}
