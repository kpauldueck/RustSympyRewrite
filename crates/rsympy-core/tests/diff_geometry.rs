//! Differential tests against SymPy: replays
//! `oracle/diff/core_geometry.json` (`sympy.geometry`'s entity.py, point.py,
//! line.py, plane.py and util.py; see `oracle/gen_diff_geometry.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, parse_expr_with};
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::obj_from_py;
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use rsympy_core::py::PyDict;
use rsympy_core::testing::{encode, parse};

/// `LOCALS` in the generator.
fn locals() -> PyDict<String, Obj> {
    let mut d = PyDict::new();
    for (name, text) in [
        ("x", "Symbol('x')"),
        ("y", "Symbol('y')"),
        ("z", "Symbol('z')"),
        ("t", "Symbol('t')"),
        ("a", "Symbol('a')"),
        ("b", "Symbol('b')"),
        ("r", "Symbol('r', real=True)"),
        ("u", "Symbol('u', real=True)"),
        ("p", "Symbol('p', positive=True)"),
    ] {
        d.insert(name.to_string(), Obj::Expr(parse(text)));
    }
    for name in ["idiff", "are_coplanar", "find"] {
        d.insert(
            name.to_string(),
            rsympy_core::parsing::dispatch::object(&format!("sympy.geometry.util.{name}"), false),
        );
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

#[test]
fn geometry_matches_sympy() {
    run_partial("geometry", 151, |v| {
        let o = parse_expr_with(v.str(0), Some(locals()), &[], None, true);
        match v.op.as_str() {
            "eval" => value(&o),
            "text" => {
                let o = obj_from_py(&o);
                Value::List(vec![
                    Value::Str(srepr_obj(&o, ReprSettings::default())),
                    Value::Str(sstr_obj(&o, StrSettings::default())),
                    Value::Str(latex_obj(&o, LatexSettings::default())),
                ])
            }
            _ => v.unknown_op(),
        }
    });
}
