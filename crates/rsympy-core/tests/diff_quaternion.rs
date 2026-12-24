//! Differential tests against SymPy: replays
//! `oracle/diff/core_quaternion.json` (`sympy.algebras.quaternion`; see
//! `oracle/gen_diff_quaternion.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, parse_expr_with};
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use rsympy_core::py::PyDict;
use rsympy_core::testing::parse;

/// `locals_()` in the generator.
fn locals() -> PyDict<String, Obj> {
    let mut d = PyDict::new();
    for (name, text) in [
        ("x", "Symbol('x')"),
        ("y", "Symbol('y')"),
        ("r", "Symbol('r', real=True)"),
        ("t", "Symbol('t', real=True)"),
        ("p", "Symbol('p', positive=True)"),
        ("A", "Symbol('A', commutative=False)"),
    ] {
        d.insert(name.to_string(), Obj::Expr(parse(text)));
    }
    for (name, code) in [
        ("q1", "Quaternion(1, 2, 3, 4)"),
        ("q2", "Quaternion(x, r, S.Half, 0)"),
        ("q3", "Quaternion(0, r, t, p)"),
        ("q4", "Quaternion(1, I, 0, 2, real_field=False)"),
        ("q5", "Quaternion(S(3)/5, 0, S(4)/5, 0)"),
        ("q6", "Quaternion(1.5, -2.0, 0.25, 1)"),
        ("q7", "Quaternion(0, 0, 0, 0)"),
        ("q8", "Quaternion(Rational(1, 2), 0, 0, 0)"),
        ("q9", "Quaternion(0, 1, 0, 0)"),
    ] {
        let q = parse_expr_with(code, Some(d.clone()), &[], None, true);
        d.insert(name.to_string(), q);
    }
    d
}

fn value(o: &Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(float_repr(*x)),
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(t) => Value::Tuple(t.iter().map(value).collect()),
        Obj::List(l) => Value::List(l.borrow().iter().map(value).collect()),
        other => panic!("{other:?}, which the oracle cannot encode"),
    }
}

fn eval(v: &Vector) -> Obj {
    parse_expr_with(v.str(0), Some(locals()), &[], None, true)
}

#[test]
fn quaternion_matches_sympy() {
    run_partial("quaternion", 14, |v| match v.op.as_str() {
        "eval" => value(&eval(v)),
        "print" => {
            let o = rsympy_core::printing::obj_from_py(&eval(v));
            Value::Tuple(vec![
                Value::Str(sstr_obj(&o, StrSettings::default())),
                Value::Str(srepr_obj(&o, ReprSettings::default())),
                Value::Str(latex_obj(&o, LatexSettings::default())),
            ])
        }
        _ => v.unknown_op(),
    });
}
