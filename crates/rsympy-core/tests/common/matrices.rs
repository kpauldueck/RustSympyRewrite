//! Replays the vectors of `oracle/gen_diff_matrices.py`'s harness: Python
//! source over some names.

use rsympy_core::matrices::simp::with_dotprodsimp;
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, dispatch, parse_expr_with};
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::obj_from_py;
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use rsympy_core::py::PyDict;
use rsympy_core::testing::{encode, encode_matrix};

use crate::common::{Value, Vector};

/// `PRELUDE` in the generator.
const PRELUDE: [(&str, &str); 20] = [
    ("x", "Symbol('x')"),
    ("y", "Symbol('y')"),
    ("z", "Symbol('z')"),
    ("r", "Symbol('r', real=True)"),
    ("p", "Symbol('p', positive=True)"),
    ("n", "Symbol('n', integer=True, positive=True)"),
    ("m", "Symbol('m', integer=True, positive=True)"),
    ("i", "Symbol('i', integer=True)"),
    ("j", "Symbol('j', integer=True)"),
    ("nc", "Symbol('nc', commutative=False)"),
    ("A", "MatrixSymbol('A', 3, 3)"),
    ("B", "MatrixSymbol('B', 3, 3)"),
    ("C", "MatrixSymbol('C', 3, 2)"),
    ("D", "MatrixSymbol('D', 2, 3)"),
    ("E2", "MatrixSymbol('E2', 2, 2)"),
    ("v", "MatrixSymbol('v', 3, 1)"),
    ("G", "MatrixSymbol('G', n, n)"),
    ("H", "MatrixSymbol('H', n, n)"),
    ("X", "MatrixSymbol('X', n, m)"),
    ("Y", "MatrixSymbol('Y', m, n)"),
];

/// The generator's `text`.
fn text(o: &Obj) -> Value {
    let pair = |(k, v): &(Obj, Obj)| Value::List(vec![text(k), text(v)]);
    match o {
        Obj::Expr(e) => Value::Str(encode(e)),
        Obj::Matrix(m) => Value::Str(encode_matrix(&m.borrow())),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(float_repr(*x)),
        Obj::Str(s) => Value::Str(format!("'{s}")),
        Obj::Tuple(t) => Value::List(t.iter().map(text).collect()),
        Obj::List(l) => Value::List(l.borrow().iter().map(text).collect()),
        Obj::Dict(d) => Value::List(d.borrow().iter().map(pair).collect()),
        Obj::Set(s) => {
            let mut v: Vec<Value> = s.iter().map(text).collect();
            v.sort_by_key(|v| format!("{v:?}"));
            Value::List(v)
        }
        Obj::Kind(k) => Value::Str(format!("kind {k}")),
        Obj::Entry(e) => {
            let name = e.target.rsplit('.').next().expect("a name");
            Value::Str(format!("class {name}"))
        }
        other => Value::Str(format!("{other:?}, which the oracle cannot encode")),
    }
}

/// The names of a vector's source: those of `imports`, `PRELUDE` and
/// `sources`, of `more`, and its own.
fn names_of(v: &Vector, sources: &[(&str, &str)], more: &[(&str, Obj)]) -> PyDict<String, Obj> {
    let mut names: PyDict<String, Obj> = PyDict::new();
    for path in v.params["imports"].as_array().into_iter().flatten() {
        let path = path.as_str().expect("a path");
        let name = path.rsplit('.').next().expect("a name");
        let is_class = name.starts_with(char::is_uppercase);
        names.insert(name.to_string(), dispatch::object(path, is_class));
    }
    for (name, source) in PRELUDE.iter().chain(sources) {
        let value = value(source, &names);
        names.insert(name.to_string(), value);
    }
    for (name, value) in more {
        names.insert(name.to_string(), value.clone());
    }
    for pair in v.params["names"].as_array().expect("names") {
        let value = value(pair[1].as_str().expect("a source"), &names);
        names.insert(pair[0].as_str().expect("a name").to_string(), value);
    }
    names
}

fn value(source: &str, names: &PyDict<String, Obj>) -> Obj {
    parse_expr_with(source, Some(names.clone()), &[], None, true)
}

/// The answer to a vector, with the names of `sources` and `more` after those
/// of `PRELUDE`.
pub fn answer(v: &Vector, sources: &[(&str, &str)], more: &[(&str, Obj)]) -> Value {
    let names = names_of(v, sources, more);
    if v.op == "dotprodsimp" {
        // (in `with dotprodsimp(True)`)
        return with_dotprodsimp(Some(true), || text(&value(v.str(0), &names)));
    }
    let o = value(v.str(0), &names);
    let printed = || obj_from_py(&o);
    match v.op.as_str() {
        "eval" => text(&o),
        "str" => Value::Str(sstr_obj(&printed(), StrSettings::default())),
        "print" => Value::List(vec![
            Value::Str(sstr_obj(&printed(), StrSettings::default())),
            Value::Str(srepr_obj(&printed(), ReprSettings::default())),
            Value::Str(latex_obj(&printed(), LatexSettings::default())),
        ]),
        _ => v.unknown_op(),
    }
}
