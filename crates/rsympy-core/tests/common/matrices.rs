//! What the vectors of `gen_diff_matrices.py` and `gen_diff_matsimp.py` have
//! in common: Python source, evaluated with the names of `PRELUDE`.

use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, parse_expr_with};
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
pub fn text(o: &Obj) -> Value {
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

/// The value of a vector's source, with `more` names.
pub fn eval(v: &Vector, more: &[(&str, Obj)]) -> Obj {
    let mut names: PyDict<String, Obj> = PyDict::new();
    let eval = |source: &str, names: &PyDict<String, Obj>| {
        parse_expr_with(source, Some(names.clone()), &[], None, true)
    };
    for (name, source) in PRELUDE {
        let value = eval(source, &names);
        names.insert(name.to_string(), value);
    }
    for (name, value) in more {
        names.insert(name.to_string(), value.clone());
    }
    for pair in v.params["names"].as_array().expect("names") {
        let value = eval(pair[1].as_str().expect("a source"), &names);
        names.insert(pair[0].as_str().expect("a name").to_string(), value);
    }
    eval(v.str(0), &names)
}
