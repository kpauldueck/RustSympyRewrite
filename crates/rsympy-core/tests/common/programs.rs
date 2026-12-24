//! The vectors that are Python expressions: those of
//! `oracle/gen_diff_stats_c.py` and the generators that use its machinery.

use std::cell::RefCell;

use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, dispatch, parse_expr_with};
use rsympy_core::py::PyDict;
use rsympy_core::testing::{encode, encode_matrix};
use rsympy_core::{Expr, basic, symbol};
use serde_json::Value as Json;

use crate::common::{Value, run_partial};

/// `e` with a Symbol for each Dummy.
fn named(e: &Expr) -> Expr {
    let mut rule = PyDict::new();
    for d in e.atoms_where(Expr::is_Dummy) {
        let name = format!("{}_dummy", d.name().expect("a Dummy has a name"));
        rule.insert(d, symbol::symbol(&name));
    }
    basic::xreplace(e, &rule)
}

/// `plain(v)` in the generator.
pub fn plain(o: &Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Str(encode(&named(e))),
        Obj::Matrix(m) => Value::Str(encode_matrix(&m.borrow())),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(float_repr(*x)),
        Obj::Str(s) => Value::Str(format!("'{s}")),
        Obj::Tuple(t) => Value::List(t.iter().map(plain).collect()),
        Obj::List(l) => Value::List(l.borrow().iter().map(plain).collect()),
        Obj::Dict(d) => {
            let pair = |(k, v): &(Obj, Obj)| Value::List(vec![plain(k), plain(v)]);
            Value::List(d.borrow().iter().map(pair).collect())
        }
        Obj::Set(s) => {
            let mut v: Vec<Value> = s.iter().map(plain).collect();
            v.sort_by_key(|v| match v {
                Value::Str(s) => s.clone(),
                v => format!("{v:?}"),
            });
            Value::List(v)
        }
        Obj::Entry(c) => Value::Str(format!(
            "'{}",
            c.target.rsplit('.').next().unwrap_or_default()
        )),
        Obj::Elem(e) => {
            let text = format!("{o:?}");
            let text = text.strip_suffix(&format!(" in {:?}", e.0));
            Value::Str(format!("'{}", text.expect("written so")))
        }
        Obj::Domain(d) => Value::Str(format!("'{}", d.name())),
        other => Value::Str(format!("{other:?}, which the oracle cannot encode")),
    }
}

/// The identifiers in `source`, outside its strings.
fn identifiers(source: &str) -> impl Iterator<Item = &str> {
    let code = source.split('\'').step_by(2);
    code.flat_map(|t| t.split(|c: char| !c.is_alphanumeric() && c != '_'))
}

/// Adds to `names` what `source` refers to: classes and functions by their
/// path, variables by their expression.
pub fn define(source: &str, table: &Json, names: &mut PyDict<String, Obj>) {
    for id in identifiers(source) {
        if names.contains_key(id) {
            continue;
        }
        if let Some(def) = table["setup"][id].as_str() {
            define(def, table, names);
            let value = eval(def, names);
            names.insert(id.to_string(), value);
        } else if let Some(path) = table["names"][id][0].as_str() {
            let is_class = table["names"][id][1] == true;
            names.insert(id.to_string(), dispatch::object(path, is_class));
        }
    }
}

fn eval(source: &str, names: &PyDict<String, Obj>) -> Obj {
    parse_expr_with(source, Some(names.clone()), &[], None, true)
}

/// Replays the vectors of an area whose operation is `eval`.
pub fn run(area: &str, not_ported: usize) {
    let table = RefCell::new(Json::Null);
    run_partial(area, not_ported, |v| match v.op.as_str() {
        "names" => {
            *table.borrow_mut() = v.params.clone();
            Value::None
        }
        "eval" => {
            let mut names = PyDict::new();
            define(v.str(0), &table.borrow(), &mut names);
            plain(&eval(v.str(0), &names))
        }
        _ => v.unknown_op(),
    });
}
