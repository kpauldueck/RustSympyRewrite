//! Vectors that are a piece of Python (op `eval` of
//! `oracle/pycode.py`), run through the Python evaluator.

use rsympy_core::parsing::{Obj, parse_expr_with};
use rsympy_core::parsing::{dispatch, namespace, pyrun};
use rsympy_core::py::PyDict;

use crate::common::{Value, Vector};

fn text(o: &Obj) -> String {
    let str = dispatch::object("builtins.str", true);
    match dispatch::call(&str, vec![o.clone()], vec![]) {
        Obj::Str(t) => t.to_string(),
        o => panic!("str() gave {o:?}"),
    }
}

/// The generator's `result`: `str(o)` where that is what was recorded.
fn value(o: &Obj, expected: &Value) -> Value {
    let all = |v: &[Obj]| -> Vec<Value> {
        let of = |i: usize| match expected {
            Value::Tuple(w) | Value::List(w) => w.get(i).unwrap_or(&Value::None),
            _ => &Value::None,
        };
        v.iter().enumerate().map(|(i, x)| value(x, of(i))).collect()
    };
    match o {
        Obj::Tuple(v) => Value::Tuple(all(v)),
        Obj::List(v) => Value::List(all(&v.borrow())),
        Obj::Str(t) => Value::Str(t.to_string()),
        Obj::Set(v) | Obj::FrozenSet(v) => {
            let mut v: Vec<String> = v.iter().map(text).collect();
            v.sort();
            Value::Str(format!("set {}", v.join("; ")))
        }
        o if matches!(expected, Value::Str(_)) => Value::Str(text(o)),
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        o => Value::Str(text(o)),
    }
}

/// The same for code with functions or comprehensions, which the
/// interpreter runs.
fn with_functions(code: &str, names: &PyDict<String, Obj>) -> Obj {
    let mut captured: Vec<(String, Obj)> =
        names.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    // (`from sympy import *`)
    let words = code.split(|c: char| !c.is_alphanumeric() && c != '_');
    for word in words.filter(|w| w.starts_with(char::is_alphabetic)) {
        if !captured.iter().any(|(k, _)| k == word)
            && let Some(e) = namespace::default_global(word)
        {
            captured.push((word.to_string(), Obj::from_entry(e)));
        }
    }
    let f = pyrun::function(&format!("lambda: {code}"), captured);
    pyrun::call(&f, vec![], vec![])
}

/// What the vector's code gives, with the names of its parameters `use` and
/// `let`.
pub fn eval(v: &Vector) -> Value {
    let mut names = PyDict::new();
    for n in ["x", "y", "z", "a", "b", "c", "t"] {
        let e = rsympy_core::symbol::symbol(n);
        names.insert(n.to_string(), Obj::Expr(e));
    }
    for (name, path) in v.params["use"].as_object().into_iter().flatten() {
        let path = path.as_str().expect("a path");
        let class = path
            .rsplit('.')
            .next()
            .is_some_and(|n| n.starts_with(char::is_uppercase));
        names.insert(name.clone(), dispatch::object(path, class));
    }
    let run = |code: &str, names: &PyDict<String, Obj>| {
        if code.contains("lambda") || code.contains(" for ") {
            return with_functions(code, names);
        }
        parse_expr_with(code, Some(names.clone()), &[], None, true)
    };
    for pair in v.params["let"].as_array().into_iter().flatten() {
        let [name, code] = [0, 1].map(|i| pair[i].as_str().expect("a str"));
        let made = run(code, &names);
        names.insert(name.to_string(), made);
    }
    value(&run(v.str(0), &names), &v.expected())
}
