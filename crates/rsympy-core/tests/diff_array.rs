//! Differential tests against SymPy: replays `oracle/diff/core_array.json`
//! (`sympy.tensor.array`; see `oracle/gen_diff_array.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::Expr;
use rsympy_core::functions::undefined_function;
use rsympy_core::parsing::{Obj, parse_expr_with};
use rsympy_core::py::PyDict;
use rsympy_core::tensor::array::{NDimArray, is_array};
use rsympy_core::testing::{encode, parse};

/// `LOCALS` in the generator.
fn locals() -> PyDict<String, Obj> {
    let mut d = PyDict::new();
    for name in ["x", "y", "z", "i", "j"] {
        d.insert(
            name.to_string(),
            Obj::Expr(rsympy_core::symbol::symbol(name)),
        );
    }
    let n = parse("Symbol('n', integer=True, positive=True)");
    d.insert("n".to_string(), Obj::Expr(n));
    d.insert(
        "f".to_string(),
        Obj::UndefFunction(undefined_function("f", &[])),
    );
    d.insert(
        "ArrayComprehension".to_string(),
        rsympy_core::parsing::dispatch::object(
            "sympy.tensor.array.array_comprehension.ArrayComprehension",
            true,
        ),
    );
    // (the namespace has them as `_PrintFunction`s)
    for name in ["latex", "pretty", "srepr", "sstr"] {
        let f = rsympy_core::parsing::dispatch::object(
            match name {
                "latex" => "sympy.latex",
                "pretty" => "sympy.pretty",
                "srepr" => "sympy.srepr",
                _ => "sympy.sstr",
            },
            true,
        );
        d.insert(name.to_string(), f);
    }
    d
}

fn has_array(e: &Expr) -> bool {
    is_array(e) || e.args().iter().any(has_array)
}

fn join(v: &[Obj]) -> String {
    v.iter().map(show).collect::<Vec<_>>().join(", ")
}

/// `show` in the generator.
fn show(o: &Obj) -> String {
    if let Some(a) = NDimArray::of(o) {
        let shape = a.shape();
        return format!(
            "{}([{}], [{}])",
            a.class().name(),
            join(&a.values()),
            join(shape)
        );
    }
    match o {
        Obj::Expr(e) if has_array(e) || e.class_name() == "ArrayComprehension" => {
            format!("{} {e}", e.class_name())
        }
        Obj::Expr(e) => encode(e),
        Obj::Str(s) => format!("'{s}'"),
        Obj::List(l) => format!("[{}]", join(&l.borrow())),
        Obj::Tuple(t) => format!("({})", join(t)),
        Obj::Set(s) => {
            let mut v: Vec<String> = s.iter().map(show).collect();
            v.sort();
            format!("{{{}}}", v.join(", "))
        }
        o => format!("{o:?}"),
    }
}

#[test]
fn arrays_match_sympy() {
    run_partial("array", 3, |v| match v.op.as_str() {
        "eval" => Value::Str(show(&parse_expr_with(
            v.str(0),
            Some(locals()),
            &[],
            None,
            true,
        ))),
        _ => v.unknown_op(),
    });
}
