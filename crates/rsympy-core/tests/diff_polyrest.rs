//! Differential tests against SymPy: replays `oracle/diff/core_polyrest.json`
//! (Groebner bases, algebraic roots, `ratsimpmodprime`, quintics; see
//! `oracle/gen_diff_polyrest.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::functions::undefined_function;
use rsympy_core::parsing::dispatch::object;
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, parse_expr_with};
use rsympy_core::py::PyDict;
use rsympy_core::testing::{encode, encode_obj, parse, with_sorted_terms};

/// `LOCALS` in the generator.
fn locals() -> PyDict<String, Obj> {
    let mut d = PyDict::new();
    for name in ["x", "y", "z", "t", "a", "b"] {
        d.insert(
            name.to_string(),
            Obj::Expr(parse(&format!("Symbol('{name}')"))),
        );
    }
    for (name, facts) in [
        ("A", "commutative=False"),
        ("B", "commutative=False"),
        ("p", "positive=True"),
    ] {
        d.insert(
            name.to_string(),
            Obj::Expr(parse(&format!("Symbol('{name}', {facts})"))),
        );
    }
    for path in [
        "simplify.ratsimp.ratsimpmodprime",
        "polys.numberfields.minpoly.minimal_polynomial",
        "polys.polytools.to_rational_coeffs",
        "polys.polyroots.roots_quintic",
        "polys.polyroots.roots_cyclotomic",
        "polys.polyroots.preprocess_roots",
        "polys.rootoftools.rootof",
    ] {
        let name = path.rsplit_once('.').expect("a dot").1.to_string();
        d.insert(name, object(&format!("sympy.{path}"), false));
    }
    d.insert(
        "f".to_string(),
        Obj::UndefFunction(undefined_function("f", &[])),
    );
    d
}

/// `show` of oracle/gen_diff_polys.py.
fn show(o: &Obj) -> String {
    let all = |v: &[Obj]| v.iter().map(|x| show(x) + ", ").collect::<String>();
    match o {
        Obj::None => "None".into(),
        Obj::Bool(true) => "True".into(),
        Obj::Bool(false) => "False".into(),
        Obj::Int(n) => n.to_string(),
        Obj::Float(x) => float_repr(*x),
        Obj::Str(s) => format!("str {s}"),
        Obj::Tuple(v) => format!("({})", all(v)),
        Obj::List(v) => format!("[{}]", all(&v.borrow())),
        Obj::Dict(d) => {
            let items: String = (d.borrow().iter())
                .map(|(k, v)| format!("{}: {}, ", show(k), show(v)))
                .collect();
            format!("{{{items}}}")
        }
        Obj::Expr(e) => encode(e),
        Obj::Entry(e) if e.target.starts_with("sympy.polys.polytools.") => e.name.to_string(),
        o => match encode_obj(o) {
            Some((_, text)) => text,
            None => format!("{o:?}"),
        },
    }
}

#[test]
fn polyrest_matches_sympy() {
    run_partial("polyrest", 0, |v| match v.op.as_str() {
        "eval" => {
            let o = parse_expr_with(v.str(0), Some(locals()), &[], None, true);
            Value::Str(with_sorted_terms(|| show(&o)))
        }
        _ => v.unknown_op(),
    });
}
