//! Differential tests against SymPy: replays `oracle/diff/core_polys.json`
//! (`Poly`, the polytools functions, domains and rings; see
//! `oracle/gen_diff_polys.py`).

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
        "orthopolys.gegenbauer_poly",
        "orthopolys.spherical_bessel_fn",
        "appellseqs.bernoulli_poly",
        "appellseqs.bernoulli_c_poly",
        "appellseqs.genocchi_poly",
        "appellseqs.euler_poly",
        "appellseqs.andre_poly",
        "solvers.solve_lin_sys",
        "polyroots.root_factors",
        "numberfields.minpoly.minimal_polynomial",
        "numberfields.subfield.primitive_element",
        "constructor.construct_domain",
    ] {
        let name = path.rsplit_once('.').expect("a dot").1.to_string();
        d.insert(name, object(&format!("sympy.polys.{path}"), false));
    }
    d.insert(
        "f".to_string(),
        Obj::UndefFunction(undefined_function("f", &[])),
    );
    d
}

/// The generator's `show`.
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
        Obj::Entry(e)
            if e.target.starts_with("sympy.polys.polytools.")
                || e.target == "sympy.core.expr.Expr" =>
        {
            e.name.to_string()
        }
        // (a class, by its path)
        Obj::Entry(e) => e.target.to_string(),
        // (what a class holds that nothing is known of: not ported)
        Obj::Py(p) if p.class() == "builtins.object" => p.text(),
        o => match encode_obj(o) {
            Some((_, text)) => text,
            None => format!("{o:?}"),
        },
    }
}

#[test]
fn polys_match_sympy() {
    run_partial("polys", 112, |v| match v.op.as_str() {
        "eval" => {
            let o = parse_expr_with(v.str(0), Some(locals()), &[], None, true);
            Value::Str(with_sorted_terms(|| show(&o)))
        }
        _ => v.unknown_op(),
    });
}
