//! Differential tests against SymPy: replays
//! `oracle/diff/core_factors.json` (`DFT`, the factorizations, `MatrixSolve`
//! and the known facts of assumptions; see `oracle/gen_diff_factors.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, dispatch, parse_expr_with};
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::obj_from_py;
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use rsympy_core::py::PyDict;
use rsympy_core::testing::{encode, encode_matrix};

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

/// `NAMES` in the generator.
const NAMES: [(&str, &str); 7] = [
    ("sympy.matrices.expressions.fourier", "DFT IDFT"),
    (
        "sympy.matrices.expressions.factorizations",
        "Factorization LofLU UofLU LofCholesky UofCholesky QofQR RofQR EigenVectors EigenValues \
         UofSVD SofSVD VofSVD lu qr eig svd",
    ),
    ("sympy.codegen.matrix_nodes", "MatrixSolve"),
    (
        "sympy.assumptions.assume",
        "UndefinedPredicate AppliedPredicate",
    ),
    ("sympy.assumptions.wrapper", "AssumptionsWrapper"),
    (
        "sympy.assumptions.facts",
        "get_known_facts get_number_facts get_matrix_facts get_known_facts_keys single_fact_lookup \
         ask_full_inference generate_known_facts_dict",
    ),
    ("sympy.assumptions.ask_generated", "get_known_facts_dict"),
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

#[test]
fn factors_match_sympy() {
    run_partial("factors", 24, |v| {
        let mut names: PyDict<String, Obj> = PyDict::new();
        let eval = |source: &str, names: &PyDict<String, Obj>| {
            parse_expr_with(source, Some(names.clone()), &[], None, true)
        };
        for (name, source) in PRELUDE {
            let value = eval(source, &names);
            names.insert(name.to_string(), value);
        }
        for (module, all) in NAMES {
            for name in all.split_whitespace() {
                let is_class = name.starts_with(char::is_uppercase);
                let o = dispatch::object(&format!("{module}.{name}"), is_class);
                names.insert(name.to_string(), o);
            }
        }
        for pair in v.params["names"].as_array().expect("names") {
            let value = eval(pair[1].as_str().expect("a source"), &names);
            names.insert(pair[0].as_str().expect("a name").to_string(), value);
        }
        let o = eval(v.str(0), &names);
        let printed = || obj_from_py(&o);
        match v.op.as_str() {
            "eval" => text(&o),
            "print" => Value::List(vec![
                Value::Str(sstr_obj(&printed(), StrSettings::default())),
                Value::Str(srepr_obj(&printed(), ReprSettings::default())),
                Value::Str(latex_obj(&printed(), LatexSettings::default())),
            ]),
            _ => v.unknown_op(),
        }
    });
}
