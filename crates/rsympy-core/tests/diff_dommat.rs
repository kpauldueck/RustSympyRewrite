//! Differential tests against SymPy: replays
//! `oracle/diff/core_dommat.json` (`sympy.polys.matrices` and what
//! `sympy.matrices` computes with polynomials; see
//! `oracle/gen_diff_dommat.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::parsing::domainmatrix::{self, MatrixObj, Wrapper};
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::{Obj, dispatch, parse_expr_with};
use rsympy_core::polys::matrices::Fmt;
use rsympy_core::py::PyDict;
use rsympy_core::testing::{encode, encode_matrix, encode_obj};

/// `PRELUDE` in the generator.
const PRELUDE: [(&str, &str); 7] = [
    ("x", "Symbol('x')"),
    ("y", "Symbol('y')"),
    ("z", "Symbol('z')"),
    ("r", "Symbol('r', real=True)"),
    ("p", "Symbol('p', positive=True)"),
    ("n", "Symbol('n', integer=True, positive=True)"),
    ("t", "Symbol('t')"),
];

/// `HIDDEN` in the generator: name, target, whether it is a class.
const HIDDEN: [(&str, &str, bool); 13] = [
    (
        "DomainMatrix",
        "sympy.polys.matrices.domainmatrix.DomainMatrix",
        true,
    ),
    ("DDM", "sympy.polys.matrices.ddm.DDM", true),
    ("SDM", "sympy.polys.matrices.sdm.SDM", true),
    ("linear", "sympy.polys.matrices.linsolve._linsolve", false),
    (
        "snf",
        "sympy.polys.matrices.normalforms.smith_normal_form",
        false,
    ),
    (
        "snd",
        "sympy.polys.matrices.normalforms.smith_normal_decomp",
        false,
    ),
    (
        "is_snf",
        "sympy.polys.matrices.normalforms.is_smith_normal_form",
        false,
    ),
    (
        "invf",
        "sympy.polys.matrices.normalforms.invariant_factors",
        false,
    ),
    (
        "hnf",
        "sympy.polys.matrices.normalforms.hermite_normal_form",
        false,
    ),
    (
        "msnf",
        "sympy.matrices.normalforms.smith_normal_form",
        false,
    ),
    (
        "msnd",
        "sympy.matrices.normalforms.smith_normal_decomp",
        false,
    ),
    (
        "minvf",
        "sympy.matrices.normalforms.invariant_factors",
        false,
    ),
    (
        "mhnf",
        "sympy.matrices.normalforms.hermite_normal_form",
        false,
    ),
];

/// A matrix over EXRAW, whose text in the oracle depends on its entries.
fn exraw(o: &MatrixObj) -> Value {
    let m = o.m.borrow();
    let kind = match (o.wrapper, m.fmt()) {
        (Wrapper::DomainMatrix, Fmt::Dense) => "DomainMatrix dense",
        (Wrapper::DomainMatrix, Fmt::Sparse) => "DomainMatrix sparse",
        (Wrapper::Raw, Fmt::Dense) => "DDM dense",
        (Wrapper::Raw, Fmt::Sparse) => "SDM sparse",
    };
    let int = |i: usize| Value::Int(rsympy_num::Int::from(i as i64));
    let mut items = m.to_sdm().items();
    items.sort_by_key(|(at, _)| *at);
    let items = items.into_iter().map(|((i, j), e)| {
        let e = rsympy_core::polys::domains::to_sympy(m.domain(), &e);
        Value::List(vec![Value::List(vec![int(i), int(j)]), text(&Obj::Expr(e))])
    });
    let (rows, cols) = m.shape();
    Value::List(vec![
        Value::Str(format!("EXRAW {kind}")),
        Value::List(vec![int(rows), int(cols)]),
        Value::List(items.collect()),
    ])
}

/// The generator's `text`.
fn text(o: &Obj) -> Value {
    let pair = |(k, v): &(Obj, Obj)| Value::List(vec![text(k), text(v)]);
    if let Some(m) = domainmatrix::as_matrix(o)
        && m.m.borrow().domain().is_exraw()
    {
        return exraw(m);
    }
    if domainmatrix::as_scalar(o).is_some_and(|s| s.domain.is_exraw()) {
        return Value::Str("an EXRAW scalar".into());
    }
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
        other => match encode_obj(other) {
            Some((class, t)) => Value::Str(format!("{class} {t}")),
            None => Value::Str(format!("{other:?}, which the oracle cannot encode")),
        },
    }
}

#[test]
fn dommat_matches_sympy() {
    run_partial("dommat", 4, |v| {
        let mut names: PyDict<String, Obj> = PyDict::new();
        for (name, target, class) in HIDDEN {
            names.insert(name.to_string(), dispatch::object(target, class));
        }
        let eval = |source: &str, names: &PyDict<String, Obj>| {
            parse_expr_with(source, Some(names.clone()), &[], None, true)
        };
        for (name, source) in PRELUDE {
            let value = eval(source, &names);
            names.insert(name.to_string(), value);
        }
        for pair in v.params["names"].as_array().expect("names") {
            let value = eval(pair[1].as_str().expect("a source"), &names);
            names.insert(pair[0].as_str().expect("a name").to_string(), value);
        }
        match v.op.as_str() {
            "eval" => text(&eval(v.str(0), &names)),
            _ => v.unknown_op(),
        }
    });
}
