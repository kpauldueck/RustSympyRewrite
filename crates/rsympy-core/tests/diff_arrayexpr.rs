//! Differential tests against SymPy: replays `oracle/diff/core_arrayexpr.json`
//! (`sympy.tensor.array.expressions`; see `oracle/gen_diff_arrayexpr.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::Expr;
use rsympy_core::matrices::expressions::{others::matrix_symbol, special::identity};
use rsympy_core::parsing::{Obj, dispatch, parse_expr_with};
use rsympy_core::printing::latex::{LatexSettings, latex_with};
use rsympy_core::printing::pretty::{PrettySettings, pretty};
use rsympy_core::printing::{self, repr::srepr};
use rsympy_core::py::PyDict;
use rsympy_core::symbol::{str_, symbol};
use rsympy_core::tensor::array::expressions::array_symbol;
use rsympy_core::testing::encode;

/// `LOCALS` in the generator.
fn locals() -> PyDict<String, Obj> {
    let mut d = PyDict::new();
    let mut set = |name: &str, o: Obj| {
        d.insert(name.to_string(), o);
    };
    let k = symbol("k");
    let one = Expr::integer(1);
    for name in ["k", "i", "j", "l", "p", "q"] {
        set(name, Obj::Expr(symbol(name)));
    }
    for name in ["A", "B", "C", "M", "N"] {
        set(name, Obj::Expr(matrix_symbol(&str_(name), &k, &k)));
    }
    for name in ["a", "b", "c", "x", "y"] {
        set(name, Obj::Expr(matrix_symbol(&str_(name), &k, &one)));
    }
    set("I_", Obj::Expr(identity(&k)));
    set("I1", Obj::Expr(identity(&one)));
    let shape = vec![k.clone(), k.clone(), k.clone()];
    set("T", Obj::Expr(array_symbol(&symbol("T"), shape)));
    let shape = vec![Expr::integer(2), Expr::integer(3)];
    set("U", Obj::Expr(array_symbol(&symbol("U"), shape)));
    for (module, names) in [
        (
            "array_expressions",
            "ArraySymbol ArrayElement ZeroArray OneArray ArrayTensorProduct ArrayAdd \
             PermuteDims ArrayDiagonal ArrayContraction ArrayElementwiseApplyFunc Reshape \
             _array_tensor_product _array_add _array_contraction _array_diagonal _permute_dims \
             nest_permutation _EditArrayContraction _ArgE _IndPos",
        ),
        (
            "from_array_to_matrix",
            "convert_array_to_matrix _remove_trivial_dims _array2matrix",
        ),
        ("from_matrix_to_array", "convert_matrix_to_array"),
        ("from_array_to_indexed", "convert_array_to_indexed"),
        ("from_indexed_to_array", "convert_indexed_to_array"),
        ("arrayexpr_derivatives", "array_derive"),
    ] {
        for name in names.split_whitespace() {
            let path = format!("sympy.tensor.array.expressions.{module}.{name}");
            let is_type = name.trim_start_matches('_').starts_with(char::is_uppercase);
            set(name, dispatch::object(&path, is_type));
        }
    }
    set(
        "Flatten",
        dispatch::object("sympy.tensor.array.arrayop.Flatten", true),
    );
    d
}

/// `show` in the generator.
fn show(o: &Obj) -> String {
    let join = |v: &[Obj]| v.iter().map(show).collect::<Vec<_>>().join(", ");
    match o {
        Obj::Expr(e) => encode(e),
        Obj::Str(s) => format!("'{s}'"),
        Obj::List(l) => format!("[{}]", join(&l.borrow())),
        Obj::Tuple(t) => format!("({})", join(t)),
        o => format!("{o:?}"),
    }
}

/// The Dummies numbered as they come, and the short names of the classes.
fn plain(text: &str) -> String {
    let mut seen: Vec<String> = Vec::new();
    let mut parts = text.split("dummy_index=");
    let mut out = parts.next().expect("a part").to_string();
    for part in parts {
        let end = part
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(part.len());
        let n = part[..end].to_string();
        let i = seen.iter().position(|s| *s == n).unwrap_or(seen.len());
        if i == seen.len() {
            seen.push(n);
        }
        out.push_str(&format!("dummy_index={i}{}", &part[end..]));
    }
    // (`module.Class(`: the generator writes `Class(`)
    let mut short = String::new();
    for word in out.split_inclusive(['(', ' ', ')', ',', '[']) {
        match word.strip_prefix("sympy.") {
            Some(w) => short.push_str(w.rsplit('.').next().expect("a name")),
            None => short.push_str(word),
        }
    }
    short
}

/// `PRINTERS` in the generator.
fn printed(how: &str, e: &Expr) -> String {
    let latex = |mode: &str, delim: &str, mat_str: Option<&str>| {
        let settings = LatexSettings {
            mode: mode.into(),
            mat_delim: delim.into(),
            mat_str: mat_str.map(Into::into),
            ..Default::default()
        };
        latex_with(e, settings)
    };
    let pretty = |unicode: bool| {
        let settings = PrettySettings {
            use_unicode: Some(unicode),
            ..Default::default()
        };
        pretty(&printing::Obj::Expr(e.clone()), settings)
    };
    match how {
        "latex" => latex("plain", "[", None),
        "latex inline" => latex("inline", "[", None),
        "latex (" => latex("plain", "(", None),
        "latex array" => latex("plain", "[", Some("array")),
        "pretty" => pretty(false),
        "pretty unicode" => pretty(true),
        _ => srepr(e),
    }
}

#[test]
fn array_expressions_match_sympy() {
    run_partial("arrayexpr", 6, |v| match v.op.as_str() {
        "eval" => Value::Str(plain(&show(&parse_expr_with(
            v.str(0),
            Some(locals()),
            &[],
            None,
            true,
        )))),
        "print" => {
            let o = parse_expr_with(v.str(1), Some(locals()), &[], None, true);
            let Obj::Expr(e) = o else {
                panic!("no expression")
            };
            Value::Str(printed(v.str(0), &e))
        }
        _ => v.unknown_op(),
    });
}
