//! Differential tests against Python and SymPy: replays
//! `oracle/diff/core_pyrun.json` (Python functions and classes, run by
//! `parsing::pyrun`; see `oracle/gen_diff_pyrun.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::pyrun::{Native, PyObj, function};
use rsympy_core::parsing::{Obj, dispatch, namespace};
use rsympy_core::py::repr_str;
use rsympy_core::testing::{encode, parse};

/// `NAMES` in the generator.
fn names() -> Vec<(String, Obj)> {
    let symbol = |n: &str| Obj::Expr(parse(&format!("Symbol('{n}')")));
    let native = |module, name| Native::named(module, name).expect("a decorator");
    let mut names = vec![
        ("x".to_string(), symbol("x")),
        ("y".to_string(), symbol("y")),
        (
            "fn".to_string(),
            dispatch::call(
                &dispatch::object("sympy.core.function.Function", true),
                vec![Obj::str("f")],
                vec![],
            ),
        ),
        (
            "cached_property".to_string(),
            native("sympy.core.cache", "cached_property"),
        ),
        (
            "call_highest_priority".to_string(),
            native("sympy.core.decorators", "call_highest_priority"),
        ),
    ];
    for name in
        "Symbol Function Expr Basic Integer Abs Add sin cos Matrix ImmutableMatrix Subs S sympify refine sstr srepr \
         QQ ZZ RR CC QQ_I ZZ_I I sqrt Poly roots"
            .split(' ')
    {
        let o = namespace::default_global_obj(name).expect("a name of SymPy");
        names.push((name.to_string(), o));
    }
    for (module, defined, is_class) in [
        ("sympy.core.operations", "LatticeOp AssocOp", true),
        (
            "sympy.multipledispatch.conflict",
            "ambiguous consistent ordering super_signature supercedes",
            false,
        ),
        ("sympy.polys.puiseux", "puiseux_ring", false),
        ("sympy.polys.orderings", "monomial_key", false),
        ("sympy.polys.orderings", "ProductOrder", true),
        ("sympy.polys.densetools", "dmp_lift", false),
        (
            "sympy.polys.densebasic",
            "dup_apply_pairs dmp_apply_pairs",
            false,
        ),
        (
            "sympy.ntheory.continued_fraction",
            "continued_fraction_reduce",
            false,
        ),
        (
            "sympy.polys.ring_series",
            "rs_mul rs_square rs_pow rs_trunc rs_series_inversion rs_nth_root rs_exp rs_log \
             rs_sin rs_cos rs_tan rs_atan rs_is_puiseux",
            false,
        ),
    ] {
        for name in defined.split(' ') {
            let o = dispatch::object(&format!("{module}.{name}"), is_class);
            names.push((name.to_string(), o));
        }
    }
    names
}

/// The generator's `value` and, for a set, `result`.
fn value(o: &Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(float_repr(*x)),
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(t) => Value::Tuple(t.iter().map(value).collect()),
        Obj::List(l) => Value::List(l.borrow().iter().map(value).collect()),
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (value(k), value(v)))
                .collect(),
        ),
        Obj::Set(v) => {
            let mut items: Vec<String> = v
                .iter()
                .map(|o| match o {
                    Obj::Expr(e) => format!("{{'expr': {}}}", repr_str(&encode(e))),
                    Obj::Int(i) => format!("{{'int': '{i}'}}"),
                    o => panic!("a set of {o:?}"),
                })
                .collect();
            items.sort();
            Value::Str(format!("set {}", items.join("; ")))
        }
        Obj::Run(p) if matches!(&**p, PyObj::Class(_)) => panic!("a class as the answer"),
        other => panic!("{other:?}, which the oracle cannot encode"),
    }
}

/// The value of `f()`, for the body of `f` and the names it sees.
fn run(body: &str, names: Vec<(String, Obj)>) -> Value {
    let lines: Vec<String> = (body.split('\n'))
        .map(|line| format!("    {line}"))
        .collect();
    let f = function(&format!("def f():\n{}", lines.join("\n")), names);
    value(&dispatch::call(&Obj::Lambda(f), vec![], vec![]))
}

#[test]
fn python_code_matches_python() {
    run_partial("pyrun", 4, |v| match v.op.as_str() {
        "run" => run(v.str(0), names()),
        _ => v.unknown_op(),
    });
}

/// `MORE` in `oracle/gen_diff_pycode.py`: the module of a name.
fn printer_module(name: &str) -> Option<&'static str> {
    Some(match name {
        "CodePrinter" => "sympy.printing.codeprinter",
        "PythonCodePrinter" | "MpmathPrinter" | "SymPyPrinter" | "CmathPrinter" => {
            "sympy.printing.pycode"
        }
        "NumPyPrinter" | "SciPyPrinter" | "CuPyPrinter" | "JaxPrinter" => "sympy.printing.numpy",
        "LambdaPrinter" | "NumExprPrinter" | "IntervalPrinter" | "lambdarepr" => {
            "sympy.printing.lambdarepr"
        }
        "OctaveCodePrinter" => "sympy.printing.octave",
        "JuliaCodePrinter" => "sympy.printing.julia",
        "MapleCodePrinter" => "sympy.printing.maple",
        "MCodePrinter" => "sympy.printing.mathematica",
        "latex" => "sympy.printing.latex",
        "split_super_sub" | "requires_partial" => "sympy.printing.conventions",
        _ => return None,
    })
}

/// What the names of `body` stand for in `oracle/gen_diff_pycode.py`.
fn printer_names(body: &str) -> Vec<(String, Obj)> {
    let words = body.split(|c: char| !c.is_alphanumeric() && c != '_');
    let words: std::collections::BTreeSet<&str> = words.collect();
    let object = |name: &str| {
        if let Some(types) = name.strip_prefix("CALL_") {
            let types: Vec<String> = types.split('_').map(|t| format!("builtins.{t}")).collect();
            let text = format!("Callable_({})", types.join(", "));
            return Some(rsympy_core::testing::parse_object(&text));
        }
        if let Some(module) = printer_module(name) {
            let class = name.ends_with("Printer");
            return Some(dispatch::object(&format!("{module}.{name}"), class));
        }
        namespace::default_global_obj(name)
    };
    words
        .into_iter()
        .filter_map(|name| Some((name.to_string(), object(name)?)))
        .collect()
}

/// The printers of Python and of the languages of mathematics (see
/// `oracle/gen_diff_pycode.py`).
#[test]
fn printers_match_sympy() {
    run_partial("pycode", 0, |v| match v.op.as_str() {
        "run" => run(v.str(0), printer_names(v.str(0))),
        _ => v.unknown_op(),
    });
}
