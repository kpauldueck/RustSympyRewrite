//! Differential tests against SymPy: replays `oracle/diff/core_ccode.json`
//! (the printers of C, C++, Fortran, Rust, R, GLSL and JavaScript, their
//! settings and objects; see `oracle/gen_diff_ccode.py`).

mod common;
#[allow(dead_code)]
#[path = "common/route.rs"]
mod route;

use common::{Value, run_partial};
use rsympy_core::parsing::pyrun::function;
use rsympy_core::parsing::{Obj, dispatch, namespace};
use rsympy_core::printing::obj_from_py;
use rsympy_core::testing::parse;

/// `NAMES` in the generator: the object called `name`.
fn named(name: &str) -> Option<Obj> {
    let symbol = |rest: &str| Some(Obj::Expr(parse(&format!("Symbol('{name}'{rest})"))));
    let module = match name {
        "x" | "y" | "z" => return symbol(""),
        "r" => return symbol(", real=True"),
        "n" | "m" => return symbol(", integer=True"),
        "p" | "q" => return symbol(", integer=True, positive=True"),
        "f" | "g" => {
            let class = dispatch::object("sympy.core.function.Function", true);
            return Some(dispatch::call(&class, vec![Obj::str(name)], vec![]));
        }
        "C89CodePrinter" | "C99CodePrinter" | "C11CodePrinter" | "get_math_macros" => "c",
        "CXX98CodePrinter" | "CXX11CodePrinter" | "CXX17CodePrinter" => "cxx",
        "FCodePrinter" => "fortran",
        "RustCodePrinter" => "rust",
        "RCodePrinter" | "rcode" => "rcode",
        "GLSLPrinter" | "glsl_code" => "glsl",
        "JavascriptCodePrinter" | "jscode" => "jscode",
        "ccode" | "cxxcode" | "fcode" | "rust_code" => "codeprinter",
        _ => return namespace::default_global_obj(name),
    };
    let is_class = name.ends_with("Printer");
    Some(dispatch::object(
        &format!("sympy.printing.{module}.{name}"),
        is_class,
    ))
}

/// The objects of the names in `source`.
fn names(source: &str) -> Vec<(String, Obj)> {
    let mut words: Vec<&str> = source
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        .filter(|w| w.starts_with(|c: char| !c.is_ascii_digit()))
        .collect();
    words.sort_unstable();
    words.dedup();
    let words = words.into_iter();
    words
        .filter_map(|w| Some((w.to_string(), named(w)?)))
        .collect()
}

/// The generator's `result`.
fn value(o: &Obj) -> Value {
    let all = |v: &[Obj]| v.iter().map(value).collect();
    match o {
        Obj::Set(v) | Obj::FrozenSet(v) => {
            let mut v = v.to_vec();
            v.sort_by_cached_key(|o| obj_from_py(o).to_string());
            Value::List(all(&v))
        }
        Obj::Tuple(v) => Value::Tuple(all(v)),
        Obj::List(v) => Value::List(all(&v.borrow())),
        Obj::Dict(d) => {
            let pairs = d.borrow();
            Value::Dict(pairs.iter().map(|(k, v)| (value(k), value(v))).collect())
        }
        o => route::to_value(o),
    }
}

#[test]
fn printers_of_c_and_its_like_match_sympy() {
    run_partial("ccode", 352, |v| match v.op.as_str() {
        "run" => {
            let lines: Vec<String> = (v.str(0).split('\n'))
                .map(|line| format!("    {line}"))
                .collect();
            let source = format!("def f_():\n{}", lines.join("\n"));
            let call = Obj::Lambda(function(&source, names(&source)));
            value(&dispatch::call(&call, vec![], vec![]))
        }
        _ => v.unknown_op(),
    });
}
