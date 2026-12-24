//! Differential tests against SymPy: replays
//! `oracle/diff/core_lambdify.json` (`sympy.utilities.lambdify`, its source
//! texts and what they give; see `oracle/gen_diff_lambdify.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::parsing::pyrepr::float_repr;
use rsympy_core::parsing::pyrun::function;
use rsympy_core::parsing::{Obj, dispatch, namespace};
use rsympy_core::printing::str::sstr;
use rsympy_core::testing::parse;
use rsympy_core::{Expr, ctx};

/// `AT` in the generator.
const AT: &str = "def at(f, *args):
    try:
        return f(*args)
    except Exception as e:
        return type(e).__name__
";

/// The generator's `names`.
fn name(name: &str) -> Option<Obj> {
    let lambdify = |n: &str| format!("sympy.utilities.lambdify.{n}");
    Some(match name {
        "x" | "y" | "z" => Obj::Expr(parse(&format!("Symbol('{name}')"))),
        "f" | "g" => Obj::UndefFunction(namespace::function_class(name)),
        "at" => Obj::Lambda(function(AT, vec![])),
        "math" | "cmath" | "mpmath" => dispatch::object(name, false),
        "inspect_getsource" => dispatch::object("inspect.getsource", false),
        "implemented_function" | "lambdastr" => dispatch::object(&lambdify(name), false),
        "_EvaluatorPrinter" | "_TensorflowEvaluatorPrinter" => {
            dispatch::object(&lambdify(name), true)
        }
        "NumExprPrinter" | "LambdaPrinter" => {
            dispatch::object(&format!("sympy.printing.lambdarepr.{name}"), true)
        }
        "expm1" | "log1p" | "log2" | "log10" | "exp2" | "hypot" | "fma" | "Sqrt" | "Cbrt" => {
            dispatch::object(&format!("sympy.codegen.cfunctions.{name}"), true)
        }
        n => return namespace::default_global_obj(n),
    })
}

/// The generator's `plain` and `value`.
fn value(o: &Obj) -> Value {
    let field = |name: &str| ints(&dispatch::attribute(o, name));
    match o {
        Obj::Expr(e) if e.preorder().iter().any(implemented) => {
            Value::Str(format!("expr {}", sstr(e)))
        }
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(float_repr(*x)),
        Obj::Complex(re, im) => {
            Value::Str(format!("complex {} {}", float_repr(*re), float_repr(*im)))
        }
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(t) => Value::Tuple(t.iter().map(value).collect()),
        Obj::List(l) => Value::List(l.borrow().iter().map(value).collect()),
        Obj::Inst(i) if i.path() == "mpmath.ctx_mp_python.mpf" => {
            Value::Str(format!("mpf {}", field("_mpf_")))
        }
        Obj::Inst(i) if i.path() == "mpmath.ctx_mp_python.mpc" => {
            Value::Str(format!("mpc {}", field("_mpc_")))
        }
        Obj::Entry(e) if e.target.starts_with("mpmath.") => {
            Value::Str(format!("constant {}", e.name))
        }
        Obj::UndefFunction(_) => Value::Str("object UndefinedFunction".to_string()),
        Obj::Lambda(_) => Value::Str("function".to_string()),
        other => Value::Str(format!("{other:?}")),
    }
}

/// Whether a function has an `_imp_`.
fn implemented(e: &Expr) -> bool {
    e.undef_data().is_some_and(|u| u.imp.is_some())
}

/// `str` of a tuple of ints and such tuples.
fn ints(o: &Obj) -> String {
    match o {
        Obj::Tuple(t) => {
            let all: Vec<String> = t.iter().map(ints).collect();
            format!("({})", all.join(", "))
        }
        Obj::Int(i) => i.to_string(),
        o => format!("{o:?}"),
    }
}

#[test]
fn lambdify_matches_sympy() {
    run_partial("lambdify", 57, |v| match v.op.as_str() {
        "run" => {
            if let Some(prec) = v.params["prec"].as_i64() {
                ctx::set_mp_prec(Some(prec));
            }
            let lines: Vec<String> = (v.str(0).split('\n'))
                .map(|line| format!("    {line}"))
                .collect();
            let f = function(&format!("def test():\n{}", lines.join("\n")), vec![]);
            let names = f.open_names().into_iter();
            f.capture(names.filter_map(|n| Some((n.clone(), name(&n)?))).collect());
            value(&dispatch::call(&Obj::Lambda(f), vec![], vec![]))
        }
        _ => v.unknown_op(),
    });
}
