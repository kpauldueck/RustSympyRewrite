//! Differential tests against SymPy: replays `oracle/diff/core_tensor.json`
//! (`sympy.tensor.tensor` and `sympy.tensor.toperators`; see
//! `oracle/gen_diff_tensor.py`) through the names SymPy has for everything.

mod common;

use std::cell::RefCell;
use std::rc::Rc;

use common::{Value, Vector, run};
use rsympy_core::parsing::dispatch;
use rsympy_core::parsing::pyobj::Obj;

fn obj(v: &Value) -> Obj {
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Str(s) => Obj::str(s),
        Value::Tuple(v) => Obj::tuple(v.iter().map(obj).collect()),
        Value::List(v) => Obj::list(v.iter().map(obj).collect()),
        Value::Dict(d) => {
            let d = d.iter().map(|(k, v)| (obj(k), obj(v))).collect();
            Obj::Dict(Rc::new(RefCell::new(d)))
        }
        v => panic!("no Python object for {v:?}"),
    }
}

fn value(o: Obj) -> Value {
    match o {
        Obj::Expr(e) => Value::Expr(e),
        Obj::Int(i) => Value::Int(i),
        Obj::Bool(b) => Value::Bool(b),
        Obj::None => Value::None,
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(v) => Value::Tuple(v.iter().cloned().map(value).collect()),
        Obj::List(v) => Value::List(v.borrow().iter().cloned().map(value).collect()),
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (value(k.clone()), value(v.clone())))
                .collect(),
        ),
        o => panic!("no value for {o:?}"),
    }
}

fn dispatch_vector(v: &Vector) -> Value {
    rsympy_core::tensor::tensor::manager_clear();
    let call = |path: &str, class: bool, args: Vec<Obj>| {
        dispatch::call(&dispatch::object(path, class), args, vec![])
    };
    let args: Vec<Obj> = v.args.iter().map(obj).collect();
    value(match v.op.as_str() {
        "str" => call("builtins.str", true, args),
        "latex" => call("sympy.printing.latex.latex", false, args),
        "pretty" | "pretty ascii" => dispatch::call(
            &dispatch::object("sympy.printing.pretty.pretty.pretty", false),
            args,
            vec![("use_unicode".to_string(), Obj::Bool(v.op == "pretty"))],
        ),
        "call" => dispatch::call(&args[0], args[1..].to_vec(), vec![]),
        "riemann_cyclic" => call("sympy.tensor.tensor.riemann_cyclic", false, args),
        "TensorElement" => call("sympy.tensor.tensor.TensorElement", true, args),
        "PartialDerivative" => call("sympy.tensor.toperators.PartialDerivative", true, args),
        // (its argument is a class)
        "method rewrite" => dispatch::method(
            &args[0],
            "rewrite",
            vec![dispatch::object("sympy.tensor.indexed.Indexed", true)],
            vec![],
        ),
        op => match op.split_once(' ') {
            Some(("method", n)) => dispatch::method(&args[0], n, args[1..].to_vec(), vec![]),
            Some(("getattr", n)) => dispatch::attribute(&args[0], n),
            Some(("op", n)) => dispatch::binary(n, &args[0], &args[1]),
            Some(("unary", n)) => dispatch::unary(n, &args[0]),
            _ => return v.unknown_op(),
        },
    })
}

#[test]
fn tensor_matches_sympy() {
    run("tensor", dispatch_vector);
}
