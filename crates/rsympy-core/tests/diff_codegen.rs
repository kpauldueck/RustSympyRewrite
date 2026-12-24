//! Differential tests against SymPy: replays
//! `oracle/diff/core_codegen.json` (`sympy.codegen`; see
//! `oracle/gen_diff_codegen.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::codegen::approximations::SeriesApprox;
use rsympy_core::codegen::rewriting::{self, Optimization};
use rsympy_core::error::not_ported;
use rsympy_core::parsing::{Obj, dispatch, pyrepr};
use rsympy_core::py::PyDict;
use rsympy_core::symbol::symbol;

fn obj(v: &Value) -> Obj {
    let all = |v: &[Value]| v.iter().map(obj).collect();
    match v {
        Value::Expr(e) => Obj::Expr(e.clone()),
        Value::Bool(b) => Obj::Bool(*b),
        Value::None => Obj::None,
        Value::Int(i) => Obj::Int(i.clone()),
        Value::Float(x) => Obj::Float(x.parse().expect("a float")),
        Value::Str(s) => Obj::str(s),
        Value::Tuple(v) => Obj::tuple(all(v)),
        Value::List(v) => Obj::list(all(v)),
        Value::Dict(d) => {
            let items = d.iter().map(|(k, v)| (obj(k), obj(v))).collect();
            Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(items)))
        }
        Value::Error(e) => panic!("the argument {e}"),
    }
}

fn value(o: &Obj) -> Value {
    let all = |v: &[Obj]| v.iter().map(value).collect();
    match o {
        Obj::Expr(e) => Value::Expr(e.clone()),
        Obj::Bool(b) => Value::Bool(*b),
        Obj::None => Value::None,
        Obj::Int(i) => Value::Int(i.clone()),
        Obj::Float(x) => Value::Float(pyrepr::float_repr(*x)),
        Obj::Str(s) => Value::Str(s.to_string()),
        Obj::Tuple(v) => Value::Tuple(all(v)),
        Obj::List(v) => Value::List(all(&v.borrow())),
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (value(k), value(v)))
                .collect(),
        ),
        o => not_ported(format!("the answer {o:?}")),
    }
}

fn dispatch_op(v: &Vector) -> Value {
    let target = v.param_str("target");
    let mut args: Vec<Obj> = v.args.iter().map(obj).collect();
    let names: Vec<&str> = v.param_str("names").split_whitespace().collect();
    let values = args.split_off(args.len() - names.len());
    let names = names.into_iter().map(String::from);
    let kwargs: Vec<(String, Obj)> = names.zip(values).collect();
    let global = |name: &str| dispatch::object(name, false);
    value(&match v.op.as_str() {
        "call" => dispatch::call(&dispatch::object(target, true), args, kwargs),
        "method" => dispatch::method(&args[0], target, args[1..].to_vec(), kwargs),
        "classmethod" => {
            let (class, name) = target.rsplit_once('.').expect("a class and a method");
            let class = dispatch::object(&format!("sympy.codegen.{class}"), true);
            dispatch::method(&class, name, args, kwargs)
        }
        "getattr" => dispatch::attribute(&args[0], target),
        "getitem" => dispatch::subscript(&args[0], &args[1]),
        "cmp" => dispatch::binary(target, &args[0], &args[1]),
        "text" => dispatch::call(&global(&format!("builtins.{target}")), args, vec![]),
        "optimize" => {
            let optims = global(&format!("sympy.codegen.rewriting.{target}"));
            let args = vec![args[0].clone(), Obj::list(vec![optims])];
            dispatch::call(&global("sympy.codegen.rewriting.optimize"), args, vec![])
        }
        "expand_pow" => {
            let limit = target.parse().expect("a limit");
            let optim = rewriting::create_expand_pow_optimization(
                limit,
                std::rc::Rc::new(rsympy_core::expr::Expr::is_symbol),
            );
            Obj::Expr(optim.apply(&v.expr(0)))
        }
        "series_approx" => {
            let number = |o: &Obj| match o {
                Obj::Int(i) => i.as_i64().expect("a small one") as f64,
                Obj::Float(x) => *x,
                o => panic!("the number {o:?}"),
            };
            let mut bounds = PyDict::new();
            bounds.insert(symbol("x"), (number(&args[1]), number(&args[2])));
            let optim = SeriesApprox {
                bounds,
                reltol: number(&args[3]),
                max_order: target.parse().expect("an order"),
                n_point_checks: 4,
            };
            Obj::Expr(optim.apply(&v.expr(0)))
        }
        _ => return v.unknown_op(),
    })
}

#[test]
fn codegen_matches_sympy() {
    run_partial("codegen", 396, dispatch_op);
}
