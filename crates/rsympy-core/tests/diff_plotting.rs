//! Differential tests against SymPy: replays `oracle/diff/core_plotting.json`
//! (`sympy.plotting`; see `oracle/gen_diff_plotting.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::parsing::{Obj, dispatch, instance};
use rsympy_core::testing;

fn call(path: &str, is_class: bool, args: Vec<Obj>, kw: Vec<(&str, Obj)>) -> Obj {
    let kw = kw.into_iter().map(|(k, x)| (k.to_string(), x)).collect();
    dispatch::call(&dispatch::object(path, is_class), args, kw)
}

/// The object that an argument stands for.
fn read(v: &Value) -> Obj {
    let all = |v: &[Value]| -> Vec<Obj> { v.iter().map(read).collect() };
    let items = match v {
        Value::Tuple(items) => items,
        Value::List(items) => return Obj::list(all(items)),
        v => return to_obj(v),
    };
    let Some((Value::Str(tag), rest)) = items.split_first() else {
        return Obj::tuple(all(items));
    };
    let mut args = all(rest);
    match tag.as_str() {
        "I" => {
            let is_valid = args.pop().expect("is_valid");
            call(
                "sympy.plotting.intervalmath.interval_arithmetic.interval",
                true,
                args,
                vec![("is_valid", is_valid)],
            )
        }
        "M" => call(
            "sympy.plotting.intervalmath.interval_membership.intervalMembership",
            true,
            args,
            vec![],
        ),
        "S" => Obj::Set(args.into()),
        "C" => match &args[0] {
            Obj::Str(path) => dispatch::object(path, true),
            o => panic!("the class {o:?}"),
        },
        "T" => {
            let text: Vec<String> = args.iter().map(instance::encode).collect();
            testing::parse_object(&format!("Tuple({})", text.join(", ")))
        }
        _ => Obj::tuple(all(items)),
    }
}

fn tagged(tag: &str, items: impl IntoIterator<Item = Value>) -> Value {
    let tag = Value::Str(tag.to_string());
    Value::Tuple(std::iter::once(tag).chain(items).collect())
}

/// The answer as plain values.
fn show(o: &Obj) -> Value {
    let attr = |name: &str| show(&dispatch::attribute(o, name));
    match o {
        Obj::Inst(i) => match i.class_name().as_str() {
            "interval" => tagged("I", ["start", "end", "is_valid"].map(attr)),
            "intervalMembership" => match attr("_wrapped") {
                Value::Tuple(v) => tagged("M", v),
                v => panic!("not a pair: {v:?}"),
            },
            "Tuple" => tagged("T", dispatch::iterate(o).iter().map(show)),
            name => panic!("the answer is a {name}"),
        },
        Obj::Expr(e) if testing::encode(e).starts_with("Tuple(Dummy(") => {
            tagged("dummy", dispatch::iterate(o)[1..].iter().map(show))
        }
        Obj::Entry(e) => tagged("C", [Value::Str(e.target.to_string())]),
        Obj::Set(_) => match to_value(o) {
            Value::List(v) => tagged("S", v),
            _ => unreachable!("a sorted list"),
        },
        Obj::Tuple(v) => Value::Tuple(v.iter().map(show).collect()),
        Obj::List(v) => Value::List(v.borrow().iter().map(show).collect()),
        o => to_value(o),
    }
}

fn replay(v: &Vector) -> Value {
    let mut args: Vec<Obj> = v.args.iter().map(read).collect();
    show(&match v.op.as_str() {
        "call" => {
            let kw = match args.pop() {
                Some(Obj::Dict(kw)) => kw.borrow().clone(),
                kw => panic!("the keywords {kw:?}"),
            };
            let kw = kw.iter().map(|(k, x)| match k {
                Obj::Str(k) => (&**k, x.clone()),
                k => panic!("the keyword {k:?}"),
            });
            let path = v.param_str("path");
            let is_class = path.contains(".interval_");
            call(path, is_class, args, kw.collect())
        }
        "op" => dispatch::binary(v.param_str("sign"), &args[0], &args[1]),
        "in" => dispatch::binary("in", &args[0], &args[1]),
        "attr" => dispatch::attribute(&args[0], v.param_str("name")),
        "text" => call(
            &format!("builtins.{}", v.param_str("name")),
            v.param_str("name") == "str",
            args,
            vec![],
        ),
        // (the arguments are symbols, the expression, the flags that are set
        // and what the function is called with)
        "lambdify" => {
            let items = |i: usize| dispatch::iterate(&args[i]);
            let names: Vec<String> = items(2)
                .iter()
                .map(|n| match n {
                    Obj::Str(n) => n.to_string(),
                    n => panic!("the flag {n:?}"),
                })
                .collect();
            let kw = names.iter().map(|n| (n.as_str(), Obj::Bool(true)));
            let path = "sympy.plotting.experimental_lambdify.experimental_lambdify";
            let fun = call(path, false, args[..2].to_vec(), kw.collect());
            let mut out = vec![dispatch::attribute(&fun, "eval_str")];
            if !items(3).is_empty() {
                out.push(dispatch::call(&fun, items(3), vec![]));
            }
            Obj::list(out)
        }
        "neg" => dispatch::unary("-", &args[0]),
        "invert" => dispatch::unary("~", &args[0]),
        "list" => Obj::list(dispatch::iterate(&args[0])),
        "len" => call("builtins.len", false, args, vec![]),
        "getitem" => dispatch::subscript(&args[0], &args[1]),
        _ => return v.unknown_op(),
    })
}

#[test]
fn plotting_matches_sympy() {
    run_partial("plotting", 71, replay);
}
