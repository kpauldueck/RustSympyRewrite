//! Differential tests against SymPy: replays `oracle/diff/core_mathematica.json`
//! (the small parsers of `sympy.parsing`, and what `parse_expr` can be given;
//! see `oracle/gen_diff_mathematica.py`).

mod common;
#[path = "common/route.rs"]
mod route;

use std::cell::RefCell;
use std::rc::Rc;

use common::{Value, Vector, run_partial};
use route::{to_obj, to_value};
use rsympy_core::parsing::namespace::default_global_obj;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::testing;

const PARSER: &str = "sympy.parsing.mathematica.MathematicaParser";

fn function(target: &str, args: Vec<Obj>) -> Obj {
    dispatch::call(&dispatch::object(target, false), args, vec![])
}

fn new(class: &str, args: Vec<Obj>) -> Obj {
    dispatch::call(&dispatch::object(class, true), args, vec![])
}

fn method(o: &Obj, name: &str, args: Vec<Obj>) -> Obj {
    dispatch::method(o, name, args, vec![])
}

/// `text` with the numbers of its Dummies replaced by 0, 1, ... in the order
/// they first appear.
fn number_dummies(text: &str) -> String {
    let mut seen = Vec::new();
    let mut parts = text.split("dummy_index=");
    let mut out = parts.next().expect("a part").to_string();
    for part in parts {
        let end = part
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(part.len());
        let number = &part[..end];
        let i = seen.iter().position(|n| *n == number).unwrap_or_else(|| {
            seen.push(number);
            seen.len() - 1
        });
        out.push_str(&format!("dummy_index={i}{}", &part[end..]));
    }
    out
}

/// The answer as `answer` of the generator writes it.
fn answer(o: &Obj) -> Value {
    let all = |v: &[Obj]| v.iter().map(answer).collect();
    match o {
        Obj::Tuple(v) => Value::Tuple(all(v)),
        Obj::List(v) => Value::List(all(&v.borrow())),
        Obj::Dict(d) => Value::Dict(
            d.borrow()
                .iter()
                .map(|(k, x)| (answer(k), answer(x)))
                .collect(),
        ),
        Obj::Expr(e) => {
            let text = testing::encode(e);
            if text.contains("dummy_index=") {
                Value::Str(format!("dummies {}", number_dummies(&text)))
            } else {
                Value::Expr(e.clone())
            }
        }
        Obj::Complex(r, i) => Value::Str(format!("complex {r:?} {i:?}")),
        Obj::Lambda(f) => Value::Str(format!("global {}", f.name)),
        Obj::Set(_) => Value::Str("a set".into()),
        Obj::UndefFunction(f) => Value::Str(format!("function {}", f.name)),
        Obj::Entry(e) => Value::Str(format!(
            "global {}",
            e.target.rsplit('.').next().expect("a name")
        )),
        o if format!("{o:?}") == "<function <lambda>>" => Value::Str("global <lambda>".into()),
        o => to_value(o),
    }
}

fn transformation(v: &Value) -> Obj {
    let Value::Str(s) = v else {
        panic!("a transformation {v:?}")
    };
    let module = "sympy.parsing.sympy_parser";
    if let Some(words) = s.strip_prefix("split:") {
        let words: Vec<String> = words.split(' ').map(|w| format!("'{w}',")).collect();
        let predicate = format!(
            "PyFunc_(1, 'lambda s: s not in words and splittable(s)', {{'words': ({}), \
             'splittable': {module}._token_splittable}})",
            words.concat()
        );
        return function(
            &format!("{module}.split_symbols_custom"),
            vec![testing::parse_object(&predicate)],
        );
    }
    match s.as_str() {
        "()" => Obj::tuple(vec![]),
        "(1)" => Obj::Int(1.into()),
        "('x')" => Obj::str("x"),
        "(None)" => Obj::None,
        s if s.starts_with("lambda ") || s.starts_with("lambda:") => {
            testing::parse_object(&format!("PyFunc_(1, {s:?}, {{}})"))
        }
        s => dispatch::object(&format!("{module}.{s}"), false),
    }
}

fn index(v: &Value) -> Obj {
    match v {
        Value::Tuple(s) => Obj::Slice(Rc::new((to_obj(&s[0]), to_obj(&s[1]), to_obj(&s[2])))),
        v => to_obj(v),
    }
}

fn items(v: &Value) -> &[Value] {
    match v {
        Value::List(v) => v,
        v => panic!("no list: {v:?}"),
    }
}

fn replay(v: &Vector) -> Value {
    let mut args: Vec<Obj> = v
        .args
        .iter()
        .filter(|_| v.op != "pick")
        .map(to_obj)
        .collect();
    let parser = || new(PARSER, vec![]);
    let form = |args| {
        let p = parser();
        let list = method(&p, "_from_fullform_to_fullformlist", args);
        method(&p, "_from_fullformlist_to_fullformsympy", vec![list])
    };
    let out = match v.op.as_str() {
        "chain" => {
            let p = parser();
            let tokens = method(&p, "_from_mathematica_to_tokens", args);
            method(&p, "_from_tokens_to_fullformlist", vec![tokens])
        }
        "mma" => function("sympy.parsing.mathematica.parse_mathematica", args),
        "old" => function("sympy.parsing.mathematica.mathematica", args),
        "list" => method(&parser(), "_from_fullform_to_fullformlist", args),
        "form" => form(args),
        "forms" => method(&parser(), "_from_fullformsympy_to_sympy", vec![form(args)]),
        "maxima" => {
            args.insert(1, Obj::None);
            function("sympy.parsing.maxima.parse_maxima", args)
        }
        "assign" => {
            let names = args[1].clone();
            function("sympy.parsing.maxima.parse_maxima", args);
            names
        }
        "ast" => function("sympy.parsing.ast_parser.parse_expr", args),
        "expr" => {
            let transformations = items(&v.args[2]).iter().map(transformation).collect();
            args[2] = Obj::tuple(transformations);
            if let Value::List(names) = &v.args[3] {
                let entry = |n: &Value| {
                    let Value::Str(n) = n else { panic!("a name") };
                    (Obj::str(n), default_global_obj(n).expect("a global"))
                };
                args[3] = Obj::Dict(Rc::new(RefCell::new(names.iter().map(entry).collect())));
            }
            function("sympy.parsing.sympy_parser.parse_expr", args)
        }
        "pick" => {
            let mut all: Vec<Obj> = items(&v.args[0]).iter().map(index).collect();
            let i = if all.len() == 1 {
                all.remove(0)
            } else {
                Obj::tuple(all)
            };
            let t = dispatch::object("sympy.parsing.sympy_parser.T", false);
            let Value::Tuple(picked) = answer(&dispatch::subscript(&t, &i)) else {
                panic!("not a tuple")
            };
            let name = |x| match x {
                Value::Str(s) => Value::Str(s.trim_start_matches("global ").to_string()),
                x => x,
            };
            return Value::Tuple(picked.into_iter().map(name).collect());
        }
        "convert" => {
            let p = new("sympy.parsing.sym_expr.SymPyExpression", vec![]);
            let Obj::List(list) = method(&p, "return_expr", vec![]) else {
                panic!("not a list")
            };
            list.borrow_mut().append(&mut args);
            let to = |language| method(&p, &format!("convert_to_{language}"), vec![]);
            Obj::tuple(vec![to("python"), to("c"), to("fortran")])
        }
        "source" => {
            let p = new("sympy.parsing.sym_expr.SymPyExpression", args);
            method(&p, "return_expr", vec![])
        }
        _ => return v.unknown_op(),
    };
    answer(&out)
}

#[test]
fn mathematica_matches_sympy() {
    run_partial("mathematica", 17, replay);
}
