//! `sympy.parsing.ast_parser`: `parse_expr`, which edits the syntax tree of
//! Python code and evaluates it.

use std::rc::Rc;

use crate::error::{ErrorKind, catch_kind, raise};
use crate::parsing::ast::{Const, Kind, N, V, constant, kind, leaf, name, node};
use crate::parsing::eval::{self, Args, type_error};
use crate::parsing::namespace::{Namespace, NsKind, default_global};
use crate::parsing::parser::parse_eval;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrepr::strip;

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.parsing.ast_parser.",
    function,
    ..ObjectArea::NONE
};

/// `Call(Name(func, Load()), args, [])`
fn call(func: &str, args: Vec<N>) -> N {
    let func = V::Node(name(func, Kind::Load));
    node(Kind::Call, vec![func, V::nodes(args), V::nodes(vec![])])
}

/// Whether `from sympy import *` gives this name a class, a `Basic` or a
/// function. (The evaluator's globals have Python's builtins too.)
fn is_global(id: &str) -> bool {
    !matches!(id, "max" | "min")
        && default_global(id).is_some_and(|e| {
            !e.target.starts_with("builtins.")
                && (matches!(e.kind, NsKind::Basic | NsKind::Type) || e.callable)
        })
}

/// `Transform(local_dict, global_dict).visit(node)`
fn visit(n: &N, ns: &Namespace) -> N {
    match kind(n) {
        Kind::Constant => {
            let func = match n.borrow().get("value") {
                // (True and False are ints)
                V::Const(Const::Int(_) | Const::True | Const::False) => "Integer",
                V::Const(Const::Float(_)) => "Float",
                _ => return Rc::clone(n),
            };
            call(func, vec![Rc::clone(n)])
        }
        Kind::Name => {
            let id = n.borrow().get("id").str().expect("Name.id").to_string();
            if ns.local_contains(&id) || is_global(&id) {
                return Rc::clone(n);
            }
            call("Symbol", vec![constant(Const::Str(id.as_str().into()))])
        }
        Kind::Lambda => {
            let (args, body) = {
                let b = n.borrow();
                (b.child("args"), b.child("body"))
            };
            let args = args.borrow().children("args");
            let body = visit(&body, ns);
            if !args.is_empty() {
                // They stay `ast.arg`s, which no Tuple can hold.
                type_error("expected some sort of expr, but got an arg");
            }
            let signature = node(
                Kind::Tuple,
                vec![V::nodes(vec![]), V::Node(leaf(Kind::Load))],
            );
            call("Lambda", vec![signature, body])
        }
        _ => {
            let mut b = n.borrow_mut();
            for field in &mut b.fields {
                match field {
                    V::Node(child) => *child = visit(child, ns),
                    V::List(items) => {
                        for item in items {
                            if let V::Node(child) = item {
                                *child = visit(child, ns);
                            }
                        }
                    }
                    _ => {}
                }
            }
            drop(b);
            Rc::clone(n)
        }
    }
}

/// The checks of `compile` on a tree that no parser made: what is assigned
/// to may now be a call of `Symbol`.
fn validate(n: &N) {
    let b = n.borrow();
    match b.kind {
        Kind::NamedExpr if kind(&b.child("target")) != Kind::Name => {
            type_error("NamedExpr target must be a Name")
        }
        Kind::ListComp | Kind::SetComp | Kind::GeneratorExp | Kind::DictComp => {
            for g in b.children("generators") {
                assignable(&g.borrow().child("target"));
            }
        }
        _ => {}
    }
    for field in &b.fields {
        match field {
            V::Node(child) => validate(child),
            V::List(items) => items.iter().filter_map(V::node).for_each(validate),
            _ => {}
        }
    }
}

fn assignable(n: &N) {
    let b = n.borrow();
    match b.kind {
        Kind::Tuple | Kind::List => b.children("elts").iter().for_each(assignable),
        Kind::Starred => assignable(&b.child("value")),
        Kind::Name | Kind::Attribute | Kind::Subscript => {}
        _ => raise(
            ErrorKind::ValueError,
            "expression which can't be assigned to in Store context",
        ),
    }
}

/// `parse_expr(s, local_dict)`
fn parse_expr(s: &str, local: &Obj) -> Obj {
    let mut ns = Namespace::new();
    if let Obj::Dict(d) = local {
        for (k, v) in d.borrow().iter() {
            // (no name is anything but a str)
            if let Obj::Str(k) = k {
                ns.local_set(k, v.clone());
            }
        }
    }
    let tree = catch_kind(ErrorKind::SyntaxError, || parse_eval(strip(s)))
        .unwrap_or_else(|| raise(ErrorKind::SympifyError, format!("Cannot parse {s:?}.")));
    let tree = visit(&tree, &ns);
    validate(&tree);
    eval::eval_expr(&eval::compile_expression(tree), &mut ns)
}

fn function(path: &str, args: &mut Args) -> Option<Obj> {
    if path != "sympy.parsing.ast_parser.parse_expr" {
        return None;
    }
    let [s, local] = args.bind(["s", "local_dict"], 2);
    let local = local.expect("required");
    let Some(Obj::Str(s)) = &s else {
        raise(ErrorKind::AttributeError, "object has no attribute 'strip'")
    };
    if !matches!(local, Obj::Dict(_)) {
        crate::error::not_ported("ast_parser.parse_expr with locals that are no dict");
    }
    Some(parse_expr(s, &local))
}
