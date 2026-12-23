//! `evaluateFalse(s)`: `ast.parse` and `EvaluateFalseTransformer`, which
//! rewrites operators as SymPy calls with `evaluate=False`.
//!
//! The transformer edits nodes in place, as `ast.NodeTransformer` does,
//! and visits the middle operands of a chained comparison twice; both
//! show in its results.

use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};

use super::ast::{Const, Kind, N, V, constant, dump, kind, leaf, name, node};
use super::parser::parse_module;

/// How deep the visitor may recurse. Python's recursion limit (1000
/// frames, up to three a level, less what the caller uses) stops it at a
/// depth this port does not model.
const MAX_VISIT_DEPTH: usize = 300;

/// `EvaluateFalseTransformer.operators`.
fn operator(op: Kind) -> Option<&'static str> {
    Some(match op {
        Kind::Add | Kind::Sub => "Add",
        Kind::Mult | Kind::Div => "Mul",
        Kind::Pow => "Pow",
        Kind::BitOr => "Or",
        Kind::BitAnd => "And",
        Kind::BitXor => "Not",
        _ => return None,
    })
}

/// `EvaluateFalseTransformer.relational_operators`.
fn relational_operator(op: Kind) -> Option<&'static str> {
    Some(match op {
        Kind::NotEq => "Ne",
        Kind::Lt => "Lt",
        Kind::LtE => "Le",
        Kind::Gt => "Gt",
        Kind::GtE => "Ge",
        Kind::Eq => "Eq",
        _ => return None,
    })
}

/// `EvaluateFalseTransformer.functions`.
const FUNCTIONS: [&str; 35] = [
    "Abs",
    "im",
    "re",
    "sign",
    "arg",
    "conjugate",
    "acos",
    "acot",
    "acsc",
    "asec",
    "asin",
    "atan",
    "acosh",
    "acoth",
    "acsch",
    "asech",
    "asinh",
    "atanh",
    "cos",
    "cot",
    "csc",
    "sec",
    "sin",
    "tan",
    "cosh",
    "coth",
    "csch",
    "sech",
    "sinh",
    "tanh",
    "exp",
    "ln",
    "log",
    "sqrt",
    "cbrt",
];

/// `ast.keyword(arg='evaluate', value=ast.Constant(value=False))`.
fn evaluate_keyword() -> N {
    node(
        Kind::Keyword,
        vec![V::ident("evaluate"), V::Node(constant(Const::False))],
    )
}

/// `func(*args, evaluate=False)`.
fn call(func: &str, args: Vec<N>) -> N {
    node(
        Kind::Call,
        vec![
            V::Node(name(func, Kind::Load)),
            V::nodes(args),
            V::nodes(vec![evaluate_keyword()]),
        ],
    )
}

/// `-1` as the transformer writes it.
fn minus_one() -> N {
    node(
        Kind::UnaryOp,
        vec![
            V::Node(leaf(Kind::USub)),
            V::Node(constant(Const::Int(1.into()))),
        ],
    )
}

fn visit(n: &N, depth: usize) -> N {
    if depth > MAX_VISIT_DEPTH {
        not_ported("evaluateFalse of code nested deeper than Python's recursion limit");
    }
    match kind(n) {
        Kind::Compare => visit_compare(n, depth),
        Kind::BinOp => visit_bin_op(n, depth),
        Kind::Call => visit_call(n, depth),
        _ => generic_visit(n, depth),
    }
}

/// `NodeTransformer.generic_visit` (no visitor here returns `None`).
fn generic_visit(n: &N, depth: usize) -> N {
    let count = n.borrow().fields.len();
    for i in 0..count {
        let old = n.borrow().fields[i].clone();
        let new = match old {
            V::Node(child) => V::Node(visit(&child, depth + 1)),
            V::List(items) => {
                let items = items.into_iter().map(|item| match item {
                    V::Node(child) => V::Node(visit(&child, depth + 1)),
                    other => other,
                });
                V::List(items.collect())
            }
            _ => continue,
        };
        n.borrow_mut().fields[i] = new;
    }
    Rc::clone(n)
}

fn visit_compare(n: &N, depth: usize) -> N {
    let (mut left, ops, comparators) = {
        let b = n.borrow();
        (
            b.child("left"),
            b.children("ops"),
            b.children("comparators"),
        )
    };
    let mut args = Vec::with_capacity(ops.len());
    for (op, right) in ops.iter().zip(comparators) {
        let Some(func) = relational_operator(kind(op)) else {
            raise(
                ErrorKind::ValueError,
                "Only equation or inequality operators are supported",
            )
        };
        let l = visit(&left, depth + 1);
        let r = visit(&right, depth + 1);
        args.push(call(func, vec![l, r]));
        left = right;
    }
    if args.len() == 1 {
        return args.swap_remove(0);
    }
    call("And", args)
}

fn flatten(args: Vec<N>, func: &str, depth: usize) -> Vec<N> {
    if depth > MAX_VISIT_DEPTH {
        not_ported("evaluateFalse of code nested deeper than Python's recursion limit");
    }
    let mut result = Vec::with_capacity(args.len());
    for arg in args {
        if kind(&arg) != Kind::Call {
            result.push(arg);
            continue;
        }
        let mut arg_func = arg.borrow().child("func");
        if kind(&arg_func) == Kind::Call {
            let inner = arg_func.borrow().child("func");
            arg_func = inner;
        }
        let same = {
            let f = arg_func.borrow();
            if f.kind != Kind::Name {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'id'", f.kind.name()),
                );
            }
            f.get("id").str() == Some(func)
        };
        if same {
            let inner = arg.borrow().children("args");
            result.extend(flatten(inner, func, depth + 1));
        } else {
            result.push(arg);
        }
    }
    result
}

fn visit_bin_op(n: &N, depth: usize) -> N {
    let (left0, op, right0) = {
        let b = n.borrow();
        (b.child("left"), kind(&b.child("op")), b.child("right"))
    };
    let Some(sympy_class) = operator(op) else {
        return Rc::clone(n);
    };
    let mut right = visit(&right0, depth + 1);
    let mut left = visit(&left0, depth + 1);
    if op == Kind::Sub {
        right = call("Mul", vec![minus_one(), right]);
    } else if op == Kind::Div {
        // SymPy swaps the operands of `-a/b`, wraps the first in Pow and
        // swaps them back, so either way it is the divisor that is
        // inverted. (`node.left` was not replaced by the visit.)
        if kind(&left0) == Kind::UnaryOp {
            std::mem::swap(&mut left, &mut right);
            left = call("Pow", vec![left, minus_one()]);
            std::mem::swap(&mut left, &mut right);
        } else {
            right = call("Pow", vec![right, minus_one()]);
        }
    }
    let mut args = vec![left, right];
    if matches!(sympy_class, "Add" | "Mul") {
        // Denest Add or Mul as appropriate
        args = flatten(args, sympy_class, 0);
    }
    call(sympy_class, args)
}

fn visit_call(n: &N, depth: usize) -> N {
    let new_node = generic_visit(n, depth);
    let func = new_node.borrow().child("func");
    let known = {
        let f = func.borrow();
        f.kind == Kind::Name && f.get("id").str().is_some_and(|id| FUNCTIONS.contains(&id))
    };
    if known {
        let mut b = new_node.borrow_mut();
        let V::List(keywords) = b.get_mut("keywords") else {
            unreachable!("Call.keywords is a list");
        };
        keywords.push(V::Node(evaluate_keyword()));
    }
    new_node
}

/// `evaluateFalse(s)`: an `ast.Expression`.
pub fn evaluate_false(code: &str) -> N {
    let module = visit(&parse_module(code), 0);
    let body = module.borrow().children("body");
    let Some(stmt) = body.first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    let stmt = stmt.borrow();
    if !stmt.kind.fields().iter().any(|(f, _)| *f == "value") {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'value'", stmt.kind.name()),
        );
    }
    node(Kind::Expression, vec![stmt.get("value").clone()])
}

/// `ast.dump(evaluateFalse(s))`.
pub fn evaluate_false_dump(code: &str) -> String {
    dump(&evaluate_false(code))
}
