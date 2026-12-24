//! Routes to `sympy.utilities`, `sympy.assumptions`, `sympy.logic` beyond
//! `boolalg`, `sympy.calculus`, `sympy.tensor.indexed`, ... (see
//! [`super::routes`]).

use super::eval::{self, Args};
use super::pyobj::Obj;
use super::utilities;
use crate::error::not_ported;
use crate::expr::Expr;

/// The functions of the `operator` module, on whatever objects.
fn operator(name: &str, args: Args) -> Result<Obj, Args> {
    use super::dispatch::{binary, unary};
    let sign = match name {
        "add" | "iadd" => "+",
        "sub" | "neg" => "-",
        "mul" => "*",
        "truediv" => "/",
        "mod" => "%",
        "pow" => "**",
        "floordiv" => "//",
        "matmul" => "@",
        "lshift" => "<<",
        "rshift" => ">>",
        "or_" => "|",
        "xor" => "^",
        "and_" => "&",
        "eq" => "==",
        "ne" => "!=",
        "lt" => "<",
        "le" => "<=",
        "gt" => ">",
        "ge" => ">=",
        "is_" => "is",
        "is_not" => "is not",
        "invert" => "~",
        _ => return Err(args),
    };
    Ok(match (args.pos.as_slice(), name) {
        ([a], "neg" | "invert") => unary(sign, a),
        (_, "neg" | "invert") => eval::type_error("expected 1 argument"),
        ([a, b], _) => binary(sign, a, b),
        _ => eval::type_error("expected 2 arguments"),
    })
}

/// `treeapply(tree, join, leaf)`.
fn treeapply(tree: &Obj, join: &Obj, leaf: Option<&Obj>) -> Obj {
    let Obj::Dict(functions) = join else {
        not_ported("treeapply without a dict");
    };
    for (class, f) in functions.borrow().iter() {
        if super::routes::isinstance(tree, class) {
            let parts = super::dispatch::iterate(tree);
            let parts = parts.iter().map(|t| treeapply(t, join, leaf)).collect();
            return super::dispatch::call(f, parts, vec![]);
        }
    }
    match leaf {
        None => tree.clone(),
        Some(f) => super::dispatch::call(f, vec![tree.clone()], vec![]),
    }
}

/// `sympy.strategies.rl`: the rules that are no functions of functions.
fn strategies(name: &str, mut args: Args) -> Result<Obj, Args> {
    if !matches!(name, "rl.unpack" | "rl.flatten" | "rl.rebuild") {
        return Err(args);
    }
    let [e] = args.bind(["expr"], 1);
    let e = match e.expect("required") {
        Obj::Expr(e) => e,
        o => not_ported(format!(
            "sympy.strategies.{name} of a {}",
            eval::type_name(&o)
        )),
    };
    fn rebuild(e: &Expr) -> Expr {
        match e.is_Atom() {
            true => e.clone(),
            false => e.func(e.args().iter().map(rebuild).collect()),
        }
    }
    Ok(Obj::Expr(match name {
        "rl.unpack" => match e.args() {
            [a] => a.clone(),
            _ => e,
        },
        // Basic.__new__(expr.__class__, *args)
        "rl.flatten" => {
            let args = e.args().iter().flat_map(|a| match a.cls() == e.cls() {
                true => a.args().to_vec(),
                false => vec![a.clone()],
            });
            crate::construct::raw(e.cls(), args.collect())
        }
        _ => rebuild(&e),
    }))
}

/// See [`super::routes::call_function`].
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("_operator.") {
        return operator(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.utilities.") {
        return utilities::call(name, args);
    }
    if target.starts_with("sympy.tensor.") {
        return super::routes_tensor::call_function(target, args);
    }
    if target == "sympy.strategies.tree.treeapply" {
        let [tree, join, leaf] = args.bind(["tree", "join", "leaf"], 2);
        return Ok(treeapply(
            &tree.expect("required"),
            &join.expect("required"),
            leaf.as_ref(),
        ));
    }
    if let Some(name) = target.strip_prefix("sympy.strategies.") {
        return strategies(name, args);
    }
    if target.starts_with("sympy.calculus.") {
        return super::routes_calculus::call_function(target, args);
    }
    super::routes_assumptions::call_function(target, args)
        .or_else(|args| super::routes_printing::call_function(target, args))
}

/// `getattr(e, name)` for the classes of these modules.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    super::routes_assumptions::attribute(e, name)
        .or_else(|| super::routes_tensor::attribute(e, name))
}
