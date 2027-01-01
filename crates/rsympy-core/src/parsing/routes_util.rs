//! Routes to `sympy.utilities`, `sympy.assumptions`, `sympy.logic` beyond
//! `boolalg`, `sympy.calculus`, `sympy.tensor.indexed`, ... (see
//! [`super::routes`]).

use super::eval::{self, Args};
use super::pyobj::Obj;
use super::utilities;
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
        "index" if args.kw.is_empty() => {
            let [a] = &args.pos[..] else {
                eval::type_error("operator.index() takes exactly one argument");
            };
            let one = super::numpy::functions::integer(a);
            return Ok(Obj::Int(one.unwrap_or_else(|| {
                eval::type_error(format!(
                    "'{}' object cannot be interpreted as an integer",
                    eval::type_name(a)
                ))
            })));
        }
        _ => return Err(args),
    };
    Ok(match (args.pos.as_slice(), name) {
        ([a], "neg" | "invert") => unary(sign, a),
        (_, "neg" | "invert") => eval::type_error("expected 1 argument"),
        ([a, b], _) => binary(sign, a, b),
        _ => eval::type_error("expected 2 arguments"),
    })
}

/// See [`super::routes::call_function`].
pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("_operator.") {
        return operator(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.utilities.") {
        return utilities::call(name, args);
    }
    if target.starts_with("sympy.tensor.") {
        return super::routes_array::call_function(target, args);
    }
    if let Some(name) = target.strip_prefix("sympy.strategies.") {
        return super::strategies::call_function(name, args);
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
        .or_else(|| super::routes_array::attribute(e, name))
}
