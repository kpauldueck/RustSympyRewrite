//! Routes to `sympy.utilities`, `sympy.assumptions`, `sympy.logic` beyond
//! `boolalg`, `sympy.calculus`, `sympy.tensor.indexed`, ... (see
//! [`super::routes`]).

use super::eval::{self, Args};
use super::pyobj::Obj;
use super::utilities;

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

/// See [`super::routes::call_function`].
pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("_operator.") {
        return operator(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.utilities.") {
        return utilities::call(name, args);
    }
    super::routes_assumptions::call_function(target, args)
}
