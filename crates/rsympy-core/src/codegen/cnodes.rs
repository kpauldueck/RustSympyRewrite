//! `sympy.codegen.cnodes`: syntax tree nodes of the C languages.

use super::ast;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::Obj;

/// `FunctionCall(name, args)`.
pub(crate) fn function_call(name: &str, args: Vec<Expr>) -> Expr {
    let args = Obj::list(args.into_iter().map(Obj::Expr).collect());
    ast::new_token(C::FunctionCall, vec![Obj::str(name), args], vec![])
}

/// `alignof(arg)`.
pub fn alignof(arg: &Obj) -> Expr {
    function_call("alignof", vec![ast::printable(arg)])
}

/// `sizeof(arg)`.
pub fn sizeof(arg: &Obj) -> Expr {
    function_call("sizeof", vec![ast::printable(arg)])
}
