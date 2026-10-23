//! `eval_expr` (placeholder).

use crate::error::not_ported;

use super::namespace::Namespace;
use super::pyobj::Obj;

pub struct PyLambda;

pub struct Compiled;

pub fn compile_eval_str(code: &str) -> Compiled {
    let _ = code;
    not_ported("eval")
}

pub fn compile_expression(e: super::evaluate_false::Expression) -> Compiled {
    let _ = e;
    not_ported("compile")
}

pub fn eval_expr(code: &Compiled, ns: &mut Namespace) -> Obj {
    let _ = (code, ns);
    not_ported("eval")
}
