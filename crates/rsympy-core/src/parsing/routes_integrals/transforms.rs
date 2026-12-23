//! Names of the transforms area.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;

use super::Method;

pub(super) const METHODS: &[Method] = &[];

pub(super) fn call_function(_target: &str, args: Args) -> Result<Obj, Args> {
    Err(args)
}

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
