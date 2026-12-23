//! Routes of `series.order`, `gruntz`, `limits`, `limitseq`, `residues`, `acceleration`, `approximants` and `kauers`: see [`super::routes`].

use crate::error::not_ported;
use crate::expr::Expr;

use super::eval::Args;
use super::pyobj::Obj;

/// The functions of this area by module path.
pub(super) fn call_function(_target: &str, args: Args) -> Result<Obj, Args> {
    Err(args)
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[];

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
