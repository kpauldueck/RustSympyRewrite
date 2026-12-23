//! Where this module needs SymPy functions rsympy does not have yet.

use crate::error::not_ported;
use crate::expr::Expr;

/// The answers of the SymPy function `what` for `args`: not ported.
pub(super) fn missing(what: &str, _args: &[Expr]) -> Vec<Expr> {
    not_ported(what)
}
