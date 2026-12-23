//! `sympy.vector.deloperator`: `Del`. `Del.gradient(field, doit)` (and a
//! call), `Del.dot` (`&`) and `Del.cross` (`^`) are `operators.gradient`,
//! `divergence` and `curl`, which `routes_core` reaches through `deps`.

use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;

/// `Del()`.
pub fn new() -> Expr {
    Expr::make(C::Del, Data::None, vec![])
}

/// `isinstance(e, Del)`.
pub fn is_del(e: &Expr) -> bool {
    e.is_cls(C::Del)
}
