//! `sympy.concrete.products`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `product(f, *symbols)`.
pub fn product(_f: &Expr, _symbols: &[crate::concrete::Limit]) -> Expr {
    not_ported("product")
}
