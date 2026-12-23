//! `sympy.integrals.deltafunctions`.

use crate::error::not_ported;
use crate::expr::Expr;

/// `deltaintegrate(f, x)`.
pub fn deltaintegrate(_f: &Expr, _x: &Expr) -> Option<Expr> {
    not_ported("deltaintegrate")
}
