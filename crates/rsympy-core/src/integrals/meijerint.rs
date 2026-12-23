//! `sympy.integrals.meijerint`: integration with Meijer G-functions.

use crate::error::not_ported;
use crate::expr::Expr;

/// `meijerint_indefinite(f, x)`.
pub fn meijerint_indefinite(_f: &Expr, _x: &Expr) -> Option<Expr> {
    not_ported("meijerint_indefinite")
}

/// `meijerint_definite(f, x, a, b)`: the value and its condition.
pub fn meijerint_definite(_f: &Expr, _x: &Expr, _a: &Expr, _b: &Expr) -> Option<(Expr, Expr)> {
    not_ported("meijerint_definite")
}

/// `meijerint_inversion(f, x, t)`.
pub fn meijerint_inversion(_f: &Expr, _x: &Expr, _t: &Expr) -> Option<Expr> {
    not_ported("meijerint_inversion")
}
