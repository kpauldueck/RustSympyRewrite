//! The functions of other packages that `gammasimp` and `meijerint` call
//! and that are not ported yet, in one place: when one lands, connect it
//! here. Each has the signature its callers need.

use crate::error::not_ported;
use crate::expr::Expr;

/// `sympy.polys.factor(e)`.
pub fn factor(_e: &Expr) -> Expr {
    not_ported("polys.factor")
}

/// `sympy.polys.factor(e, x)`.
pub fn factor_in(_e: &Expr, _x: &Expr) -> Expr {
    not_ported("polys.factor")
}

/// `sympy.polys.cancel(e)`.
pub fn cancel(_e: &Expr) -> Expr {
    not_ported("polys.cancel")
}

/// `sympy.simplify.simplify(e)`.
pub fn simplify(_e: &Expr) -> Expr {
    not_ported("simplify")
}

/// `sympy.simplify.powdenest(e, polar=True)`.
pub fn powdenest_polar(_e: &Expr) -> Expr {
    not_ported("powdenest with polar=True")
}

/// `sympy.simplify.fu.sincos_to_sum(e)`.
pub fn sincos_to_sum(_e: &Expr) -> Expr {
    not_ported("simplify.fu.sincos_to_sum")
}
