//! The functions of other packages that `gammasimp` and `meijerint` call,
//! each with the signature its callers need.

use crate::expr::Expr;

/// `sympy.polys.factor(e)`.
pub fn factor(e: &Expr) -> Expr {
    crate::polys::polytools::factor(e)
}

/// `sympy.polys.factor(e, x)`.
pub fn factor_in(e: &Expr, x: &Expr) -> Expr {
    let opt = crate::polys::options::Options::with_gens(std::slice::from_ref(x));
    crate::polys::polytools::factor_with(e, &opt)
}

/// `sympy.polys.cancel(e)`.
pub fn cancel(e: &Expr) -> Expr {
    crate::polys::polytools::cancel(e)
}

/// `sympy.simplify.simplify(e)`.
pub fn simplify(e: &Expr) -> Expr {
    crate::polyhooks::simplify(e)
}

/// `sympy.simplify.powdenest(e, polar=True)`.
pub use crate::powsimp::powdenest_polar;

/// `sympy.simplify.fu.sincos_to_sum(e)`.
pub fn sincos_to_sum(e: &Expr) -> Expr {
    crate::fu::sincos_to_sum(e)
}

/// `sympy.simplify.radsimp.collect(e, exps)` for a list of exponentials.
pub fn collect_exps(e: &Expr, exps: &[Expr]) -> Expr {
    crate::simptools::collect(e, exps, None, false)
}

/// `InverseLaplaceTransform(f, x, t, None)`: the unevaluated object.
pub fn inverse_laplace_object(f: &Expr, x: &Expr, t: &Expr) -> Expr {
    super::transforms::inverse_laplace(f, x, t, None)
}
