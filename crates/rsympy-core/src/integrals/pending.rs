//! The functions of other packages that `gammasimp` and `meijerint` call
//! and that are not ported yet, in one place: when one lands, connect it
//! here. Each has the signature its callers need.

use crate::error::not_ported;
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
pub fn powdenest_polar(_e: &Expr) -> Expr {
    not_ported("powdenest with polar=True")
}

/// `sympy.simplify.fu.sincos_to_sum(e)`.
pub fn sincos_to_sum(e: &Expr) -> Expr {
    crate::fu::sincos_to_sum(e)
}

/// `sympy.simplify.radsimp.collect(e, exps)` for a list of exponentials.
pub fn collect_exps(_e: &Expr, _exps: &[Expr]) -> Expr {
    not_ported("radsimp.collect with functions as syms")
}

/// `InverseLaplaceTransform(f, x, t, None)`: the unevaluated object.
pub fn inverse_laplace_object(_f: &Expr, _x: &Expr, _t: &Expr) -> Expr {
    not_ported("class InverseLaplaceTransform")
}

/// The `integrator` hint of `mellin_transform`: `integrator(f, x)`.
pub type Integrator<'a> = &'a dyn Fn(&Expr, &Expr) -> Expr;

/// `F, strip, _ = mellin_transform(f, x, s, integrator=integrator,
/// simplify=False, needeval=True)`: F and the strip. Raises
/// `IntegralTransformError`.
pub fn mellin_transform(
    _f: &Expr,
    _x: &Expr,
    _s: &Expr,
    _integrator: Integrator<'_>,
) -> (Expr, (Expr, Expr)) {
    not_ported("transforms.mellin_transform")
}

/// `inverse_mellin_transform(F, s, x, strip, as_meijerg=True,
/// needeval=True)`. Raises `IntegralTransformError` and
/// `MellinTransformStripError`.
pub fn inverse_mellin_transform(_f: &Expr, _s: &Expr, _x: &Expr, _strip: &(Expr, Expr)) -> Expr {
    not_ported("transforms.inverse_mellin_transform")
}
