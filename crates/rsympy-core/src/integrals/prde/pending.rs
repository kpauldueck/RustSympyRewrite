//! What `w/risch` does not have yet.
use crate::error::not_ported;
use crate::expr::Expr;
use crate::integrals::risch::DifferentialExtension;
use crate::polys::poly::Poly;

pub fn residue_reduce(
    _: &Poly,
    _: &Poly,
    _: &DifferentialExtension,
    _: Option<&Expr>,
    _: bool,
) -> (Vec<(Poly, Poly)>, bool) {
    not_ported("residue_reduce")
}
pub fn residue_reduce_derivation(_: &[(Poly, Poly)], _: &DifferentialExtension, _: &Expr) -> Expr {
    not_ported("residue_reduce_derivation")
}
pub fn recognize_log_derivative(
    _: &Poly,
    _: &Poly,
    _: &DifferentialExtension,
    _: Option<&Expr>,
) -> bool {
    not_ported("recognize_log_derivative")
}
