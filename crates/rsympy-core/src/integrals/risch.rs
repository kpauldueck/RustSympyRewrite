//! `sympy.integrals.risch`: the transcendental Risch algorithm.

pub mod extension;

pub use extension::{
    DifferentialExtension, Fraction, PolyLike, as_poly, as_poly_1t, as_poly_with, derivation,
    derivation_basic, derivation_with, frac_in, frac_in_cancel, frac_in_field, frac_in_with,
    gcdex_diophantine, get_case, must_poly, poly_has, poly_in, poly_int, poly_of, quo_ground,
    splitfactor, splitfactor_with,
};

use crate::error::not_ported;
use crate::expr::Expr;

/// `risch_integrate(f, x)` with its default options.
pub fn risch_integrate(_f: &Expr, _x: &Expr) -> Expr {
    not_ported("risch_integrate")
}
