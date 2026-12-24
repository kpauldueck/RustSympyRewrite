//! `sympy.integrals.risch`: the transcendental Risch algorithm.
//!
//! See "Symbolic Integration I: Transcendental Functions" by Manuel
//! Bronstein. A [`DifferentialExtension`] holds the tower of extensions
//! that an integrand lives in; a fraction is a pair of polynomials in its
//! top variable. The Risch differential equation and the parametric
//! problems are in [`super::rde`] and [`super::prde`].

pub mod build;
pub mod extension;
pub mod integrate;
pub mod reduce;
pub mod rootsum;

pub use build::{BuildOptions, First, integer_powers};
pub use extension::{
    DifferentialExtension, Fraction, PolyLike, as_poly, as_poly_1t, as_poly_with, derivation,
    derivation_basic, derivation_with, frac_in, frac_in_cancel, frac_in_field, frac_in_with,
    gcdex_diophantine, get_case, must_poly, poly_has, poly_in, poly_int, poly_of, quo_ground,
    splitfactor, splitfactor_with,
};
pub use integrate::{
    RischOptions, integrate_hyperexponential, integrate_hyperexponential_polynomial,
    integrate_hypertangent_polynomial, integrate_nonlinear_no_specials, integrate_primitive,
    integrate_primitive_polynomial, non_elementary_integral, risch_integrate,
    risch_integrate_parts, risch_integrate_with,
};
pub use reduce::{
    canonical_representation, hermite_reduce, laurent_series, polynomial_reduce,
    recognize_derivative, recognize_log_derivative, residue_reduce, residue_reduce_derivation,
    residue_reduce_to_basic, splitfactor_sqf,
};
