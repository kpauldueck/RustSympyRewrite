//! `sympy.integrals.quadrature`: the points and weights of Gauss
//! quadrature.
//!
//! The Chebyshev rules are closed forms. The others round the roots of an
//! orthogonal polynomial as `CRootOf.eval_rational` leaves them (a rational
//! that depends on how the root was isolated), so they wait for
//! `Poly.real_roots`.

use crate::error::not_ported;
use crate::evalf::{EvalfOptions, n_with};
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// The points and the weights.
pub type Rule = (Vec<Expr>, Vec<Expr>);

fn n_digits(e: &Expr, digits: i64) -> Expr {
    n_with(e, digits, &EvalfOptions::default())
}

/// `i/n*pi`.
fn angle(i: i64, n: i64) -> Expr {
    let ratio = ops::div(&Expr::integer(i), &Expr::integer(n));
    ops::mul(&ratio, &s::pi())
}

/// `gauss_chebyshev_t(n, n_digits)`.
pub fn gauss_chebyshev_t(n: i64, digits: i64) -> Rule {
    (1..=n)
        .map(|i| {
            let x = call(C::Cos, vec![angle(2 * i - 1, 2 * n)]);
            let w = ops::div(&s::pi(), &Expr::integer(n));
            (n_digits(&x, digits), n_digits(&w, digits))
        })
        .unzip()
}

/// `gauss_chebyshev_u(n, n_digits)`.
pub fn gauss_chebyshev_u(n: i64, digits: i64) -> Rule {
    (1..=n)
        .map(|i| {
            let x = call(C::Cos, vec![angle(i, n + 1)]);
            let sin = call(C::Sin, vec![angle(i, n + 1)]);
            let w = ops::mul(
                &ops::div(&s::pi(), &Expr::integer(n + 1)),
                &ops::pow(&sin, &Expr::integer(2)),
            );
            (n_digits(&x, digits), n_digits(&w, digits))
        })
        .unzip()
}

/// `gauss_legendre(n, n_digits)`.
pub fn gauss_legendre(_n: i64, _digits: i64) -> Rule {
    not_ported("gauss_legendre: Poly.real_roots of legendre_poly")
}

/// `gauss_laguerre(n, n_digits)`.
pub fn gauss_laguerre(_n: i64, _digits: i64) -> Rule {
    not_ported("gauss_laguerre: Poly.real_roots of laguerre_poly")
}

/// `gauss_hermite(n, n_digits)`.
pub fn gauss_hermite(_n: i64, _digits: i64) -> Rule {
    not_ported("gauss_hermite: Poly.real_roots of hermite_poly")
}

/// `gauss_gen_laguerre(n, alpha, n_digits)`.
pub fn gauss_gen_laguerre(_n: i64, _alpha: &Expr, _digits: i64) -> Rule {
    not_ported("gauss_gen_laguerre: Poly.real_roots of laguerre_poly")
}

/// `gauss_jacobi(n, alpha, beta, n_digits)`.
pub fn gauss_jacobi(_n: i64, _alpha: &Expr, _beta: &Expr, _digits: i64) -> Rule {
    not_ported("gauss_jacobi: Poly.real_roots of jacobi_poly")
}

/// `gauss_lobatto(n, n_digits)`.
pub fn gauss_lobatto(_n: i64, _digits: i64) -> Rule {
    not_ported("gauss_lobatto: Poly.real_roots of legendre_poly")
}
