//! `sympy.integrals.quadrature`: the points and weights of Gauss
//! quadrature.
//!
//! The Chebyshev rules are closed forms. The others round the roots of an
//! orthogonal polynomial as `CRootOf.eval_rational` leaves them.

use rsympy_num::Rational;

use crate::evalf::{EvalfOptions, n_with};
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::polys::poly::Poly;
use crate::polys::rootoftools::RootOf;
use crate::polys::specialpolys::{Family, named_poly};
use crate::symbol::dummy;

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

/// The points and weights at the real roots of `p`, `weight(r)` the weight
/// before it is rounded.
fn at_roots(p: &Poly, digits: i64, weight: impl Fn(&Expr) -> Expr) -> Rule {
    let dx = Rational::from(10).pow(-(digits + 2));
    let dx = dx.expect("ten is not zero");
    p.real_roots(true)
        .into_iter()
        .map(|mut r| {
            if let Some(root) = RootOf::of(&r) {
                r = root.eval_rational(Some((dx.clone(), dx.clone())), 15);
            }
            (n_digits(&r, digits), n_digits(&weight(&r), digits))
        })
        .unzip()
}

fn poly(family: Family, n: i64, x: &Expr, params: &[Expr]) -> Poly {
    named_poly(n, family, Some(x), params)
}

/// `p.subs(x, r)`.
fn at(p: &Poly, r: &Expr) -> Expr {
    crate::polys::poly::eval_subs(p, p.generator(), r)
}

fn gamma(e: &Expr) -> Expr {
    call(C::Gamma, vec![e.clone()])
}

fn square(e: &Expr) -> Expr {
    ops::pow(e, &Expr::integer(2))
}

/// `gauss_legendre(n, n_digits)`.
pub fn gauss_legendre(n: i64, digits: i64) -> Rule {
    let p = poly(Family::Legendre, n, &dummy(Some("x"), &[]), &[]);
    let pd = p.diff(&[(0, 1)]);
    at_roots(&p, digits, |r| {
        let d = (s::one() - square(r)) * square(&at(&pd, r));
        Expr::integer(2) / d
    })
}

/// `gauss_laguerre(n, n_digits)`.
pub fn gauss_laguerre(n: i64, digits: i64) -> Rule {
    let x = dummy(Some("x"), &[]);
    let p = poly(Family::Laguerre, n, &x, &[s::zero()]);
    let p1 = poly(Family::Laguerre, n + 1, &x, &[s::zero()]);
    at_roots(&p, digits, |r| {
        r / (square(&Expr::integer(n + 1)) * square(&at(&p1, r)))
    })
}

/// `gauss_hermite(n, n_digits)`.
pub fn gauss_hermite(n: i64, digits: i64) -> Rule {
    let x = dummy(Some("x"), &[]);
    let p = poly(Family::Hermite, n, &x, &[]);
    let p1 = poly(Family::Hermite, n - 1, &x, &[]);
    at_roots(&p, digits, |r| {
        let c = ops::pow(&Expr::integer(2), &Expr::integer(n - 1));
        let c = c * call(C::Factorial, vec![Expr::integer(n)]) * ops::pow(&s::pi(), &s::half());
        c / (square(&Expr::integer(n)) * square(&at(&p1, r)))
    })
}

/// `gauss_gen_laguerre(n, alpha, n_digits)`.
pub fn gauss_gen_laguerre(n: i64, alpha: &Expr, digits: i64) -> Rule {
    let x = dummy(Some("x"), &[]);
    let p = poly(Family::Laguerre, n, &x, std::slice::from_ref(alpha));
    let p1 = poly(Family::Laguerre, n - 1, &x, std::slice::from_ref(alpha));
    let p2 = poly(Family::Laguerre, n - 1, &x, &[alpha + s::one()]);
    let n = Expr::integer(n);
    at_roots(&p, digits, |r| {
        gamma(&(alpha + &n)) / (&n * gamma(&n) * at(&p1, r) * at(&p2, r))
    })
}

/// `gauss_jacobi(n, alpha, beta, n_digits)`.
pub fn gauss_jacobi(n: i64, alpha: &Expr, beta: &Expr, digits: i64) -> Rule {
    let x = dummy(Some("x"), &[]);
    let ab = [alpha.clone(), beta.clone()];
    let p = poly(Family::Jacobi, n, &x, &ab);
    let pd = p.diff(&[(0, 1)]);
    let pn = poly(Family::Jacobi, n + 1, &x, &ab);
    let (n, one, two) = (Expr::integer(n), s::one(), Expr::integer(2));
    at_roots(&p, digits, |r| {
        let c = -(&two * &n + alpha + beta + &two) / (&n + alpha + beta + &one);
        let g = gamma(&(&n + alpha + &one)) * gamma(&(&n + beta + &one));
        let d = gamma(&(&n + alpha + beta + &one)) * gamma(&(&n + &two));
        c * g / d * ops::pow(&two, &(alpha + beta)) / (at(&pd, r) * at(&pn, r))
    })
}

/// `gauss_lobatto(n, n_digits)`.
pub fn gauss_lobatto(n: i64, digits: i64) -> Rule {
    let p = poly(Family::Legendre, n - 1, &dummy(Some("x"), &[]), &[]);
    let nn = Expr::integer(n * (n - 1));
    let two = Expr::integer(2);
    let (mut xi, mut w) = at_roots(&p.diff(&[(0, 1)]), digits, |r| {
        &two / (&nn * square(&at(&p, r)))
    });
    xi.insert(0, s::negative_one());
    xi.push(s::one());
    let end = n_digits(&ops::div(&two, &nn), digits);
    w.insert(0, end.clone());
    w.push(end);
    (xi, w)
}
