//! `scipy.special`.

// (constants are written with the digits that scipy's source has)
#![allow(clippy::excessive_precision, clippy::approx_constant)]

mod bessel;
mod complex;
pub mod exact;
mod gamma;
mod integrals;
mod lambert;
mod legendre;
mod orthogonal;
mod tables;
mod unity;
mod zeta;

pub use bessel::{airy, iv, jv, kv, spherical_jn, spherical_yn, yv};
pub use complex::complex;
pub use gamma::{beta, binom, gamma, gammainc, gammaincc, gammaln, lbeta, poch, rgamma};
pub use integrals::{erf, erfc, exp1, expi, fresnel, sici};
pub use lambert::lambertw;
pub use legendre::lpmv;
pub use orthogonal::{
    Order, chebyt, chebyu, gegenbauer, genlaguerre, hermite, hermitenorm, jacobi, laguerre,
    legendre,
};
pub use unity::{cosm1, expm1, log1p, powm1};
pub use zeta::{hurwitz, polygamma, psi, riemann_zeta};

use std::f64::consts::PI;

const MACHEP: f64 = 1.110_223_024_625_156_5e-16;
const MAXLOG: f64 = 7.097_827_128_933_84e2;
const EULER: f64 = 0.577_215_664_901_532_9;
const NAN: f64 = f64::NAN;
const INF: f64 = f64::INFINITY;

/// `polevl(x, coefficients, n)`: from the highest power down.
fn polevl(x: f64, c: &[f64]) -> f64 {
    c[1..].iter().fold(c[0], |ans, c| ans * x + c)
}

/// `p1evl(x, coefficients, n)`: the coefficient of the highest power is 1.
fn p1evl(x: f64, c: &[f64]) -> f64 {
    c[1..].iter().fold(x + c[0], |ans, c| ans * x + c)
}

/// `ratevl` for as many coefficients above as below.
fn ratevl(x: f64, num: &[f64], den: &[f64]) -> f64 {
    fn value<'a>(mut c: impl Iterator<Item = &'a f64>, y: f64) -> f64 {
        let first = c.next().copied().unwrap_or(0.0);
        c.fold(first, |ans, c| ans * y + c)
    }
    if x.abs() > 1.0 {
        let y = 1.0 / x;
        value(num.iter().rev(), y) / value(den.iter().rev(), y)
    } else {
        value(num.iter(), x) / value(den.iter(), x)
    }
}

/// `chbevl(x, coefficients, n)`: a series of Chebyshev polynomials.
fn chbevl(x: f64, c: &[f64]) -> f64 {
    let (mut b0, mut b1, mut b2) = (c[0], 0.0, 0.0);
    for c in &c[1..] {
        b2 = b1;
        b1 = b0;
        b0 = x * b1 - b2 + c;
    }
    0.5 * (b0 - b2)
}

fn sinpi(x: f64) -> f64 {
    let (x, s) = if x < 0.0 { (-x, -1.0) } else { (x, 1.0) };
    let r = x % 2.0;
    if r < 0.5 {
        s * (PI * r).sin()
    } else if r > 1.5 {
        s * (PI * (r - 2.0)).sin()
    } else {
        -s * (PI * (r - 1.0)).sin()
    }
}

fn cospi(x: f64) -> f64 {
    let r = x.abs() % 2.0;
    if r == 0.5 {
        0.0
    } else if r < 1.0 {
        -(PI * (r - 0.5)).sin()
    } else {
        (PI * (r - 1.5)).sin()
    }
}
