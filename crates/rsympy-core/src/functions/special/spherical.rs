//! `sympy.functions.special.spherical_harmonics`.

use super::orthogonal::assoc_legendre;
use super::*;
use crate::functions::factorials::{factorial, minus_one_to};
use crate::functions::{Head, conjugate, cos, exp, sin};
use crate::simplify::simplify;
use crate::trigsimp::trigsimp;

fn cot(x: &Expr) -> Expr {
    call(C::Cot, vec![x.clone()])
}

/// `Ynm_c(n, m, theta, phi)`: `conjugate(Ynm(n, m, theta, phi))`.
pub fn ynm_c(n: &Expr, m: &Expr, theta: &Expr, phi: &Expr) -> Expr {
    conjugate(&ynm(n, m, theta, phi))
}

constructors! {
    /// `Ynm(n, m, theta, phi)`.
    ynm(n, m, theta, phi) => Ynm;
    /// `Znm(n, m, theta, phi)`.
    znm(n, m, theta, phi) => Znm;
}

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    Some(match cls {
        C::Ynm => &YnmHead,
        C::Znm => &ZnmHead,
        _ => return None,
    })
}

/// `sqrt((2*n + 1)/(4*pi)*factorial(n - m)/factorial(n + m))`.
fn normalization(n: &Expr, m: &Expr) -> Expr {
    sqrt(&((int(2) * n + 1) / (int(4) * pi()) * factorial(&(n - m)) / factorial(&(n + m))))
}

// ---------------------------------------------------------------------------
// Ynm

/// The head of `Ynm`.
pub struct YnmHead;

impl Head for YnmHead {
    fn class_id(&self) -> C {
        C::Ynm
    }

    /// `Ynm._eval_evalf(prec)`: `mpmath.spherharm`.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        Some(mpmath_eval("spherharm", &mpmath_args(e.args(), prec), prec))
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let m = &args[1];
        let theta = &args[2];
        let phi = &args[3];
        if m.could_extract_minus_sign() {
            let m = -m;
            return Some(
                minus_one_to(&m) * exp(&(int(-2) * i() * &m * phi)) * ynm(n, &m, theta, phi),
            );
        }
        if theta.could_extract_minus_sign() {
            let theta = -theta;
            return Some(ynm(n, m, &theta, phi));
        }
        if phi.could_extract_minus_sign() {
            let phi = -phi;
            return Some(exp(&(int(-2) * i() * m * &phi)) * ynm(n, m, theta, &phi));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 3 {
            let (n, m, theta, phi) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
            m * cot(theta) * ynm(n, m, theta, phi)
                + sqrt(&((n - m) * (n + m + 1))) * exp(&(-i() * phi)) * ynm(n, &(m + 1), theta, phi)
        } else if argindex == 4 {
            let (n, m, theta, phi) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
            i() * m * ynm(n, m, theta, phi)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let (n, m, theta, phi) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
        Some(minus_one_to(m) * call(e.cls(), vec![n.clone(), -m, theta.clone(), phi.clone()]))
    }

    fn as_real_imag(&self, e: &Expr, _deep: bool, _hints: &Hints) -> Option<(Expr, Expr)> {
        let (n, m, theta, phi) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
        let re = normalization(n, m) * cos(&(m * phi)) * assoc_legendre(n, m, &cos(theta));
        let im = normalization(n, m) * sin(&(m * phi)) * assoc_legendre(n, m, &cos(theta));
        Some((re, im))
    }
}

/// `Ynm._eval_expand_func`.
fn ynm_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (n, m, theta, phi) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
    let rv = normalization(n, m) * exp(&(i() * m * phi)) * assoc_legendre(n, m, &cos(theta));
    rv.subs(&sqrt(&(-cos(theta).powi(2) + 1)), &sin(theta))
}

/// `Ynm._eval_rewrite_as_polynomial`.
fn ynm_rewrite_polynomial(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(e.expand(true, &Hints::flags(&[("func", true)])))
}

/// `Ynm._eval_rewrite_as_cos` (and `_sin`, which calls it).
fn ynm_rewrite_cos(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let term = simplify(&e.expand(true, &Hints::flags(&[("func", true)])));
    // We can do this because of the range of theta
    let sin = sin(e.arg(2));
    let mut rule = crate::py::PyDict::new();
    rule.insert(crate::ops::abs(&sin), sin);
    Some(simplify(&trigsimp(&term.xreplace(&rule))))
}

// ---------------------------------------------------------------------------
// Znm

/// The head of `Znm`.
pub struct ZnmHead;

impl Head for ZnmHead {
    fn class_id(&self) -> C {
        C::Znm
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let m = &args[1];
        let theta = &args[2];
        let phi = &args[3];
        if yes(m.is_positive()) {
            return Some((ynm(n, m, theta, phi) + ynm_c(n, m, theta, phi)) / sqrt(&int(2)));
        } else if yes(m.is_zero()) {
            return Some(ynm(n, m, theta, phi));
        } else if yes(m.is_negative()) {
            return Some((ynm(n, m, theta, phi) - ynm_c(n, m, theta, phi)) / (sqrt(&int(2)) * i()));
        }
        None
    }
}

/// The rewrites of this module: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("Ynm", "polynomial", ynm_rewrite_polynomial),
    ("Ynm", "sin", ynm_rewrite_cos),
    ("Ynm", "cos", ynm_rewrite_cos),
];

/// The expand hints of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[("Ynm", "func", ynm_expand_func)];
