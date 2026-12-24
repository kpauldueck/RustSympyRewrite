//! `sympy.functions.special.elliptic_integrals`.
//!
//! Not ported: the series methods.

mod series;

use super::hyper::{hyper, meijerg};
use super::*;
use crate::facts::Fact;
use crate::functions::{Head, conjugate, default_eval_is, sign, sin};

fn tan(x: &Expr) -> Expr {
    call(C::Tan, vec![x.clone()])
}

fn atanh(x: &Expr) -> Expr {
    call(C::Atanh, vec![x.clone()])
}

/// `elliptic_e(z, m)`.
pub fn elliptic_e2(z: &Expr, m: &Expr) -> Expr {
    call(C::EllipticE, vec![z.clone(), m.clone()])
}

/// `elliptic_pi(n, z, m)`.
pub fn elliptic_pi3(n: &Expr, z: &Expr, m: &Expr) -> Expr {
    call(C::EllipticPi, vec![n.clone(), z.clone(), m.clone()])
}

/// `(m.is_real and (m - 1).is_positive) is False`.
fn not_above_one(m: &Expr) -> bool {
    match m.is_real() {
        Some(true) => no((m - 1).is_positive()),
        r => no(r),
    }
}

fn is_infinity(m: &Expr) -> bool {
    m.is_cls(C::Infinity) || m.is_cls(C::NegativeInfinity)
}

constructors! {
    /// `elliptic_k(m)`.
    elliptic_k(m) => EllipticK;
    /// `elliptic_f(z, m)`.
    elliptic_f(z, m) => EllipticF;
    /// `elliptic_e(m)`.
    elliptic_e(m) => EllipticE;
    /// `elliptic_pi(n, m)`.
    elliptic_pi(n, m) => EllipticPi;
}

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    Some(match cls {
        C::EllipticK => &EllipticKHead,
        C::EllipticF => &EllipticFHead,
        C::EllipticE => &EllipticEHead,
        C::EllipticPi => &EllipticPiHead,
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// elliptic_k

/// The head of `elliptic_k`.
pub struct EllipticKHead;

impl Head for EllipticKHead {
    fn class_id(&self) -> C {
        C::EllipticK
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::nseries;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let m = &args[0];
        if yes(m.is_zero()) {
            return Some(pi() * s::half());
        } else if m.is_cls(C::Half) {
            return Some(
                int(8) * pow(&pi(), &Expr::rational(3, 2)) / gamma(&Expr::rational(-1, 4)).powi(2),
            );
        } else if m.is_cls(C::One) {
            return Some(s::complex_infinity());
        } else if m.is_cls(C::NegativeOne) {
            return Some(gamma(&Expr::rational(1, 4)).powi(2) / (int(4) * sqrt(&(int(2) * pi()))));
        } else if m.is_cls(C::Infinity)
            || m.is_cls(C::NegativeInfinity)
            || py_eq(m, &(i() * s::infinity()))
            || py_eq(m, &(i() * s::negative_infinity()))
            || m.is_cls(C::ComplexInfinity)
        {
            return Some(s::zero());
        }
        None
    }

    fn fdiff(&self, e: &Expr, _argindex: usize) -> Expr {
        let m = e.arg(0);
        (elliptic_e(m) - (s::one() - m) * elliptic_k(m)) / (int(2) * m * (s::one() - m))
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let m = e.arg(0);
        if not_above_one(m) {
            return Some(call(e.cls(), vec![conjugate(m)]));
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("elliptic_k._eval_is_zero") => (|| {
                let m = e.arg(0);
                if yes(m.is_infinite()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `elliptic_k._eval_rewrite_as_hyper`.
fn elliptic_k_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let m = &args[0];
    Some(pi() * s::half() * hyper(&[s::half(), s::half()], &[s::one()], m))
}

/// `elliptic_k._eval_rewrite_as_meijerg`.
fn elliptic_k_rewrite_meijerg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let m = &args[0];
    Some(
        meijerg(
            &[s::half(), s::half()],
            &[],
            &[s::zero()],
            &[s::zero()],
            &-m,
        ) / 2,
    )
}

/// `elliptic_k._eval_rewrite_as_Integral`.
fn elliptic_k_rewrite_integral(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let t = fresh("t", args);
    let m = e.arg(0);
    Some(integral_over(
        &(s::one() / sqrt(&(s::one() - m * sin(&t).powi(2)))),
        &t,
        &s::zero(),
        &(pi() / 2),
    ))
}

// ---------------------------------------------------------------------------
// elliptic_f

/// The head of `elliptic_f`.
pub struct EllipticFHead;

impl Head for EllipticFHead {
    fn class_id(&self) -> C {
        C::EllipticF
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let z = &args[0];
        let m = &args[1];
        if yes(z.is_zero()) {
            return Some(s::zero());
        }
        if yes(m.is_zero()) {
            return Some(z.clone());
        }
        let k = int(2) * z / pi();
        if yes(k.is_integer()) {
            return Some(&k * elliptic_k(m));
        } else if is_infinity(m) {
            return Some(s::zero());
        } else if z.could_extract_minus_sign() {
            return Some(-elliptic_f(&-z, m));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (z, m) = (e.arg(0), e.arg(1));
        let fm = sqrt(&(s::one() - m * sin(z).powi(2)));
        if argindex == 1 {
            return s::one() / &fm;
        } else if argindex == 2 {
            return elliptic_e2(z, m) / (int(2) * m * (s::one() - m))
                - elliptic_f(z, m) / (int(2) * m)
                - sin(&(int(2) * z)) / (int(4) * (s::one() - m) * &fm);
        }
        argument_index_error(e, argindex);
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let (z, m) = (e.arg(0), e.arg(1));
        if not_above_one(m) {
            return Some(call(e.cls(), vec![conjugate(z), conjugate(m)]));
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("elliptic_f._eval_is_zero") => (|| {
                let (z, m) = (e.arg(0), e.arg(1));
                if yes(z.is_zero()) {
                    return Some(true);
                }
                if yes(m.is_extended_real()) && yes(m.is_infinite()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `elliptic_f._eval_rewrite_as_Integral`.
fn elliptic_f_rewrite_integral(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let t = fresh("t", args);
    let (z, m) = (e.arg(0).clone(), e.arg(1).clone());
    Some(integral_over(
        &(s::one() / sqrt(&(s::one() - m * sin(&t).powi(2)))),
        &t,
        &s::zero(),
        &z,
    ))
}

// ---------------------------------------------------------------------------
// elliptic_e

/// The head of `elliptic_e`.
pub struct EllipticEHead;

impl Head for EllipticEHead {
    fn class_id(&self) -> C {
        C::EllipticE
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::nseries;
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let m = &args[0];
        let z = args.get(1); // default None
        if let Some(third) = z {
            let (z, m) = (m, third);
            let k = int(2) * z / pi();
            if yes(m.is_zero()) {
                return Some(z.clone());
            }
            if yes(z.is_zero()) {
                return Some(s::zero());
            } else if yes(k.is_integer()) {
                return Some(&k * elliptic_e(m));
            } else if is_infinity(m) {
                return Some(s::complex_infinity());
            } else if z.could_extract_minus_sign() {
                return Some(-elliptic_e2(&-z, m));
            }
        } else if yes(m.is_zero()) {
            return Some(pi() / 2);
        } else if m.is_cls(C::One) {
            return Some(s::one());
        } else if m.is_cls(C::Infinity) {
            return Some(i() * s::infinity());
        } else if m.is_cls(C::NegativeInfinity) {
            return Some(s::infinity());
        } else if m.is_cls(C::ComplexInfinity) {
            return Some(s::complex_infinity());
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if e.args().len() == 2 {
            let (z, m) = (e.arg(0), e.arg(1));
            if argindex == 1 {
                return sqrt(&(s::one() - m * sin(z).powi(2)));
            } else if argindex == 2 {
                return (elliptic_e2(z, m) - elliptic_f(z, m)) / (int(2) * m);
            }
        } else {
            let m = e.arg(0);
            if argindex == 1 {
                return (elliptic_e(m) - elliptic_k(m)) / (int(2) * m);
            }
        }
        argument_index_error(e, argindex);
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        if e.args().len() == 2 {
            let (z, m) = (e.arg(0), e.arg(1));
            if not_above_one(m) {
                return Some(call(e.cls(), vec![conjugate(z), conjugate(m)]));
            }
        } else {
            let m = e.arg(0);
            if not_above_one(m) {
                return Some(call(e.cls(), vec![conjugate(m)]));
            }
        }
        None
    }
}

/// `elliptic_e._eval_rewrite_as_hyper`.
fn elliptic_e_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    if args.len() == 1 {
        let m = &args[0];
        return Some(pi() / 2 * hyper(&[Expr::rational(-1, 2), s::half()], &[s::one()], m));
    }
    None
}

/// `elliptic_e._eval_rewrite_as_meijerg`.
fn elliptic_e_rewrite_meijerg(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    if args.len() == 1 {
        let m = &args[0];
        return Some(
            -meijerg(
                &[s::half(), Expr::rational(3, 2)],
                &[],
                &[s::zero()],
                &[s::zero()],
                &-m,
            ) / 4,
        );
    }
    None
}

/// `elliptic_e._eval_rewrite_as_Integral`.
fn elliptic_e_rewrite_integral(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (z, m) = if e.args().len() == 1 {
        (pi() / 2, e.arg(0))
    } else {
        (e.arg(0).clone(), e.arg(1))
    };
    let t = fresh("t", args);
    Some(integral_over(
        &sqrt(&(s::one() - m * sin(&t).powi(2))),
        &t,
        &s::zero(),
        &z,
    ))
}

// ---------------------------------------------------------------------------
// elliptic_pi

/// The head of `elliptic_pi`.
pub struct EllipticPiHead;

impl Head for EllipticPiHead {
    fn class_id(&self) -> C {
        C::EllipticPi
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let m = &args[1];
        let z = args.get(2); // default None
        if let Some(third) = z {
            let (z, m) = (m, third);
            if yes(n.is_zero()) {
                return Some(elliptic_f(z, m));
            } else if n.is_cls(C::One) {
                return Some(
                    elliptic_f(z, m)
                        + (sqrt(&(s::one() - m * sin(z).powi(2))) * tan(z) - elliptic_e2(z, m))
                            / (s::one() - m),
                );
            }
            let k = int(2) * z / pi();
            if yes(k.is_integer()) {
                return Some(&k * elliptic_pi(n, m));
            } else if yes(m.is_zero()) {
                return Some(atanh(&(sqrt(&(n - 1)) * tan(z))) / sqrt(&(n - 1)));
            } else if py_eq(n, m) {
                return Some(
                    elliptic_f(z, n) - elliptic_pi3(&s::one(), z, n)
                        + tan(z) / sqrt(&(s::one() - n * sin(z).powi(2))),
                );
            } else if is_infinity(n) {
                return Some(s::zero());
            } else if is_infinity(m) {
                return Some(s::zero());
            } else if z.could_extract_minus_sign() {
                return Some(-elliptic_pi3(n, &-z, m));
            }
            if yes(n.is_zero()) {
                return Some(elliptic_f(z, m));
            }
            if yes(m.is_extended_real()) && yes(m.is_infinite())
                || yes(n.is_extended_real()) && yes(n.is_infinite())
            {
                return Some(s::zero());
            }
        } else {
            if yes(n.is_zero()) {
                return Some(elliptic_k(m));
            } else if n.is_cls(C::One) {
                return Some(s::complex_infinity());
            } else if yes(m.is_zero()) {
                return Some(pi() / (int(2) * sqrt(&(s::one() - n))));
            } else if py_eq(m, &s::one()) {
                return Some(s::negative_infinity() / sign(&(n - 1)));
            } else if py_eq(n, m) {
                return Some(elliptic_e(n) / (s::one() - n));
            } else if is_infinity(n) {
                return Some(s::zero());
            } else if is_infinity(m) {
                return Some(s::zero());
            }
            if yes(n.is_zero()) {
                return Some(elliptic_k(m));
            }
            if yes(m.is_extended_real()) && yes(m.is_infinite())
                || yes(n.is_extended_real()) && yes(n.is_infinite())
            {
                return Some(s::zero());
            }
        }
        None
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        if e.args().len() == 3 {
            let (n, z, m) = (e.arg(0), e.arg(1), e.arg(2));
            if not_above_one(n) && not_above_one(m) {
                return Some(call(
                    e.cls(),
                    vec![conjugate(n), conjugate(z), conjugate(m)],
                ));
            }
        } else {
            let (n, m) = (e.arg(0), e.arg(1));
            return Some(call(e.cls(), vec![conjugate(n), conjugate(m)]));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if e.args().len() == 3 {
            let (n, z, m) = (e.arg(0), e.arg(1), e.arg(2));
            let (fm, f_n) = (
                sqrt(&(s::one() - m * sin(z).powi(2))),
                s::one() - n * sin(z).powi(2),
            );
            if argindex == 1 {
                return (elliptic_e2(z, m)
                    + (m - n) * elliptic_f(z, m) / n
                    + (n.powi(2) - m) * elliptic_pi3(n, z, m) / n
                    - n * &fm * sin(&(int(2) * z)) / (int(2) * &f_n))
                    / (int(2) * (m - n) * (n - 1));
            } else if argindex == 2 {
                return s::one() / (&fm * &f_n);
            } else if argindex == 3 {
                return (elliptic_e2(z, m) / (m - 1) + elliptic_pi3(n, z, m)
                    - m * sin(&(int(2) * z)) / (int(2) * (m - 1) * &fm))
                    / (int(2) * (n - m));
            }
        } else {
            let (n, m) = (e.arg(0), e.arg(1));
            if argindex == 1 {
                return (elliptic_e(m)
                    + (m - n) * elliptic_k(m) / n
                    + (n.powi(2) - m) * elliptic_pi(n, m) / n)
                    / (int(2) * (m - n) * (n - 1));
            } else if argindex == 2 {
                return (elliptic_e(m) / (m - 1) + elliptic_pi(n, m)) / (int(2) * (n - m));
            }
        }
        argument_index_error(e, argindex);
    }
}

/// `elliptic_pi._eval_rewrite_as_Integral`.
fn elliptic_pi_rewrite_integral(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (n, z, m) = if e.args().len() == 2 {
        (e.arg(0), pi() / 2, e.arg(1))
    } else {
        (e.arg(0), e.arg(1).clone(), e.arg(2))
    };
    let t = fresh("t", args);
    Some(integral_over(
        &(s::one() / ((s::one() - n * sin(&t).powi(2)) * sqrt(&(s::one() - m * sin(&t).powi(2))))),
        &t,
        &s::zero(),
        &z,
    ))
}

/// The rewrites of this module: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("elliptic_k", "hyper", elliptic_k_rewrite_hyper),
    ("elliptic_k", "meijerg", elliptic_k_rewrite_meijerg),
    ("elliptic_k", "Integral", elliptic_k_rewrite_integral),
    ("elliptic_f", "Integral", elliptic_f_rewrite_integral),
    ("elliptic_e", "hyper", elliptic_e_rewrite_hyper),
    ("elliptic_e", "meijerg", elliptic_e_rewrite_meijerg),
    ("elliptic_e", "Integral", elliptic_e_rewrite_integral),
    ("elliptic_pi", "Integral", elliptic_pi_rewrite_integral),
];

/// The expand hints of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[];
