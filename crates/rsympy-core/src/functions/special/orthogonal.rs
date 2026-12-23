//! `sympy.functions.special.polynomials` (`chebyshevt` and `chebyshevu`
//! have their heads in [`crate::functions::chebyshev`]).

use super::hyper::hyper;
use super::*;
use crate::error::not_ported;
use crate::functions::chebyshev::{chebyshevt, chebyshevu};
use crate::functions::factorials::{binomial, factorial, minus_one_to, small};
use crate::functions::{Head, conjugate, cos, exp, floor, named_polys, re};
use crate::numbers::number_int;
use crate::ops;
use crate::symbol::dummy;
use rsympy_num::Rational;

constructors! {
    /// `jacobi(n, a, b, x)`.
    jacobi(n, a, b, x) => Jacobi;
    /// `gegenbauer(n, a, x)`.
    gegenbauer(n, a, x) => Gegenbauer;
    /// `chebyshevt_root(n, k)`.
    chebyshevt_root(n, k) => ChebyshevtRoot;
    /// `chebyshevu_root(n, k)`.
    chebyshevu_root(n, k) => ChebyshevuRoot;
    /// `legendre(n, x)`.
    legendre(n, x) => Legendre;
    /// `assoc_legendre(n, m, x)`.
    assoc_legendre(n, m, x) => AssocLegendre;
    /// `hermite(n, x)`.
    hermite(n, x) => Hermite;
    /// `hermite_prob(n, x)`.
    hermite_prob(n, x) => HermiteProb;
    /// `laguerre(n, x)`.
    laguerre(n, x) => Laguerre;
    /// `assoc_laguerre(n, alpha, x)`.
    assoc_laguerre(n, alpha, x) => AssocLaguerre;
}

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    Some(match cls {
        C::Jacobi => &JacobiHead,
        C::Gegenbauer => &GegenbauerHead,
        C::ChebyshevtRoot => &ChebyshevtRootHead,
        C::ChebyshevuRoot => &ChebyshevuRootHead,
        C::Legendre => &LegendreHead,
        C::AssocLegendre => &AssocLegendreHead,
        C::Hermite => &HermiteHead,
        C::HermiteProb => &HermiteProbHead,
        C::Laguerre => &LaguerreHead,
        C::AssocLaguerre => &AssocLaguerreHead,
        _ => return None,
    })
}

fn sec(x: &Expr) -> Expr {
    call(C::Sec, vec![x.clone()])
}

/// `OrthogonalPolynomial._eval_at_order(n, x)`:
/// `cls._ortho_poly(int(n), _x).subs(_x, x)`.
fn eval_at_order(p: fn(i64) -> Vec<Rational>, n: &Expr, x: &Expr) -> Option<Expr> {
    if !(yes(n.is_integer()) && ops::ge(n, &s::zero()).truthy()) {
        return None;
    }
    let d = dummy(Some("x"), &[]);
    Some(named_polys::poly_expr(&p(index(n)), &d).subs(&d, x))
}

/// `int(n)` for a Number `n`.
fn index(n: &Expr) -> i64 {
    small(
        &number_int(n).expect("a Number"),
        "an orthogonal polynomial",
    )
}

/// `OrthogonalPolynomial._eval_conjugate`.
fn conjugate_argument(e: &Expr) -> Option<Expr> {
    Some(call(e.cls(), vec![e.arg(0).clone(), conjugate(e.arg(1))]))
}

/// `raise ValueError(...)` about an index.
fn value_error(message: String) -> ! {
    raise(ErrorKind::ValueError, message)
}

/// `named_poly(n, f, None, name, (x, *params), False)`: the polynomial
/// `sum(coeffs[k]*x**k)` over the field the parameters generate.
///
/// Rational and polynomial parameters (over the rationals) are supported:
/// their coefficients are polynomials of the parameters, so expanding them
/// gives the domain's normal form.
fn named_poly(
    name: &str,
    n: &Expr,
    params: &[&Expr],
    x: &Expr,
    coeff: impl Fn(i64) -> Expr,
) -> Expr {
    if ops::lt(n, &s::zero()).truthy() {
        value_error(format!("Cannot generate {name} of index {n}"));
    }
    if !params.iter().all(|p| is_polynomial(p)) {
        not_ported(format!("{name}: polys domain of {params:?}"));
    }
    let n = index(n);
    let terms = (0..=n)
        .filter_map(|k| {
            let c = coeff(k).expand(true, &Hints::default());
            if c.is_cls(C::Zero) {
                return None;
            }
            // expr_from_dict
            Some(match k {
                0 => crate::mul::mul(vec![c]),
                _ => crate::mul::mul(vec![c, pow(x, &int(k))]),
            })
        })
        .collect();
    crate::add::add(terms)
}

/// Whether `e` is a polynomial of Symbols with rational coefficients.
fn is_polynomial(e: &Expr) -> bool {
    e.is_Rational()
        || e.is_a(Tag::Symbol)
        || (e.is_Add() || e.is_Mul()) && e.args().iter().all(is_polynomial)
        || e.is_Pow()
            && is_polynomial(e.arg(0))
            && e.arg(1).is_Integer()
            && e.arg(1).p().is_positive()
}

/// `jacobi_poly(n, a, b, x)`:
/// `sum(binomial(n, k)*rf(a + k + 1, n - k)*rf(a + b + n + 1, k)/n!
/// *((x - 1)/2)**k)`.
fn jacobi_poly(n: &Expr, a: &Expr, b: &Expr, x: &Expr) -> Expr {
    named_poly("Jacobi polynomial", n, &[a, b], x, |j| {
        let m = index(n);
        // the coefficient of x**j in ((x - 1)/2)**k
        let term = |k: i64| {
            let c = binomial(&int(m), &int(k)) * binomial(&int(k), &int(j))
                / (factorial(&int(m)) * int(2).powi(k));
            let signed = if (k - j) % 2 == 0 { c } else { -c };
            signed * rf(&(a + k + 1), &int(m - k)) * rf(&(a + b + m + 1), &int(k))
        };
        crate::add::add((j..=m).map(term).collect())
    })
}

/// `gegenbauer_poly(n, a, x)`:
/// `sum((-1)**k*rf(a, n - k)/(k!*(n - 2*k)!)*(2*x)**(n - 2*k))`.
fn gegenbauer_poly(n: &Expr, a: &Expr, x: &Expr) -> Expr {
    named_poly("Gegenbauer polynomial", n, &[a], x, |j| {
        let m = index(n);
        if (m - j) % 2 != 0 {
            return s::zero();
        }
        let k = (m - j) / 2;
        let c = int(2).powi(j) / (factorial(&int(k)) * factorial(&int(j)));
        minus_one_to(&int(k)) * c * rf(a, &int(m - k))
    })
}

/// `laguerre_poly(n, x, alpha)`:
/// `sum((-1)**k*rf(alpha + k + 1, n - k)/((n - k)!*k!)*x**k)`.
fn laguerre_poly(n: &Expr, x: &Expr, alpha: &Expr) -> Expr {
    named_poly("Laguerre polynomial", n, &[alpha], x, |k| {
        let m = index(n);
        let c = s::one() / (factorial(&int(m - k)) * factorial(&int(k)));
        minus_one_to(&int(k)) * c * rf(&(alpha + k + 1), &int(m - k))
    })
}

// ---------------------------------------------------------------------------
// jacobi

/// The head of `jacobi`.
pub struct JacobiHead;

impl Head for JacobiHead {
    fn class_id(&self) -> C {
        C::Jacobi
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let a = &args[1];
        let b = &args[2];
        let x = &args[3];
        if py_eq(a, b) {
            if py_eq(a, &Expr::rational(-1, 2)) {
                return Some(rf(&s::half(), n) / factorial(n) * chebyshevt(n, x));
            } else if yes(a.is_zero()) {
                return Some(legendre(n, x));
            } else if py_eq(a, &s::half()) {
                return Some(rf(&(int(3) * s::half()), n) / factorial(&(n + 1)) * chebyshevu(n, x));
            }
            return Some(rf(&(a + 1), n) / rf(&(int(2) * a + 1), n) * gegenbauer(n, &(a + s::half()), x));
        } else if py_eq(b, &-a) {
            return Some(
                gamma(&(n + a + 1)) / gamma(&(n + 1)) * pow(&(s::one() + x), &(a / 2))
                    / pow(&(s::one() - x), &(a / 2))
                    * assoc_legendre(n, &-a, x),
            );
        }
        if !n.is_Number() {
            if x.could_extract_minus_sign() {
                return Some(minus_one_to(n) * jacobi(n, b, a, &-x));
            }
            if yes(x.is_zero()) {
                return Some(
                    pow(&int(2), &-n) * gamma(&(a + n + 1)) / (gamma(&(a + 1)) * factorial(n))
                        * hyper(&[-b - n, -n], &[a + 1], &s::negative_one()),
                );
            }
            if py_eq(x, &s::one()) {
                return Some(rf(&(a + 1), n) / factorial(n));
            } else if x.is_cls(C::Infinity)
                && yes(n.is_positive()) {
                    if yes((a + b + int(2) * n).is_integer()) {
                        raise(
                            ErrorKind::ValueError,
                            "Error. a + b + 2*n should not be an integer.",
                        );
                    }
                    return Some(rf(&(a + b + n + 1), n) * s::infinity());
                }
        } else {
            return Some(jacobi_poly(n, a, b, x));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 2 {
            let (n, a, b, x) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
            let k = dummy(Some("k"), &[]);
            let f1 = s::one() / (a + b + n + &k + 1);
            let f2 = (a + b + int(2) * &k + 1) * rf(&(b + &k + 1), &(n - &k))
                / ((n - &k) * rf(&(a + b + &k + 1), &(n - &k)));
            sum_over(
                &(&f1 * (jacobi(n, a, b, x) + &f2 * jacobi(&k, a, b, x))),
                &k,
                &s::zero(),
                &(n - 1),
            )
        } else if argindex == 3 {
            let (n, a, b, x) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
            let k = dummy(Some("k"), &[]);
            let f1 = s::one() / (a + b + n + &k + 1);
            let f2 = minus_one_to(&(n - &k))
                * ((a + b + int(2) * &k + 1) * rf(&(a + &k + 1), &(n - &k))
                    / ((n - &k) * rf(&(a + b + &k + 1), &(n - &k))));
            sum_over(
                &(&f1 * (jacobi(n, a, b, x) + &f2 * jacobi(&k, a, b, x))),
                &k,
                &s::zero(),
                &(n - 1),
            )
        } else if argindex == 4 {
            let (n, a, b, x) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
            s::half() * (a + b + n + 1) * jacobi(&(n - 1), &(a + 1), &(b + 1), x)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let (n, a, b, x) = (e.arg(0), e.arg(1), e.arg(2), e.arg(3));
        Some(call(
            e.cls(),
            vec![n.clone(), conjugate(a), conjugate(b), conjugate(x)],
        ))
    }
}

/// `jacobi._eval_rewrite_as_Sum`.
fn jacobi_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let a = &args[1];
    let b = &args[2];
    let x = &args[3];
    if yes(n.is_negative()) || n.is_integer() == Some(false) {
        raise(
            ErrorKind::ValueError,
            "Error: n should be a non-negative integer.",
        );
    }
    let k = dummy(Some("k"), &[]);
    let kern = rf(&-n, &k) * rf(&(a + b + n + 1), &k) * rf(&(a + &k + 1), &(n - &k))
        / factorial(&k)
        * pow(&((s::one() - x) / 2), &k);
    Some(s::one() / factorial(n) * sum_over(&kern, &k, &s::zero(), n))
}

/// `jacobi._eval_rewrite_as_polynomial`.
fn jacobi_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    jacobi_rewrite_sum(e, args, h)
}

// ---------------------------------------------------------------------------
// gegenbauer

/// The head of `gegenbauer`.
pub struct GegenbauerHead;

impl Head for GegenbauerHead {
    fn class_id(&self) -> C {
        C::Gegenbauer
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let a = &args[1];
        let x = &args[2];
        if yes(n.is_negative()) {
            return Some(s::zero());
        }
        if py_eq(a, &s::half()) {
            return Some(legendre(n, x));
        } else if py_eq(a, &s::one()) {
            return Some(chebyshevu(n, x));
        } else if py_eq(a, &s::negative_one()) {
            return Some(s::zero());
        }
        if !n.is_Number() {
            if py_eq(x, &s::negative_one()) {
                if ops::gt(&re(a), &s::half()).is_cls(C::BooleanTrue) {
                    return Some(s::complex_infinity());
                }
                return Some(
                    cos(&(s::pi() * (a + n))) * sec(&(s::pi() * a)) * gamma(&(int(2) * a + n))
                        / (gamma(&(int(2) * a)) * gamma(&(n + 1))),
                );
            }
            if x.could_extract_minus_sign() {
                return Some(minus_one_to(n) * gegenbauer(n, a, &-x));
            }
            if yes(x.is_zero()) {
                return Some(
                    pow(&int(2), n) * sqrt(&s::pi()) * gamma(&(a + s::half() * n))
                        / (gamma(&((s::one() - n) / 2)) * gamma(&(n + 1)) * gamma(a)),
                );
            }
            if py_eq(x, &s::one()) {
                return Some(gamma(&(int(2) * a + n)) / (gamma(&(int(2) * a)) * gamma(&(n + 1))));
            } else if x.is_cls(C::Infinity)
                && yes(n.is_positive()) {
                    return Some(rf(a, n) * s::infinity());
                }
        } else {
            return Some(gegenbauer_poly(n, a, x));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 2 {
            let (n, a, x) = (e.arg(0), e.arg(1), e.arg(2));
            let k = dummy(Some("k"), &[]);
            let factor1 = int(2) * (s::one() + minus_one_to(&(n - &k))) * (&k + a)
                / ((&k + n + int(2) * a) * (n - &k));
            let factor2 = int(2) * (&k + 1) / ((&k + int(2) * a) * (int(2) * &k + int(2) * a + 1))
                + int(2) / (&k + n + int(2) * a);
            let kern = &factor1 * gegenbauer(&k, a, x) + &factor2 * gegenbauer(n, a, x);
            sum_over(&kern, &k, &s::zero(), &(n - 1))
        } else if argindex == 3 {
            let (n, a, x) = (e.arg(0), e.arg(1), e.arg(2));
            int(2) * a * gegenbauer(&(n - 1), &(a + 1), x)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let (n, a, x) = (e.arg(0), e.arg(1), e.arg(2));
        Some(call(e.cls(), vec![n.clone(), conjugate(a), conjugate(x)]))
    }
}

/// `gegenbauer._eval_rewrite_as_Sum`.
fn gegenbauer_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let a = &args[1];
    let x = &args[2];
    let k = dummy(Some("k"), &[]);
    let kern = minus_one_to(&k) * rf(a, &(n - &k)) * pow(&(int(2) * x), &(n - int(2) * &k))
        / (factorial(&k) * factorial(&(n - int(2) * &k)));
    Some(sum_over(&kern, &k, &s::zero(), &floor(&(n / 2))))
}

/// `gegenbauer._eval_rewrite_as_polynomial`.
fn gegenbauer_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    gegenbauer_rewrite_sum(e, args, h)
}

// ---------------------------------------------------------------------------
// chebyshevt

/// `chebyshevt._eval_rewrite_as_Sum`.
fn chebyshevt_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = &args[1];
    let k = dummy(Some("k"), &[]);
    let kern = binomial(n, &(int(2) * &k)) * pow(&(x.powi(2) - 1), &k) * pow(x, &(n - int(2) * &k));
    Some(sum_over(&kern, &k, &s::zero(), &floor(&(n / 2))))
}

/// `chebyshevt._eval_rewrite_as_polynomial`.
fn chebyshevt_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    chebyshevt_rewrite_sum(e, args, h)
}

// ---------------------------------------------------------------------------
// chebyshevu

/// `chebyshevu._eval_rewrite_as_Sum`.
fn chebyshevu_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = &args[1];
    let k = dummy(Some("k"), &[]);
    let kern = minus_one_to(&k) * factorial(&(n - &k)) * pow(&(int(2) * x), &(n - int(2) * &k))
        / (factorial(&k) * factorial(&(n - int(2) * &k)));
    Some(sum_over(&kern, &k, &s::zero(), &floor(&(n / 2))))
}

/// `chebyshevu._eval_rewrite_as_polynomial`.
fn chebyshevu_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    chebyshevu_rewrite_sum(e, args, h)
}

// ---------------------------------------------------------------------------
// chebyshevt_root

/// The head of `chebyshevt_root`.
pub struct ChebyshevtRootHead;

impl Head for ChebyshevtRootHead {
    fn class_id(&self) -> C {
        C::ChebyshevtRoot
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let k = &args[1];
        if !(ops::le(&s::zero(), k).truthy() && ops::lt(k, n).truthy()) {
            value_error(format!("must have 0 <= k < n, got k = {k} and n = {n}"));
        }
        Some(cos(&(s::pi() * (int(2) * k + 1) / (int(2) * n))))
    }
}

// ---------------------------------------------------------------------------
// chebyshevu_root

/// The head of `chebyshevu_root`.
pub struct ChebyshevuRootHead;

impl Head for ChebyshevuRootHead {
    fn class_id(&self) -> C {
        C::ChebyshevuRoot
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let k = &args[1];
        if !(ops::le(&s::zero(), k).truthy() && ops::lt(k, n).truthy()) {
            value_error(format!("must have 0 <= k < n, got k = {k} and n = {n}"));
        }
        Some(cos(&(s::pi() * (k + 1) / (n + 1))))
    }
}

// ---------------------------------------------------------------------------
// legendre

/// The head of `legendre`.
pub struct LegendreHead;

impl Head for LegendreHead {
    fn class_id(&self) -> C {
        C::Legendre
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        conjugate_argument(e)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let x = &args[1];
        if !n.is_Number() {
            if x.could_extract_minus_sign() {
                return Some(minus_one_to(n) * legendre(n, &-x));
            }
            if n.could_extract_minus_sign() && !(-n - 1).could_extract_minus_sign() {
                return Some(legendre(&(-n - s::one()), x));
            }
            if yes(x.is_zero()) {
                return Some(
                    sqrt(&s::pi()) / (gamma(&(s::half() - n / 2)) * gamma(&(s::one() + n / 2))),
                );
            } else if py_eq(x, &s::one()) {
                return Some(s::one());
            } else if x.is_cls(C::Infinity) {
                return Some(s::infinity());
            }
        } else {
            if yes(n.is_negative()) {
                return eval_at_order(named_polys::legendre, &(-n - s::one()), x);
            }
            return eval_at_order(named_polys::legendre, n, x);
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 2 {
            let (n, x) = (e.arg(0), e.arg(1));
            n / (x.powi(2) - 1) * (x * legendre(n, x) - legendre(&(n - 1), x))
        } else {
            argument_index_error(e, argindex)
        }
    }
}

/// `legendre._eval_rewrite_as_Sum`.
fn legendre_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = &args[1];
    let k = dummy(Some("k"), &[]);
    let kern = minus_one_to(&k)
        * binomial(n, &k).powi(2)
        * pow(&((s::one() + x) / 2), &(n - &k))
        * pow(&((s::one() - x) / 2), &k);
    Some(sum_over(&kern, &k, &s::zero(), n))
}

/// `legendre._eval_rewrite_as_polynomial`.
fn legendre_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    legendre_rewrite_sum(e, args, h)
}

// ---------------------------------------------------------------------------
// assoc_legendre

/// The head of `assoc_legendre`.
pub struct AssocLegendreHead;

impl Head for AssocLegendreHead {
    fn class_id(&self) -> C {
        C::AssocLegendre
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let m = &args[1];
        let x = &args[2];
        if m.could_extract_minus_sign() {
            return Some(
                minus_one_to(&-m)
                    * (factorial(&(m + n)) / factorial(&(n - m)))
                    * assoc_legendre(n, &-m, x),
            );
        }
        if py_eq(m, &s::zero()) {
            return Some(legendre(n, x));
        }
        if py_eq(x, &s::zero()) {
            return Some(
                pow(&int(2), m) * sqrt(&s::pi())
                    / (gamma(&((s::one() - m - n) / 2)) * gamma(&(s::one() - (m - n) / 2))),
            );
        }
        if n.is_Number() && m.is_Number() && yes(n.is_integer()) && yes(m.is_integer()) {
            if yes(n.is_negative()) {
                raise(
                    ErrorKind::ValueError,
                    format!("assoc_legendre : 1st index must be nonnegative integer (got {n})"),
                );
            }
            if ops::gt(&ops::abs(m), n).truthy() {
                raise(
                    ErrorKind::ValueError,
                    format!(
                        "assoc_legendre : abs('2nd index') must be <= '1st index' (got {n}, {m})"
                    ),
                );
            }
            return Some(assoc_legendre_eval_at_order(index(n), index(m).abs(), x));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 3 {
            let (n, m, x) = (e.arg(0), e.arg(1), e.arg(2));
            s::one() / (x.powi(2) - 1)
                * (x * n * assoc_legendre(n, m, x) - (m + n) * assoc_legendre(&(n - 1), m, x))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let (n, m, x) = (e.arg(0), e.arg(1), e.arg(2));
        Some(call(e.cls(), vec![n.clone(), conjugate(m), conjugate(x)]))
    }
}

/// `assoc_legendre._eval_at_order(n, m)`, with `x` substituted.
fn assoc_legendre_eval_at_order(n: i64, m: i64, x: &Expr) -> Expr {
    let d = dummy(Some("x"), &[]);
    // P = legendre_poly(n, _x, polys=True).diff((_x, m))
    let mut p = named_polys::legendre(n);
    for _ in 0..m {
        p = named_polys::diff(&p);
    }
    let p = named_polys::poly_expr(&p, &d);
    let w = pow(&(s::one() - d.powi(2)), &Expr::rational(m, 2));
    (minus_one_to(&int(m)) * w * p).subs(&d, x)
}

/// `assoc_legendre._eval_rewrite_as_Sum`.
fn assoc_legendre_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let m = &args[1];
    let x = &args[2];
    let k = dummy(Some("k"), &[]);
    let kern = factorial(&(int(2) * n - int(2) * &k))
        / (pow(&int(2), n)
            * factorial(&(n - &k))
            * factorial(&k)
            * factorial(&(n - int(2) * &k - m)))
        * minus_one_to(&k)
        * pow(x, &(n - m - int(2) * &k));
    Some(
        pow(&(s::one() - x.powi(2)), &(m / 2))
            * sum_over(&kern, &k, &s::zero(), &floor(&((n - m) * s::half()))),
    )
}

/// `assoc_legendre._eval_rewrite_as_polynomial`.
fn assoc_legendre_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    assoc_legendre_rewrite_sum(e, args, h)
}

// ---------------------------------------------------------------------------
// hermite

/// The head of `hermite`.
pub struct HermiteHead;

impl Head for HermiteHead {
    fn class_id(&self) -> C {
        C::Hermite
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        conjugate_argument(e)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let x = &args[1];
        if !n.is_Number() {
            if x.could_extract_minus_sign() {
                return Some(minus_one_to(n) * hermite(n, &-x));
            }
            if yes(x.is_zero()) {
                return Some(pow(&int(2), n) * sqrt(&s::pi()) / gamma(&((s::one() - n) / 2)));
            } else if x.is_cls(C::Infinity) {
                return Some(s::infinity());
            }
        } else if yes(n.is_negative()) {
            raise(
                ErrorKind::ValueError,
                format!("The index n must be nonnegative integer (got {n})"),
            );
        } else {
            return eval_at_order(named_polys::hermite, n, x);
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 2 {
            let (n, x) = (e.arg(0), e.arg(1));
            int(2) * n * hermite(&(n - 1), x)
        } else {
            argument_index_error(e, argindex)
        }
    }
}

/// `hermite._eval_rewrite_as_Sum`.
fn hermite_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = &args[1];
    let k = dummy(Some("k"), &[]);
    let kern = minus_one_to(&k) / (factorial(&k) * factorial(&(n - int(2) * &k)))
        * pow(&(int(2) * x), &(n - int(2) * &k));
    Some(factorial(n) * sum_over(&kern, &k, &s::zero(), &floor(&(n / 2))))
}

/// `hermite._eval_rewrite_as_polynomial`.
fn hermite_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    hermite_rewrite_sum(e, args, h)
}

/// `hermite._eval_rewrite_as_hermite_prob`.
fn hermite_rewrite_hermite_prob(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = &args[1];
    Some(pow(&sqrt(&int(2)), n) * hermite_prob(n, &(x * sqrt(&int(2)))))
}

// ---------------------------------------------------------------------------
// hermite_prob

/// The head of `hermite_prob`.
pub struct HermiteProbHead;

impl Head for HermiteProbHead {
    fn class_id(&self) -> C {
        C::HermiteProb
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        conjugate_argument(e)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let x = &args[1];
        if !n.is_Number() {
            if x.could_extract_minus_sign() {
                return Some(minus_one_to(n) * hermite_prob(n, &-x));
            }
            if yes(x.is_zero()) {
                return Some(sqrt(&s::pi()) / gamma(&((s::one() - n) / 2)));
            } else if x.is_cls(C::Infinity) {
                return Some(s::infinity());
            }
        } else if yes(n.is_negative()) {
            return None;
        } else {
            return eval_at_order(named_polys::hermite_prob, n, x);
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 2 {
            let (n, x) = (e.arg(0), e.arg(1));
            n * hermite_prob(&(n - 1), x)
        } else {
            argument_index_error(e, argindex)
        }
    }
}

/// `hermite_prob._eval_rewrite_as_Sum`.
fn hermite_prob_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = &args[1];
    let k = dummy(Some("k"), &[]);
    let kern = pow(&-s::half(), &k) * pow(x, &(n - int(2) * &k))
        / (factorial(&k) * factorial(&(n - int(2) * &k)));
    Some(factorial(n) * sum_over(&kern, &k, &s::zero(), &floor(&(n / 2))))
}

/// `hermite_prob._eval_rewrite_as_polynomial`.
fn hermite_prob_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    hermite_prob_rewrite_sum(e, args, h)
}

/// `hermite_prob._eval_rewrite_as_hermite`.
fn hermite_prob_rewrite_hermite(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = &args[1];
    Some(pow(&sqrt(&int(2)), &-n) * hermite(n, &(x / sqrt(&int(2)))))
}

// ---------------------------------------------------------------------------
// laguerre

/// The head of `laguerre`.
pub struct LaguerreHead;

impl Head for LaguerreHead {
    fn class_id(&self) -> C {
        C::Laguerre
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        conjugate_argument(e)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let x = &args[1];
        if n.is_integer() == Some(false) {
            raise(ErrorKind::ValueError, "Error: n should be an integer.");
        }
        if !n.is_Number() {
            if n.could_extract_minus_sign() && !(-n - 1).could_extract_minus_sign() {
                return Some(exp(x) * laguerre(&(-n - 1), &-x));
            }
            if yes(x.is_zero()) {
                return Some(s::one());
            } else if x.is_cls(C::NegativeInfinity) {
                return Some(s::infinity());
            } else if x.is_cls(C::Infinity) {
                return Some(minus_one_to(n) * s::infinity());
            }
        } else if yes(n.is_negative()) {
            return Some(exp(x) * laguerre(&(-n - 1), &-x));
        } else {
            return eval_at_order(named_polys::laguerre, n, x);
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 2 {
            let (n, x) = (e.arg(0), e.arg(1));
            -assoc_laguerre(&(n - 1), &s::one(), x)
        } else {
            argument_index_error(e, argindex)
        }
    }
}

/// `laguerre._eval_rewrite_as_Sum`.
fn laguerre_rewrite_sum(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let x = &args[1];
    if yes(n.is_negative()) {
        return Some(exp(x) * laguerre_rewrite_sum(e, &[-n - 1, -x], h)?);
    }
    if n.is_integer() == Some(false) {
        raise(ErrorKind::ValueError, "Error: n should be an integer.");
    }
    let k = dummy(Some("k"), &[]);
    let kern = rf(&-n, &k) / factorial(&k).powi(2) * pow(x, &k);
    Some(sum_over(&kern, &k, &s::zero(), n))
}

/// `laguerre._eval_rewrite_as_polynomial`.
fn laguerre_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    laguerre_rewrite_sum(e, args, h)
}

// ---------------------------------------------------------------------------
// assoc_laguerre

/// The head of `assoc_laguerre`.
pub struct AssocLaguerreHead;

impl Head for AssocLaguerreHead {
    fn class_id(&self) -> C {
        C::AssocLaguerre
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let n = &args[0];
        let alpha = &args[1];
        let x = &args[2];
        if yes(alpha.is_zero()) {
            return Some(laguerre(n, x));
        }
        if !n.is_Number() {
            if yes(x.is_zero()) {
                return Some(binomial(&(n + alpha), alpha));
            } else if x.is_cls(C::Infinity) && ops::gt(n, &s::zero()).truthy() {
                return Some(minus_one_to(n) * s::infinity());
            } else if x.is_cls(C::NegativeInfinity) && ops::gt(n, &s::zero()).truthy() {
                return Some(s::infinity());
            }
        } else if yes(n.is_negative()) {
            raise(
                ErrorKind::ValueError,
                format!("The index n must be nonnegative integer (got {n})"),
            );
        } else {
            return Some(laguerre_poly(n, x, alpha));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 2 {
            let (n, alpha, x) = (e.arg(0), e.arg(1), e.arg(2));
            let k = dummy(Some("k"), &[]);
            sum_over(
                &(assoc_laguerre(&k, alpha, x) / (n - alpha)),
                &k,
                &s::zero(),
                &(n - 1),
            )
        } else if argindex == 3 {
            let (n, alpha, x) = (e.arg(0), e.arg(1), e.arg(2));
            -assoc_laguerre(&(n - 1), &(alpha + 1), x)
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let (n, alpha, x) = (e.arg(0), e.arg(1), e.arg(2));
        Some(call(
            e.cls(),
            vec![n.clone(), conjugate(alpha), conjugate(x)],
        ))
    }
}

/// `assoc_laguerre._eval_rewrite_as_Sum`.
fn assoc_laguerre_rewrite_sum(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let n = &args[0];
    let alpha = &args[1];
    let x = &args[2];
    if yes(n.is_negative()) || n.is_integer() == Some(false) {
        raise(
            ErrorKind::ValueError,
            "Error: n should be a non-negative integer.",
        );
    }
    let k = dummy(Some("k"), &[]);
    let kern = rf(&-n, &k) / (gamma(&(&k + alpha + 1)) * factorial(&k)) * pow(x, &k);
    Some(gamma(&(n + alpha + 1)) / factorial(n) * sum_over(&kern, &k, &s::zero(), n))
}

/// `assoc_laguerre._eval_rewrite_as_polynomial`.
fn assoc_laguerre_rewrite_polynomial(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    assoc_laguerre_rewrite_sum(e, args, h)
}

/// The rewrites of this module: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("jacobi", "Sum", jacobi_rewrite_sum),
    ("jacobi", "polynomial", jacobi_rewrite_polynomial),
    ("gegenbauer", "Sum", gegenbauer_rewrite_sum),
    ("gegenbauer", "polynomial", gegenbauer_rewrite_polynomial),
    ("chebyshevt", "Sum", chebyshevt_rewrite_sum),
    ("chebyshevt", "polynomial", chebyshevt_rewrite_polynomial),
    ("chebyshevu", "Sum", chebyshevu_rewrite_sum),
    ("chebyshevu", "polynomial", chebyshevu_rewrite_polynomial),
    ("legendre", "Sum", legendre_rewrite_sum),
    ("legendre", "polynomial", legendre_rewrite_polynomial),
    ("assoc_legendre", "Sum", assoc_legendre_rewrite_sum),
    (
        "assoc_legendre",
        "polynomial",
        assoc_legendre_rewrite_polynomial,
    ),
    ("hermite", "Sum", hermite_rewrite_sum),
    ("hermite", "polynomial", hermite_rewrite_polynomial),
    ("hermite", "hermite_prob", hermite_rewrite_hermite_prob),
    ("hermite_prob", "Sum", hermite_prob_rewrite_sum),
    (
        "hermite_prob",
        "polynomial",
        hermite_prob_rewrite_polynomial,
    ),
    ("hermite_prob", "hermite", hermite_prob_rewrite_hermite),
    ("laguerre", "Sum", laguerre_rewrite_sum),
    ("laguerre", "polynomial", laguerre_rewrite_polynomial),
    ("assoc_laguerre", "Sum", assoc_laguerre_rewrite_sum),
    (
        "assoc_laguerre",
        "polynomial",
        assoc_laguerre_rewrite_polynomial,
    ),
];

/// The expand hints of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[];
