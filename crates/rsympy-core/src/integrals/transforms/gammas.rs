//! `_rewrite_sin` and `_rewrite_gamma`: a product of gamma and
//! trigonometric functions, exponentials and linear factors as the
//! parameters of a Meijer G function.

use rsympy_num::Int;

use crate::basic::{Pattern, atoms};
use crate::compare::sorted_default;
use crate::error::{ErrorKind, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::functions::{Hints, abs, call, call_with, ceiling, re};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;

use super::super::hooks;
use super::transform_error;

fn gamma(x: &Expr) -> Expr {
    call(C::Gamma, vec![x.clone()])
}

/// `_rewrite_sin((m, n), s, a, b)`: `(gamma1, gamma2, fac)` so that
/// `sin(m*s + n) == fac/(gamma1 * gamma2)`, compatible with the strip
/// `(a, b)`. (`b` is not used.)
pub fn rewrite_sin(m_n: (&Expr, &Expr), sv: &Expr, a: &Expr) -> (Expr, Expr, Expr) {
    // We want to use pi/sin(pi*x) = gamma(x)*gamma(1-x).
    // But there is one complication: the gamma functions determine the
    // integration contour in the definition of the G-function. Usually
    // it would not matter if this is slightly shifted, unless this way
    // we create an undefined function!
    // So we try to write this in such a way that the gammas are
    // eminently on the right side of the strip.
    let pi = s::pi();
    let m = expand_mul(&(m_n.0 / &pi), true);
    let n = expand_mul(&(m_n.1 / &pi), true);
    // Don't use re(n), does not expand
    let r = ceiling(&(-&m * a - n.as_real_imag().0));
    (
        gamma(&(&m * sv + &n + &r)),
        gamma(&(s::one() - &n - &r - &m * sv)),
        s::negative_one().pow(&r) * pi,
    )
}

/// What [`rewrite_gamma`] returns: `(an, ap), (bm, bq), arg, exponent, fac`.
#[derive(Clone, Debug, PartialEq)]
pub struct Gammas {
    pub a: (Vec<Expr>, Vec<Expr>),
    pub b: (Vec<Expr>, Vec<Expr>),
    pub arg: Expr,
    pub exponent: Expr,
    pub fac: Expr,
}

/// Whether the pole at `c` lies to the left of the fundamental strip: a
/// Boolean, or `None` where SymPy returns `None`.
fn left(c: &Expr, is_numer: bool, a_: Option<&Expr>, b_: Option<&Expr>) -> Option<Expr> {
    // heuristically, this is the best chance for us to solve the inequalities
    let c = re(c).expand(true, &Hints::default());
    let (a_, b_) = match (a_, b_) {
        (None, Some(b)) if b.is_cls(C::Infinity) => return Some(s::true_()),
        // c < b_
        (None, None) => raise(
            ErrorKind::TypeError,
            "'<' not supported between an expression and NoneType",
        ),
        (None, Some(b)) => return Some(ops::lt(&c, b)),
        (Some(a), None) => return Some(ops::le(&c, a)),
        (Some(a), Some(b)) => (a, b),
    };
    if ops::ge(&c, b_) == s::true_() {
        return Some(s::false_());
    }
    if ops::le(&c, a_) == s::true_() {
        return Some(s::true_());
    }
    if is_numer {
        return None;
    }
    if [a_, b_, &c].iter().any(|e| !e.free_symbols().is_empty()) {
        return None;
    }
    raise(
        ErrorKind::MellinTransformStripError,
        "Pole inside critical strip?",
    )
}

/// The coefficients of `s` in the arguments of the functions `classes` in
/// `f`.
fn multipliers(f: &Expr, sv: &Expr, classes: &[C]) -> Vec<Expr> {
    let classes: Vec<Pattern> = classes.iter().map(|c| Pattern::Class(*c)).collect();
    let deps = [Pattern::Expr(sv.clone())];
    atoms(f, &classes)
        .iter()
        .filter(|g| g.has(sv))
        .map(|g| {
            let mut arg = g.arg(0).clone();
            if arg.is_Add() {
                arg = arg.as_independent(&deps, None).1;
            }
            arg.as_coeff_mul_deps(&deps).0
        })
        .collect()
}

/// `_rewrite_gamma(f, s, a, b)`: rewrites the product `f(s)` as a product of
/// gamma functions, such that
/// `G((an, ap), (bm, bq), arg/z**exponent)*fac` is its inverse Mellin
/// transform. `None` for an end of the strip leaves it open. Raises
/// `IntegralTransformError` or `MellinTransformStripError` on failure.
pub fn rewrite_gamma(f: &Expr, sv: &Expr, a: Option<&Expr>, b: Option<&Expr>) -> Gammas {
    // Our strategy will be as follows:
    // 1) Guess a constant c such that the inversion integral should be
    //    performed wrt s'=c*s (instead of plain s). Write s for s'.
    // 2) Process all factors, rewrite them independently as gamma functions in
    //    argument s, or exponentials of s.
    // 3) Try to transform all gamma functions s.t. they have argument
    //    a+s or a-s.
    // 4) Check that the resulting G function parameters are valid.
    // 5) Combine all the exponentials.
    let (mut a_, mut b_) = (a.cloned(), b.cloned());
    let (one, pi) = (s::one(), s::pi());

    // 1)
    let mut s_multipliers = multipliers(f, sv, &[C::Gamma]);
    s_multipliers.extend(
        multipliers(f, sv, &[C::Sin, C::Cos, C::Tan, C::Cot])
            .iter()
            .map(|c| c / &pi),
    );
    for x in &mut s_multipliers {
        if x.is_extended_real() == Some(true) {
            *x = abs(x);
        }
    }
    let common = s_multipliers
        .iter()
        .find(|x| !x.is_Rational())
        .cloned()
        .unwrap_or_else(s::one);
    let s_multipliers: Vec<Expr> = s_multipliers.iter().map(|x| x / &common).collect();
    if !s_multipliers.iter().all(Expr::is_Rational) || common.is_extended_real() != Some(true) {
        transform_error("Gamma", "Nonrational multiplier");
    }
    let q = s_multipliers.iter().fold(Int::ONE, |l, x| l.lcm(&x.q()));
    let mut s_multiplier = &common / Expr::integer(q);
    if s_multiplier == common {
        s_multiplier = match s_multipliers.split_first() {
            None => common,
            Some((x, rest)) => {
                let p = rest.iter().fold(x.p(), |g, x| g.gcd(&x.p()));
                common * Expr::integer(p)
            }
        };
    }

    let f = f.subs(sv, &(sv / &s_multiplier));
    let mut fac = &one / &s_multiplier;
    let exponent = &one / &s_multiplier;
    a_ = a_.map(|a| a * &s_multiplier);
    b_ = b_.map(|b| b * &s_multiplier);
    let left = |c: &Expr, is_numer: bool| left(c, is_numer, a_.as_ref(), b_.as_ref());
    let is_false = |v: Option<Expr>| v == Some(s::false_());
    let is_true = |v: Option<Expr>| v == Some(s::true_());

    // 2)
    let (numer, denom) = f.as_numer_denom();
    let mut args: Vec<(Expr, bool)> = Vec::new();
    args.extend(numer.mul_args().into_iter().map(|x| (x, true)));
    args.extend(denom.mul_args().into_iter().map(|x| (x, false)));

    let mut facs: Vec<Expr> = Vec::new();
    let mut dfacs: Vec<Expr> = Vec::new();
    // [numer, denom]_gammas will contain pairs (a, c) representing
    // Gamma(a*s + c)
    let mut gammas: [Vec<(Expr, Expr)>; 2] = [Vec::new(), Vec::new()];
    // exponentials will contain bases for exponentials of s
    let mut exponentials: Vec<Expr> = Vec::new();

    let exception = |fact: &Expr| -> ! {
        transform_error("Inverse Mellin", format!("Unrecognised form '{fact}'."))
    };
    let poly = |e: &Expr| -> Vec<Expr> {
        hooks::all_coeffs(e, sv).unwrap_or_else(|| {
            raise(
                ErrorKind::PolynomialError,
                format!("{e} is no polynomial in {sv}"),
            )
        })
    };
    while let Some((fact, is_numer)) = args.pop() {
        let (upper, lower) = if is_numer { (0, 1) } else { (1, 0) };
        let mut ufacs: Vec<Expr> = Vec::new();

        // Test if arg is of form a*s+b, raise exception if not.
        let linear_arg = |arg: &Expr| -> (Expr, Expr) {
            if arg.is_polynomial(std::slice::from_ref(sv)) != Some(true) {
                exception(&fact);
            }
            match poly(arg).as_slice() {
                [a, b] => (a.clone(), b.clone()),
                _ => exception(&fact),
            }
        };
        let unevaluated_sin = |a: Expr| call_with(C::Sin, vec![a], Some(false));
        let half_pi = || &pi / 2;

        if !fact.has(sv) {
            // constants
            ufacs.push(fact.clone());
        } else if fact.is_Pow() || fact.is_cls(C::Exp) {
            // exponentials
            let (mut base, exp_) = if fact.is_Pow() {
                (fact.arg(0).clone(), fact.arg(1).clone())
            } else {
                (call(C::ExpPolar, vec![one.clone()]), fact.arg(0).clone())
            };
            if exp_.is_Integer() {
                let n = exp_.p();
                let cond = is_numer != n.is_negative();
                let n = n.abs().as_i64().filter(|n| *n < 1 << 20);
                let n = n.unwrap_or_else(|| crate::error::not_ported("a huge power"));
                for _ in 0..n {
                    args.push((base.clone(), cond));
                }
                continue;
            } else if !base.has(sv) {
                let (a, b) = linear_arg(&exp_);
                if !is_numer {
                    base = &one / &base;
                }
                exponentials.push(base.pow(&a));
                facs.push(base.pow(&b));
            } else {
                exception(&fact);
            }
        } else if fact.is_polynomial(std::slice::from_ref(sv)) == Some(true) {
            // linear factors
            let coeffs = poly(&fact);
            if coeffs.len() != 2 {
                // We completely factor the poly. For this we need the roots.
                // Now roots() only works in some cases (low degree), and
                // CRootOf only works without parameters. So try both...
                let mut rs: Vec<Expr> = hooks::roots(&fact, sv)
                    .into_iter()
                    .map(|(r, _)| r)
                    .collect();
                if rs.len() != coeffs.len() - 1 {
                    rs = hooks::all_roots(&fact, sv);
                }
                ufacs.push(coeffs[0].clone());
                args.extend(rs.iter().map(|c| (sv - c, is_numer)));
            } else {
                let a = coeffs[0].clone();
                let c = &coeffs[1] / -&a;
                ufacs.push(a);
                // Now need to convert s - c
                if left(&c, is_numer).is_some_and(|v| v.truthy()) {
                    gammas[upper].push((one.clone(), -&c + 1));
                    gammas[lower].push((one.clone(), -&c));
                } else {
                    ufacs.push(s::negative_one());
                    gammas[upper].push((s::negative_one(), &c + 1));
                    gammas[lower].push((s::negative_one(), c));
                }
            }
        } else if fact.is_cls(C::Gamma) {
            let (a, b) = linear_arg(fact.arg(0));
            if is_numer {
                let zero = s::zero();
                let pole = || left(&(-&b / &a), is_numer);
                if ops::gt(&a, &zero).truthy() && is_false(pole())
                    || ops::lt(&a, &zero).truthy() && is_true(pole())
                {
                    raise(
                        ErrorKind::NotImplementedError,
                        "Gammas partially over the strip.",
                    );
                }
            }
            gammas[upper].push((a, b));
        } else if fact.is_cls(C::Sin) {
            // We try to re-write all trigs as gammas. This is not in
            // general the best strategy, since sometimes this is impossible,
            // but rewriting as exponentials would work. However trig functions
            // in inverse mellin transforms usually all come from simplifying
            // gamma terms, so this should work.
            let a = fact.arg(0);
            let (gamma1, gamma2, fac_) = if is_numer {
                // No problem with the poles.
                (gamma(&(a / &pi)), gamma(&(&one - a / &pi)), pi.clone())
            } else {
                let (m, n) = linear_arg(a);
                match &a_ {
                    Some(left_end) => rewrite_sin((&m, &n), sv, left_end),
                    None => raise(
                        ErrorKind::TypeError,
                        "unsupported operand type(s) for *: an expression and NoneType",
                    ),
                }
            };
            args.push((gamma1, !is_numer));
            args.push((gamma2, !is_numer));
            ufacs.push(fac_);
        } else if fact.is_cls(C::Tan) {
            let a = fact.arg(0);
            args.push((unevaluated_sin(a.clone()), is_numer));
            args.push((unevaluated_sin(half_pi() - a), !is_numer));
        } else if fact.is_cls(C::Cos) {
            args.push((unevaluated_sin(half_pi() - fact.arg(0)), is_numer));
        } else if fact.is_cls(C::Cot) {
            let a = fact.arg(0);
            args.push((unevaluated_sin(half_pi() - a), is_numer));
            args.push((unevaluated_sin(a.clone()), !is_numer));
        } else {
            exception(&fact);
        }
        if is_numer {
            facs.extend(ufacs);
        } else {
            dfacs.extend(ufacs);
        }
    }

    fac = fac * (mul(facs) / mul(dfacs));

    // 3)
    let [numer_gammas, denom_gammas] = gammas;
    let two_pi = &pi * 2;
    let mut expand = |mut gammas: Vec<(Expr, Expr)>, is_numer: bool| {
        let (mut plus, mut minus) = (Vec::new(), Vec::new());
        while let Some((a, c)) = gammas.pop() {
            if a.is_cls(C::One) {
                plus.push(&one - &c);
            } else if a.is_cls(C::NegativeOne) {
                minus.push(c);
            } else {
                // We use the gamma function multiplication theorem.
                let p = abs(&a);
                let newa = &a / &p;
                let newc = &c / &p;
                if !a.is_Integer() {
                    raise(ErrorKind::TypeError, "a is not an integer");
                }
                let n = p.p().as_i64().filter(|n| *n < 1 << 20);
                let n = n.unwrap_or_else(|| crate::error::not_ported("a huge multiplier"));
                for k in 0..n {
                    gammas.push((newa.clone(), &newc + Expr::integer(k) / &p));
                }
                let factor = two_pi.pow(&((&one - &p) / 2)) * p.pow(&(&c - s::half()));
                if is_numer {
                    fac = &fac * factor;
                    exponentials.push(p.pow(&a));
                } else {
                    fac = &fac / factor;
                    exponentials.push(p.pow(&-&a));
                }
            }
        }
        // for testability, sort the arguments
        sorted_default(&mut plus);
        sorted_default(&mut minus);
        (plus, minus)
    };
    let (an, bm) = expand(numer_gammas, true);
    let (bq, ap) = expand(denom_gammas, false);

    // 5)
    Gammas {
        a: (an, ap),
        b: (bm, bq),
        arg: mul(exponentials),
        exponent,
        fac,
    }
}
