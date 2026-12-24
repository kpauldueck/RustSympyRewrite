//! `sympy.functions.special.bessel`: the Bessel, Hankel, spherical Bessel
//! and Airy functions, and Marcum's Q.
//!
//! `_eval_is_meromorphic` is in `series::meromorphic`. Not ported:
//! `jn_zeros(method='scipy')`.

mod series;

use super::hyper::hyper;
use super::*;
use crate::error::not_ported;
use crate::facts::Fact;
use crate::functions::factorials::minus_one_to;
use crate::functions::{Head, conjugate, cos, default_eval_is, exp, im, re, sin};
use crate::ops;
use crate::symbol::dummy;

fn csc(x: &Expr) -> Expr {
    call(C::Csc, vec![x.clone()])
}

fn cot(x: &Expr) -> Expr {
    call(C::Cot, vec![x.clone()])
}

constructors! {
    /// `besselj(nu, z)`.
    besselj(nu, z) => Besselj;
    /// `bessely(nu, z)`.
    bessely(nu, z) => Bessely;
    /// `besseli(nu, z)`.
    besseli(nu, z) => Besseli;
    /// `besselk(nu, z)`.
    besselk(nu, z) => Besselk;
    /// `hankel1(nu, z)`.
    hankel1(nu, z) => Hankel1;
    /// `hankel2(nu, z)`.
    hankel2(nu, z) => Hankel2;
    /// `jn(nu, z)`.
    jn(nu, z) => Jn;
    /// `yn(nu, z)`.
    yn(nu, z) => Yn;
    /// `hn1(nu, z)`.
    hn1(nu, z) => Hn1;
    /// `hn2(nu, z)`.
    hn2(nu, z) => Hn2;
    /// `airyai(z)`.
    airyai(z) => Airyai;
    /// `airybi(z)`.
    airybi(z) => Airybi;
    /// `airyaiprime(z)`.
    airyaiprime(z) => Airyaiprime;
    /// `airybiprime(z)`.
    airybiprime(z) => Airybiprime;
    /// `marcumq(m, a, b)`.
    marcumq(m, a, b) => Marcumq;
    /// `_besseli(nu, z)`.
    scaled_besseli(nu, z) => BesseliScaled;
    /// `_besselk(nu, z)`.
    scaled_besselk(nu, z) => BesselkScaled;
}

/// The heads of this module's classes.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    Some(match cls {
        C::Besselj => &BesseljHead,
        C::Bessely => &BesselyHead,
        C::Besseli => &BesseliHead,
        C::Besselk => &BesselkHead,
        C::Hankel1 => &Hankel1Head,
        C::Hankel2 => &Hankel2Head,
        C::Jn => &JnHead,
        C::Yn => &YnHead,
        C::Hn1 => &Hn1Head,
        C::Hn2 => &Hn2Head,
        C::Airyai => &AiryaiHead,
        C::Airybi => &AirybiHead,
        C::Airyaiprime => &AiryaiprimeHead,
        C::Airybiprime => &AirybiprimeHead,
        C::Marcumq => &MarcumqHead,
        C::BesseliScaled => &BesseliScaledHead,
        C::BesselkScaled => &BesselkScaledHead,
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// BesselBase

/// `self._a` and `self._b`.
fn a_b_of(cls: C) -> (Expr, Expr) {
    let (a, b) = match cls {
        C::Besseli => (-1, 1),
        C::Besselk => (1, -1),
        _ => (1, 1),
    };
    (int(a), int(b))
}

/// `self.__class__(order, argument)`.
fn same(e: &Expr, order: Expr) -> Expr {
    call(e.cls(), vec![order, e.arg(1).clone()])
}

/// `BesselBase.fdiff(argindex)`.
fn bessel_fdiff(e: &Expr, argindex: usize) -> Expr {
    if argindex != 2 {
        argument_index_error(e, argindex);
    }
    let (a, b) = a_b_of(e.cls());
    let nu = e.arg(0);
    b / 2 * same(e, nu - 1) - a / 2 * same(e, nu + 1)
}

/// `BesselBase._eval_conjugate`.
fn bessel_conjugate(e: &Expr) -> Option<Expr> {
    let z = e.arg(1);
    no(z.is_extended_negative()).then(|| call(e.cls(), vec![conjugate(e.arg(0)), conjugate(z)]))
}

/// `BesselBase._eval_expand_func`.
fn bessel_expand_func(e: &Expr, h: &Hints) -> Expr {
    let (nu, z) = (e.arg(0), e.arg(1));
    // (`f(...)._eval_expand_func()`, an `AttributeError` when `f(...)` is
    // not a Bessel function)
    let step = |order: Expr| {
        let f = same(e, order);
        let f = &f;
        crate::functions::eval_expand_of(f, "func", h).unwrap_or_else(|| {
            raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute '_eval_expand_func'",
                    f.class_name()
                ),
            )
        })
    };
    if yes(nu.is_real()) {
        let (a, b) = a_b_of(e.cls());
        if yes((nu - 1).is_positive()) {
            return -&a * &b * step(nu - 2) + int(2) * &a * (nu - 1) * step(nu - 1) / z;
        } else if yes((nu + 1).is_negative()) {
            return int(2) * &b * (nu + 1) * step(nu + 1) / z - &a * &b * step(nu + 2);
        }
    }
    e.clone()
}

// ---------------------------------------------------------------------------
// SphericalBesselBase and SphericalHankelBase

/// `SphericalBesselBase.fdiff(argindex)`.
fn spherical_fdiff(e: &Expr, argindex: usize) -> Expr {
    if argindex != 2 {
        argument_index_error(e, argindex);
    }
    let nu = e.arg(0);
    same(e, nu - 1) - e * (nu + 1) / e.arg(1)
}

/// `SphericalBesselBase._eval_expand_func`.
fn spherical_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (n, z) = (e.arg(0), e.arg(1));
    if !n.is_Integer() {
        return e.clone();
    }
    match e.cls() {
        C::Jn => jn_value(n, z),
        _ => yn_value(n, z),
    }
}

/// `spherical_bessel_fn(n, z)`.
fn fn_(n: &Expr, z: &Expr) -> Expr {
    crate::polys::specialpolys::spherical_bessel_fn(small_int(n), Some(z)).as_expr()
}

/// `_jn(n, z)`.
fn jn_value(n: &Expr, z: &Expr) -> Expr {
    fn_(n, z) * sin(z) + minus_one_to(&(n + 1)) * fn_(&(-n - 1), z) * cos(z)
}

/// `_yn(n, z)`.
fn yn_value(n: &Expr, z: &Expr) -> Expr {
    // (-1)**(n + 1) * _jn(-n - 1, z)
    minus_one_to(&(n + 1)) * fn_(&(-n - 1), z) * sin(z) - fn_(n, z) * cos(z)
}

/// `self._hankel_kind_sign`.
fn hks_of(cls: C) -> Expr {
    int(if cls == C::Hn1 { 1 } else { -1 })
}

/// `SphericalHankelBase._eval_rewrite_as_besselj`.
fn hankel_rewrite_besselj(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (nu, z) = (&args[0], &args[1]);
    // @assume_integer_order
    if !yes(nu.is_integer()) {
        return None;
    }
    // jn as besselj + hks*I * yn as besselj
    let hks = hks_of(e.cls());
    let j = besselj(&(nu + s::half()), z);
    let y = besselj(&(-nu - s::half()), z);
    Some(sqrt(&(pi() / (int(2) * z))) * (j + hks * i() * minus_one_to(&(nu + 1)) * y))
}

/// `SphericalHankelBase._eval_rewrite_as_bessely`.
fn hankel_rewrite_bessely(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (nu, z) = (&args[0], &args[1]);
    // @assume_integer_order
    if !yes(nu.is_integer()) {
        return None;
    }
    let hks = hks_of(e.cls());
    let j = minus_one_to(nu) * bessely(&(-nu - s::half()), z);
    let y = hks * i() * bessely(&(nu + s::half()), z);
    Some(sqrt(&(pi() / (int(2) * z))) * (j + y))
}

/// `SphericalHankelBase._eval_rewrite_as_yn`.
fn hankel_rewrite_yn(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (nu, z) = (&args[0], &args[1]);
    let hks = hks_of(e.cls());
    Some(jn(nu, z).rewrite("yn") + hks * i() * yn(nu, z))
}

/// `SphericalHankelBase._eval_rewrite_as_jn`.
fn hankel_rewrite_jn(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (nu, z) = (&args[0], &args[1]);
    let hks = hks_of(e.cls());
    Some(jn(nu, z) + hks * i() * yn(nu, z).rewrite("jn"))
}

/// `SphericalHankelBase._eval_expand_func`.
fn hankel_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (n, z) = (e.arg(0), e.arg(1));
    let hks = hks_of(e.cls());
    if n.is_Integer() {
        let v = jn_value(n, z) + hks * i() * yn_value(n, z);
        return v.expand(true, &Hints::default());
    }
    jn(n, z) + hks * i() * yn(n, z)
}

/// `self.rewrite(besselj)._eval_evalf(prec)` for an Integer order (`yn`
/// rewrites to `bessely`), else `None`.
fn spherical_evalf(e: &Expr, prec: i64) -> Option<Expr> {
    if !e.arg(0).is_Integer() {
        return None;
    }
    let target = if e.is_cls(C::Yn) {
        "bessely"
    } else {
        "besselj"
    };
    crate::evalf::eval_evalf(&e.rewrite(target), prec)
}

/// `jn_zeros(n, k, method='sympy', dps)`.
pub fn jn_zeros(n: &Expr, k: i64, dps: i64) -> Vec<Expr> {
    let prec = rsympy_mpf::dps_to_prec(dps);
    // S(n + 0.5)
    let half = crate::numbers::float_from_f64(0.5);
    let nu = mpmath_args(&[n + half], prec).remove(0);
    let zero = |l: i64| {
        // (outside any `workprec`: mp's own precision)
        let r = rsympy_mpf::special::call("besseljzero", &[nu.clone(), N::from(l)]);
        let v = r.expect("mpmath.besseljzero");
        from_mpmath(&v.unwrap_or_else(|e| crate::error::raise_ctx(e)), prec)
    };
    (1..=k).map(zero).collect()
}

// ---------------------------------------------------------------------------
// AiryBase

/// `AiryBase.as_real_imag`.
fn airy_as_real_imag(e: &Expr) -> (Expr, Expr) {
    let z = e.arg(0);
    let f = |x: &Expr| call(e.cls(), vec![x.clone()]);
    let (fz, fc) = (f(z), f(&conjugate(z)));
    ((&fz + &fc) / 2, i() * (fc - fz) / 2)
}

/// `AiryBase._eval_expand_complex`.
fn airy_expand_complex(e: &Expr, _h: &Hints) -> Expr {
    let (re, im) = airy_as_real_imag(e);
    re + im * i()
}

/// The split of an Airy function's argument `c*(d*z**n)**m` its
/// `_eval_expand_func` makes: `(pf, c*d**m*z**(m*n))`, where `pf` is
/// `(d*z**n)**m / (d**m*z**(m*n))` or (`inverted`) its inverse.
fn airy_split(e: &Expr, inverted: bool) -> (Expr, Expr) {
    // (Python returns None where the argument has no such split)
    let none = || not_ported(format!("{}._eval_expand_func: None", e.class_name()));
    let arg = e.arg(0);
    let symbols = arg.free_symbols();
    let [z] = &symbols[..] else { none() };
    let wild = |name: &str| {
        crate::symbol::wild_with(
            name,
            vec![crate::basic::Pattern::Expr(z.clone())],
            vec![],
            &[],
        )
    };
    let (c, d, m, n) = (wild("c"), wild("d"), wild("m"), wild("n"));
    let Some(found) = arg.match_(&(&c * pow(&(&d * pow(z, &n)), &m))) else {
        none()
    };
    let get = |w: &Expr| found.get(w).expect("a wild's match").clone();
    let m = get(&m);
    if !yes((int(3) * &m).is_integer()) {
        none();
    }
    let (c, d, n) = (get(&c), get(&d), get(&n));
    let whole = pow(&(&d * pow(z, &n)), &m);
    let split = pow(&d, &m) * pow(z, &(&m * &n));
    let newarg = c * &split;
    let pf = if inverted {
        split / whole
    } else {
        whole / split
    };
    (pf, newarg)
}

/// `besseli._eval_rewrite_as_tractable`.
fn besseli_rewrite_tractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (nu, z) = (&args[0], &args[1]);
    yes(z.is_extended_real()).then(|| exp(z) * scaled_besseli(nu, z))
}

/// `besselk._eval_rewrite_as_tractable`.
fn besselk_rewrite_tractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (nu, z) = (&args[0], &args[1]);
    yes(z.is_extended_real()).then(|| exp(&-z) * scaled_besselk(nu, z))
}

// ---------------------------------------------------------------------------
// besselj

/// The head of `besselj`.
pub struct BesseljHead;

impl Head for BesseljHead {
    fn class_id(&self) -> C {
        C::Besselj
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::nseries;
        leading_term = series::leading_term;
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        bessel_fdiff(e, argindex)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        bessel_conjugate(e)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let nu = &args[0];
        let z = &args[1];
        if yes(z.is_zero()) {
            if yes(nu.is_zero()) {
                return Some(s::one());
            } else if yes(nu.is_integer()) && nu.is_zero() == Some(false)
                || yes(re(nu).is_positive())
            {
                return Some(s::zero());
            } else if yes(re(nu).is_negative()) && !(nu.is_integer() == Some(true)) {
                return Some(s::complex_infinity());
            } else if yes(nu.is_imaginary()) {
                return Some(s::nan());
            }
        }
        if z.is_cls(C::Infinity) || z.is_cls(C::NegativeInfinity) {
            return Some(s::zero());
        }
        if z.could_extract_minus_sign() {
            return Some(pow(z, nu) * pow(&-z, &-nu) * besselj(nu, &-z));
        }
        if yes(nu.is_integer()) {
            if nu.could_extract_minus_sign() {
                return Some(minus_one_to(&-nu) * besselj(&-nu, z));
            }
            let newz = z.extract_multiplicatively(&i());
            if let Some(newz) = newz.as_ref().filter(|z| z.truthy()) {
                return Some(pow(&i(), nu) * besseli(nu, newz));
            }
        }
        if yes(nu.is_integer()) {
            let newz = unpol(z);
            if !py_eq(&newz, z) {
                return Some(besselj(nu, &newz));
            }
        } else {
            let (newz, n) = z.extract_branch_factor();
            if !py_eq(&n, &s::zero()) {
                return Some(exp(&(int(2) * &n * pi() * nu * i())) * besselj(nu, &newz));
            }
        }
        let nnu = unpol(nu);
        if !py_eq(nu, &nnu) {
            return Some(besselj(&nnu, z));
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("besselj._eval_is_extended_real") => (|| {
                let (nu, z) = (e.arg(0), e.arg(1));
                if yes(nu.is_integer()) && yes(z.is_extended_real()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `besselj._eval_rewrite_as_besseli`.
fn besselj_rewrite_besseli(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(exp(&(i() * pi() * nu / 2)) * besseli(nu, &(polar_lift(&-i()) * z)))
}

/// `besselj._eval_rewrite_as_bessely`.
fn besselj_rewrite_bessely(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    if nu.is_integer() == Some(false) {
        return Some(csc(&(pi() * nu)) * bessely(&-nu, z) - cot(&(pi() * nu)) * bessely(nu, z));
    }
    None
}

/// `besselj._eval_rewrite_as_jn`.
fn besselj_rewrite_jn(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(sqrt(&(int(2) * z / pi())) * jn(&(nu - s::half()), e.arg(1)))
}

// ---------------------------------------------------------------------------
// bessely

/// The head of `bessely`.
pub struct BesselyHead;

impl Head for BesselyHead {
    fn class_id(&self) -> C {
        C::Bessely
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::bessely_nseries;
        leading_term = series::leading_term;
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        bessel_fdiff(e, argindex)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        bessel_conjugate(e)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let nu = &args[0];
        let z = &args[1];
        if yes(z.is_zero()) {
            if yes(nu.is_zero()) {
                return Some(s::negative_infinity());
            } else if re(nu).is_zero() == Some(false) {
                return Some(s::complex_infinity());
            } else if yes(re(nu).is_zero()) {
                return Some(s::nan());
            }
        }
        if z.is_cls(C::Infinity) || z.is_cls(C::NegativeInfinity) {
            return Some(s::zero());
        }
        if py_eq(z, &(i() * s::infinity())) {
            return Some(exp(&(i() * pi() * (nu + 1) / 2)) * s::infinity());
        }
        if py_eq(z, &(i() * s::negative_infinity())) {
            return Some(exp(&(-i() * pi() * (nu + 1) / 2)) * s::infinity());
        }
        if yes(nu.is_integer()) && nu.could_extract_minus_sign() {
            return Some(minus_one_to(&-nu) * bessely(&-nu, z));
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("bessely._eval_is_extended_real") => (|| {
                let (nu, z) = (e.arg(0), e.arg(1));
                if yes(nu.is_integer()) && yes(z.is_positive()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `bessely._eval_rewrite_as_besselj`.
fn bessely_rewrite_besselj(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    if nu.is_integer() == Some(false) {
        return Some(csc(&(pi() * nu)) * (cos(&(pi() * nu)) * besselj(nu, z) - besselj(&-nu, z)));
    }
    None
}

/// `bessely._eval_rewrite_as_besseli`.
fn bessely_rewrite_besseli(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let _nu = &args[0];
    let _z = &args[1];
    let aj = bessely_rewrite_besselj(e, e.args(), h)?;
    if aj.truthy() {
        return Some(aj.rewrite("besseli"));
    }
    None
}

/// `bessely._eval_rewrite_as_yn`.
fn bessely_rewrite_yn(e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(sqrt(&(int(2) * z / pi())) * yn(&(nu - s::half()), e.arg(1)))
}

// ---------------------------------------------------------------------------
// besseli

/// The head of `besseli`.
pub struct BesseliHead;

impl Head for BesseliHead {
    fn class_id(&self) -> C {
        C::Besseli
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::nseries;
        leading_term = series::leading_term;
        aseries = series::aseries;
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        bessel_fdiff(e, argindex)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        bessel_conjugate(e)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let nu = &args[0];
        let z = &args[1];
        if yes(z.is_zero()) {
            if yes(nu.is_zero()) {
                return Some(s::one());
            } else if yes(nu.is_integer()) && nu.is_zero() == Some(false)
                || yes(re(nu).is_positive())
            {
                return Some(s::zero());
            } else if yes(re(nu).is_negative()) && !(nu.is_integer() == Some(true)) {
                return Some(s::complex_infinity());
            } else if yes(nu.is_imaginary()) {
                return Some(s::nan());
            }
        }
        if im(z).is_cls(C::Infinity) || im(z).is_cls(C::NegativeInfinity) {
            return Some(s::zero());
        }
        if z.is_cls(C::Infinity) {
            return Some(s::infinity());
        }
        if z.is_cls(C::NegativeInfinity) {
            return Some(minus_one_to(nu) * s::infinity());
        }
        if z.could_extract_minus_sign() {
            return Some(pow(z, nu) * pow(&-z, &-nu) * besseli(nu, &-z));
        }
        if yes(nu.is_integer()) {
            if nu.could_extract_minus_sign() {
                return Some(besseli(&-nu, z));
            }
            let newz = z.extract_multiplicatively(&i());
            if let Some(newz) = newz.as_ref().filter(|z| z.truthy()) {
                return Some(pow(&i(), &-nu) * besselj(nu, &-newz));
            }
        }
        if yes(nu.is_integer()) {
            let newz = unpol(z);
            if !py_eq(&newz, z) {
                return Some(besseli(nu, &newz));
            }
        } else {
            let (newz, n) = z.extract_branch_factor();
            if !py_eq(&n, &s::zero()) {
                return Some(exp(&(int(2) * &n * pi() * nu * i())) * besseli(nu, &newz));
            }
        }
        let nnu = unpol(nu);
        if !py_eq(nu, &nnu) {
            return Some(besseli(&nnu, z));
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("besseli._eval_is_extended_real") => (|| {
                let (nu, z) = (e.arg(0), e.arg(1));
                if yes(nu.is_integer()) && yes(z.is_extended_real()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `besseli._eval_rewrite_as_besselj`.
fn besseli_rewrite_besselj(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(exp(&(-i() * pi() * nu / 2)) * besselj(nu, &(polar_lift(&i()) * z)))
}

/// `besseli._eval_rewrite_as_bessely`.
fn besseli_rewrite_bessely(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let _nu = &args[0];
    let _z = &args[1];
    let aj = besseli_rewrite_besselj(e, e.args(), h)?;
    if aj.truthy() {
        return Some(aj.rewrite("bessely"));
    }
    None
}

/// `besseli._eval_rewrite_as_jn`.
fn besseli_rewrite_jn(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let _nu = &args[0];
    let _z = &args[1];
    Some(besseli_rewrite_besselj(e, e.args(), h)?.rewrite("jn"))
}

// ---------------------------------------------------------------------------
// besselk

/// The head of `besselk`.
pub struct BesselkHead;

impl Head for BesselkHead {
    fn class_id(&self) -> C {
        C::Besselk
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::besselk_nseries;
        leading_term = series::besselk_leading_term;
        aseries = series::aseries;
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        bessel_fdiff(e, argindex)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        bessel_conjugate(e)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let nu = &args[0];
        let z = &args[1];
        if yes(z.is_zero()) {
            if yes(nu.is_zero()) {
                return Some(s::infinity());
            } else if re(nu).is_zero() == Some(false) {
                return Some(s::complex_infinity());
            } else if yes(re(nu).is_zero()) {
                return Some(s::nan());
            }
        }
        if z.is_cls(C::Infinity)
            || py_eq(z, &(i() * s::infinity()))
            || py_eq(z, &(i() * s::negative_infinity()))
        {
            return Some(s::zero());
        }
        if yes(nu.is_integer()) && nu.could_extract_minus_sign() {
            return Some(besselk(&-nu, z));
        }
        None
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("besselk._eval_is_extended_real") => (|| {
                let (nu, z) = (e.arg(0), e.arg(1));
                if yes(nu.is_integer()) && yes(z.is_positive()) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `besselk._eval_rewrite_as_besseli`.
fn besselk_rewrite_besseli(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    if nu.is_integer() == Some(false) {
        return Some(pi() * csc(&(pi() * nu)) * (besseli(&-nu, z) - besseli(nu, z)) / 2);
    }
    None
}

/// `besselk._eval_rewrite_as_besselj`.
fn besselk_rewrite_besselj(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let _nu = &args[0];
    let _z = &args[1];
    let ai = besselk_rewrite_besseli(e, e.args(), h)?;
    if ai.truthy() {
        return Some(ai.rewrite("besselj"));
    }
    None
}

/// `besselk._eval_rewrite_as_bessely`.
fn besselk_rewrite_bessely(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let _nu = &args[0];
    let _z = &args[1];
    let aj = besselk_rewrite_besselj(e, e.args(), h)?;
    if aj.truthy() {
        return Some(aj.rewrite("bessely"));
    }
    None
}

/// `besselk._eval_rewrite_as_yn`.
fn besselk_rewrite_yn(e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let _nu = &args[0];
    let _z = &args[1];
    let ay = besselk_rewrite_bessely(e, e.args(), h)?;
    if ay.truthy() {
        return Some(ay.rewrite("yn"));
    }
    None
}

// ---------------------------------------------------------------------------
// hankel1

/// The head of `hankel1`.
pub struct Hankel1Head;

impl Head for Hankel1Head {
    fn class_id(&self) -> C {
        C::Hankel1
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        bessel_fdiff(e, argindex)
    }

    /// (`BesselBase.eval` returns `None`.)
    fn eval(&self, _args: &[Expr]) -> Option<Expr> {
        None
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let z = e.arg(1);
        if z.is_extended_negative() == Some(false) {
            return Some(hankel2(&conjugate(e.arg(0)), &conjugate(z)));
        }
        None
    }
}

// ---------------------------------------------------------------------------
// hankel2

/// The head of `hankel2`.
pub struct Hankel2Head;

impl Head for Hankel2Head {
    fn class_id(&self) -> C {
        C::Hankel2
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        bessel_fdiff(e, argindex)
    }

    /// (`BesselBase.eval` returns `None`.)
    fn eval(&self, _args: &[Expr]) -> Option<Expr> {
        None
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        let z = e.arg(1);
        if z.is_extended_negative() == Some(false) {
            return Some(hankel1(&conjugate(e.arg(0)), &conjugate(z)));
        }
        None
    }
}

// ---------------------------------------------------------------------------
// jn

/// The head of `jn`.
pub struct JnHead;

impl Head for JnHead {
    fn class_id(&self) -> C {
        C::Jn
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        spherical_fdiff(e, argindex)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        bessel_conjugate(e)
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        spherical_evalf(e, prec)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let nu = &args[0];
        let z = &args[1];
        if yes(z.is_zero()) {
            if yes(nu.is_zero()) {
                return Some(s::one());
            } else if yes(nu.is_integer()) {
                if yes(nu.is_positive()) {
                    return Some(s::zero());
                }
                return Some(s::complex_infinity());
            }
        }
        if z.is_cls(C::NegativeInfinity) || z.is_cls(C::Infinity) {
            return Some(s::zero());
        }
        None
    }
}

/// `jn._eval_rewrite_as_besselj`.
fn jn_rewrite_besselj(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(sqrt(&(pi() / (int(2) * z))) * besselj(&(nu + s::half()), z))
}

/// `jn._eval_rewrite_as_bessely`.
fn jn_rewrite_bessely(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(minus_one_to(nu) * sqrt(&(pi() / (int(2) * z))) * bessely(&(-nu - s::half()), z))
}

/// `jn._eval_rewrite_as_yn`.
fn jn_rewrite_yn(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(minus_one_to(nu) * yn(&(-nu - 1), z))
}

// ---------------------------------------------------------------------------
// yn

/// The head of `yn`.
pub struct YnHead;

impl Head for YnHead {
    fn class_id(&self) -> C {
        C::Yn
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        spherical_fdiff(e, argindex)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        bessel_conjugate(e)
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        spherical_evalf(e, prec)
    }

    /// (`BesselBase.eval` returns `None`.)
    fn eval(&self, _args: &[Expr]) -> Option<Expr> {
        None
    }
}

/// `yn._eval_rewrite_as_besselj`.
fn yn_rewrite_besselj(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    // @assume_integer_order
    if !yes(nu.is_integer()) {
        return None;
    }
    Some(minus_one_to(&(nu + 1)) * sqrt(&(pi() / (int(2) * z))) * besselj(&(-nu - s::half()), z))
}

/// `yn._eval_rewrite_as_bessely`.
fn yn_rewrite_bessely(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    // @assume_integer_order
    if !yes(nu.is_integer()) {
        return None;
    }
    Some(sqrt(&(pi() / (int(2) * z))) * bessely(&(nu + s::half()), z))
}

/// `yn._eval_rewrite_as_jn`.
fn yn_rewrite_jn(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(minus_one_to(&(nu + 1)) * jn(&(-nu - 1), z))
}

// ---------------------------------------------------------------------------
// hn1

/// The head of `hn1`.
pub struct Hn1Head;

impl Head for Hn1Head {
    fn class_id(&self) -> C {
        C::Hn1
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        spherical_fdiff(e, argindex)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        bessel_conjugate(e)
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        spherical_evalf(e, prec)
    }

    /// (`BesselBase.eval` returns `None`.)
    fn eval(&self, _args: &[Expr]) -> Option<Expr> {
        None
    }
}

/// `hn1._eval_rewrite_as_hankel1`.
fn hn1_rewrite_hankel1(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    // @assume_integer_order
    if !yes(nu.is_integer()) {
        return None;
    }
    Some(sqrt(&(pi() / (int(2) * z))) * hankel1(nu, z))
}

// ---------------------------------------------------------------------------
// hn2

/// The head of `hn2`.
pub struct Hn2Head;

impl Head for Hn2Head {
    fn class_id(&self) -> C {
        C::Hn2
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        spherical_fdiff(e, argindex)
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        bessel_conjugate(e)
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        spherical_evalf(e, prec)
    }

    /// (`BesselBase.eval` returns `None`.)
    fn eval(&self, _args: &[Expr]) -> Option<Expr> {
        None
    }
}

/// `hn2._eval_rewrite_as_hankel2`.
fn hn2_rewrite_hankel2(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    // @assume_integer_order
    if !yes(nu.is_integer()) {
        return None;
    }
    Some(sqrt(&(pi() / (int(2) * z))) * hankel2(nu, z))
}

// ---------------------------------------------------------------------------
// airyai

/// The head of `airyai`.
pub struct AiryaiHead;

impl Head for AiryaiHead {
    fn class_id(&self) -> C {
        C::Airyai
    }

    crate::series::hooks::series_hooks! {
        taylor_term = super::taylor::taylor_term;
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn as_real_imag(&self, e: &Expr, _deep: bool, _hints: &Hints) -> Option<(Expr, Expr)> {
        Some(airy_as_real_imag(e))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("AiryBase._eval_is_extended_real") => e.arg(0).is_extended_real(),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if arg.is_Number() {
            if arg.is_cls(C::NaN) {
                return Some(s::nan());
            } else if arg.is_cls(C::Infinity) {
                return Some(s::zero());
            } else if arg.is_cls(C::NegativeInfinity) {
                return Some(s::zero());
            } else if yes(arg.is_zero()) {
                return Some(
                    s::one() / (pow(&int(3), &Expr::rational(2, 3)) * gamma(&Expr::rational(2, 3))),
                );
            }
        }
        if yes(arg.is_zero()) {
            return Some(
                s::one() / (pow(&int(3), &Expr::rational(2, 3)) * gamma(&Expr::rational(2, 3))),
            );
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            airyaiprime(e.arg(0))
        } else {
            argument_index_error(e, argindex)
        }
    }
}

/// `airyai._eval_rewrite_as_besselj`.
fn airyai_rewrite_besselj(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let ot = Expr::rational(1, 3);
    let tt = Expr::rational(2, 3);
    let a = pow(&-z, &Expr::rational(3, 2));
    if yes(re(z).is_negative()) {
        return Some(&ot * sqrt(&-z) * (besselj(&-&ot, &(&tt * &a)) + besselj(&ot, &(&tt * &a))));
    }
    None
}

/// `airyai._eval_rewrite_as_besseli`.
fn airyai_rewrite_besseli(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let ot = Expr::rational(1, 3);
    let tt = Expr::rational(2, 3);
    let a = pow(z, &Expr::rational(3, 2));
    if yes(re(z).is_positive()) {
        return Some(&ot * sqrt(z) * (besseli(&-&ot, &(&tt * &a)) - besseli(&ot, &(&tt * &a))));
    }
    Some(
        &ot * (pow(&a, &ot) * besseli(&-&ot, &(&tt * &a))
            - z * pow(&a, &-&ot) * besseli(&ot, &(&tt * &a))),
    )
}

/// `airyai._eval_rewrite_as_hyper`.
fn airyai_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let pf1 = s::one() / (pow(&int(3), &Expr::rational(2, 3)) * gamma(&Expr::rational(2, 3)));
    let pf2 = z / (root(&int(3), 3) * gamma(&Expr::rational(1, 3)));
    Some(
        &pf1 * hyper(&[], &[Expr::rational(2, 3)], &(z.powi(3) / 9))
            - &pf2 * hyper(&[], &[Expr::rational(4, 3)], &(z.powi(3) / 9)),
    )
}

/// `airyai._eval_expand_func`.
fn airyai_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (pf, newarg) = airy_split(e, false);
    s::half()
        * ((&pf + s::one()) * airyai(&newarg) - (&pf - s::one()) / sqrt(&int(3)) * airybi(&newarg))
}

// ---------------------------------------------------------------------------
// airybi

/// The head of `airybi`.
pub struct AirybiHead;

impl Head for AirybiHead {
    fn class_id(&self) -> C {
        C::Airybi
    }

    crate::series::hooks::series_hooks! {
        taylor_term = super::taylor::taylor_term;
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn as_real_imag(&self, e: &Expr, _deep: bool, _hints: &Hints) -> Option<(Expr, Expr)> {
        Some(airy_as_real_imag(e))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("AiryBase._eval_is_extended_real") => e.arg(0).is_extended_real(),
            _ => default_eval_is(e, fact),
        }
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if arg.is_Number() {
            if arg.is_cls(C::NaN) {
                return Some(s::nan());
            } else if arg.is_cls(C::Infinity) {
                return Some(s::infinity());
            } else if arg.is_cls(C::NegativeInfinity) {
                return Some(s::zero());
            } else if yes(arg.is_zero()) {
                return Some(
                    s::one() / (pow(&int(3), &Expr::rational(1, 6)) * gamma(&Expr::rational(2, 3))),
                );
            }
        }
        if yes(arg.is_zero()) {
            return Some(
                s::one() / (pow(&int(3), &Expr::rational(1, 6)) * gamma(&Expr::rational(2, 3))),
            );
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            airybiprime(e.arg(0))
        } else {
            argument_index_error(e, argindex)
        }
    }
}

/// `airybi._eval_rewrite_as_besselj`.
fn airybi_rewrite_besselj(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let ot = Expr::rational(1, 3);
    let tt = Expr::rational(2, 3);
    let a = pow(&-z, &Expr::rational(3, 2));
    if yes(re(z).is_negative()) {
        return Some(sqrt(&(-z / 3)) * (besselj(&-&ot, &(&tt * &a)) - besselj(&ot, &(&tt * &a))));
    }
    None
}

/// `airybi._eval_rewrite_as_besseli`.
fn airybi_rewrite_besseli(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let ot = Expr::rational(1, 3);
    let tt = Expr::rational(2, 3);
    let a = pow(z, &Expr::rational(3, 2));
    if yes(re(z).is_positive()) {
        Some(sqrt(z) / sqrt(&int(3)) * (besseli(&-&ot, &(&tt * &a)) + besseli(&ot, &(&tt * &a))))
    } else {
        let b = pow(&a, &ot);
        let c = pow(&a, &-&ot);
        Some(sqrt(&ot) * (&b * besseli(&-&ot, &(&tt * &a)) + z * &c * besseli(&ot, &(&tt * &a))))
    }
}

/// `airybi._eval_rewrite_as_hyper`.
fn airybi_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let pf1 = s::one() / (root(&int(3), 6) * gamma(&Expr::rational(2, 3)));
    let pf2 = z * root(&int(3), 6) / gamma(&Expr::rational(1, 3));
    Some(
        &pf1 * hyper(&[], &[Expr::rational(2, 3)], &(z.powi(3) / 9))
            + &pf2 * hyper(&[], &[Expr::rational(4, 3)], &(z.powi(3) / 9)),
    )
}

/// `airybi._eval_expand_func`.
fn airybi_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (pf, newarg) = airy_split(e, false);
    s::half()
        * (sqrt(&int(3)) * (s::one() - &pf) * airyai(&newarg) + (s::one() + &pf) * airybi(&newarg))
}

// ---------------------------------------------------------------------------
// airyaiprime

/// The head of `airyaiprime`.
pub struct AiryaiprimeHead;

impl Head for AiryaiprimeHead {
    fn class_id(&self) -> C {
        C::Airyaiprime
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn as_real_imag(&self, e: &Expr, _deep: bool, _hints: &Hints) -> Option<(Expr, Expr)> {
        Some(airy_as_real_imag(e))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("AiryBase._eval_is_extended_real") => e.arg(0).is_extended_real(),
            _ => default_eval_is(e, fact),
        }
    }

    /// `mp.airyai(z, derivative=1)`.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let mut args = mpmath_args(e.args(), prec);
        args.push(N::from(1));
        Some(mpmath_eval("airyai", &args, prec))
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if arg.is_Number() {
            if arg.is_cls(C::NaN) {
                return Some(s::nan());
            } else if arg.is_cls(C::Infinity) {
                return Some(s::zero());
            }
        }
        if yes(arg.is_zero()) {
            return Some(
                s::negative_one()
                    / (pow(&int(3), &Expr::rational(1, 3)) * gamma(&Expr::rational(1, 3))),
            );
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            e.arg(0) * airyai(e.arg(0))
        } else {
            argument_index_error(e, argindex)
        }
    }
}

/// `airyaiprime._eval_rewrite_as_besselj`.
fn airyaiprime_rewrite_besselj(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let tt = Expr::rational(2, 3);
    let a = pow(&-z, &Expr::rational(3, 2));
    if yes(re(z).is_negative()) {
        return Some(z / 3 * (besselj(&-&tt, &(&tt * &a)) - besselj(&tt, &(&tt * &a))));
    }
    None
}

/// `airyaiprime._eval_rewrite_as_besseli`.
fn airyaiprime_rewrite_besseli(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let ot = Expr::rational(1, 3);
    let tt = Expr::rational(2, 3);
    let a = &tt * pow(z, &Expr::rational(3, 2));
    if yes(re(z).is_positive()) {
        Some(z / 3 * (besseli(&tt, &a) - besseli(&-&tt, &a)))
    } else {
        let a = pow(z, &Expr::rational(3, 2));
        let b = pow(&a, &tt);
        let c = pow(&a, &-&tt);
        Some(&ot * (z.powi(2) * &c * besseli(&tt, &(&tt * &a)) - &b * besseli(&-&ot, &(&tt * &a))))
    }
}

/// `airyaiprime._eval_rewrite_as_hyper`.
fn airyaiprime_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let pf1 =
        z.powi(2) / (int(2) * pow(&int(3), &Expr::rational(2, 3)) * gamma(&Expr::rational(2, 3)));
    let pf2 = s::one() / (root(&int(3), 3) * gamma(&Expr::rational(1, 3)));
    Some(
        &pf1 * hyper(&[], &[Expr::rational(5, 3)], &(z.powi(3) / 9))
            - &pf2 * hyper(&[], &[Expr::rational(1, 3)], &(z.powi(3) / 9)),
    )
}

/// `airyaiprime._eval_expand_func`.
fn airyaiprime_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (pf, newarg) = airy_split(e, true);
    s::half()
        * ((&pf + s::one()) * airyaiprime(&newarg)
            + (&pf - s::one()) / sqrt(&int(3)) * airybiprime(&newarg))
}

// ---------------------------------------------------------------------------
// airybiprime

/// The head of `airybiprime`.
pub struct AirybiprimeHead;

impl Head for AirybiprimeHead {
    fn class_id(&self) -> C {
        C::Airybiprime
    }

    fn eval_conjugate(&self, e: &Expr) -> Option<Expr> {
        Some(call(e.cls(), vec![conjugate(e.arg(0))]))
    }

    fn as_real_imag(&self, e: &Expr, _deep: bool, _hints: &Hints) -> Option<(Expr, Expr)> {
        Some(airy_as_real_imag(e))
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("AiryBase._eval_is_extended_real") => e.arg(0).is_extended_real(),
            _ => default_eval_is(e, fact),
        }
    }

    /// `mp.airybi(z, derivative=1)`.
    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        let mut args = mpmath_args(e.args(), prec);
        args.push(N::from(1));
        Some(mpmath_eval("airybi", &args, prec))
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        if arg.is_Number() {
            if arg.is_cls(C::NaN) {
                return Some(s::nan());
            } else if arg.is_cls(C::Infinity) {
                return Some(s::infinity());
            } else if arg.is_cls(C::NegativeInfinity) {
                return Some(s::zero());
            } else if yes(arg.is_zero()) {
                return Some(pow(&int(3), &Expr::rational(1, 6)) / gamma(&Expr::rational(1, 3)));
            }
        }
        if yes(arg.is_zero()) {
            return Some(pow(&int(3), &Expr::rational(1, 6)) / gamma(&Expr::rational(1, 3)));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        if argindex == 1 {
            e.arg(0) * airybi(e.arg(0))
        } else {
            argument_index_error(e, argindex)
        }
    }
}

/// `airybiprime._eval_rewrite_as_besselj`.
fn airybiprime_rewrite_besselj(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let tt = Expr::rational(2, 3);
    let a = &tt * pow(&-z, &Expr::rational(3, 2));
    if yes(re(z).is_negative()) {
        return Some(-z / sqrt(&int(3)) * (besselj(&-&tt, &a) + besselj(&tt, &a)));
    }
    None
}

/// `airybiprime._eval_rewrite_as_besseli`.
fn airybiprime_rewrite_besseli(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let ot = Expr::rational(1, 3);
    let tt = Expr::rational(2, 3);
    let a = &tt * pow(z, &Expr::rational(3, 2));
    if yes(re(z).is_positive()) {
        Some(z / sqrt(&int(3)) * (besseli(&-&tt, &a) + besseli(&tt, &a)))
    } else {
        let a = pow(z, &Expr::rational(3, 2));
        let b = pow(&a, &tt);
        let c = pow(&a, &-&tt);
        Some(
            sqrt(&ot)
                * (&b * besseli(&-&tt, &(&tt * &a)) + z.powi(2) * &c * besseli(&tt, &(&tt * &a))),
        )
    }
}

/// `airybiprime._eval_rewrite_as_hyper`.
fn airybiprime_rewrite_hyper(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let z = &args[0];
    let pf1 = z.powi(2) / (int(2) * root(&int(3), 6) * gamma(&Expr::rational(2, 3)));
    let pf2 = root(&int(3), 6) / gamma(&Expr::rational(1, 3));
    Some(
        &pf1 * hyper(&[], &[Expr::rational(5, 3)], &(z.powi(3) / 9))
            + &pf2 * hyper(&[], &[Expr::rational(1, 3)], &(z.powi(3) / 9)),
    )
}

/// `airybiprime._eval_expand_func`.
fn airybiprime_expand_func(e: &Expr, _h: &Hints) -> Expr {
    let (pf, newarg) = airy_split(e, true);
    s::half()
        * (sqrt(&int(3)) * (&pf - s::one()) * airyaiprime(&newarg)
            + (&pf + s::one()) * airybiprime(&newarg))
}

// ---------------------------------------------------------------------------
// marcumq

/// The head of `marcumq`.
pub struct MarcumqHead;

impl Head for MarcumqHead {
    fn class_id(&self) -> C {
        C::Marcumq
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let m = &args[0];
        let a = &args[1];
        let b = &args[2];
        if a.is_cls(C::Zero) {
            if m.is_cls(C::Zero) && b.is_cls(C::Zero) {
                return Some(s::zero());
            }
            return Some(uppergamma(m, &(b.powi(2) * s::half())) / gamma(m));
        }
        if m.is_cls(C::Zero) && b.is_cls(C::Zero) {
            return Some(s::one() - s::one() / exp(&(a.powi(2) * s::half())));
        }
        if py_eq(a, b) {
            if m.is_cls(C::One) {
                return Some(
                    (s::one() + exp(&-a.powi(2)) * besseli(&s::zero(), &a.powi(2))) * s::half(),
                );
            }
            if py_eq(m, &int(2)) {
                return Some(
                    s::half()
                        + s::half() * exp(&-a.powi(2)) * besseli(&s::zero(), &a.powi(2))
                        + exp(&-a.powi(2)) * besseli(&s::one(), &a.powi(2)),
                );
            }
        }
        if yes(a.is_zero()) {
            if yes(m.is_zero()) && yes(b.is_zero()) {
                return Some(s::zero());
            }
            return Some(uppergamma(m, &(b.powi(2) * s::half())) / gamma(m));
        }
        if yes(m.is_zero()) && yes(b.is_zero()) {
            return Some(s::one() - s::one() / exp(&(a.powi(2) * s::half())));
        }
        None
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let (m, a, b) = (e.arg(0), e.arg(1), e.arg(2));
        if argindex == 2 {
            a * (-marcumq(m, a, b) + marcumq(&(s::one() + m), a, b))
        } else if argindex == 3 {
            -pow(b, m) / pow(a, &(m - 1))
                * exp(&(-(a.powi(2) + b.powi(2)) / 2))
                * besseli(&(m - 1), &(a * b))
        } else {
            argument_index_error(e, argindex)
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        match e.handler_owner(fact) {
            Some("marcumq._eval_is_zero") => (|| {
                if e.args().iter().all(|a| yes(a.is_zero())) {
                    return Some(true);
                }
                None
            })(),
            _ => default_eval_is(e, fact),
        }
    }
}

/// `kwargs.get(name, default)`.
fn hint_symbol(h: &Hints, name: &str, default: impl Fn() -> Expr) -> Expr {
    match h.get(name) {
        Some(HintValue::Expr(x)) => x.clone(),
        _ => default(),
    }
}

/// `marcumq._eval_rewrite_as_Integral`.
fn marcumq_rewrite_integral(_e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let (m, a, b) = (&args[0], &args[1], &args[2]);
    let x = hint_symbol(h, "x", || dummy(Some("x"), &[]));
    let f = pow(&x, m) * exp(&(-(x.powi(2) + a.powi(2)) / 2)) * besseli(&(m - 1), &(a * &x));
    Some(pow(a, &(s::one() - m)) * integral_over(&f, &x, b, &s::infinity()))
}

/// `marcumq._eval_rewrite_as_Sum`.
fn marcumq_rewrite_sum(_e: &Expr, args: &[Expr], h: &Hints) -> Option<Expr> {
    let (m, a, b) = (&args[0], &args[1], &args[2]);
    let k = hint_symbol(h, "k", || dummy(Some("k"), &[]));
    let f = pow(&(a / b), &k) * besseli(&k, &(a * b));
    Some(exp(&(-(a.powi(2) + b.powi(2)) / 2)) * sum_over(&f, &k, &(s::one() - m), &s::infinity()))
}

/// `marcumq._eval_rewrite_as_besseli`.
fn marcumq_rewrite_besseli(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let (m, a, b) = (&args[0], &args[1], &args[2]);
    if !py_eq(a, b) {
        return None;
    }
    let a2 = a.powi(2);
    let decay = exp(&-&a2);
    if py_eq(m, &s::one()) {
        return Some((s::one() + decay * besseli(&s::zero(), &a2)) / 2);
    }
    if m.is_Integer() && ops::ge(m, &int(2)).truthy() {
        let sum = crate::add::add((1..small_int(m)).map(|k| besseli(&int(k), &a2)).collect());
        return Some(s::half() + &decay * besseli(&s::zero(), &a2) / 2 + &decay * sum);
    }
    None
}

// ---------------------------------------------------------------------------
// _besseli

/// The head of `_besseli`.
pub struct BesseliScaledHead;

impl Head for BesseliScaledHead {
    fn class_id(&self) -> C {
        C::BesseliScaled
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::scaled_nseries;
        aseries = series::aseries;
    }
}

/// `_besseli._eval_rewrite_as_intractable`.
fn scaled_besseli_rewrite_intractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(exp(&-z) * besseli(nu, z))
}

// ---------------------------------------------------------------------------
// _besselk

/// The head of `_besselk`.
pub struct BesselkScaledHead;

impl Head for BesselkScaledHead {
    fn class_id(&self) -> C {
        C::BesselkScaled
    }

    crate::series::hooks::series_hooks! {
        nseries_to = series::scaled_nseries;
        aseries = series::aseries;
    }
}

/// `_besselk._eval_rewrite_as_intractable`.
fn scaled_besselk_rewrite_intractable(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    let nu = &args[0];
    let z = &args[1];
    Some(exp(z) * besselk(nu, z))
}

/// The rewrites of this module: (defining class, target, function).
pub(crate) static REWRITES: &[(&str, &str, RewriteFn)] = &[
    ("besselj", "besseli", besselj_rewrite_besseli),
    ("besseli", "tractable", besseli_rewrite_tractable),
    ("besselk", "tractable", besselk_rewrite_tractable),
    ("SphericalHankelBase", "besselj", hankel_rewrite_besselj),
    ("SphericalHankelBase", "bessely", hankel_rewrite_bessely),
    ("SphericalHankelBase", "yn", hankel_rewrite_yn),
    ("SphericalHankelBase", "jn", hankel_rewrite_jn),
    ("besselj", "bessely", besselj_rewrite_bessely),
    ("besselj", "jn", besselj_rewrite_jn),
    ("bessely", "besselj", bessely_rewrite_besselj),
    ("bessely", "besseli", bessely_rewrite_besseli),
    ("bessely", "yn", bessely_rewrite_yn),
    ("besseli", "besselj", besseli_rewrite_besselj),
    ("besseli", "bessely", besseli_rewrite_bessely),
    ("besseli", "jn", besseli_rewrite_jn),
    ("besselk", "besseli", besselk_rewrite_besseli),
    ("besselk", "besselj", besselk_rewrite_besselj),
    ("besselk", "bessely", besselk_rewrite_bessely),
    ("besselk", "yn", besselk_rewrite_yn),
    ("jn", "besselj", jn_rewrite_besselj),
    ("jn", "bessely", jn_rewrite_bessely),
    ("jn", "yn", jn_rewrite_yn),
    ("yn", "besselj", yn_rewrite_besselj),
    ("yn", "bessely", yn_rewrite_bessely),
    ("yn", "jn", yn_rewrite_jn),
    ("hn1", "hankel1", hn1_rewrite_hankel1),
    ("hn2", "hankel2", hn2_rewrite_hankel2),
    ("airyai", "besselj", airyai_rewrite_besselj),
    ("airyai", "besseli", airyai_rewrite_besseli),
    ("airyai", "hyper", airyai_rewrite_hyper),
    ("airybi", "besselj", airybi_rewrite_besselj),
    ("airybi", "besseli", airybi_rewrite_besseli),
    ("airybi", "hyper", airybi_rewrite_hyper),
    ("airyaiprime", "besselj", airyaiprime_rewrite_besselj),
    ("airyaiprime", "besseli", airyaiprime_rewrite_besseli),
    ("airyaiprime", "hyper", airyaiprime_rewrite_hyper),
    ("airybiprime", "besselj", airybiprime_rewrite_besselj),
    ("airybiprime", "besseli", airybiprime_rewrite_besseli),
    ("airybiprime", "hyper", airybiprime_rewrite_hyper),
    ("marcumq", "Integral", marcumq_rewrite_integral),
    ("marcumq", "Sum", marcumq_rewrite_sum),
    ("marcumq", "besseli", marcumq_rewrite_besseli),
    (
        "_besseli",
        "intractable",
        scaled_besseli_rewrite_intractable,
    ),
    (
        "_besselk",
        "intractable",
        scaled_besselk_rewrite_intractable,
    ),
];

/// The expand hints of this module.
pub(crate) static EXPANDS: &[(&str, &str, ExpandFn)] = &[
    ("BesselBase", "func", bessel_expand_func),
    ("SphericalBesselBase", "func", spherical_expand_func),
    ("SphericalHankelBase", "func", hankel_expand_func),
    ("AiryBase", "complex", airy_expand_complex),
    ("airyai", "func", airyai_expand_func),
    ("airybi", "func", airybi_expand_func),
    ("airyaiprime", "func", airyaiprime_expand_func),
    ("airybiprime", "func", airybiprime_expand_func),
];
