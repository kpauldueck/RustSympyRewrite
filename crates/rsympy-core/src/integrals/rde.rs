//! `sympy.integrals.rde`: the Risch differential equation `Dy + f*y == g`.
//!
//! See Chapter 6 of "Symbolic Integration I: Transcendental Functions" by
//! Manuel Bronstein.

use rsympy_num::InOrder;
use rsympy_num::Int;

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::polys::options::Options;
use crate::polys::poly::{Poly, PolyOr};
use crate::polys::polyroots::preprocess_roots;
use crate::polys::polytools::cancel;
use crate::symbol::dummy;

use super::prde;
use super::risch::{
    DifferentialExtension, as_poly, derivation, frac_in, gcdex_diophantine, must_poly, poly_has,
    poly_int, poly_of, recognize_log_derivative, splitfactor,
};

/// A numerator and a denominator.
pub type Frac = (Poly, Poly);

/// `raise NonElementaryIntegralException`.
pub fn non_elementary() -> ! {
    raise(ErrorKind::NonElementaryIntegralException, "")
}

fn type_error(what: &str) -> ! {
    raise(ErrorKind::TypeError, what)
}

fn not_implemented(what: impl Into<String>) -> ! {
    raise(ErrorKind::NotImplementedError, what)
}

// ---------------------------------------------------------------------------
// numbers

/// A degree bound: a Python `int`, or a SymPy object (`oo`, an `Integer`, a
/// symbol). Which of the two it is shows in results, and in `n < 0 is True`,
/// which no SymPy object satisfies.
#[derive(Clone, Debug, PartialEq)]
pub enum Num {
    Int(i64),
    Expr(Expr),
}

impl Num {
    pub fn expr(&self) -> Expr {
        match self {
            Num::Int(i) => int(*i),
            Num::Expr(e) => e.clone(),
        }
    }

    /// `self - k`.
    pub(super) fn minus(&self, k: i64) -> Num {
        match self {
            Num::Int(i) => Num::Int(i - k),
            Num::Expr(e) => Num::Expr(ops::sub(e, &int(k))),
        }
    }

    /// `bool(self > other)`.
    fn gt(&self, other: &Num) -> bool {
        match (self, other) {
            (Num::Int(a), Num::Int(b)) => a > b,
            _ => truth(&ops::gt(&self.expr(), &other.expr())),
        }
    }

    /// `max(self, other)`.
    fn max(self, other: Num) -> Num {
        if other.gt(&self) { other } else { self }
    }

    /// `self == k`.
    fn is(&self, k: i64) -> bool {
        match self {
            Num::Int(i) => *i == k,
            Num::Expr(e) => *e == int(k),
        }
    }
}

/// `bool(e)` of a comparison.
fn truth(e: &Expr) -> bool {
    if e.is_a(Tag::Relational) {
        type_error("cannot determine truth value of Relational");
    }
    e.truthy()
}

pub(super) fn int(i: i64) -> Expr {
    Expr::integer(Int::from(i))
}

/// An `Integer` of machine size.
pub(super) fn small(e: &Expr) -> i64 {
    match e.as_int().and_then(Int::as_i64) {
        Some(i) => i,
        None => not_ported("a degree that is no small integer"),
    }
}

/// `p.degree(t)`: `None` for `-oo`, which is less than every number.
pub(super) fn deg(p: &Poly, t: &Expr) -> Option<i64> {
    p.degree(p.level_of(t))
}

/// A degree that takes part in sums, where SymPy would go on with `-oo`.
fn finite(d: Option<i64>, what: &str) -> i64 {
    d.unwrap_or_else(|| not_ported(format!("{what} of a zero polynomial")))
}

// ---------------------------------------------------------------------------
// polynomials

/// `Poly(e, t, expand=False)`.
fn unexpanded(e: &Expr, t: &Expr) -> Poly {
    let opt = Options {
        expand: Some(false),
        ..Options::with_gens(std::slice::from_ref(t))
    };
    Poly::from_basic(e, &opt)
}

/// `c*t**m`.
fn monomial(c: &Expr, t: &Expr, m: i64) -> Expr {
    ops::mul(c, &ops::pow(t, &int(m)))
}

/// `p.as_poly(t).LC()`.
pub(super) fn lead(p: &Poly, t: &Expr) -> Expr {
    must_poly(p, std::slice::from_ref(t)).lc()
}

/// `p**n`.
pub(super) fn power(p: &Poly, n: i64) -> Poly {
    if n < 0 {
        type_error("unsupported operand type(s) for ** or pow()");
    }
    p.pow(n)
}

pub(super) fn is_zero(p: &Poly) -> bool {
    p.rep.is_zero()
}

/// `p.eval(a)` as an expression.
fn eval(p: &Poly, a: &Expr) -> Expr {
    p.eval(0, a).as_expr()
}

/// `p.diff(t)`.
pub(super) fn diff(p: &Poly, t: &Expr) -> Poly {
    p.diff(&[(p.level_of(t), 1)])
}

/// The rational numbers among `p.real_roots()`, in their order and with
/// their multiplicities, and whether those are all roots of `p`.
///
/// (No other root is ever asked for: `CRootOf` is not needed here.)
pub fn rational_roots(p: &Poly) -> (Vec<Expr>, bool) {
    if !p.is_univariate() {
        raise(
            ErrorKind::PolynomialError,
            "only univariate polynomials are allowed",
        );
    }
    let dom = p.dom();
    if dom.is_gaussian() || dom.is_alg() {
        // the roots of p.lift() that are roots of p
        let lifted = p.per(p.rep.lift());
        let mut candidates = rational_roots(&lifted).0;
        candidates.dedup();
        let mut roots = Vec::new();
        for r in candidates {
            let factor = Poly::with_domain(&ops::sub(p.generator(), &r), &p.gens, &dom.get_field());
            let mut q = p.to_field();
            while is_zero(&q.rem(&factor, true)) {
                q = q.quo(&factor, true);
                roots.push(r.clone());
            }
        }
        let all = p.degree(0).is_none_or(|n| roots.len() as i64 == n);
        return (roots, all);
    }
    let p = if dom.is_exact() {
        p.clone()
    } else {
        p.to_exact()
    };
    let degree = p.degree(0);
    let (coeff, p) = preprocess_roots(&p);
    if !p.dom().is_zz() {
        not_implemented(format!("sorted roots not supported over {:?}", p.dom()));
    }
    let mut roots = Vec::new();
    for (f, k) in p.factor_list().1 {
        if f.degree(0) == Some(1) {
            let root = ops::neg(&ops::div(&f.nth(&[0]), &f.nth(&[1])));
            roots.extend((0..k).map(|_| root.clone()));
        }
    }
    let all = degree.is_none_or(|n| roots.len() as i64 == n) && coeff.is_Rational();
    roots.in_order_by_key(|r| r.as_rational().expect("a rational root"));
    let roots: Vec<Expr> = roots.iter().map(|r| ops::mul(&coeff, r)).collect();
    (roots.into_iter().filter(Expr::is_Rational).collect(), all)
}

// ---------------------------------------------------------------------------
// the algorithms

/// `order_at(a, p, t)`: the largest `n` with `p**n | a`; `None` is `oo`.
pub fn order_at(a: &Poly, p: &Poly, t: &Expr) -> Option<i64> {
    if is_zero(a) {
        return None;
    }
    if p.py_eq(&poly_of(t, t).into_expr()) {
        let a = must_poly(a, std::slice::from_ref(t));
        let last = a.monoms(None).pop().expect("a nonzero polynomial");
        return Some(last[0]);
    }
    // binary search
    let mut powers = Vec::new();
    let mut p1 = p.clone();
    let mut tracks_power = 1;
    while is_zero(&a.rem(&p1, true)) {
        powers.push((p1.clone(), tracks_power));
        p1 = p1.mul(&p1);
        tracks_power *= 2;
    }
    let mut n = 0;
    let mut product = poly_int(1, t);
    while let Some((q, k)) = powers.pop() {
        let more = product.mul(&q);
        if is_zero(&a.rem(&more, true)) {
            n += k;
            product = more;
        }
    }
    Some(n)
}

/// `order_at_oo(a, d, t)`: the order of `a/d` at infinity; `None` is `oo`.
pub fn order_at_oo(a: &Poly, d: &Poly, t: &Expr) -> Option<i64> {
    if is_zero(a) {
        return None;
    }
    Some(finite(deg(d, t), "order_at_oo") - finite(deg(a, t), "order_at_oo"))
}

/// `order_at(a, p, t) - order_at(d, p, t)`.
pub(super) fn order_of(a: &Poly, d: &Poly, p: &Poly, t: &Expr) -> Option<i64> {
    let nd = order_at(d, p, t)
        .unwrap_or_else(|| not_ported("special_denom with a denominator that is zero"));
    Some(order_at(a, p, t)? - nd)
}

/// `weak_normalizer(a, d, DE, z)`: `(q, f - Dq/q)` with `f - Dq/q` weakly
/// normalized.
pub fn weak_normalizer(
    a: &Poly,
    d: &Poly,
    de: &DifferentialExtension,
    z: Option<&Expr>,
) -> (Poly, Frac) {
    let z = &z.map_or_else(|| dummy(Some("z"), &[]), Expr::clone);
    let t = de.t();
    let ts = std::slice::from_ref(t);
    let (dn, _) = splitfactor(d, de);

    // d1, where dn == d1*d2**2*...*dn**n is a square-free factorization
    let g = dn.gcd(&diff(&dn, t));
    let d_sqf_part = dn.quo(&g, true);
    let d1 = d_sqf_part.quo(&d_sqf_part.gcd(&g), true);

    // (its result is not used, but it may raise)
    gcdex_diophantine(
        &must_poly(&d.quo(&d1, true), ts),
        &must_poly(&d1, ts),
        &must_poly(a, ts),
    );
    let d_d1 = derivation(&d1, de);
    let r = must_poly(&a.sub(&poly_of(z, t).mul(&d_d1)), ts).resultant(&must_poly(&d1, ts));
    let r = poly_of(&r.node(), z);

    if !poly_has(&r, z) {
        return (poly_int(1, t), (a.clone(), d.clone()));
    }

    let positive = |i: &&Expr| i.is_Integer() && i.is_positive() == Some(true);
    let roots = rational_roots(&r).0;
    let q = roots
        .iter()
        .filter(positive)
        .map(|n| a.sub(&poly_of(n, t).mul(&d_d1)).gcd(&d1))
        .fold(poly_int(1, t), |q, f| q.mul(&f));

    let dq = derivation(&q, de);
    let sn = q.mul(a).sub(&d.mul(&dq));
    let sd = q.mul(d);
    (q, sn.cancel_include(&sd))
}

/// `normal_denom(fa, fd, ga, gd, DE)`: the normal part of the denominator,
/// as `(a, (ba, bd), (ca, cd), h)`.
pub fn normal_denom(
    fa: &Poly,
    fd: &Poly,
    ga: &Poly,
    gd: &Poly,
    de: &DifferentialExtension,
) -> (Poly, Frac, Frac, Poly) {
    let (dn, _) = splitfactor(fd, de);
    let (en, _) = splitfactor(gd, de);
    let (a, h) = common_denom(&dn, &en, de);
    let c = a.mul(&h);
    if !is_zero(&c.div(&en, true).1) {
        // en does not divide dn*h**2
        non_elementary();
    }
    let ca = c.mul(ga).cancel_include(gd);
    let ba = (a.mul(fa))
        .sub(&dn.mul(&derivation(&h, de)).mul(fd))
        .cancel_include(fd);
    // (dn*h, dn*h*f - dn*Dh, dn*h**2*g, h)
    (a, ba, ca, h)
}

/// `(dn*h, h)` of the normal parts of two denominators.
pub(super) fn common_denom(dn: &Poly, en: &Poly, de: &DifferentialExtension) -> Frac {
    let t = de.t();
    let p = dn.gcd(en);
    let h = en.gcd(&diff(en, t)).quo(&p.gcd(&diff(&p, t)), true);
    (dn.mul(&h), h)
}

/// The special polynomial of a case, `None` where all of `k<t>` is `k[t]`.
pub(super) fn special_poly(case: &str, t: &Expr) -> Option<Poly> {
    match case {
        "exp" => Some(poly_of(t, t)),
        "tan" => Some(poly_of(&ops::add(&ops::pow(t, &int(2)), &int(1)), t)),
        "primitive" | "base" => None,
        _ => raise(
            ErrorKind::ValueError,
            format!("case must be one of {{'exp', 'tan', 'primitive', 'base'}}, not {case}."),
        ),
    }
}

/// `-ba.eval(x)/bd.eval(x)/a.eval(x)`.
pub(super) fn minus_quotient(ba: &Poly, bd: &Poly, a: &Poly, x: &Expr) -> Expr {
    let top = match ba.eval(0, x) {
        PolyOr::Poly(p) => p.neg().as_expr(),
        PolyOr::Expr(e) => ops::neg(&e),
    };
    ops::div(&ops::div(&top, &eval(bd, x)), &eval(a, x))
}

/// `special_denom(a, ba, bd, ca, cd, DE, case)`: the special part of the
/// denominator, as `(A, B, C, 1/h)`.
#[allow(clippy::too_many_arguments)]
pub fn special_denom(
    a: &Poly,
    ba: &Poly,
    bd: &Poly,
    ca: &Poly,
    cd: &Poly,
    de: &DifferentialExtension,
    case: Option<&str>,
) -> (Poly, Poly, Poly, Poly) {
    let case = case.unwrap_or(de.case());
    let t = de.t();
    let Some(p) = special_poly(case, t) else {
        let b = ba.to_field().quo(bd, true);
        let c = ca.to_field().quo(cd, true);
        return (a.clone(), b, c, poly_int(1, t));
    };

    let nb = order_of(ba, bd, &p, t);
    let nc = order_of(ca, cd, &p, t);
    let below = nb.map_or(0, |n| n.min(0));
    let mut n = nc.map_or(0, |nc| (nc - below).min(0));
    if nb == Some(0) {
        // Possible cancellation.
        let dcoeff = de
            .d()
            .quo(&special_poly(case, t).expect("no other case"), true);
        let found = de.decremented(|| {
            let u = de.t();
            if case == "exp" {
                let (alphaa, alphad) = frac_in(&minus_quotient(ba, bd, a, &s::zero()), u);
                let (etaa, etad) = frac_in(&dcoeff, u);
                return prde::parametric_log_deriv(&alphaa, &alphad, &etaa, &etad, de);
            }
            let i = s::imaginary_unit();
            let f = minus_quotient(ba, bd, a, &i);
            let (alphaa, alphad) = frac_in(&call(C::Im, vec![f.clone()]), u);
            let (betaa, betad) = frac_in(&call(C::Re, vec![f]), u);
            let (etaa, etad) = frac_in(&dcoeff, u);
            if !recognize_log_derivative(&poly_int(2, u).mul(&betaa), &betad, de, None) {
                return None;
            }
            let top = (alphaa.mul(&poly_of(&i, u)).mul(&betad)).add(&alphad.mul(&betaa));
            prde::parametric_log_deriv(&top, &alphad.mul(&betad), &etaa, &etad, de)
        });
        if let Some((q, m, _)) = found
            && q == s::one()
        {
            n = n.min(small(&m));
        }
    }
    // max(0, -nb, n - nc), where an order can be oo
    let big = [nb.map(|nb| -nb), nc.map(|nc| n - nc)];
    let big = big.into_iter().flatten().fold(0, i64::max);
    let p_big = power(&p, big);
    let pn = power(&p, -n);

    let b = reduced_b(a, ba, bd, &p, &p_big, &int(n), de);
    let c = ca.mul(&p_big).mul(&pn).quo(cd, true);
    // (a*p**N, (b + n*a*Dp/p)*p**N, c*p**(N - n), p**-n)
    (a.mul(&p_big), b, c, pn)
}

/// `ba*pN.quo(bd) + Poly(n, t)*a*derivation(p, DE).quo(p)*pN`.
pub(super) fn reduced_b(
    a: &Poly,
    ba: &Poly,
    bd: &Poly,
    p: &Poly,
    p_big: &Poly,
    n: &Expr,
    de: &DifferentialExtension,
) -> Poly {
    let dp = derivation(p, de).quo(p, true);
    let more = poly_of(n, de.t()).mul(a).mul(&dp).mul(p_big);
    ba.mul(&p_big.quo(bd, true)).add(&more)
}

/// `(za, zd), m = limited_integrate(...)`: what SymPy does with `None`.
fn limited(f: &Frac, eta: Frac, de: &DifferentialExtension) -> Option<Vec<Poly>> {
    let found = catch_any(&[ErrorKind::NonElementaryIntegralException], || {
        prde::limited_integrate(&f.0, &f.1, &[eta], de)
            .unwrap_or_else(|| type_error("cannot unpack non-iterable NoneType object"))
            .1
    });
    let m = found.ok()?;
    if m.len() != 1 {
        raise(ErrorKind::ValueError, "Length of m should be 1");
    }
    Some(m)
}

/// `bound_degree(a, b, cQ, DE, case, parametric)`: a bound for the degree
/// of polynomial solutions of `a*Dq + b*q == c`; `cq` holds `c`, or the
/// polynomials of the parametric equation.
pub fn bound_degree(
    a: &Poly,
    b: &Poly,
    cq: &[Poly],
    de: &DifferentialExtension,
    case: Option<&str>,
) -> Num {
    let case = case.unwrap_or(de.case());
    let t = de.t();
    let da = finite(deg(a, t), "bound_degree");
    let db = deg(b, t);
    let dc = (cq.iter().map(|c| deg(c, t)).max())
        .unwrap_or_else(|| raise(ErrorKind::ValueError, "max() iterable argument is empty"));
    // max(0, dc - k)
    let over = |k: i64| Num::Int(dc.map_or(0, |dc| (dc - k).max(0)));
    let mut alpha = cancel(&ops::div(&ops::neg(&lead(b, t)), &lead(a, t)));
    // max(0, alpha, dc - db)
    let with_alpha = |alpha: &Expr, db: i64| {
        let n = Num::Int(0).max(Num::Expr(alpha.clone()));
        dc.map_or(n.clone(), |dc| n.max(Num::Int(dc - db)))
    };

    match case {
        "base" => {
            if db == Some(da - 1) && alpha.is_Integer() {
                return with_alpha(&alpha, da - 1);
            }
            over(db.unwrap_or(da - 1).max(da - 1))
        }
        "primitive" => {
            let mut n = match db {
                Some(db) if db > da => over(db),
                _ => over(da - 1),
            };
            let eta = frac_in(de.d(), de.gen_at(de.level() - 1));
            de.decremented(|| {
                let u = de.t();
                let f = frac_in(&alpha, u);
                if db == Some(da - 1) {
                    // if alpha == m*Dt + Dz for z in k and m in ZZ:
                    if limited(&f, eta, de).is_some() {
                        // max(n, m[0])
                        type_error("'>' not supported between instances of 'Poly' and 'int'");
                    }
                } else if db == Some(da) {
                    // if alpha == Dz/z for z in k*:
                    //     beta = -lc(a*Dz + b*z)/(z*lc(a))
                    //     if beta == m*Dt + Dw for w in k and m in ZZ:
                    //         n = max(n, m)
                    let found = prde::is_log_deriv_k_t_radical_in_field(&f.0, &f.1, de, None, None);
                    if let Some((aa, z)) = found
                        && aa == s::one()
                    {
                        let ts = std::slice::from_ref(t);
                        let top = (a.mul(&must_poly(&derivation(&z, de), ts)))
                            .add(&b.mul(&must_poly(&z, ts)));
                        let beta = ops::div(&ops::neg(&top.lc()), &ops::mul(&z, &a.lc()));
                        if let Some(m) = limited(&frac_in(&beta, u), eta, de) {
                            n = n.clone().max(Num::Expr(m[0].as_expr()));
                        }
                    }
                }
            });
            n
        }
        "exp" => {
            let mut n = over(db.unwrap_or(da).max(da));
            if db == Some(da) {
                let eta = de.d().quo(&poly_of(t, t), true);
                let (etaa, etad) = frac_in(&eta, de.gen_at(de.level() - 1));
                de.decremented(|| {
                    let (alphaa, alphad) = frac_in(&alpha, de.t());
                    let found = prde::parametric_log_deriv(&alphaa, &alphad, &etaa, &etad, de);
                    // if alpha == m*Dt/t + Dz/z for z in k* and m in ZZ:
                    //     n = max(n, m)
                    if let Some((a, m, _)) = found
                        && a == s::one()
                    {
                        n = n.clone().max(Num::Expr(m));
                    }
                });
            }
            n
        }
        "tan" | "other_nonlinear" => {
            let delta = finite(deg(de.d(), t), "bound_degree: D");
            alpha = cancel(&ops::div(&alpha, &de.d().lc()));
            let k = da + delta - 1;
            if db == Some(k) && alpha.is_Integer() {
                return with_alpha(&alpha, k);
            }
            over(db.unwrap_or(k).max(k))
        }
        _ => raise(
            ErrorKind::ValueError,
            format!(
                "case must be one of {{'exp', 'tan', 'primitive', 'other_nonlinear', 'base'}}, \
                 not {case}."
            ),
        ),
    }
}

/// `spde(a, b, c, n, DE)`: Rothstein's Special Polynomial Differential
/// Equation algorithm. The solutions of `a*Dq + b*q == c` are
/// `alpha*h + beta` for those of `Dh + B*h == C`: `(B, C, m, alpha, beta)`.
pub fn spde(
    a: &Poly,
    b: &Poly,
    c: &Poly,
    n: &Num,
    de: &DifferentialExtension,
) -> (Poly, Poly, Num, Poly, Poly) {
    let t = de.t();
    let zero = poly_int(0, t);
    let (mut a, mut b, mut c, mut n) = (a.clone(), b.clone(), c.clone(), n.clone());
    let mut alpha = poly_int(1, t);
    let mut beta = poly_int(0, t);
    loop {
        if is_zero(&c) {
            // -1 is more to the point
            return (zero.clone(), zero.clone(), Num::Int(0), zero, beta);
        }
        // (n < 0) is True: a SymPy object gives S.true, which is not True
        if matches!(n, Num::Int(n) if n < 0) {
            non_elementary();
        }
        let g = a.gcd(&b);
        if !is_zero(&c.rem(&g, true)) {
            non_elementary(); // g does not divide c
        }
        (a, b, c) = (a.quo(&g, true), b.quo(&g, true), c.quo(&g, true));

        let da = deg(&a, t);
        if da == Some(0) {
            let b = b.to_field().quo(&a, true);
            let c = c.to_field().quo(&a, true);
            return (b, c, n, alpha, beta);
        }
        let (r, z) = gcdex_diophantine(&b, &a, &c);
        b = b.add(&derivation(&a, de));
        c = z.sub(&derivation(&r, de));
        n = n.minus(finite(da, "spde"));
        beta = beta.add(&alpha.mul(&r));
        alpha = alpha.mul(&a);
    }
}

/// `if not 0 <= m <= n: raise NonElementaryIntegralException`.
fn check_degree(m: &Num, n: &Num) {
    if Num::Int(0).gt(m) || !truth(&ops::le(&m.expr(), &n.expr())) {
        non_elementary();
    }
}

/// `c - derivation(p, DE) - b*p`.
fn rest(b: &Poly, c: &Poly, p: &Poly, de: &DifferentialExtension) -> Poly {
    c.sub(&derivation(p, de)).sub(&b.mul(p))
}

/// `no_cancel_b_large(b, c, n, DE)`: a solution of `Dq + b*q == c` where
/// the degree of `b` is large enough.
pub fn no_cancel_b_large(b: &Poly, c: &Poly, n: &Num, de: &DifferentialExtension) -> Poly {
    let t = de.t();
    let mut q = poly_int(0, t);
    let (mut c, mut n) = (c.clone(), n.clone());
    while let Some(dc) = nonzero_degree(&c, t) {
        let m = dc - finite(deg(b, t), "no_cancel_b_large: b");
        check_degree(&Num::Int(m), &n);
        let p = unexpanded(&monomial(&ops::div(&lead(&c, t), &lead(b, t)), t, m), t);
        q = q.add(&p);
        n = Num::Int(m - 1);
        c = rest(b, &c, &p, de);
    }
    q
}

/// The degree of `c` unless it is zero.
fn nonzero_degree(c: &Poly, t: &Expr) -> Option<i64> {
    if is_zero(c) { None } else { deg(c, t) }
}

/// What the algorithms without cancellation return: a solution, or what is
/// left to solve.
#[derive(Clone, Debug)]
pub enum Solution {
    Poly(Poly),
    /// `(h, b0, c0)`: `q - h` solves `Dy + b0*y == c0` in `k`.
    Below(Poly, Option<Poly>, Option<Poly>),
    /// `(h, m, C)`: `q - h` solves `Dy + b*y == C` and has a degree of at
    /// most `m`.
    Equal(Poly, Num, Poly),
}

/// `no_cancel_b_small(b, c, n, DE)`.
pub fn no_cancel_b_small(b: &Poly, c: &Poly, n: &Num, de: &DifferentialExtension) -> Solution {
    let t = de.t();
    let mut q = poly_int(0, t);
    let (mut c, mut n) = (c.clone(), n.clone());
    while let Some(dc) = nonzero_degree(&c, t) {
        let m = if n.is(0) {
            0
        } else {
            dc - finite(deg(de.d(), t), "no_cancel_b_small: D") + 1
        };
        check_degree(&Num::Int(m), &n);
        let p = if m > 0 {
            let below = ops::mul(&int(m), &lead(de.d(), t));
            unexpanded(&monomial(&ops::div(&lead(&c, t), &below), t, m), t)
        } else {
            if deg(b, t) != Some(dc) {
                non_elementary();
            }
            if dc == 0 {
                let u = std::slice::from_ref(de.gen_at(de.level() - 1));
                return Solution::Below(q, as_poly(b, u), as_poly(&c, u));
            }
            unexpanded(&ops::div(&lead(&c, t), &lead(b, t)), t)
        };
        q = q.add(&p);
        n = Num::Int(m - 1);
        c = rest(b, &c, &p, de);
    }
    Solution::Poly(q)
}

/// `no_cancel_equal(b, c, n, DE)`: where the degree of `b` is one less than
/// that of `D`.
pub fn no_cancel_equal(b: &Poly, c: &Poly, n: &Num, de: &DifferentialExtension) -> Solution {
    let t = de.t();
    let mut q = poly_int(0, t);
    let d_lead = lead(de.d(), t);
    let lc = cancel(&ops::div(&ops::neg(&lead(b, t)), &d_lead));
    let least = if lc.is_Integer() && lc.is_positive() == Some(true) {
        Num::Expr(lc)
    } else {
        Num::Int(-1)
    };
    let (mut c, mut n) = (c.clone(), n.clone());
    while let Some(dc) = nonzero_degree(&c, t) {
        let dd = finite(deg(de.d(), t), "no_cancel_equal: D");
        let m = least.clone().max(Num::Int(dc - dd + 1));
        check_degree(&m, &n);
        let u = cancel(&ops::add(&ops::mul(&m.expr(), &d_lead), &lead(b, t)));
        if u.is_zero() == Some(true) {
            return Solution::Equal(q, m, c);
        }
        let k = small(&m.expr());
        let p = if k > 0 {
            unexpanded(&monomial(&ops::div(&lead(&c, t), &u), t, k), t)
        } else {
            if dc != dd - 1 {
                non_elementary();
            }
            // (an expression, which the sums and products take as a Poly)
            poly_of(&ops::div(&lead(&c, t), &lead(b, t)), t)
        };
        q = q.add(&p);
        n = m.minus(1);
        c = rest(b, &c, &p, de);
    }
    Solution::Poly(q)
}

/// The loop of the two cases with cancellation: `lower(m)` gives `sa/sd`
/// for the coefficient of `t**m`.
fn cancel_loop(
    b: &Poly,
    c: &Poly,
    n: Num,
    de: &DifferentialExtension,
    lower: impl Fn(&Expr, i64) -> Frac,
) -> Poly {
    let t = de.t();
    if is_zero(c) {
        return c.clone(); // return 0
    }
    let below = |n: &Num, c: &Poly| {
        let m = finite(deg(c, t), "a cancellation case");
        if truth(&ops::lt(&n.expr(), &int(m))) {
            non_elementary();
        }
        m
    };
    let (mut c, mut n) = (c.clone(), n);
    below(&n, &c);
    let mut q = poly_int(0, t);
    while !is_zero(&c) {
        let m = below(&n, &c);
        let (sa, sd) = lower(&c.lc(), m);
        let y = ops::div(&sa.as_expr(), &sd.as_expr());
        let stm = unexpanded(&monomial(&y, t, m), t);
        q = q.add(&stm);
        n = Num::Int(m - 1);
        // deg(c) becomes smaller
        c = c.sub(&b.mul(&stm).add(&derivation(&stm, de)));
    }
    q
}

const NEEDS_DERIV: &str = "is_deriv_in_field() is required to solve this problem.";

/// `cancel_primitive(b, c, n, DE)`: `b` in `k`, primitive case.
pub fn cancel_primitive(b: &Poly, c: &Poly, n: &Num, de: &DifferentialExtension) -> Poly {
    let mut n = n.clone();
    let (ba, bd) = de.decremented(|| {
        let (ba, bd) = frac_in(b, de.t());
        if let Some((m, _)) = prde::is_log_deriv_k_t_radical_in_field(&ba, &bd, de, None, None) {
            // (SymPy gives the bound this value, too)
            if m == s::one() {
                not_implemented(NEEDS_DERIV); // b == Dz/z
            }
            n = Num::Expr(m);
        }
        (ba, bd)
    });
    cancel_loop(b, c, n, de, |lc, _| {
        de.decremented(|| {
            let (a2a, a2d) = frac_in(lc, de.t());
            risch_de(&ba, &bd, &a2a, &a2d, de)
        })
    })
}

/// `cancel_exp(b, c, n, DE)`: `b` in `k`, hyperexponential case.
pub fn cancel_exp(b: &Poly, c: &Poly, n: &Num, de: &DifferentialExtension) -> Poly {
    let t = de.t();
    let eta = de.d().quo(&poly_of(t, t), true).as_expr();
    let (etaa, etad) = de.decremented(|| {
        let u = de.t();
        let (etaa, etad) = frac_in(&eta, u);
        let (ba, bd) = frac_in(b, u);
        if let Some((a, _, _)) = prde::parametric_log_deriv(&ba, &bd, &etaa, &etad, de)
            && a == s::one()
        {
            not_implemented(NEEDS_DERIV);
        }
        (etaa, etad)
    });
    cancel_loop(b, c, n.clone(), de, |lc, m| {
        // a1 = b + m*Dt/t
        let a1 = b.as_expr();
        de.decremented(|| {
            let u = de.t();
            let (a1a, a1d) = frac_in(&a1, u);
            let a1a = a1a.mul(&etad).add(&etaa.mul(&a1d).mul(&poly_int(m, u)));
            let a1d = a1d.mul(&etad);
            let (a2a, a2d) = frac_in(lc, u);
            risch_de(&a1a, &a1d, &a2a, &a2d, de)
        })
    })
}

/// Which of the algorithms for polynomial equations is the one for `b`.
pub(super) enum Kind {
    Large,
    Small,
    Equal,
    Cancellation,
}

pub(super) fn poly_rde_kind(b: &Poly, n: &Num, de: &DifferentialExtension) -> Kind {
    let t = de.t();
    let base = de.case() == "base";
    let dd = deg(de.d(), t);
    let less = finite(dd, "solve_poly_rde: D") - 1;
    if !is_zero(b) && (base || deg(b, t) > Some(less.max(0))) {
        return Kind::Large;
    }
    if (is_zero(b) || deg(b, t) < Some(less)) && (base || less >= 1) {
        return Kind::Small;
    }
    let bound = || ops::div(&ops::neg(&lead(b, t)), &lead(de.d(), t));
    if less >= 1 && deg(b, t) == Some(less) && truth(&ops::gt(&n.expr(), &bound())) {
        return Kind::Equal;
    }
    Kind::Cancellation
}

/// `b.as_poly(DE.t).LC().is_number`.
fn check_number(b: &Poly, t: &Expr) {
    if !lead(b, t).is_number() {
        type_error("Result should be a number");
    }
}

fn cancellation(b: &Poly, de: &DifferentialExtension) -> &'static str {
    if is_zero(b) {
        not_implemented(
            "Remaining cases for Poly (P)RDE are not yet implemented (is_deriv_in_field() \
             required).",
        );
    }
    match de.case() {
        c @ ("exp" | "primitive") => c,
        c => not_implemented(format!(
            "Other Poly (P)RDE cancellation cases are not yet implemented ({c})."
        )),
    }
}

/// `solve_poly_rde(b, c, n, DE)`: a solution of `Dq + b*q == c` of degree
/// at most `n`.
pub fn solve_poly_rde(b: &Poly, c: &Poly, n: &Num, de: &DifferentialExtension) -> Poly {
    let t = de.t();
    match poly_rde_kind(b, n, de) {
        Kind::Large => no_cancel_b_large(b, c, n, de),
        Kind::Small => match no_cancel_b_small(b, c, n, de) {
            Solution::Below(h, b0, c0) => {
                let y = de.decremented(|| {
                    let ts = std::slice::from_ref(de.t());
                    let none = || -> ! { raise(ErrorKind::AttributeError, "as_poly") };
                    let b0 = as_poly(&b0.unwrap_or_else(|| none()), ts);
                    let c0 = as_poly(&c0.unwrap_or_else(|| none()), ts);
                    let null = || -> ! {
                        raise(ErrorKind::ValueError, "b0 and c0 should be non-Null values")
                    };
                    let b0 = b0.unwrap_or_else(|| null());
                    let c0 = c0.unwrap_or_else(|| null());
                    must_poly(&solve_poly_rde(&b0, &c0, n, de), ts)
                });
                h.add(&y)
            }
            Solution::Poly(q) => q,
            Solution::Equal(..) => unreachable!("no result of no_cancel_b_small"),
        },
        Kind::Equal => {
            check_number(b, t);
            match no_cancel_equal(b, c, n, de) {
                Solution::Equal(h, m, c) => h.add(&solve_poly_rde(b, &c, &m, de)),
                Solution::Poly(q) => q,
                Solution::Below(..) => unreachable!("no result of no_cancel_equal"),
            }
        }
        Kind::Cancellation => match cancellation(b, de) {
            "exp" => cancel_exp(b, c, n, de),
            _ => cancel_primitive(b, c, n, de),
        },
    }
}

/// `solve_poly_rde(b, Q, n, DE, parametric=True)`.
pub fn solve_poly_prde(
    b: &Poly,
    q: &mut [Poly],
    n: &Num,
    de: &DifferentialExtension,
) -> (Vec<Poly>, prde::PolyMatrix) {
    let bound = || match n {
        Num::Int(n) => *n,
        Num::Expr(e) if e.is_Integer() => small(e),
        // range(n, -1, -1)
        Num::Expr(_) => type_error("the bound cannot be interpreted as an integer"),
    };
    match poly_rde_kind(b, n, de) {
        Kind::Large => prde::prde_no_cancel_b_large(b, &mut q.to_vec(), bound(), de),
        Kind::Small => prde::prde_no_cancel_b_small(b, &mut q.to_vec(), bound(), de),
        Kind::Equal => {
            check_number(b, de.t());
            not_implemented("prde_no_cancel_b_equal() is not yet implemented.")
        }
        Kind::Cancellation => not_implemented(format!(
            "Parametric RDE cancellation {} case is not yet implemented.",
            cancellation(b, de)
        )),
    }
}

/// `rischDE(fa, fd, ga, gd, DE)`: a solution `y` of `Dy + f*y == g`, as a
/// numerator and a denominator.
pub fn risch_de(fa: &Poly, fd: &Poly, ga: &Poly, gd: &Poly, de: &DifferentialExtension) -> Frac {
    let (_, (fa, fd)) = weak_normalizer(fa, fd, de, None);
    let (a, (ba, bd), (ca, cd), hn) = normal_denom(&fa, &fd, ga, gd, de);
    let (a, b, c, hs) = special_denom(&a, &ba, &bd, &ca, &cd, de, None);
    let n = match catch_any(&[ErrorKind::NotImplementedError], || {
        bound_degree(&a, &b, std::slice::from_ref(&c), de, None)
    }) {
        Ok(n) => n,
        Err(_) => Num::Expr(s::infinity()),
    };
    let (b, c, m, alpha, beta) = spde(&a, &b, &c, &n, de);
    let y = if is_zero(&c) {
        c
    } else {
        solve_poly_rde(&b, &c, &m, de)
    };
    (alpha.mul(&y).add(&beta), hn.mul(&hs))
}
