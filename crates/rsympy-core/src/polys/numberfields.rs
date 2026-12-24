//! `sympy.polys.numberfields`: minimal polynomials (`minpoly.py`) and
//! subfields (`subfield.py`) of algebraic numbers. Its modules have the ring of
//! integers of a number field (`basis.py`), prime ideals (`primes.py`) and what
//! both are made of.

pub mod basis;
pub mod modules;
pub mod primes;
pub mod utilities;

use rsympy_num::{Int, Rational};
use rsympy_poly::densearith::dup_rem;
use rsympy_poly::densebasic::dup_strip;
use rsympy_poly::{Dom, El};

use super::algebraicnumber;
use super::dmp::DMP;
use super::domains::{self, add_args, mul_args};
use super::options::Options;
use super::poly::{Poly, PolyOr};
use super::polytools::{
    Method, Polified, generic_factor_list, parallel_poly_from_expr, poly_from_expr,
};
use super::polyutils::expand;
use super::specialpolys::cyclotomic_poly;
use crate::add::add;
use crate::basic::{SubsArgs, subs};
use crate::compare::py_sort_by;
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::evalf::evalf;
use crate::expand::{expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::exprtools::Factors;
use crate::functions::misc::{cbrt, sqrt};
use crate::functions::{cos, exponential};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::simptools::collect;
use crate::symbol::dummy;

fn int(n: impl Into<Int>) -> Expr {
    Expr::integer(n)
}

fn pow(e: &Expr, n: impl Into<Int>) -> Expr {
    ops::pow(e, &int(n))
}

fn out<T>(r: Polified<T>) -> T {
    match r {
        Ok(v) => v,
        Err(e) => e.raise(),
    }
}

/// `_mexpand(e, recursive)`.
fn mexpand(e: &Expr, recursive: bool) -> Expr {
    let mut e = e.clone();
    loop {
        let new = expand_mul(&expand_multinomial(&e, true), true);
        if !recursive || new == e {
            return new;
        }
        e = new;
    }
}

fn not_algebraic(e: &Expr) -> ! {
    raise(
        ErrorKind::NotAlgebraic,
        format!("{e} does not seem to be an algebraic element"),
    )
}

/// `dom.symbols` of a polynomial ring or a fraction field.
fn symbols_of(dom: &Dom) -> Vec<Expr> {
    match dom {
        Dom::Poly(_) | Dom::Frac(_) => domains::symbols(dom),
        _ => vec![],
    }
}

/// `degree(e, x)`.
fn degree(e: &Expr, x: &Expr) -> i64 {
    let p = Poly::with_gens(e, std::slice::from_ref(x));
    p.degree(0).unwrap_or(-1)
}

/// The factors `factor_list(e, *gens, domain=dom)[1]`.
fn factor_list(e: &Expr, gens: &[Expr], dom: Option<&Dom>) -> Vec<Poly> {
    let opt = Options {
        domain: dom.cloned(),
        ..Options::with_gens(gens)
    };
    let v = generic_factor_list(e, &opt, Method::Factor);
    v.numer.into_iter().map(|(f, _)| f).collect()
}

/// `_choose_factor(factors, x, v, dom)`: the factor that has the root `v`.
pub fn choose_factor(factors: &[Poly], x: &Expr, v: &Expr, dom: &Dom) -> Poly {
    if let [f] = factors {
        return f.clone();
    }
    const PREC: i64 = 200;
    const BOUND: i64 = 5;
    let symbols = symbols_of(dom);
    let mut root = crate::py::PyDict::new();
    root.insert(x.clone(), v.clone());
    let mut fe: Vec<Expr> = factors
        .iter()
        .map(|f| f.as_expr().xreplace(&root))
        .collect();
    if v.is_number() {
        fe = fe.iter().map(|f| evalf(f, PREC)).collect();
    }
    let illegal = |e: &Expr| {
        [C::NaN, C::Infinity, C::NegativeInfinity, C::ComplexInfinity]
            .iter()
            .any(|c| e.is_cls(*c))
    };
    let mut prec1 = 10;
    while prec1 <= PREC {
        for n in with_replacement(BOUND, symbols.len()) {
            let points: Vec<(Expr, Expr)> = symbols
                .iter()
                .cloned()
                .zip(n.into_iter().map(int))
                .collect();
            let value = |f: &Expr| {
                let f = if points.is_empty() {
                    f.clone()
                } else {
                    subs(f, SubsArgs::Unordered(points.clone()), false)
                };
                ops::abs(&evalf(&f, prec1))
            };
            let mut can: Vec<(Expr, usize)> = fe.iter().map(value).zip(0..).collect();
            if can.iter().any(|(c, _)| illegal(c)) {
                continue;
            }
            py_sort_by(&mut can, |a, b| {
                if a.0 == b.0 {
                    a.1 < b.1
                } else {
                    ops::lt(&a.0, &b.0).truthy()
                }
            });
            if ops::gt(&can[1].0, &(&can[0].0 * int(1_000_000))).truthy() {
                return factors[can[0].1].clone();
            }
        }
        prec1 *= 2;
    }
    raise(
        ErrorKind::NotImplementedError,
        format!("multiple candidates for the minimal polynomial of {v}"),
    )
}

/// `subsets(range(n), k, repetition=True)`.
fn with_replacement(n: i64, k: usize) -> Vec<Vec<i64>> {
    if k == 0 {
        return vec![vec![]];
    }
    let mut all = vec![];
    for v in with_replacement(n, k - 1) {
        for i in v.last().copied().unwrap_or(0)..n {
            all.push([&v[..], &[i]].concat());
        }
    }
    all
}

/// `_is_sum_surds(p)`.
pub(crate) fn is_sum_surds(p: &Expr) -> bool {
    add_args(p).iter().flat_map(mul_args).all(|f| {
        f.is_Rational()
            || (f.is_Pow()
                && f.arg(0).is_Rational()
                && (int(2) * f.arg(1)).is_Integer()
                && f.is_extended_real() == Some(true))
    })
}

/// `_separate_sq(p)`: the square roots of `p` halved; None where `p` is
/// returned as it is.
pub fn separate_sq(p: &Expr) -> Option<Expr> {
    let is_sqrt = |e: &Expr| e.is_Pow() && *e.arg(1) == s::half();
    let mut a: Vec<(Expr, Expr)> = vec![];
    for y in p.args() {
        a.push(if !y.is_Mul() {
            if is_sqrt(y) {
                (s::one(), pow(y, 2))
            } else if y.is_Atom() || (y.is_Pow() && y.arg(1).is_integer() == Some(true)) {
                (y.clone(), s::one())
            } else {
                raise(ErrorKind::NotImplementedError, "");
            }
        } else {
            let (t, f): (Vec<Expr>, Vec<Expr>) = y.args().iter().cloned().partition(is_sqrt);
            (mul(f), pow(&mul(t), 2))
        });
    }
    py_sort_by(&mut a, |a, b| ops::lt(&a.1, &b.1).truthy());
    if a.last()?.1 == s::one() {
        // there are no surds
        return None;
    }
    let surds: Vec<&Int> = a
        .iter()
        .map(|(_, z)| {
            z.as_int()
                .unwrap_or_else(|| not_ported("a surd of no integer"))
        })
        .collect();
    let first = surds.iter().position(|z| !z.is_one())?;
    // _split_gcd(*surds[i:])
    let mut g = surds[first].clone();
    let mut b1 = vec![surds[first]];
    for z in &surds[first + 1..] {
        let g1 = g.gcd(z);
        if !g1.is_one() {
            g = g1;
            b1.push(z);
        }
    }
    let (mut a1, mut a2) = (vec![], vec![]);
    for ((y, z), i) in a.iter().zip(&surds) {
        let part = if b1.contains(i) { &mut a1 } else { &mut a2 };
        part.push(y * sqrt(z, None));
    }
    let square = |v: Vec<Expr>| mexpand(&pow(&add(v), 2), false);
    Some(square(a1) - square(a2))
}

/// `_minimal_polynomial_sq(p, n, x)`: of the n-th root of a sum of surds.
pub(crate) fn minimal_polynomial_sq(p: &Expr, n: &Expr, x: &Expr) -> Option<Expr> {
    if !n.is_Integer() || !ops::gt(n, &s::zero()).truthy() || !is_sum_surds(p) {
        return None;
    }
    let pn = ops::pow(p, &(s::one() / n));
    // eliminate the square roots
    let mut p = p - x;
    while let Some(p1) = separate_sq(&p) {
        p = p1;
    }
    p = p.subs(x, &ops::pow(x, n));
    if *n == s::one() {
        let d = Poly::with_gens(&p, &[]).degree(0).unwrap_or(-1);
        if ops::lt(&p.coeff(&pow(x, d), 1, false), &s::zero()).truthy() {
            p = -p;
        }
        return Some(p.primitive().1);
    }
    let factors = factor_list(&p, &[], None);
    Some(choose_factor(&factors, x, &pn, &Dom::QQ).as_expr())
}

/// The operation of `_minpoly_op_algebraic_element`.
#[derive(Clone, Copy, PartialEq)]
pub enum Op {
    Add,
    Mul,
}

/// `resultant(f, g, gens=[y, x])`.
fn resultant(f: &Expr, g: &Expr, y: &Expr, x: &Expr) -> Expr {
    let opt = Options::with_gens(&[y.clone(), x.clone()]);
    let (v, _) = out(parallel_poly_from_expr(&[f.clone(), g.clone()], &opt));
    match v[0].resultant(&v[1]) {
        PolyOr::Poly(p) => p.as_expr(),
        PolyOr::Expr(e) => e,
    }
}

/// `_minpoly_op_algebraic_element(op, ex1, ex2, x, dom, mp1, mp2)`.
pub fn minpoly_op(
    op: Op,
    ex1: &Expr,
    ex2: &Expr,
    x: &Expr,
    dom: &Dom,
    mp1: Option<Expr>,
    mp2: Option<Expr>,
) -> Expr {
    let y = &dummy(Some(&x.to_string()), &[]);
    let mp1 = mp1.unwrap_or_else(|| minpoly_compose(ex1, x, dom));
    let mp2 = match mp2 {
        None => minpoly_compose(ex2, y, dom),
        Some(mp) => mp.subs(x, y),
    };
    let r = if op == Op::Mul {
        resultant(&muly(&mp1, x, y), &mp2, y, x)
    } else {
        let opt = Options::with_gens(&[x.clone(), y.clone()]);
        let (v, _) = out(parallel_poly_from_expr(&[mp1.clone(), x - y], &opt));
        let mp1a = v[0].compose(&v[1]).as_expr();
        let r = resultant(&mp1a, &mp2, y, x);
        if dom.is_qq() {
            // rs_compose_add: primitive, with a positive leading coefficient
            let p = Poly::with_domain(&r, std::slice::from_ref(x), &Dom::QQ);
            let p = p.primitive().1;
            let negative = matches!(p.rep.lc(), El::Rat(q) if q.is_negative());
            if negative { p.neg() } else { p }.as_expr()
        } else {
            r
        }
    };
    let (deg1, deg2) = (degree(&mp1, x), degree(&mp2, y));
    if (op == Op::Mul && deg1 == 1) || deg2 == 1 {
        // if deg1 == 1, then mp1 = x - a; mp1a = x - y - a;
        // r = mp2(x - a), so that `r` is irreducible
        return r;
    }
    let r = Poly::with_domain(&r, std::slice::from_ref(x), dom);
    let factors: Vec<Poly> = r.factor_list().1.into_iter().map(|(f, _)| f).collect();
    let v = match op {
        Op::Add => ex1 + ex2,
        Op::Mul => ex1 * ex2,
    };
    choose_factor(&factors, x, &v, dom).as_expr()
}

fn terms_in(p: &Expr, x: &Expr) -> (i64, Vec<(i64, Expr)>) {
    let opt = Options::with_gens(std::slice::from_ref(x));
    let p = out(poly_from_expr(p, &opt)).0;
    let v = p.terms(None).into_iter().map(|(m, c)| (m[0], c)).collect();
    (p.degree(0).unwrap_or(-1), v)
}

/// `_invertx(p, x)`: `expand_mul(x**degree(p, x)*p.subs(x, 1/x))`.
fn invertx(p: &Expr, x: &Expr) -> Expr {
    let (n, v) = terms_in(p, x);
    add(v.into_iter().map(|(i, c)| c * pow(x, n - i)).collect())
}

/// `_muly(p, x, y)`: `_mexpand(y**deg*p.subs({x: x/y}))`.
fn muly(p: &Expr, x: &Expr, y: &Expr) -> Expr {
    let (n, v) = terms_in(p, x);
    let one = |(i, c): (i64, Expr)| c * pow(x, i) * pow(y, n - i);
    add(v.into_iter().map(one).collect())
}

/// `_minpoly_pow(ex, pw, x, dom)`.
pub(crate) fn minpoly_pow(ex: &Expr, pw: &Expr, x: &Expr, dom: &Dom) -> Expr {
    let mut mp = minpoly_compose(ex, x, dom);
    if pw.is_rational() != Some(true) {
        not_algebraic(ex);
    }
    let (mut ex, mut pw) = (ex.clone(), pw.clone());
    if ops::lt(&pw, &s::zero()).truthy() {
        if mp == *x {
            raise(ErrorKind::ZeroDivisionError, format!("{ex} is zero"));
        }
        mp = invertx(&mp, x);
        if pw == s::negative_one() {
            return mp;
        }
        pw = -pw;
        ex = s::one() / ex;
    }
    let y = &dummy(Some(&x.to_string()), &[]);
    let mp = mp.subs(x, y);
    let (n, d) = pw.as_numer_denom();
    let g = ops::pow(x, &d) - ops::pow(y, &n);
    // (gens=[y])
    let opt = Options::with_gens(std::slice::from_ref(y));
    let (v, _) = out(parallel_poly_from_expr(&[mp, g], &opt));
    let r = match v[0].resultant(&v[1]) {
        PolyOr::Poly(p) => p.as_expr(),
        PolyOr::Expr(e) => e,
    };
    let r = Poly::with_domain(&r, std::slice::from_ref(x), dom);
    let factors: Vec<Poly> = r.factor_list().1.into_iter().map(|(f, _)| f).collect();
    choose_factor(&factors, x, &ops::pow(&ex, &pw), dom).as_expr()
}

/// `_minpoly_add(x, dom, *a)` and `_minpoly_mul(x, dom, *a)`.
fn minpoly_args(op: Op, x: &Expr, dom: &Dom, a: &[Expr]) -> Expr {
    let join = |p: &Expr, q: &Expr| match op {
        Op::Add => p + q,
        Op::Mul => p * q,
    };
    let mut mp = minpoly_op(op, &a[0], &a[1], x, dom, None, None);
    let mut p = join(&a[0], &a[1]);
    for px in &a[2..] {
        mp = minpoly_op(op, &p, px, x, dom, Some(mp), None);
        p = join(&p, px);
    }
    mp
}

/// The rational `c` where the argument of `ex` is `c*unit`.
fn multiple_of(ex: &Expr, unit: &Expr) -> Rational {
    let (c, a) = ex.arg(0).as_coeff_Mul(false);
    match c.as_rational() {
        Some(c) if a == *unit => c.clone(),
        _ if a == *unit && c.is_Integer() => Rational::from_int(c.as_int().expect("int").clone()),
        _ => not_algebraic(ex),
    }
}

fn small(n: &Int) -> i64 {
    n.as_i64()
        .unwrap_or_else(|| not_ported("a minimal polynomial of this degree"))
}

/// `[x**(n - i)*a[i] for i in range(n + 1)]` for the Chebyshev polynomial
/// `a`.
fn chebyshev(n: i64, x: &Expr) -> Vec<Expr> {
    let a = rsympy_poly::orthopolys::dup_chebyshevt(n, &Dom::ZZ);
    let term = |(c, i): (&El, i64)| pow(x, n - i) * domains::to_sympy(&Dom::ZZ, c);
    a.iter().zip(0..).map(term).collect()
}

/// `_minpoly_sin(ex, x)`.
fn minpoly_sin(ex: &Expr, x: &Expr) -> Expr {
    let c = multiple_of(ex, &s::pi());
    let n = small(c.denom());
    if rsympy_ntheory::isprime(c.denom()) {
        // for a = pi*p/q with q odd prime, using chebyshevt
        let a = rsympy_poly::orthopolys::dup_chebyshevt(n, &Dom::ZZ);
        let term = |i: i64| pow(x, n - i - 1) * domains::to_sympy(&Dom::ZZ, &a[i as usize]);
        return add((0..n).map(term).collect());
    }
    if c.numer().is_one() && n == 9 {
        return int(64) * pow(x, 6) - int(96) * pow(x, 4) + int(36) * pow(x, 2) - 3;
    }
    if n % 2 == 1 {
        // for a = pi*p/q with q odd, use sin(q*a) = 0
        let factors = factor_list(&add(chebyshev(n, x)), &[], None);
        return choose_factor(&factors, x, ex, &Dom::QQ).as_expr();
    }
    let angle = int(2) * Expr::from_rational(&c) * s::pi();
    let expr = sqrt(&((int(1) - cos(&angle)) / 2), None);
    minpoly_compose(&expr, x, &Dom::QQ)
}

/// `_minpoly_cos(ex, x)`.
fn minpoly_cos(ex: &Expr, x: &Expr) -> Expr {
    let c = multiple_of(ex, &s::pi());
    let n = small(c.denom());
    let p = small(c.numer());
    if p == 1 {
        if n == 7 {
            return int(8) * pow(x, 3) - int(4) * pow(x, 2) - int(4) * x + 1;
        }
        if n == 9 {
            return int(8) * pow(x, 3) - int(6) * x - 1;
        }
    } else if p == 2 && rsympy_ntheory::isprime(c.denom()) {
        let e = minpoly_sin(ex, x);
        return mexpand(&e.subs(x, &sqrt(&((int(1) - x) / 2), None)), false);
    }
    // for a = pi*p/q, cos(q*a) = T_q(cos(a)) = (-1)**p
    let r = add(chebyshev(n, x)) - if p % 2 == 0 { 1 } else { -1 };
    choose_factor(&factor_list(&r, &[], None), x, ex, &Dom::QQ).as_expr()
}

/// `_minpoly_tan(ex, x)`.
fn minpoly_tan(ex: &Expr, x: &Expr) -> Expr {
    let c = multiple_of(ex, &s::pi());
    let c = &c * &Rational::from_int(Int::from(2));
    let n = small(c.denom());
    let even = c.numer().is_even();
    let mut a = if even { Int::from(n) } else { Int::ONE };
    let mut terms = vec![];
    for k in (i64::from(even)..=n).step_by(2) {
        terms.push(int(a.clone()) * pow(x, k));
        let up = &a * &Int::from((n - k - 1) * (n - k));
        let d = Int::from((k + 1) * (k + 2));
        a = -up.floor_div(&d).expect("not zero");
    }
    let factors = factor_list(&add(terms), &[], None);
    choose_factor(&factors, x, ex, &Dom::QQ).as_expr()
}

/// `_minpoly_exp(ex, x)`.
fn minpoly_exp(ex: &Expr, x: &Expr) -> Expr {
    let (c, a) = exponential::exp_arg(ex).as_coeff_Mul(false);
    if a != s::imaginary_unit() * s::pi() || !c.is_Rational() {
        not_algebraic(ex);
    }
    let q = small(&c.q());
    if c.p().abs().is_one() {
        let sum = |v: &[(i64, i64)]| add(v.iter().map(|(c, n)| int(*c) * pow(x, *n)).collect());
        match q {
            3 => return sum(&[(1, 2), (-1, 1), (1, 0)]),
            4 => return sum(&[(1, 4), (1, 0)]),
            6 => return sum(&[(1, 4), (-1, 2), (1, 0)]),
            8 => return sum(&[(1, 8), (1, 0)]),
            9 => return sum(&[(1, 6), (-1, 3), (1, 0)]),
            10 => return sum(&[(1, 8), (-1, 6), (1, 4), (-1, 2), (1, 0)]),
            _ if rsympy_ntheory::isprime(&c.q()) => {
                return (0..q).fold(s::zero(), |t, i| t + pow(&-x, i));
            }
            _ => {}
        }
    }
    // x**(2*q) = product(factors)
    let n = Int::from(2 * q);
    let divisors = crate::ctx::with_nt(|nt| rsympy_ntheory::divisors(nt, &n));
    let factors: Vec<Poly> = divisors
        .iter()
        .map(|i| cyclotomic_poly(i, Some(x)))
        .collect();
    choose_factor(&factors, x, ex, &Dom::QQ).as_expr()
}

/// `_minpoly_rootof(ex, x)`.
fn minpoly_rootof(ex: &Expr, r: &super::rootoftools::RootOf, x: &Expr) -> Expr {
    let p = r.poly.as_expr_in(std::slice::from_ref(x));
    let factors = factor_list(&p, std::slice::from_ref(x), None);
    choose_factor(&factors, x, ex, &Dom::QQ).as_expr()
}

/// `_minpoly_compose(ex, x, dom)`.
fn minpoly_compose(ex: &Expr, x: &Expr, dom: &Dom) -> Expr {
    let gens = std::slice::from_ref(x);
    // The polynomial `p` of a constant, or its factor over `dom`.
    let constant = |p: Expr, v: &dyn Fn() -> Expr| {
        let factors = factor_list(&p, gens, Some(dom));
        if factors.len() == 1 {
            p
        } else {
            choose_factor(&factors, x, &v(), dom).as_expr()
        }
    };
    if ex.is_Rational() {
        return int(ex.q()) * x - int(ex.p());
    }
    if ex.is_cls(C::ImaginaryUnit) {
        let p = pow(x, 2) + 1;
        let one = factor_list(&p, gens, Some(dom)).len() == 1;
        return if one { p } else { x - s::imaginary_unit() };
    }
    if ex.is_cls(C::GoldenRatio) {
        return constant(pow(x, 2) - x - 1, &|| (int(1) + sqrt(&int(5), None)) / 2);
    }
    if ex.is_cls(C::TribonacciConstant) {
        return constant(pow(x, 3) - pow(x, 2) - x - 1, &|| {
            let r = int(3) * sqrt(&int(33), None);
            (int(1) + cbrt(&(int(19) - &r), None) + cbrt(&(int(19) + r), None)) / 3
        });
    }
    if symbols_of(dom).contains(ex) {
        return x - ex;
    }
    if dom.is_qq() && is_sum_surds(ex) {
        // eliminate the square roots
        let mut e = ex - x;
        while let Some(e1) = separate_sq(&e) {
            e = e1;
        }
        return choose_factor(&factor_list(&e, &[], None), x, ex, &Dom::QQ).as_expr();
    }
    if ex.is_Add() {
        minpoly_args(Op::Add, x, dom, ex.args())
    } else if ex.is_Mul() {
        minpoly_mul(ex, x, dom)
    } else if ex.is_Pow() {
        minpoly_pow(ex.arg(0), ex.arg(1), x, dom)
    } else if ex.is_cls(C::Sin) {
        minpoly_sin(ex, x)
    } else if ex.is_cls(C::Cos) {
        minpoly_cos(ex, x)
    } else if ex.is_cls(C::Tan) {
        minpoly_tan(ex, x)
    } else if exponential::is_exp(ex) {
        minpoly_exp(ex, x)
    } else if let Some(r) = super::rootoftools::RootOf::of(ex) {
        minpoly_rootof(ex, r, x)
    } else {
        not_algebraic(ex)
    }
}

/// `_minpoly_compose` of a Mul: the powers of rational numbers apart.
fn minpoly_mul(ex: &Expr, x: &Expr, dom: &Dom) -> Expr {
    let mut rational: Vec<(Expr, Rational)> = vec![];
    let mut others = vec![];
    for (b, e) in Factors::from_expr(ex).factors.iter() {
        let e = e.to_expr();
        if b.is_Rational() && e.is_Rational() {
            rational.push((b.clone(), Rational::new(e.p(), e.q()).expect("not zero")));
        } else {
            others.push(ops::pow(b, &e));
        }
    }
    if rational.is_empty() || !dom.is_qq() {
        return minpoly_args(Op::Mul, x, dom, ex.args());
    }
    let ex1 = mul(others);
    let lcmdens = rational.iter().fold(Int::ONE, |l, (_, y)| l.lcm(y.denom()));
    let neg1 = s::negative_one();
    let expn1 = rational.iter().position(|(b, _)| *b == neg1);
    let expn1 = expn1.map_or(s::zero(), |i| Expr::from_rational(&rational.remove(i).1));
    let nums = rational.iter().map(|(b, y)| {
        let e = (y.numer() * &lcmdens).floor_div(y.denom());
        pow(b, e.expect("not zero"))
    });
    let ex2 = mul(nums.collect());
    let mp1 = minimal_polynomial(&ex1, x, true, None);
    // use the fact that in SymPy canonicalization products of integers
    // raised to rational powers are organized in relatively prime bases
    let l = int(lcmdens);
    let sign = ops::pow(&neg1, &(&expn1 * &l));
    let mp2 = int(ex2.q()) * ops::pow(x, &l) - int(ex2.p()) * sign;
    let ex2 = ops::pow(&neg1, &expn1) * ops::pow(&ex2, &(s::one() / l));
    minpoly_op(Op::Mul, &ex1, &ex2, x, dom, Some(mp1), Some(mp2))
}

/// `minimal_polynomial(ex, x, compose, domain=domain)`.
pub fn minimal_polynomial(ex: &Expr, x: &Expr, compose: bool, domain: Option<&Dom>) -> Expr {
    collect(
        &minimal_polynomial_raw(ex, x, compose, domain),
        std::slice::from_ref(x),
        None,
        false,
    )
}

fn minimal_polynomial_raw(ex: &Expr, x: &Expr, compose: bool, domain: Option<&Dom>) -> Expr {
    let ex = &if ex.is_number() {
        // not sure if it's always needed but try it for numbers (issue 8354)
        mexpand(ex, true)
    } else {
        ex.clone()
    };
    let domain = domain.cloned().unwrap_or_else(|| {
        let free = ex.free_symbols();
        if free.is_empty() {
            Dom::QQ
        } else {
            domains::frac_field(&Dom::QQ, &free)
        }
    });
    if symbols_of(&domain).contains(x) {
        raise(
            ErrorKind::GeneratorsError,
            format!("the variable {x} is an element of the ground domain"),
        );
    }
    if compose && !ex.has_cls(C::AlgebraicNumber) {
        let result = minpoly_compose(ex, x, &domain).primitive().1;
        let c = result.coeff(&pow(x, degree(&result, x)), 1, false);
        if c.is_negative() == Some(true) {
            return expand_mul(&-result, true);
        }
        return result;
    }
    if !domain.is_qq() {
        raise(
            ErrorKind::NotImplementedError,
            "groebner method only works for QQ",
        );
    }
    minpoly_groebner(ex, x)
}

/// The relations between the numbers in an expression, each of which
/// `_minpoly_groebner` gives a symbol.
struct Scan<'a> {
    x: &'a Expr,
    /// The number, its symbol `a` and a polynomial in `a` that is 0.
    mapping: Vec<(Expr, Expr, Expr)>,
}

impl Scan<'_> {
    /// `symbols[ex]`, new with `a**exp + base` where `ex` had none.
    fn symbol(&mut self, ex: &Expr, exp: &Expr, base: &Expr) -> Expr {
        self.relation(ex, |a| ops::pow(a, exp) + base)
    }

    /// `symbols[ex]`, new with the polynomial `of` its symbol where `ex` had
    /// none.
    fn relation(&mut self, ex: &Expr, of: impl Fn(&Expr) -> Expr) -> Expr {
        if let Some((_, a, _)) = self.mapping.iter().find(|m| m.0 == *ex) {
            return a.clone();
        }
        let a = dummy(Some(&format!("a{}", self.mapping.len())), &[]);
        self.mapping.push((ex.clone(), a.clone(), of(&a)));
        a
    }

    /// `bottom_up_scan(ex)`: a transformation of the given algebraic
    /// expression into a multivariate polynomial, by introducing fresh
    /// variables with defining equations.
    fn up(&mut self, ex: &Expr) -> Expr {
        if ex.is_cls(C::ImaginaryUnit) {
            return self.symbol(ex, &int(2), &s::one());
        }
        if ex.is_Rational() {
            return ex.clone();
        }
        if ex.is_Add() {
            return add(ex.args().iter().map(|g| self.up(g)).collect());
        }
        if ex.is_Mul() {
            return mul(ex.args().iter().map(|g| self.up(g)).collect());
        }
        if let Some(a) = algebraicnumber::number(ex) {
            let p = a.minpoly_of_element();
            return self.relation(ex, |a| p.as_expr_in(std::slice::from_ref(a)));
        }
        if !ex.is_Pow() || !ex.arg(1).is_Rational() {
            not_algebraic(ex);
        }
        let (mut base, mut exp) = (ex.arg(0).clone(), ex.arg(1).clone());
        if exp.is_negative() == Some(true) {
            let minpoly = minpoly_groebner(&base, self.x);
            let opt = Options::default();
            let (f, g, _) = out(super::polytools::pair_from_expr(self.x, &minpoly, &opt));
            let inverse = f.invert(&g, true).as_expr();
            let inverse = expand(&inverse.subs(self.x, &base));
            if exp == s::negative_one() {
                return self.up(&inverse);
            }
            let e = ops::pow(&inverse, &-exp);
            if !e.is_Pow() {
                not_ported("minimal_polynomial of a power that is none after its inversion");
            }
            (base, exp) = (e.arg(0).clone(), e.arg(1).clone());
        }
        if !exp.is_Integer() {
            base = expand(&pow(&base, exp.p()));
            exp = Expr::rational(1, exp.q());
        }
        let base = self.up(&base);
        let e = ops::pow(&base, &exp);
        if exp.is_Integer() && !self.mapping.iter().any(|m| m.0 == e) {
            return expand(&e);
        }
        self.symbol(&e, &(s::one() / exp), &-base)
    }
}

/// `_minpoly_groebner(ex, x, cls)`.
pub fn minpoly_groebner(ex: &Expr, x: &Expr) -> Expr {
    let mut ex = expand_multinomial(ex, true);
    if let Some(a) = algebraicnumber::number(&ex) {
        return a.minpoly_of_element().as_expr_in(std::slice::from_ref(x));
    }
    if ex.is_Rational() {
        return int(ex.q()) * x - int(ex.p());
    }
    // simpler_inverse(ex): whether 1/ex is more simple
    let is_add_power = |e: &Expr| e.is_Pow() && e.arg(0).is_Add();
    let inverted = (ex.is_Pow()
        && (s::one() / ex.arg(1)).is_integer() == Some(true)
        && ops::lt(ex.arg(1), &s::zero()).truthy()
        && ex.arg(0).is_Add())
        || (ex.is_Mul()
            && !ex.args().iter().any(|p| {
                p.is_Add() || (is_add_power(p) && ops::gt(p.arg(1), &s::zero()).truthy())
            }));
    if inverted {
        ex = pow(&ex, -1);
    }
    let found = if ex.is_Pow() && (s::one() / ex.arg(1)).is_Integer() {
        minimal_polynomial_sq(ex.arg(0), &(s::one() / ex.arg(1)), x)
    } else if is_sum_surds(&ex) {
        minimal_polynomial_sq(&ex, &s::one(), x)
    } else {
        None
    };
    let mut result = found.unwrap_or_else(|| {
        let mut scan = Scan { x, mapping: vec![] };
        let mut basis = vec![x - scan.up(&ex)];
        basis.extend(scan.mapping.iter().map(|(_, _, p)| p.clone()));
        let mut gens: Vec<Expr> = scan.mapping.iter().map(|(_, a, _)| a.clone()).collect();
        gens.push(x.clone());
        let opt = Options {
            order: Some(rsympy_poly::Order::Lex),
            ..Options::with_gens(&gens)
        };
        let g = super::groebner::groebner(&basis, &opt).exprs();
        let factors = factor_list(g.last().expect("a basis"), &[], None);
        // by construction G[-1] has root `ex`
        choose_factor(&factors, x, &ex, &Dom::QQ).as_expr()
    });
    if inverted {
        result = invertx(&result, x);
        let c = result.coeff(&pow(x, degree(&result, x)), 1, false);
        if ops::lt(&c, &s::zero()).truthy() {
            result = expand_mul(&-result, true);
        }
    }
    result
}

/// `minimal_polynomial(ex, x, polys=True)`.
pub fn minimal_poly(ex: &Expr, x: &Expr, compose: bool, domain: Option<&Dom>) -> Poly {
    let e = minimal_polynomial_raw(ex, x, compose, domain);
    let opt = Options {
        field: Some(true),
        ..Options::with_gens(std::slice::from_ref(x))
    };
    Poly::from_basic(&e, &opt)
}

/// `_canonicalize(f)` of `primitive_element`.
fn canonicalize(f: &Poly) -> Poly {
    let f = f.primitive().1;
    if ops::lt(&f.lc(), &s::zero()).truthy() {
        f.neg()
    } else {
        f
    }
}

/// The step of `primitive_element` for one more element: the factor of
/// `f` over `QQ(ext)` that belongs to `gen_`, and its `sqf_norm`.
fn adjoin(f: &Poly, x: &Expr, gen_: &Expr, k: &Dom) -> (i64, Poly, Poly) {
    let f = f.set_domain(k);
    let factors: Vec<Poly> = f.factor_list().1.into_iter().map(|(f, _)| f).collect();
    let (s, g, r) = choose_factor(&factors, x, gen_, &Dom::QQ).sqf_norm();
    (s[0], g, r)
}

/// `primitive_element(extension, x, polys=True)`.
pub fn primitive_element(extension: &[Expr], x: &Expr) -> (Poly, Vec<i64>) {
    let Some(first) = extension.first() else {
        raise(
            ErrorKind::ValueError,
            "Cannot compute primitive element for empty extension",
        );
    };
    let (mut gen_, mut coeffs) = (first.clone(), vec![1]);
    let mut g = minimal_poly(&gen_, x, true, None);
    for ext in &extension[1..] {
        if ext.is_Rational() {
            coeffs.push(0);
            continue;
        }
        let k = domains::algebraic_field(std::slice::from_ref(ext));
        let (c, _, r) = adjoin(&g, x, &gen_, &k);
        g = r;
        gen_ = gen_ + int(c) * ext;
        coeffs.push(c);
    }
    (canonicalize(&g), coeffs)
}

/// `primitive_element(extension, x, ex=True, polys=True)`: also the
/// elements of `extension` in terms of the primitive one.
pub fn primitive_element_ex(extension: &[Expr], x: &Expr) -> (Poly, Vec<i64>, Vec<Vec<El>>) {
    let Some(first) = extension.first() else {
        raise(
            ErrorKind::ValueError,
            "Cannot compute primitive element for empty extension",
        );
    };
    let field = |f: &Poly, e: &Expr| domains::algebraic_field_of(f.rep.rep.clone(), e);
    let unit = || El::Alg(vec![El::Rat(Rational::ONE), El::Rat(Rational::ZERO)]);
    let of_rational = |k: &Dom, e: &Expr| k.convert(&domains::from_sympy(&Dom::QQ, e), &Dom::QQ);
    // `K.unit`, reduced where the field is QQ itself
    let unit_of = |k: &Dom| k.mul(&unit(), &k.one());
    let (mut gen_, mut coeffs) = (first.clone(), vec![1]);
    let mut f = minimal_poly(&gen_, x, true, None);
    let mut k = field(&f, &gen_);
    let mut reps = vec![unit_of(&k)];
    for ext in &extension[1..] {
        if ext.is_Rational() {
            coeffs.push(0);
            reps.push(of_rational(&k, ext));
            continue;
        }
        let p = minimal_poly(ext, x, true, None);
        let l = field(&p, ext);
        let (c, g, r) = adjoin(&f, x, &gen_, &l);
        f = r;
        gen_ = gen_ + int(c) * ext;
        coeffs.push(c);
        k = field(&f, &gen_);
        // _switch_domain(g, K): the coefficient of x**i*ext**j goes to
        // K.unit**i*x**j
        let mut rows: Vec<Vec<El>> = vec![];
        for (i, a) in g.rep.rep.iter().rev().enumerate() {
            let El::Alg(a) = a else {
                unreachable!("an element of L")
            };
            for (j, q) in a.iter().rev().enumerate() {
                if rows.len() <= j {
                    rows.resize(j + 1, vec![]);
                }
                if rows[j].len() <= i {
                    rows[j].resize(i + 1, Dom::QQ.zero());
                }
                rows[j][i] = q.clone();
            }
        }
        let modulus = &f.rep.rep;
        let element = |mut row: Vec<El>| {
            row.reverse();
            El::Alg(dup_rem(&dup_strip(row), modulus, &Dom::QQ))
        };
        let h: Vec<El> = rows.into_iter().rev().map(element).collect();
        let h = DMP::new(dup_strip(h), &k, 0);
        let linear = h.gcd(&p.rep.convert(&k)).rep;
        let [a, b] = linear.as_slice() else {
            not_ported("primitive_element: a gcd that is not linear");
        };
        let erep = k.truediv(&k.neg(b), a);
        let ogen = k.sub(&unit_of(&k), &k.mul(&k.from_i64(c), &erep));
        // replace each generator by its value in the new field
        for rep in &mut reps {
            let El::Alg(v) = &*rep else {
                unreachable!("an element of K")
            };
            *rep = v.iter().fold(k.zero(), |sum, q| {
                k.add(&k.mul(&sum, &ogen), &k.convert(q, &Dom::QQ))
            });
        }
        reps.push(erep);
    }
    if gen_.is_Rational() {
        let h = extension.iter().map(|e| of_rational(&k, e));
        let h = h.map(alg_rep).collect();
        let f = Poly::with_domain(x, std::slice::from_ref(x), &Dom::QQ);
        return (f, vec![0; extension.len()], h);
    }
    let h = reps.into_iter().map(alg_rep).collect();
    (canonicalize(&f), coeffs, h)
}

fn alg_rep(e: El) -> Vec<El> {
    match e {
        El::Alg(v) => v,
        _ => unreachable!("an element of an algebraic field"),
    }
}

/// `to_number_field(extension)`: the minimal polynomial and the root.
pub fn to_number_field(extension: &[Expr], gen_: Option<&Expr>) -> (Poly, Expr) {
    let x = gen_.cloned().unwrap_or_else(|| dummy(Some("x"), &[]));
    let (g, coeffs) = primitive_element(extension, &x);
    let pure = gen_.is_none();
    let g = Poly { pure, ..g };
    let terms = coeffs.iter().zip(extension).map(|(c, e)| int(*c) * e);
    (g, terms.fold(s::zero(), |t, e| t + e))
}

/// `to_number_field(a, theta).native_coeffs()` where `theta` generates the
/// field `k` and has the minimal polynomial `modulus`.
pub fn field_isomorphism(a: &Expr, k: &Dom, modulus: &[El], theta: &Expr) -> Vec<El> {
    let (_, root) = to_number_field(std::slice::from_ref(a), None);
    let x = dummy(Some("x"), &[]);
    let f = minimal_poly(&root, &x, true, None);
    if root == *theta {
        return vec![El::Rat(Rational::ONE), El::Rat(Rational::ZERO)];
    }
    let n = f.degree(0).unwrap_or(-1);
    let m = modulus.len() as i64 - 1;
    if n == 1 {
        if !(f.rep.dom.is_zz() || f.rep.dom.is_qq()) {
            // (an expression with symbols is no rational number)
            return dup_strip(vec![domains::from_sympy(&Dom::QQ, &root)]);
        }
        let of = |c: &El| Dom::QQ.convert_from(c, &f.rep.dom);
        let value = Dom::QQ.truediv(&of(&f.rep.tc()), &of(&f.rep.lc()));
        return dup_strip(vec![Dom::QQ.neg(&value)]);
    }
    let not_in = || -> ! {
        raise(
            ErrorKind::IsomorphismFailed,
            format!("{root} is not in a subfield of {theta}"),
        )
    };
    if m % n != 0 {
        not_in();
    }
    if !root.is_number() {
        if root.is_real() == Some(true) && theta.is_real() == Some(true) {
            // what mpmath says to a symbol
            raise(
                ErrorKind::TypeError,
                format!("cannot create mpf from {root}"),
            );
        }
        domains::coercion_failed(k, a);
    }
    // field_isomorphism_factor (the coefficients that
    // field_isomorphism_pslq finds are the same, as the powers of theta
    // are independent)
    linear_factor(&f, k, theta, &root).unwrap_or_else(|| not_in())
}

/// The coefficients of `root` in the powers of `theta`, which generates `k`:
/// a linear factor over `k` of `f`, its minimal polynomial, gives them.
pub(super) fn linear_factor(f: &Poly, k: &Dom, theta: &Expr, root: &Expr) -> Option<Vec<El>> {
    for (g, _) in f.set_domain(k).factor_list().1 {
        if g.degree(0) != Some(1) {
            continue;
        }
        let c = k.neg(&k.truediv(&g.rep.tc(), &g.rep.lc()));
        let El::Alg(c) = c else {
            unreachable!("an element of K")
        };
        let d = c.len() as i64 - 1;
        let term = |(i, q): (i64, &El)| domains::to_sympy(&Dom::QQ, q) * pow(theta, d - i);
        let r = add((0..).zip(&c).map(term).collect());
        if same_root(f, &r, root) {
            return Some(c);
        }
    }
    None
}

/// `f.same_root(a, b)`.
pub fn same_root(f: &Poly, a: &Expr, b: &Expr) -> bool {
    if !f.is_univariate() {
        raise(
            ErrorKind::MultivariatePolynomialError,
            "Must be a univariate polynomial",
        );
    }
    let delta_sq = rsympy_poly::rootisolation::dup_mignotte_sep_bound_squared(&f.rep.rep, f.dom());
    // delta_sq = delta**2, where delta is a lower bound on the minimum
    // separation between any two roots of this polynomial; eps = delta/3
    let eps_sq = Expr::from_rational(&delta_sq) / 9;
    let m = crate::evalf::log_bound(&(s::one() / &eps_sq));
    // Then 2^m > 1/eps**2, and with n = ceiling(m/2), 2^(-n) < eps.
    let m = m.div_euclid(2) + m.rem_euclid(2);
    // for any complex numbers a, b: |a - ev(a)| < eps and |b - ev(b)| < eps.
    // So if |ev(a) - ev(b)|**2 < eps**2, then |a - b| < 3*eps = delta.
    crate::evalf::close_with_bounded_error(a, b, m, &eps_sq)
}

/// `powers` of `_make_converter(K)` for an extension that is an Add: the
/// powers of the primitive element, reduced by the minimal polynomials of
/// its terms.
pub fn powers_of_sum(ext: &Expr, degree: usize) -> Vec<Expr> {
    let mut gens = vec![];
    let mut coeffs = vec![];
    for (g, c) in ext.as_coefficients_dict(&[]).iter() {
        gens.push(g.clone());
        coeffs.push(c.clone());
    }
    let syms: Vec<Expr> = (0..gens.len())
        .map(|i| dummy(Some(&format!("a{i}")), &[]))
        .collect();
    let mut exprs = vec![add(syms.iter().zip(coeffs).map(|(a, c)| a * c).collect())];
    for (g, a) in gens.iter().zip(&syms) {
        exprs.push(minimal_polynomial(g, a, true, None));
    }
    let opt = Options {
        domain: Some(Dom::QQ),
        ..Options::with_gens(&syms)
    };
    let (ring, polys, _) = super::polytools::sring(&exprs, &opt);
    let (ext, minpolys) = (&polys[0], &polys[1..]);
    let mut powers = vec![ring.one(), ext.clone()];
    for _ in 2..degree {
        powers.push(powers[powers.len() - 1].mul(ext).rem(minpolys));
    }
    let hints = crate::functions::Hints::default();
    powers
        .iter()
        .map(|p| domains::poly_as_expr(p, Some(&gens)).expand(true, &hints))
        .collect()
}

/// `catch_any` for what `AlgebraicField.from_sympy` turns into
/// CoercionFailed.
pub fn or_coercion_failed<T>(k: &Dom, e: &Expr, f: impl FnOnce() -> T) -> T {
    let kinds = [ErrorKind::NotAlgebraic, ErrorKind::IsomorphismFailed];
    catch_any(&kinds, f).unwrap_or_else(|_| domains::coercion_failed(k, e))
}
