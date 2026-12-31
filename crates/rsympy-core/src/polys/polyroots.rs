//! `sympy.polys.polyroots`: the roots of a univariate polynomial in
//! radicals.

use rsympy_num::InOrder;
use rsympy_num::Int;
use rsympy_poly::{Dom, El};

use super::domains::algebraic_field;
use super::options::{Keywords, Options};
use super::poly::{Poly, PolyOr, coefficients};
use super::polytools::{self, cancel};
use super::quintic::roots_quintic;
use super::specialpolys::cyclotomic_poly;
use crate::add::unevaluated_add;
use crate::assume::fuzzy_not;
use crate::basic::Pattern;
use crate::compare::ordered;
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expand::{expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::functions::misc::{root as root_k, sqrt as sqrt_with};
use crate::functions::piecewise::piecewise;
use crate::functions::{HintValue, Hints, call, cos, exp};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::relational::equality;
use crate::symbol::dummy;
use crate::traversal::bottom_up;

type Roots = PyDict<Expr, i64>;

/// The keyword arguments of `roots`.
#[derive(Clone)]
pub struct RootsOptions<'a> {
    pub auto: bool,
    pub cubics: bool,
    pub trig: bool,
    pub quartics: bool,
    pub quintics: bool,
    pub filter: Option<String>,
    pub predicate: Option<&'a dyn Fn(&Expr) -> bool>,
    pub strict: bool,
    /// Whether the caller wants a list (see [`multiple`]).
    pub multiple: bool,
    /// The options of `Poly`.
    pub flags: Keywords,
}

impl Default for RootsOptions<'_> {
    fn default() -> Self {
        RootsOptions {
            auto: true,
            cubics: true,
            trig: false,
            quartics: true,
            quintics: false,
            filter: None,
            predicate: None,
            strict: false,
            multiple: false,
            flags: vec![],
        }
    }
}

fn sqrt(e: &Expr) -> Expr {
    sqrt_with(e, None)
}

fn root(e: &Expr, n: i64) -> Expr {
    root_k(e, &Expr::integer(n), &s::zero(), None)
}

fn terms(e: &Expr) -> Expr {
    factor_terms(e, false, false, false, true)
}

fn mexpand(e: &Expr) -> Expr {
    expand_mul(&expand_multinomial(e, true), true)
}

fn q(p: i64, q: i64) -> Expr {
    Expr::rational(p, q)
}

/// `factor` over a composite domain, `simplify` elsewhere.
fn simplified(e: &Expr, dom: &Dom) -> Expr {
    if dom.is_composite() {
        polytools::factor(e)
    } else {
        crate::polyhooks::simplify(e)
    }
}

/// `Poly({n: c, ...}, x, field=True)` with a dummy `x`.
fn of_coeffs(coeffs: &[Expr]) -> Poly {
    let x = dummy(Some("x"), &[]);
    let opt = Options {
        field: Some(true),
        ..Options::with_gens(&[x])
    };
    let (dom, v) = coefficients(coeffs.iter(), &opt);
    Poly::from_list(v, &dom, &opt)
}

/// `roots([...], multiple=True)`.
fn roots_of(coeffs: &[Expr]) -> Vec<Expr> {
    multiple(&roots_poly(of_coeffs(coeffs), &RootsOptions::default()))
}

/// The two roots that the quadratic and cubic formulas unpack.
fn two(v: Vec<Expr>) -> (Expr, Expr) {
    match <[Expr; 2]>::try_from(v) {
        Ok([a, b]) => (a, b),
        Err(_) => raise(ErrorKind::ValueError, "not enough values to unpack"),
    }
}

/// `roots_linear(f)`.
pub fn roots_linear(f: &Poly) -> Vec<Expr> {
    let r = -f.nth(&[0]) / f.nth(&[1]);
    let dom = f.dom();
    vec![if dom.is_numerical() {
        r
    } else {
        simplified(&r, dom)
    }]
}

/// `_sqrt(d)` of `roots_quadratic`: even powers leave the root.
fn sqrt_of_factors(d: &Expr) -> Expr {
    let (mut co, mut other) = (vec![], vec![]);
    let factors = if d.is_Mul() {
        d.args().to_vec()
    } else {
        vec![d.clone()]
    };
    for di in factors {
        let even = di.is_Pow().then(|| di.arg(1).as_int()).flatten();
        let even = even.filter(|e| e.is_even());
        let half = even.map(|e| e.div_exact(&Int::from(2)));
        match half {
            Some(h) => co.push(ops::pow(di.arg(0), &Expr::integer(h))),
            None => other.push(di),
        }
    }
    if co.is_empty() {
        return sqrt(d);
    }
    mul(co) * sqrt(&mul(other))
}

/// `expand_2arg(e)`.
pub(crate) fn expand_2arg(e: &Expr) -> Expr {
    let f = |e: &Expr| {
        if e.is_Mul() {
            let (c, r) = e.as_coeff_Mul(false);
            if c.is_Number() && r.is_Add() {
                return unevaluated_add(r.args().iter().map(|ri| &c * ri).collect());
            }
        }
        e.clone()
    };
    bottom_up(e, &f, false)
}

/// `roots_quadratic(f)`.
pub fn roots_quadratic(f: &Poly) -> Vec<Expr> {
    let v = f.all_coeffs();
    let (a, b, c) = (&v[0], &v[1], &v[2]);
    let dom = f.dom();
    let numerical = dom.is_numerical();
    let (mut r0, mut r1);
    if *c == s::zero() {
        (r0, r1) = (s::zero(), -b / a);
        if !numerical {
            r1 = simplified(&r1, dom);
        } else if r1.is_negative() == Some(true) {
            (r0, r1) = (r1, r0);
        }
    } else if *b == s::zero() {
        let mut r = -c / a;
        if !numerical {
            r = simplified(&r, dom);
        }
        r1 = sqrt_of_factors(&r);
        r0 = -&r1;
    } else {
        let mut d = ops::pow(b, &Expr::integer(2)) - Expr::integer(4) * a * c;
        let a2 = Expr::integer(2) * a;
        let mut b2 = -b / &a2;
        if !numerical {
            d = simplified(&d, dom);
            b2 = simplified(&b2, dom);
        }
        let d = terms(&(sqrt_of_factors(&d) / a2));
        r0 = &b2 - &d;
        r1 = b2 + d;
        if a.is_negative() == Some(true) {
            (r0, r1) = (r1, r0);
        } else if !numerical {
            (r0, r1) = (expand_2arg(&r0), expand_2arg(&r1));
        }
    }
    vec![r0, r1]
}

fn power(e: &Expr, n: i64) -> Expr {
    ops::pow(e, &Expr::integer(n))
}

/// `roots_cubic(f, trig)`.
pub fn roots_cubic(f: &Poly, trig: bool) -> Vec<Expr> {
    let int = |n: i64| Expr::integer(n);
    if trig {
        let v = f.all_coeffs();
        let (a, b, c, d) = (&v[0], &v[1], &v[2], &v[3]);
        let p = (int(3) * a * c - power(b, 2)) / (int(3) * power(a, 2));
        let q_ = (int(2) * power(b, 3) - int(9) * a * b * c + int(27) * power(a, 2) * d)
            / (int(27) * power(a, 3));
        let disc = int(18) * a * b * c * d - int(4) * power(b, 3) * d + power(b, 2) * power(c, 2)
            - int(4) * a * power(c, 3)
            - int(27) * power(a, 2) * power(d, 2);
        if ops::gt(&disc, &s::zero()) == s::true_() {
            let rv: Vec<Expr> = (0..3)
                .map(|k| {
                    let arg = &q_ / &p * sqrt(&(int(-3) / &p)) * q(3, 2);
                    let angle = call(C::Acos, vec![arg]) / 3 - int(k) * s::pi() * q(2, 3);
                    int(2) * sqrt(&(-&p / 3)) * cos(&angle)
                })
                .collect();
            return rv.into_iter().map(|i| i - b / 3 / a).collect();
        }
    }
    let v = f.monic(true).all_coeffs();
    let (a, b, c) = (&v[1], &v[2], &v[3]);
    if *c == s::zero() {
        let (x1, x2) = two(roots_of(&[s::one(), a.clone(), b.clone()]));
        return vec![x1, s::zero(), x2];
    }
    let p = b - power(a, 2) / 3;
    let q_ = c - a * b / 3 + int(2) * power(a, 3) / 27;
    let (pon3, aon3) = (&p / 3, a / 3);
    let mut u1 = None;
    if p == s::zero() {
        if q_ == s::zero() {
            return vec![-aon3; 3];
        }
        u1 = Some(if q_.is_positive() == Some(true) {
            -root(&q_, 3)
        } else {
            root(&-&q_, 3)
        });
    } else if q_ == s::zero() {
        let (y1, y2) = two(roots_of(&[s::one(), s::zero(), p]));
        return [y1, s::zero(), y2].map(|t| t - &aon3).to_vec();
    } else if q_.is_real() == Some(true) && q_.is_negative() == Some(true) {
        let r = sqrt(&(power(&q_, 2) / 4 + power(&pon3, 3)));
        u1 = Some(-root(&(-&q_ / 2 + r), 3));
    }
    let coeff = s::imaginary_unit() * sqrt(&int(3)) / 2;
    let Some(u1) = u1 else {
        let us = [s::one(), q(-1, 2) + &coeff, q(-1, 2) - &coeff];
        let (b, c, d) = (a, b, c);
        let d0 = power(b, 2) - int(3) * c;
        let d1 = int(2) * power(b, 3) - int(9) * b * c + int(27) * d;
        let r = sqrt(&(power(&d1, 2) - int(4) * power(&d0, 3)));
        let c_ = root(&((&d1 + r) / 2), 3);
        let one = |uk: &Expr| -(b + uk * &c_ + &d0 / &c_ / uk) / 3;
        return us.iter().map(one).collect();
    };
    let u2 = &u1 * (q(-1, 2) + &coeff);
    let u3 = &u1 * (q(-1, 2) - &coeff);
    if p == s::zero() {
        return vec![u1 - &aon3, u2 - &aon3, u3 - &aon3];
    }
    [u1, u2, u3]
        .iter()
        .map(|u| -u + &pon3 / u - &aon3)
        .collect()
}

/// `_roots_quartic_euler(p, q, r, a)`.
pub fn roots_quartic_euler(p: &Expr, q_: &Expr, r: &Expr, a: &Expr) -> Option<Vec<Expr>> {
    let int = |n: i64| Expr::integer(n);
    let x = dummy(Some("x"), &[]);
    let eq = int(64) * power(&x, 3)
        + int(32) * p * power(&x, 2)
        + (int(4) * power(p, 2) - int(16) * r) * &x
        - power(q_, 2);
    let options = RootsOptions {
        cubics: false,
        ..RootsOptions::default()
    };
    let sols = roots_poly(Poly::with_gens(&eq, &[x]), &options);
    let sols: Vec<Expr> = sols
        .iter()
        .map(|(k, _)| k.clone())
        .filter(|k| k.is_rational() == Some(true) && k.is_nonzero() == Some(true))
        .collect();
    if sols.is_empty() {
        return None;
    }
    let max = |a: Expr, b: &Expr| {
        if ops::gt(b, &a).truthy() {
            b.clone()
        } else {
            a
        }
    };
    let big = sols[1..].iter().fold(sols[0].clone(), max);
    let c1 = sqrt(&big);
    let b = -q_ * &c1 / (int(4) * &big);
    let a_ = -&big - p / 2;
    let c2 = sqrt(&(&a_ + &b));
    let c3 = sqrt(&(&a_ - &b));
    Some(vec![
        &c1 - &c2 - a,
        -&c1 - &c3 - a,
        -&c1 + &c3 - a,
        &c1 + &c2 - a,
    ])
}

/// `roots_quartic(f)`.
pub fn roots_quartic(f: &Poly) -> Vec<Expr> {
    let int = |n: i64| Expr::integer(n);
    let v = f.monic(true).all_coeffs();
    // `_, a, b, c, d = f.monic().all_coeffs()`
    if v.len() != 5 {
        crate::error::raise(
            crate::error::ErrorKind::ValueError,
            match v.len() {
                n if n < 5 => format!("not enough values to unpack (expected 5, got {n})"),
                _ => "too many values to unpack (expected 5)".to_string(),
            },
        );
    }
    let (a, b, c, d) = (&v[1], &v[2], &v[3], &v[4]);
    if !d.truthy() {
        let mut r = vec![s::zero()];
        r.extend(roots_of(&[s::one(), a.clone(), b.clone(), c.clone()]));
        return r;
    }
    if power(&(c / a), 2) == *d {
        let (x, m) = (&f.gens[0], c / a);
        let gens = std::slice::from_ref(x);
        let poly = |e: Expr| Poly::with_gens(&e, gens);
        let g = poly(power(x, 2) + a * x + b - int(2) * &m);
        let mut r = vec![];
        for z in roots_quadratic(&g) {
            r.extend(roots_quadratic(&poly(power(x, 2) - z * x + &m)));
        }
        return r;
    }
    let a2 = power(a, 2);
    let e = b - int(3) * &a2 / 8;
    let f = mexpand(&(c + a * (&a2 / 8 - b / 2)));
    let aon4 = a / 4;
    let g = mexpand(&(d - &aon4 * (a * (int(3) * &a2 / 64 - b / 4) + c)));
    if f.is_zero() == Some(true) {
        let (y1, y2) = two(roots_of(&[s::one(), e, g]));
        let (y1, y2) = (sqrt(&y1), sqrt(&y2));
        return [-&y1, -&y2, y1, y2].map(|t| t - &aon4).to_vec();
    }
    if g.is_zero() == Some(true) {
        let mut y = vec![s::zero()];
        y.extend(roots_of(&[s::one(), s::zero(), e, f]));
        return y.into_iter().map(|t| t - &aon4).collect();
    }
    if let Some(sols) = roots_quartic_euler(&e, &f, &g, &aon4) {
        return sols;
    }
    let p = -power(&e, 2) / 12 - &g;
    let q_ = -power(&e, 3) / 108 + &e * &g / 3 - power(&f, 2) / 8;
    let th = q(1, 3);
    let ans = |y: &Expr| -> Vec<Expr> {
        let w = sqrt(&(&e + int(2) * y));
        let arg1 = int(3) * &e + int(2) * y;
        let arg2 = int(2) * &f / &w;
        let mut ans = vec![];
        for s_ in [-1, 1] {
            let root = sqrt(&-(&arg1 + int(s_) * &arg2));
            for t in [-1, 1] {
                ans.push((int(s_) * &w - int(t) * &root) / 2 - &aon4);
            }
        }
        ans
    };
    // whether a Piecewise is returned depends on knowledge about p
    let p = mexpand(&p);
    let y1 = &e * q(-5, 6) - ops::pow(&q_, &th);
    if p.is_zero() == Some(true) {
        return ans(&y1);
    }
    let r = -&q_ / 2 + sqrt(&(power(&q_, 2) / 4 + power(&p, 3) / 27));
    let u = ops::pow(&r, &th);
    let y2 = &e * q(-5, 6) + &u - &p / &u / 3;
    if fuzzy_not(p.is_zero()) == Some(true) {
        return ans(&y2);
    }
    let pairs = ans(&y1).into_iter().zip(ans(&y2));
    pairs
        .map(|(a1, a2)| piecewise(vec![(a1, equality(&p, &s::zero())), (a2, s::true_())]))
        .collect()
}

fn expand(e: &Expr, hint: &str, on: bool) -> Expr {
    e.expand(true, &Hints(vec![(hint.to_string(), HintValue::Bool(on))]))
}

/// `roots_binomial(f)`.
pub fn roots_binomial(f: &Poly) -> Vec<Expr> {
    let n = f.degree(0).expect("two terms");
    let (a, b) = (f.nth(&[n]), f.nth(&[0]));
    let base = -cancel(&(b / a));
    let mut alpha = root(&base, n);
    if alpha.is_number() {
        alpha = expand(&alpha, "complex", true);
    }
    // define some parameters that will allow us to order the roots.
    let neg = base.is_negative() == Some(true);
    let mut ks = vec![];
    let mut imax = n / 2;
    if n % 2 == 0 {
        ks.push(imax);
        imax -= 1;
    }
    if !neg {
        ks.push(0);
    }
    for i in (1..=imax).rev() {
        ks.extend(if neg { [i, -i] } else { [-i, i] });
    }
    if neg {
        // (the reversal of the pairs of `big` has no effect in SymPy)
        ks.push(0);
    }
    let d = Expr::integer(2) * s::imaginary_unit() * s::pi() / n;
    ks.into_iter()
        .map(|k| {
            let zeta = expand(&exp(&(Expr::integer(k) * &d)), "complex", true);
            expand(&(&alpha * zeta), "power_base", false)
        })
        .collect()
}

/// `_inv_totient_estimate(m)`: bounds of the numbers with totient `m`.
pub fn inv_totient_estimate(m: i64) -> (i64, i64) {
    let prime = |n: i64| rsympy_ntheory::isprime(&Int::from(n));
    let (mut a, mut b) = (1.0f64, 1.0f64);
    for d in (1..=m).filter(|d| m % d == 0 && prime(d + 1)) {
        a *= (d + 1) as f64;
        b *= d as f64;
    }
    let upper = (m as f64 * (a / b)).ceil() as i64;
    let (mut p, mut big) = (2i64, 2i64);
    let mut primes = vec![];
    while big <= upper {
        p += 1;
        while !prime(p) {
            p += 1;
        }
        primes.push(p);
        big *= p;
    }
    big /= p;
    primes.pop();
    let b: i64 = primes.iter().map(|p| p - 1).product();
    (m, (m as f64 * (big as f64 / b as f64)).ceil() as i64)
}

/// `roots_cyclotomic(f, factor=factor)`.
pub fn roots_cyclotomic(f: &Poly, factor: bool) -> Vec<Expr> {
    let (low, high) = inv_totient_estimate(f.degree(0).expect("not zero"));
    let e = f.as_expr();
    let n = (low..=high)
        .find(|n| cyclotomic_poly(&Int::from(*n), Some(&f.gens[0])).as_expr() == e)
        .unwrap_or_else(|| {
            raise(
                ErrorKind::RuntimeError,
                "failed to find index of a cyclotomic polynomial",
            )
        });
    if factor {
        let opt = Options {
            domain: Some(algebraic_field(&[root(&s::negative_one(), n)])),
            ..Options::with_gens(&f.gens)
        };
        let (_, factors) = Poly::from_poly(f, &opt).factor_list();
        let factors = ordered(factors.iter().map(|(h, _)| h.expr()).collect());
        let last = |h: &Expr| -Poly::of(h).expect("a Poly").tc();
        return factors.iter().map(last).collect();
    }
    let h = n / 2;
    let gcd = |i: i64| Int::from(i).gcd(&Int::from(n)).is_one();
    let mut ks: Vec<i64> = (1..=n).filter(|i| gcd(*i)).collect();
    ks.in_order_by_key(|&x| if x <= h { (x, -1) } else { ((x - n).abs(), 1) });
    let d = Expr::integer(2) * s::imaginary_unit() * s::pi() / n;
    ks.iter()
        .rev()
        .map(|k| expand(&exp(&(Expr::integer(*k) * &d)), "complex", true))
        .collect()
}

/// `_integer_basis(poly)`.
pub fn integer_basis(f: &Poly) -> Option<Int> {
    let terms = f.rep.terms(None);
    let mut monoms: Vec<i64> = terms.iter().map(|(m, _)| m[0]).collect();
    let mut coeffs: Vec<Int> = terms
        .iter()
        .map(|(_, c)| match c {
            El::Int(i) => i.abs(),
            _ => unreachable!("over ZZ"),
        })
        .collect();
    if coeffs[0] >= *coeffs.last().expect("a term") {
        return None;
    }
    coeffs.reverse();
    let n = monoms[0];
    monoms = monoms.iter().rev().map(|i| n - i).collect();
    monoms.pop();
    coeffs.pop();
    if monoms.len() == 1 {
        let exponent = Expr::rational(1, monoms[0]);
        let r = ops::pow(&Expr::integer(coeffs[0].clone()), &exponent);
        return r.as_int().cloned();
    }
    let g = coeffs.iter().fold(Int::ZERO, |g, c| g.gcd(c));
    let divs = crate::ctx::with_nt(|nt| rsympy_ntheory::divisors(nt, &g));
    // `for ... else`: the loop starts again with each divisor
    divs.into_iter().skip(1).rev().find(|div| {
        let mut all = monoms.iter().zip(&coeffs);
        all.all(|(m, c)| c.py_mod(&div.pow(*m as u64)).is_ok_and(|r| r.is_zero()))
    })
}

/// `preprocess_roots(poly)`: takes symbolic coefficients and a common
/// integer basis out.
pub fn preprocess_roots(f: &Poly) -> (Expr, Poly) {
    let mut coeff = s::one();
    let f = match catch_any(&[ErrorKind::DomainError], || f.clear_denoms(true)) {
        Ok((_, f)) => f,
        Err(_) => return (coeff, f.clone()),
    };
    let mut f = f.primitive().1.retract(None);
    let terms_only = |f: &Poly| {
        let one = |c: &El| matches!(c, El::Poly(p) if p.d.len() <= 1);
        f.rep.coeffs(None).iter().all(one)
    };
    if matches!(f.dom(), Dom::Poly(_)) && terms_only(&f) {
        f = f.inject(false);
        let monoms = f.monoms(None);
        let strip = |j: usize| -> Vec<i64> { monoms.iter().map(|m| m[j]).collect() };
        let base = strip(0);
        let mut gens = f.gens[1..].to_vec();
        for (j, g) in gens.clone().iter().enumerate() {
            let mut strip = strip(j + 1);
            let reverse = strip[0] < strip[strip.len() - 1];
            if reverse {
                strip.reverse();
            }
            let mut ratio: Option<i64> = None;
            let fits = base.iter().zip(&strip).all(|(&a, &b)| {
                if a == 0 && b == 0 {
                    return true;
                }
                if a == 0 || b == 0 || b % a != 0 {
                    return false;
                }
                let r = b / a;
                *ratio.get_or_insert(r) == r
            });
            if fits {
                let mut ratio = ratio.unwrap_or_else(|| not_ported("a ratio of no terms"));
                if reverse {
                    ratio = -ratio;
                }
                let j = f.level_of(g);
                f = match f.eval(j, &s::one()) {
                    PolyOr::Poly(p) => p,
                    PolyOr::Expr(_) => unreachable!("the main generator stays"),
                };
                coeff = coeff * power(g, -ratio);
                gens.retain(|h| h != g);
            }
        }
        if !gens.is_empty() {
            f = f.eject(&gens);
        }
    }
    if f.is_univariate()
        && matches!(f.dom(), Dom::ZZ)
        && let Some(basis) = integer_basis(&f)
    {
        let n = f.degree(0).expect("not zero");
        let terms = f.rep.terms(None).into_iter().map(|(m, c)| {
            let El::Int(c) = c else {
                unreachable!("over ZZ")
            };
            let c = c.floor_div(&basis.pow((n - m[0]) as u64));
            (m, El::Int(c.expect("a basis is not 0")))
        });
        f = Poly::from_terms(terms.collect(), &Dom::ZZ, &f.gens);
        coeff = coeff * Expr::integer(basis);
    }
    (coeff, f)
}

/// The steps of `roots` that recur.
struct Finder<'a>(&'a RootsOptions<'a>);

impl Finder<'_> {
    /// `_try_decompose(f)`.
    fn decompose(&self, f: &Poly) -> Vec<Expr> {
        let factors = f.decompose();
        let mut roots = self.heuristics(&factors[0]);
        let gens = &f.gens;
        for factor in &factors[1..] {
            let mut next = vec![];
            for r in &roots {
                let g = factor.sub(&Poly::with_gens(r, gens));
                next.extend(self.heuristics(&g));
            }
            roots = next;
        }
        roots
    }

    /// `_try_heuristics(f)`.
    fn heuristics(&self, f: &Poly) -> Vec<Expr> {
        if f.rep.is_ground() {
            return vec![];
        }
        let n = f.degree(0).expect("not zero");
        if f.rep.is_monomial() {
            return vec![s::zero(); n as usize];
        }
        let linear = |f: &Poly| roots_linear(f).iter().map(cancel).collect();
        if f.rep.terms(None).len() == 2 {
            return if n == 1 { linear(f) } else { roots_binomial(f) };
        }
        let mut f = f.clone();
        let mut result = vec![];
        for i in [-1, 1] {
            let zero = match f.eval(0, &Expr::integer(i)) {
                PolyOr::Expr(e) => !e.truthy(),
                PolyOr::Poly(_) => unreachable!("univariate"),
            };
            if zero {
                let x = &f.gens[0];
                let g = Poly::with_gens(&(x - i), std::slice::from_ref(x));
                f = f.quo(&g, true);
                result.push(Expr::integer(i));
                break;
            }
        }
        let o = self.0;
        let more: Vec<Expr> = match f.degree(0).expect("not zero") {
            1 => linear(&f),
            2 => roots_quadratic(&f).iter().map(cancel).collect(),
            _ if f.rep.is_cyclotomic() => roots_cyclotomic(&f, false),
            3 if o.cubics => roots_cubic(&f, o.trig),
            4 if o.quartics => roots_quartic(&f),
            5 if o.quintics => roots_quintic(&f),
            _ => vec![],
        };
        result.extend(more);
        result
    }
}

/// What [`to_rational_coeffs`] finds.
pub enum RationalCoeffs {
    /// `(lc, r, None, g)`: with `y = x/r`, `f(x) = lc*r**n*g(y)`.
    Rescaled(Expr, Expr, Poly),
    /// `(None, None, t, g)`: `f(x) = g(x - t)`.
    Translated(Expr, Poly),
}

/// `to_rational_coeffs(f)`: a transformation of a polynomial with square
/// roots in its coefficients to one with rational coefficients.
pub fn to_rational_coeffs(f: &Poly) -> Option<RationalCoeffs> {
    if !f.dom().is_ex() || !has_square_roots(f) {
        return None;
    }
    let f1 = f.monic(true);
    if f.gens.len() != 1 || !f.gens[0].is_Atom() {
        raise(ErrorKind::IndexError, "tuple index out of range");
    }
    try_rescale(f, &f1).or_else(|| try_translate(&f1))
}

/// `_try_rescale(f, f1)`: tries `x -> alpha*x` with a real `alpha`.
fn try_rescale(f: &Poly, f1: &Poly) -> Option<RationalCoeffs> {
    let simplify = crate::polyhooks::simplify;
    let coeffs: Vec<Expr> = f1.all_coeffs()[1..].iter().map(simplify).collect();
    let [.., a, b] = &coeffs[..] else { return None };
    if !a.truthy() {
        return None;
    }
    let scale = simplify(&(a / b));
    let x = f.generator();
    let n = f.degree(0).unwrap_or(-1);
    let mut terms = vec![ops::pow(x, &Expr::integer(n))];
    for (c, i) in coeffs.iter().zip(1..) {
        let c = simplify(&(c * ops::pow(&scale, &Expr::integer(i))));
        if c.is_rational() != Some(true) {
            return None;
        }
        terms.push(c * ops::pow(x, &Expr::integer(n - i)));
    }
    let back = simplify(&(s::one() / scale));
    let g = Poly::with_gens(&crate::add::add(terms), &[]);
    Some(RationalCoeffs::Rescaled(f.lc(), back, g))
}

/// `_try_translate(f, f1)`: tries `x -> x + alpha` with a real `alpha`.
fn try_translate(f1: &Poly) -> Option<RationalCoeffs> {
    let c = crate::polyhooks::simplify(&f1.all_coeffs()[1]);
    if !c.is_Add() || c.is_rational() == Some(true) {
        return None;
    }
    let other = c.args().iter().filter(|z| z.is_rational() != Some(true));
    let n = f1.degree(0).unwrap_or(-1);
    let alpha = -c.func(other.cloned().collect()) / n;
    let shift = super::domains::from_sympy(f1.dom(), &alpha);
    let g = f1.per(f1.rep.shift(&shift));
    Some(RationalCoeffs::Translated(alpha, g))
}

/// `_has_square_roots(p)`: whether the coefficients have square roots, but
/// no roots of a higher order.
fn has_square_roots(p: &Poly) -> bool {
    use crate::exprtools::{Exponent, Factors};
    let mut has_sq = false;
    for y in p.coeffs(None) {
        let terms = if y.is_Add() {
            y.args().to_vec()
        } else {
            vec![y]
        };
        for x in terms {
            let factors = Factors::from_expr(&x).factors;
            let q = factors.iter().filter_map(|(b, w)| match w {
                Exponent::Expr(w) if b.is_number() && w.is_Rational() => Some(w.q()),
                _ => None,
            });
            let two = Int::from(2);
            let q: Vec<Int> = q.filter(|q| *q >= two).collect();
            has_sq |= q.contains(&two);
            if q.iter().any(|q| *q > two) {
                return false;
            }
        }
    }
    has_sq
}

/// `_torational_factor_list(p, x)`: factors by [`to_rational_coeffs`].
pub fn torational_factor_list(p: &Expr, x: &Expr) -> Option<(Expr, Vec<(Expr, polytools::Exp)>)> {
    let simplify = crate::polyhooks::simplify;
    let opt = Options {
        domain: Some(super::domains::ex_domain()),
        ..Options::with_gens(std::slice::from_ref(x))
    };
    let p1 = Poly::from_basic(p, &opt);
    let n = p1.degree(0).unwrap_or(-1);
    let found = to_rational_coeffs(&p1)?;
    let (RationalCoeffs::Rescaled(_, _, g) | RationalCoeffs::Translated(_, g)) = &found;
    let opt = Options::default();
    let lists = polytools::generic_factor_list(&g.as_expr(), &opt, polytools::Method::Factor);
    let c = lists.coeff;
    let factors = (lists.numer.into_iter()).map(|(f, k)| (f.as_expr(), k));
    let subs = |f: &Expr, new: Expr| f.subs(x, &new);
    Some(match &found {
        RationalCoeffs::Rescaled(lc, r, _) => {
            let c = simplify(&(c * lc * ops::pow(r, &Expr::integer(n))));
            let r1 = simplify(&(s::one() / r));
            let own = |(f, k): (Expr, polytools::Exp)| (simplify(&subs(&f, x * &r1)), k);
            (c, factors.map(own).collect())
        }
        RationalCoeffs::Translated(t, _) => {
            let own = |(f, k): (Expr, polytools::Exp)| (subs(&f, x - t), k);
            (c, factors.map(own).collect())
        }
    })
}

/// `_nsort(roots, separated=True)`: the numerical roots that are real and
/// those that are not, each by real then imaginary part.
pub fn nsort(roots: &[Expr]) -> (Vec<Expr>, Vec<Expr>) {
    if roots.iter().any(|r| !r.is_number()) {
        raise(ErrorKind::NotImplementedError, "");
    }
    // see issue 6137:
    // the real part of the evaluated real and imaginary parts of each root
    let part = |i: Expr| {
        let n = crate::evalf::n_with(&i, 2, &Default::default());
        n.as_real_imag().0
    };
    let mut keyed: Vec<(Expr, Expr, Expr)> = roots
        .iter()
        .map(|r| {
            let (re, im) = r.as_real_imag();
            (part(re), part(im), r.clone())
        })
        .collect();
    // make sure the parts were computed with precision
    let vague = |x: &Expr| match x.as_float() {
        Some((_, prec)) => prec == 1,
        None if x.is_Number() => false,
        None => raise(ErrorKind::AttributeError, "no attribute '_prec'"),
    };
    if roots.len() > 1 && keyed.iter().any(|(re, im, _)| vague(re) || vague(im)) {
        raise(
            ErrorKind::NotImplementedError,
            "could not compute root with precision",
        );
    }
    let cmp = |a: &Expr, b: &Expr| {
        if a == b {
            std::cmp::Ordering::Equal
        } else if ops::lt(a, b).truthy() {
            std::cmp::Ordering::Less
        } else {
            std::cmp::Ordering::Greater
        }
    };
    keyed.in_order_by(|a, b| {
        let (p, q) = (a.1.truthy(), b.1.truthy());
        (p.cmp(&q))
            .then_with(|| cmp(&a.0, &b.0))
            .then_with(|| cmp(&a.1, &b.1))
            .then_with(|| cmp(&a.2, &b.2))
    });
    let (complex, real): (Vec<_>, Vec<_>) = keyed.into_iter().partition(|k| k.1.truthy());
    let root = |v: Vec<(Expr, Expr, Expr)>| v.into_iter().map(|k| k.2).collect();
    (root(real), root(complex))
}

/// `roots(f, *gens, **options)` of an expression or a Poly.
pub fn roots(f: &Expr, gens: &[crate::parsing::Obj], o: &RootsOptions) -> Roots {
    let options = Options::build(gens, &o.flags);
    let new = || {
        let p = Poly::from_basic(f, &options);
        if Poly::of(f).is_none() && !p.gens[0].is_Symbol() {
            raise(ErrorKind::PolynomialError, "generator must be a Symbol");
        }
        p
    };
    match catch_any(&[ErrorKind::GeneratorsNeeded], new) {
        Ok(p) => roots_expr(p, o),
        Err(_) => PyDict::new(),
    }
}

/// `roots(f)` where `f` was a Poly or an expression, not a list.
pub(crate) fn roots_expr(f: Poly, o: &RootsOptions) -> Roots {
    let n = f.degree(0).unwrap_or(-1);
    if f.rep.terms(None).len() == 2 && n > 2 {
        // check for foo**n in the constant
        let deps: Vec<Pattern> = f.gens.iter().cloned().map(Pattern::Expr).collect();
        let (con, dep) = f.as_expr().as_independent(&deps, None);
        let fcon = -polytools::factor(&-&con);
        if fcon != con {
            let factors = if fcon.is_Mul() {
                fcon.args().to_vec()
            } else {
                vec![fcon.clone()]
            };
            let mut bases: PyDict<Expr, Expr> = PyDict::new();
            for i in factors.iter().filter(|i| i.is_Pow()) {
                let (b, e) = i.as_base_exp();
                if e.is_Integer() && b.is_Add() {
                    let d = dummy(None, &[(crate::facts::Fact::Positive, true)]);
                    bases.insert(b, d);
                }
            }
            if !bases.is_empty() {
                let g = Poly::with_gens(&(dep + fcon).xreplace(&bases), &f.gens);
                let mut back = PyDict::new();
                for (k, v) in bases.iter() {
                    back.insert(v.clone(), k.clone());
                }
                // (`strict` is not handed on)
                let inner = RootsOptions {
                    strict: false,
                    ..o.clone()
                };
                let found = roots_expr(g, &inner);
                if o.multiple {
                    raise(
                        ErrorKind::AttributeError,
                        "'list' object has no attribute 'items'",
                    );
                }
                let mut out = PyDict::new();
                for (k, v) in found.iter() {
                    out.insert(terms(&k.xreplace(&back)), *v);
                }
                return out;
            }
        }
    }
    roots_poly(f, o)
}

/// The rest of `roots`, from the check of the number of generators on.
fn roots_poly(f: Poly, o: &RootsOptions) -> Roots {
    if !f.is_univariate() {
        raise(
            ErrorKind::PolynomialError,
            "multivariate polynomials are not supported",
        );
    }
    let mut zeros: Roots = PyDict::new();
    let update = |result: &mut Roots, zeros: &mut Roots, r: Expr, k: i64| {
        if r == s::zero() {
            let n = zeros.get(&s::zero()).copied().unwrap_or(0);
            zeros.insert(s::zero(), n + k);
        }
        let n = result.get(&r).copied().unwrap_or(0);
        result.insert(r, n + k);
    };
    let find = Finder(o);

    let mut f = Poly {
        gens: vec![dummy(Some("x0"), &[])],
        ..f
    };
    let (k, g) = f.terms_gcd();
    f = g;
    if k[0] != 0 {
        zeros.insert(s::zero(), k[0]);
    }
    let (coeff, g) = preprocess_roots(&f);
    f = g;
    if o.auto && !f.dom().is_field() {
        f = f.to_field();
    }
    // Use EX instead of ZZ_I or QQ_I
    if matches!(f.dom(), Dom::QQI) {
        f = f.per(f.rep.convert(&super::domains::ex_domain()));
    }

    let mut coeffs = None;
    let mut result: Roots = PyDict::new();
    if !f.rep.is_ground() {
        let dom = f.dom().clone();
        let two_terms = f.rep.terms(None).len() == 2;
        if matches!(dom, Dom::RR(_) | Dom::CC(_)) {
            for r in f.nroots(15, 50, true) {
                update(&mut result, &mut zeros, r, 1);
            }
        } else if f.degree(0) == Some(1) {
            update(&mut result, &mut zeros, roots_linear(&f).remove(0), 1);
        } else if two_terms {
            let quadratic = f.degree(0) == Some(2);
            let v = if quadratic {
                roots_quadratic(&f)
            } else {
                roots_binomial(&f)
            };
            for r in v {
                update(&mut result, &mut zeros, r, 1);
            }
        } else {
            let (_, factors) = Poly::with_gens(&f.as_expr(), &[]).factor_list();
            let single = factors.len() == 1;
            if single && f.degree(0) == Some(2) {
                for r in roots_quadratic(&f) {
                    update(&mut result, &mut zeros, r, 1);
                }
            } else if single && factors[0].1 == 1 {
                if dom.is_ex() {
                    coeffs = to_rational_coeffs(&f);
                }
                let found = match &coeffs {
                    Some(RationalCoeffs::Rescaled(_, _, g) | RationalCoeffs::Translated(_, g)) => {
                        f = g.clone();
                        result = roots_expr(f.clone(), &RootsOptions::default());
                        if result.is_empty() {
                            find.decompose(&f)
                        } else {
                            vec![]
                        }
                    }
                    None if dom.is_ex() => find.heuristics(&f),
                    None => find.decompose(&f),
                };
                for r in found {
                    update(&mut result, &mut zeros, r, 1);
                }
            } else {
                let opt = Options {
                    field: Some(true),
                    ..Options::with_gens(&f.gens)
                };
                for (g, k) in &factors {
                    for r in find.heuristics(&Poly::from_poly(g, &opt)) {
                        update(&mut result, &mut zeros, r, *k);
                    }
                }
            }
        }
    }
    if coeff != s::one() {
        let mut scaled = PyDict::new();
        for (r, k) in result.iter() {
            scaled.insert(&coeff * r, *k);
        }
        result = scaled;
    }
    if let Some(name) = o.filter.as_deref().filter(|f| *f != "C") {
        let query: fn(&Expr) -> bool = match name {
            "Z" => |r| r.is_Integer(),
            "Q" => |r| r.is_Rational(),
            "R" => |r| {
                let (n, d) = r.as_numer_denom();
                n.is_real() == Some(true) && d.is_real() == Some(true)
            },
            "I" => |r| r.is_imaginary() == Some(true),
            _ => raise(ErrorKind::ValueError, format!("Invalid filter: {name}")),
        };
        result = keep(result, &query);
    }
    if let Some(p) = o.predicate {
        result = keep(result, p);
    }
    if let Some(back) = coeffs {
        let mut own = PyDict::new();
        for (r, k) in result.iter() {
            let r = match &back {
                RationalCoeffs::Rescaled(_, scale, _) => r * scale,
                RationalCoeffs::Translated(t, _) => r + t,
            };
            own.insert(r, *k);
        }
        result = own;
    }
    // adding zero roots after non-trivial roots have been translated
    for (z, k) in zeros.iter() {
        result.insert(z.clone(), *k);
    }
    let found: i64 = result.iter().map(|(_, k)| k).sum();
    if o.strict && found < f.degree(0).unwrap_or(-1) {
        raise(
            ErrorKind::UnsolvableFactorError,
            "\nStrict mode: some factors cannot be solved in radicals, so a complete\n\
             list of solutions cannot be returned. Call roots with strict=False to\n\
             get solutions expressible in radicals (if there are any).",
        );
    }
    result
}

/// The roots mapped by `to`; of equal ones the last counts.
fn moved(v: Roots, to: &dyn Fn(&Expr) -> Expr) -> Roots {
    v.iter().map(|(r, k)| (to(r), *k)).collect()
}

fn keep(v: Roots, query: &dyn Fn(&Expr) -> bool) -> Roots {
    let mut out = PyDict::new();
    for (r, k) in v.iter().filter(|(r, _)| query(r)) {
        out.insert(r.clone(), *k);
    }
    out
}

/// `roots(..., multiple=True)`: a sorted list.
pub fn multiple(v: &Roots) -> Vec<Expr> {
    let mut zeros = vec![];
    for r in ordered(v.iter().map(|(r, _)| r.clone()).collect()) {
        let n = *v.get(&r).expect("a root") as usize;
        zeros.extend(vec![r; n]);
    }
    zeros
}

/// `roots([...])`.
pub fn roots_list(coeffs: &[Expr], o: &RootsOptions) -> Roots {
    roots_poly(of_coeffs(coeffs), o)
}

/// `root_factors(f, filter=filter)` of a Poly.
pub fn root_factors(f: &Poly, filter: Option<String>) -> Vec<Poly> {
    if !f.is_univariate() {
        raise(
            ErrorKind::ValueError,
            "multivariate polynomials are not supported",
        );
    }
    let x = &f.gens[0];
    let o = RootsOptions {
        filter,
        ..RootsOptions::default()
    };
    let zeros = roots_expr(f.clone(), &o);
    if zeros.is_empty() {
        return vec![f.clone()];
    }
    let (mut factors, mut n) = (vec![], 0);
    // (ordered(zeros.items()) sorts the pairs by the roots first)
    for r in ordered(zeros.iter().map(|(r, _)| r.clone()).collect()) {
        let k = *zeros.get(&r).expect("a root");
        let g = Poly::with_gens(&(x - &r), std::slice::from_ref(x));
        factors.extend(vec![g; k as usize]);
        n += k;
    }
    if n < f.degree(0).unwrap_or(-1) {
        let mut g = factors[0].clone();
        for h in &factors[1..] {
            g = g.mul(h);
        }
        factors.push(f.quo(&g, true));
    }
    factors
}
