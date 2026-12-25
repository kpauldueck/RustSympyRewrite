//! `sympy.polys.ring_series`: truncated power series as elements of a
//! polynomial ring.
//!
//! The series variable is given by its symbol, so that it is found again in
//! a ring with more generators. Puiseux series are not here. Python lets
//! the elements of a domain, integers and polynomials meet in these
//! functions; where they do, the operators are the dynamic ones of the
//! evaluator.

use std::cell::Cell;
use std::sync::Arc;

use rsympy_num::{Int, Rational};
use rsympy_poly::{Dom, El, Monom, Obj as Symbol, PolyElem, PolyRing, densebasic::Terms};

use crate::basic::{Pattern, has};
use crate::construct::rebuild;
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::functions;
use crate::generated::{ClassId as C, Tag};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::ast::Kind;
use crate::parsing::eval;
use crate::parsing::polyobj as py;
use crate::py::PyDict;

use super::domains::{convert_expr, poly_as_expr, ring_from_expr, wrap};
use super::options::Options;
use super::polytools::sring;

// ----- operators -----

fn value_error(what: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, what)
}

fn not_implemented(what: impl Into<String>) -> ! {
    raise(ErrorKind::NotImplementedError, what)
}

fn int(n: impl Into<Int>) -> Obj {
    Obj::Int(n.into())
}

fn obj(p: &PolyElem) -> Obj {
    py::poly_elem(p.clone())
}

/// The polynomial that an operator gave.
fn poly(o: Obj) -> PolyElem {
    match o {
        Obj::Elem(e) if matches!(e.1, El::Poly(_)) => e.1.as_poly().clone(),
        _ => not_ported("a series that is no element of a ring"),
    }
}

/// `p / o`.
fn div(p: &PolyElem, o: &Obj) -> PolyElem {
    poly(eval::binop(Kind::Div, &obj(p), o))
}

/// `R(1) / n`.
fn reciprocal(r: &Arc<PolyRing>, n: &Int) -> PolyElem {
    div(&r.one(), &int(n.clone()))
}

/// `c * p` for a coefficient `c` of any kind.
fn times(c: &Obj, p: &PolyElem) -> Obj {
    match c {
        // (most of these are 0)
        Obj::Int(n) if n.is_zero() => py::poly_elem(p.ring.zero()),
        c => eval::binop(Kind::Mult, c, &obj(p)),
    }
}

/// `n * p`.
fn scaled(p: &PolyElem, n: i64) -> PolyElem {
    p.mul_ground(&p.ring.domain.from_i64(n))
}

/// `p + n`.
fn plus(p: &PolyElem, n: i64) -> PolyElem {
    p.add_ground(&p.ring.domain.from_i64(n))
}

/// `R(1)` or another integer in the ring.
fn constant(r: &Arc<PolyRing>, n: i64) -> PolyElem {
    r.ground_new(r.domain.from_i64(n))
}

/// `R.gens.index(x)`.
pub fn var(r: &PolyRing, x: &Symbol) -> usize {
    match r.symbols.iter().position(|s| s == x) {
        Some(i) => i,
        None => value_error("tuple.index(x): x not in tuple"),
    }
}

/// `p[p.ring.zero_monom]`.
fn constant_coeff(p: &PolyElem) -> El {
    match p.d.get(&p.ring.zero_monom()) {
        Some(c) => c.clone(),
        None => raise(ErrorKind::KeyError, format!("{:?}", p.ring.zero_monom())),
    }
}

fn has_constant_coeff(p: &PolyElem) -> bool {
    p.d.contains_key(&p.ring.zero_monom())
}

/// `min(p, key=lambda k: k[i])[i]`.
fn low_degree(p: &PolyElem, i: usize) -> i64 {
    match p.d.keys().map(|m| m[i]).min() {
        Some(m) => m,
        None => value_error("min() iterable argument is empty"),
    }
}

// ----- rings -----

thread_local! {
    static SET_ORDER: Cell<bool> = const { Cell::new(false) };
}

/// `f()`, and whether a ring got its generators from a `set` of several
/// symbols: their order then is that of Python's hashes, unknown here.
pub fn with_order<T>(f: impl FnOnce() -> T) -> (T, bool) {
    let old = SET_ORDER.replace(false);
    let v = f();
    (v, SET_ORDER.replace(old))
}

/// `R.add_gens(symbols)`. The new symbols are the last ones here.
fn add_gens(r: &Arc<PolyRing>, symbols: &[Symbol]) -> Arc<PolyRing> {
    let mut all = r.symbols.clone();
    for s in symbols {
        if !all.contains(s) {
            all.push(s.clone());
        }
    }
    if all.len() > 1 {
        SET_ORDER.set(true);
    }
    if all.len() == r.symbols.len() {
        return r.clone();
    }
    r.with_symbols(all)
}

/// `R.compose(other)`.
fn compose(r: &Arc<PolyRing>, other: &Arc<PolyRing>) -> Arc<PolyRing> {
    if r == other {
        return r.clone();
    }
    add_gens(r, &other.symbols)
}

// ----- the parts -----

/// `_invert_monoms(p1)`: `x**n * p1(1/x)` for the degree n.
pub fn invert_monoms(p1: &PolyElem) -> PolyElem {
    let r = &p1.ring;
    if r.ngens() != 1 {
        not_ported("_invert_monoms in several generators");
    }
    let deg = if p1.is_zero() { 0 } else { p1.degree(0) };
    let mut p = r.zero();
    for (m, c) in p1.terms(None) {
        p.d.insert(vec![deg - m[0]], c);
    }
    p
}

/// `_giant_steps(target)`: the precisions of a Newton iteration.
pub fn giant_steps(target: i64) -> Vec<i64> {
    let mut l = vec![target];
    while l[l.len() - 1] > 4 {
        l.push(l[l.len() - 1].div_euclid(2) + 2);
    }
    if l[l.len() - 1] != 2 {
        l.push(2);
    }
    l.reverse();
    l
}

/// `rs_trunc(p1, x, prec)`.
pub fn rs_trunc(p1: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    let i = var(&p1.ring, x);
    let kept = p1.d.iter().filter(|(m, _)| m[i] < prec);
    p1.ring
        .from_terms(kept.map(|(m, c)| (m.clone(), c.clone())))
}

/// `rs_is_puiseux(p, x)`: exponents are integers here, so this only tells
/// of negative ones.
pub fn rs_is_puiseux(p: &PolyElem, x: &Symbol) -> bool {
    let i = var(&p.ring, x);
    if p.d.keys().any(|m| m[i] < 0) {
        value_error(format!("The series is not regular in {x}"));
    }
    false
}

fn monom_mul(a: &Monom, b: &Monom) -> Monom {
    a.iter().zip(b).map(|(a, b)| a + b).collect()
}

/// `p[exp] = p.get(exp, 0) + v`.
fn accumulate(k: &Dom, p: &mut Terms, exp: Monom, v: El) {
    match p.get_mut(&exp) {
        Some(old) => *old = k.add(old, &v),
        None => {
            // (0 + v simplifies an Expression)
            let v = if k.is_ex() { k.add(&k.zero(), &v) } else { v };
            p.insert(exp, v);
        }
    }
}

/// The terms with the lowest exponents of the generator `i` first.
fn by_degree(p: &PolyElem, i: usize) -> Vec<(Monom, El)> {
    let mut items = p.terms(None);
    items.sort_by_key(|(m, _)| m[i]);
    items
}

/// `rs_mul(p1, p2, x, prec)`.
pub fn rs_mul(p1: &PolyElem, p2: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    let r = &p1.ring;
    if *r != p2.ring {
        value_error("p1 and p2 must have the same ring");
    }
    let i = var(r, x);
    let k = &r.domain;
    let items = by_degree(p2, i);
    let mut p = Terms::new();
    for (e1, v1) in p1.d.iter() {
        for (e2, v2) in &items {
            if e1[i] + e2[i] >= prec {
                break;
            }
            accumulate(k, &mut p, monom_mul(e1, e2), k.mul(v1, v2));
        }
    }
    r.from_terms(p)
}

/// `rs_square(p1, x, prec)`.
pub fn rs_square(p1: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    let r = &p1.ring;
    let k = &r.domain;
    let i = var(r, x);
    let items = by_degree(p1, i);
    let mut p = Terms::new();
    for (n, (e1, v1)) in items.iter().enumerate() {
        for (e2, v2) in &items[..n] {
            if e1[i] + e2[i] >= prec {
                break;
            }
            accumulate(k, &mut p, monom_mul(e1, e2), k.mul(v1, v2));
        }
    }
    let two = k.from_i64(2);
    let mut p: Terms = p.into_iter().map(|(m, v)| (m, k.mul(&two, &v))).collect();
    for (e, v) in p1.d.iter() {
        if 2 * e[i] < prec {
            accumulate(k, &mut p, monom_mul(e, e), k.pow(v, 2));
        }
    }
    r.from_terms(p)
}

/// `rs_pow(p1, n, x, prec)` for the Rational p/q.
pub fn rs_pow_rational(p1: &PolyElem, p: i64, q: i64, x: &Symbol, prec: i64) -> PolyElem {
    if q == 1 {
        return rs_pow(p1, p, x, prec);
    }
    let res = rs_nth_root(p1, q, x, prec);
    if p == 1 {
        return res;
    }
    rs_pow(&res, p, x, prec)
}

/// `rs_pow(p1, n, x, prec)`.
pub fn rs_pow(p1: &PolyElem, mut n: i64, x: &Symbol, prec: i64) -> PolyElem {
    let r = &p1.ring;
    match n {
        0 if p1.is_zero() => value_error("0**0 is undefined"),
        0 => return r.one(),
        ..0 => return rs_series_inversion(&rs_pow(p1, -n, x, prec), x, prec),
        1 => return rs_trunc(p1, x, prec),
        2 => return rs_square(p1, x, prec),
        3 => return rs_mul(p1, &rs_square(p1, x, prec), x, prec),
        _ => {}
    }
    let mut p = r.one();
    let mut p1 = p1.clone();
    loop {
        if n & 1 == 1 {
            p = rs_mul(&p1, &p, x, prec);
            n -= 1;
            if n == 0 {
                return p;
            }
        }
        p1 = rs_square(&p1, x, prec);
        n /= 2;
    }
}

/// `rs_subs(p, rules, x, prec)`, the rules by the index of the generator.
pub fn rs_subs(p: &PolyElem, rules: &[(usize, PolyElem)], x: &Symbol, prec: i64) -> PolyElem {
    let r = &p.ring;
    let mut d: PyDict<(usize, i64), PolyElem> = PyDict::new();
    for (i, g) in r.gens().into_iter().enumerate() {
        d.insert((i, 1), g);
    }
    for (i, v) in rules {
        d.insert((*i, 1), v.clone());
    }
    let mut p1 = r.zero();
    let mut keys: Vec<&Monom> = p.d.keys().collect();
    keys.sort();
    for m in keys {
        let mut p2 = r.one();
        for (i, &power) in m.iter().enumerate() {
            if power == 0 {
                continue;
            }
            if !d.contains_key(&(i, power)) {
                let half = (i, power.div_euclid(2));
                let v = if power % 2 == 0 && d.contains_key(&half) {
                    rs_square(&d[&half], x, prec)
                } else if let Some(v) = d.get(&(i, power - 1)) {
                    rs_mul(v, &d[&(i, 1)], x, prec)
                } else {
                    rs_pow(&d[&(i, 1)], power, x, prec)
                };
                d.insert((i, power), v);
            }
            p2 = rs_mul(&p2, &d[&(i, power)], x, prec);
        }
        p1 = p1.add(&p2.mul_ground(&p.d[m]));
    }
    p1
}

/// Whether the exponents are those of a term of `_get_constant_term`.
fn is_constant_monom(m: &Monom, i: usize) -> bool {
    m.iter()
        .enumerate()
        .all(|(j, &e)| if j == i { e == 0 } else { e >= 0 })
}

/// `_has_constant_term(p, x)`: a term without `x`.
pub fn has_constant_term(p: &PolyElem, x: &Symbol) -> bool {
    let i = var(&p.ring, x);
    p.d.keys().any(|m| is_constant_monom(m, i))
}

/// `_get_constant_term(p, x)`: the terms without `x`; `None` for 0.
pub fn constant_term(p: &PolyElem, x: &Symbol) -> Option<PolyElem> {
    let i = var(&p.ring, x);
    let terms = p.d.iter().filter(|(m, _)| is_constant_monom(m, i));
    let c = p
        .ring
        .from_terms(terms.map(|(m, c)| (m.clone(), c.clone())));
    (!c.is_zero()).then_some(c)
}

/// `_check_series_var(p, x, name)`.
pub fn check_series_var(p: &PolyElem, x: &Symbol, name: &str) -> (usize, i64) {
    let i = var(&p.ring, x);
    let m = low_degree(p, i);
    if m < 0 {
        raise(
            ErrorKind::PoleError,
            format!("Asymptotic expansion of {name} around [oo] not implemented."),
        );
    }
    (i, m)
}

/// `p - p[zm]`.
fn without_constant(p: &PolyElem) -> PolyElem {
    p.add_ground(&p.ring.domain.neg(&constant_coeff(p)))
}

/// `_series_inversion1(p, x, prec)`.
pub fn series_inversion1(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    let r = &p.ring;
    let k = &r.domain;
    let c = constant_coeff(p);
    if has_constant_term(&without_constant(p), x) {
        value_error("p cannot contain a constant term depending on parameters");
    }
    if !k.is_unit(&c) {
        value_error("Constant term must be a unit in the domain");
    }
    let c = py::elem(k, c);
    let one = if k.is_ex() { int(1) } else { obj(&r.one()) };
    let mut p1 = if eval::py_eq(&c, &one) {
        r.one()
    } else {
        div(&r.one(), &c)
    };
    for precx in giant_steps(prec) {
        let t = plus(&rs_mul(&p1, p, x, precx).neg(), 1);
        p1 = p1.add(&rs_mul(&p1, &t, x, precx));
    }
    p1
}

/// `rs_series_inversion(p, x, prec)`.
pub fn rs_series_inversion(p: &PolyElem, x: &Symbol, mut prec: i64) -> PolyElem {
    if p.is_zero() {
        raise(ErrorKind::ZeroDivisionError, "");
    }
    let i = var(&p.ring, x);
    let m = low_degree(p, i);
    let mut p = p.clone();
    if m != 0 {
        p = mul_xin(&p, i, -m);
        prec += m;
    }
    if !has_constant_coeff(&p) {
        not_implemented("No constant term in series");
    }
    if has_constant_term(&without_constant(&p), x) {
        not_implemented("p - p[0] must not have a constant term in the series variables");
    }
    let r = series_inversion1(&p, x, prec);
    if m == 0 { r } else { mul_xin(&r, i, -m) }
}

/// `_coefficient_t(p, (i, j))`: the coefficient of the j-th power of the
/// i-th generator.
pub fn coefficient_t(p: &PolyElem, i: usize, j: i64) -> PolyElem {
    let mut p1 = p.ring.zero();
    for (m, c) in p.d.iter() {
        if m[i] == j {
            // (monomial_div: None if an exponent is negative)
            if m.iter().any(|e| *e < 0) {
                not_ported("_coefficient_t with negative exponents");
            }
            let mut m = m.clone();
            m[i] = 0;
            p1.d.insert(m, c.clone());
        }
    }
    p1
}

/// `rs_series_reversion(p, x, n, y)`.
pub fn rs_series_reversion(p: &PolyElem, x: &Symbol, n: i64, y: &Symbol) -> PolyElem {
    rs_is_puiseux(p, x);
    let r = &p.ring;
    let nx = var(r, x);
    let ny = var(r, y);
    let gen_y = r.gen_at(ny);
    if has_constant_term(p, x) {
        value_error("p must not contain a constant term in the series variable");
    }
    let a = coefficient_t(p, nx, 1);
    if !has_constant_coeff(&a) || a.d.len() != 1 {
        raise(ErrorKind::AssertionError, "");
    }
    let a = py::elem(&r.domain, constant_coeff(&a));
    let mut res = div(&gen_y, &a);
    for i in 2..n {
        let sp = rs_subs(p, &[(nx, res.clone())], y, i + 1);
        let sp = coefficient_t(&sp, ny, i).mul(&gen_y.pow(i));
        res = res.sub(&div(&sp, &a));
    }
    res
}

/// `rs_series_from_list(p, c, x, prec, concur)`.
pub fn rs_series_from_list(
    p: &PolyElem,
    c: &[Obj],
    x: &Symbol,
    prec: i64,
    concur: bool,
) -> PolyElem {
    let r = &p.ring;
    let n = c.len();
    let add = |a: &Obj, b: &Obj| eval::binop(Kind::Add, a, b);
    if n == 0 {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    if !concur {
        let mut q = r.one();
        let mut res = times(&c[0], &q);
        for c in &c[1..] {
            q = rs_mul(&q, p, x, prec);
            res = add(&res, &times(c, &q));
        }
        return poly(res);
    }
    let j_max = ((n as f64).sqrt() + 1.0) as usize;
    let k_max = n.div_ceil(j_max);
    let mut ax = vec![r.one()];
    let mut q = r.one();
    for i in 1..j_max {
        q = if p.d.len() >= 20 && i % 2 == 0 {
            rs_square(&ax[i / 2], x, prec)
        } else {
            rs_mul(&q, p, x, prec)
        };
        ax.push(q.clone());
    }
    let pj = rs_mul(&ax[ax.len() - 1], p, x, prec);
    let mut b = r.one();
    let mut res = r.zero();
    for k in 0..k_max - 1 {
        let at = j_max * k;
        let mut s1 = c[at].clone();
        for j in 1..j_max {
            s1 = add(&s1, &times(&c[at + j], &ax[j]));
        }
        res = res.add(&rs_mul(&poly(s1), &b, x, prec));
        b = rs_mul(&b, &pj, x, prec);
        if b.is_zero() {
            break;
        }
    }
    let at = j_max * (k_max - 1);
    let mut s1 = times(&c[at], &r.one());
    for (j, ax) in ax.iter().enumerate().skip(1) {
        if at + j >= n {
            break;
        }
        s1 = add(&s1, &times(&c[at + j], ax));
    }
    res.add(&rs_mul(&poly(s1), &b, x, prec))
}

/// `rs_diff(p, x)`.
pub fn rs_diff(p: &PolyElem, x: &Symbol) -> PolyElem {
    let r = &p.ring;
    let k = &r.domain;
    let n = var(r, x);
    let terms = p.d.iter().filter(|(m, _)| m[n] != 0).map(|(m, c)| {
        let mut e = m.clone();
        e[n] -= 1;
        (e, k.mul(c, &k.from_i64(m[n])))
    });
    r.from_terms(terms)
}

/// `rs_integrate(p, x)`.
pub fn rs_integrate(p: &PolyElem, x: &Symbol) -> PolyElem {
    let r = &p.ring;
    let k = &r.domain;
    let n = var(r, x);
    let terms = p.d.iter().map(|(m, c)| {
        let mut e = m.clone();
        e[n] += 1;
        let v = if k.is_qq() && e[n] != 0 {
            k.truediv(c, &k.from_i64(e[n]))
        } else {
            let v = eval::binop(Kind::Div, &py::elem(k, c.clone()), &int(e[n]));
            py::convert(k, &v)
        };
        (e, v)
    });
    r.from_terms(terms.collect::<Vec<_>>())
}

/// `rs_fun(p, f, x, prec)`: `f` of a series in several generators from the
/// series of `f` in one.
pub fn rs_fun(
    p: &PolyElem,
    f: impl FnOnce(&PolyElem, &Symbol, i64) -> PolyElem,
    x: &Symbol,
    prec: i64,
) -> PolyElem {
    let k = &p.ring.domain;
    let name = wrap(&crate::symbol::symbol("_x"));
    let r1 = PolyRing::new(vec![name.clone()], k.clone(), rsympy_poly::Order::Lex);
    let mut x1 = r1.gen_at(0);
    let mut p1 = p.clone();
    if has_constant_coeff(p) {
        x1 = x1.add_ground(&constant_coeff(p));
        p1 = without_constant(p);
    }
    let q = f(&x1, &name, prec);
    let mut c = vec![int(0); usize::try_from(prec).unwrap_or(0)];
    let mut items: Vec<_> = q.d.iter().collect();
    items.sort_by(|a, b| a.0.cmp(b.0));
    for (m, v) in items {
        let i = m[0];
        let i = if i < 0 { i + c.len() as i64 } else { i };
        match usize::try_from(i).ok().and_then(|i| c.get_mut(i)) {
            Some(c) => *c = py::elem(k, v.clone()),
            None => raise(ErrorKind::IndexError, "list assignment index out of range"),
        }
    }
    rs_series_from_list(&p1, &c, x, prec, true)
}

/// `mul_xin(p, i, n)`: `p*x_i**n`.
pub fn mul_xin(p: &PolyElem, i: usize, n: i64) -> PolyElem {
    let terms = p.terms(None).into_iter().map(|(mut m, c)| {
        m[i] += n;
        (m, c)
    });
    p.ring.from_terms(terms)
}

/// `pow_xin(p, i, n)`: `p` at `x_i**n`.
pub fn pow_xin(p: &PolyElem, i: usize, n: i64) -> PolyElem {
    let terms = p.terms(None).into_iter().map(|(mut m, c)| {
        m[i] *= n;
        (m, c)
    });
    // (a dict: of equal monomials the last one stays)
    p.ring.from_terms(terms.collect::<Terms>())
}

// ----- roots -----

/// `_nth_root1(p, n, x, prec)`: of a series that starts with 1.
pub fn nth_root1(p: &PolyElem, n: i64, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    let r = &p.ring;
    if !has_constant_coeff(p) {
        not_implemented("No constant term in series");
    }
    let c = py::elem(&r.domain, constant_coeff(p));
    if !eval::py_eq(&c, &int(1)) {
        raise(ErrorKind::AssertionError, "");
    }
    if eval::py_eq(&obj(p), &int(1)) {
        return p.clone();
    }
    match n {
        0 => return r.one(),
        1 => return p.clone(),
        _ => {}
    }
    let mut p1 = r.one();
    let m = int(n.abs());
    for precx in giant_steps(prec) {
        let tmp = rs_pow(&p1, n.abs() + 1, x, precx);
        let tmp = rs_mul(&tmp, p, x, precx);
        p1 = p1.add(&div(&p1, &m).sub(&div(&tmp, &m)));
    }
    if n < 0 {
        p1
    } else {
        series_inversion1(&p1, x, prec)
    }
}

/// `rs_nth_root(p, n, x, prec)`.
pub fn rs_nth_root(p: &PolyElem, n: i64, x: &Symbol, prec: i64) -> PolyElem {
    let r = &p.ring;
    match n {
        0 if p.is_zero() => value_error("0**0 expression"),
        0 => return r.one(),
        1 => return rs_trunc(p, x, prec),
        _ => {}
    }
    let i = var(r, x);
    let m = low_degree(p, i);
    if m % n != 0 {
        not_ported("rs_nth_root with rational exponents");
    }
    let p = mul_xin(p, i, -m);
    let prec = prec - m;
    let res = if has_constant_term(&plus(&p, -1), x) {
        let c = constant_coeff(&p);
        let root = root_constant(r, &c, n);
        let q = div(&p, &py::elem(&r.domain, c));
        if q == p {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        let res = rs_nth_root(&q, n, x, prec);
        match root {
            Some(root) => res.mul(&root),
            None => raise(ErrorKind::TypeError, "a fraction of powers"),
        }
    } else {
        nth_root1(&p, n, x, prec)
    };
    if m == 0 { res } else { mul_xin(&res, i, m / n) }
}

/// `R(c**Rational(1, n))` for an element `c` of the domain. `None` is a
/// fraction with powers as its parts: the first product with it is a
/// TypeError.
fn root_constant(r: &Arc<PolyRing>, c: &El, n: i64) -> Option<PolyElem> {
    let k = &r.domain;
    let exp = Expr::rational(1, n);
    let of_expr = |f: &dyn Fn() -> PolyElem| match catch_any(&[ErrorKind::ValueError], f) {
        Ok(p) => p,
        Err(_) => raise(
            ErrorKind::DomainError,
            "The given series cannot be expanded in this domain.",
        ),
    };
    Some(match (k, c) {
        (Dom::ZZ, El::Int(c)) => {
            of_expr(&|| ring_from_expr(r, &ops::pow(&Expr::integer(c.clone()), &exp)))
        }
        // (the two parts of the fraction become powers)
        (Dom::QQ, c) => {
            let e = super::domains::to_sympy(k, c);
            let v = ops::pow(&e, &exp);
            let negative = e.is_negative() == Some(true) && n != -1;
            if negative && n < 0 {
                raise(ErrorKind::TypeError, "Invalid comparison of non-real");
            }
            if negative || !v.is_Rational() {
                return None;
            }
            r.ground_new(convert_expr(k, &v))
        }
        (Dom::Poly(_), c) => {
            let e = poly_as_expr(c.as_poly(), None);
            of_expr(&|| ring_from_expr(r, &ops::pow(&e, &exp)))
        }
        (Dom::RR(prec), El::Real(v)) => {
            use rsympy_mpf::{Rnd, from_rational, mpf_pow};
            let (prec, rnd) = (*prec, Rnd::Nearest);
            let (p, q) = (n.signum(), n.abs());
            let t = from_rational(&Int::from(p), &Int::from(q), prec, rnd);
            let v = t.and_then(|t| mpf_pow(v, &t, prec, rnd));
            match v {
                Ok(v) => r.ground_new(El::Real(v)),
                Err(_) => not_ported("a root of this real number"),
            }
        }
        (Dom::FF(_), c) => r.ground_new(k.pow(c, if n == -1 { -1 } else { 0 })),
        (k, _) if k.is_alg() || k.is_frac() => {
            raise(ErrorKind::TypeError, "the exponent must be an integer")
        }
        (k, c) if k.is_ex() => {
            let v = eval::binop(Kind::Pow, &py::elem(k, c.clone()), &Obj::Expr(exp));
            r.ground_new(py::convert(k, &v))
        }
        _ => not_ported("a root in this domain"),
    })
}

// ----- the functions -----

/// A series whose constant term has been given to functions: maybe in a
/// ring with more generators.
struct Split {
    p: PolyElem,
    c: PolyElem,
    /// `R(f(c))` for the functions.
    values: Vec<PolyElem>,
}

/// The constant term `c` of `p` and `R(f(c))`. If the ring does not have
/// `f(c)`, then the `f(c)` become generators.
fn split(p: &PolyElem, c: PolyElem, fs: &[C], extend: bool) -> Split {
    let r = &p.ring;
    let e = poly_as_expr(&c, None);
    let call = |f: &C| functions::call(*f, vec![e.clone()]);
    let values = |r: &Arc<PolyRing>| -> Vec<PolyElem> {
        fs.iter().map(|f| ring_from_expr(r, &call(f))).collect()
    };
    if let Ok(values) = catch_any(&[ErrorKind::ValueError], || values(r)) {
        return Split {
            p: p.clone(),
            c,
            values,
        };
    }
    if !extend {
        raise(
            ErrorKind::DomainError,
            "The given series cannot be expanded in this domain.",
        );
    }
    let symbols: Vec<Symbol> = fs.iter().map(|f| wrap(&call(f))).collect();
    let r = add_gens(r, &symbols);
    Split {
        p: p.set_ring(&r),
        c: c.set_ring(&r),
        values: values(&r),
    }
}

/// `rs_log(p, x, prec)`.
pub fn rs_log(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    if eval::py_eq(&obj(p), &int(1)) {
        return p.ring.zero();
    }
    let Some(c) = constant_term(p, x) else {
        not_implemented("");
    };
    let v = split(p, c, &[C::Log], true);
    let dlog = v.p.diff(var(&v.p.ring, x));
    let dlog = rs_mul(&dlog, &series_inversion1(&v.p, x, prec), x, prec - 1);
    rs_integrate(&dlog, x).add(&v.values[0])
}

/// `rs_LambertW(p, x, prec)`.
pub fn rs_lambertw(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    if has_constant_term(p, x) {
        not_implemented("Polynomial must not have constant term in the series variables");
    }
    let mut p1 = p.ring.zero();
    for precx in giant_steps(prec) {
        let e = rs_exp(&p1, x, precx);
        let p2 = rs_mul(&e, &p1, x, precx).sub(p);
        let p3 = rs_mul(&e, &plus(&p1, 1), x, precx);
        let p3 = rs_series_inversion(&p3, x, precx);
        p1 = p1.sub(&rs_mul(&p2, &p3, x, precx));
    }
    p1
}

/// `q` if it is still in the ring of `p`.
fn within(p: &PolyElem, q: PolyElem) -> PolyElem {
    if p.ring != q.ring {
        not_ported("an iteration that adds generators to the ring");
    }
    q
}

/// `_exp1(p, x, prec)`.
pub fn exp1(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    let mut p1 = p.ring.one();
    for precx in giant_steps(prec) {
        let pt = p.sub(&within(p, rs_log(&p1, x, precx)));
        p1 = p1.add(&rs_mul(&pt, &p1, x, precx));
    }
    p1
}

/// `rs_exp(p, x, prec)`.
pub fn rs_exp(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    if let Some(c) = constant_term(p, x) {
        let v = split(p, c, &[C::Exp], true);
        return v.values[0].mul(&rs_exp(&v.p.sub(&v.c), x, prec));
    }
    if p.d.len() > 20 {
        return exp1(p, x, prec);
    }
    let mut n = Int::ONE;
    let mut c = Vec::new();
    for k in 1..=prec {
        c.push(obj(&reciprocal(&p.ring, &n)));
        n = n * Int::from(k);
    }
    rs_series_from_list(p, &c, x, prec, true)
}

/// `_atan(p, x, prec)`, and `_atanh(p, x, prec)` with the sign 1.
pub fn atan_series(p: &PolyElem, x: &Symbol, prec: i64, sign: i64) -> PolyElem {
    let r = &p.ring;
    let p2 = rs_square(p, x, prec);
    let mut c = vec![obj(&r.one())];
    let mo = constant(r, sign);
    for k in 1..prec {
        c.push(obj(&div(&mo.pow(k), &int(2 * k + 1))));
    }
    let res = rs_series_from_list(&p2, &c, x, prec, true);
    rs_mul(&res, p, x, prec)
}

/// `rs_atan(p, x, prec)`.
pub fn rs_atan(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    let (p, value) = match constant_term(p, x) {
        Some(c) => {
            let mut v = split(p, c, &[C::Atan], true);
            (v.p, v.values.pop())
        }
        None => (p.clone(), None),
    };
    let dp = p.diff(var(&p.ring, x));
    let p1 = plus(&rs_square(&p, x, prec), 1);
    let p1 = rs_series_inversion(&p1, x, prec - 1);
    let p1 = rs_mul(&dp, &p1, x, prec - 1);
    add_constant(rs_integrate(&p1, x), value)
}

/// `p + const`, where the constant is the integer 0 if there is none.
fn add_constant(p: PolyElem, c: Option<PolyElem>) -> PolyElem {
    match c {
        Some(c) => p.add(&c),
        None => p,
    }
}

/// `rs_asin(p, x, prec)`.
pub fn rs_asin(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    if has_constant_term(p, x) {
        not_implemented("Polynomial must not have constant term in series variables");
    }
    if p.d.len() > 20 {
        let dp = rs_diff(p, x);
        let p1 = plus(&rs_square(p, x, prec - 1).neg(), 1);
        let p1 = rs_nth_root(&p1, -2, x, prec - 1);
        let p1 = rs_mul(&dp, &p1, x, prec - 1);
        return rs_integrate(&p1, x);
    }
    let mut last = p.ring.one();
    let mut c = vec![int(0), obj(&last), int(0)];
    for k in (3..prec).step_by(2) {
        last = div(&scaled(&last, (k - 2) * (k - 2)), &int(k * (k - 1)));
        c.push(obj(&last));
        c.push(int(0));
    }
    rs_series_from_list(p, &c, x, prec, true)
}

/// `_tan1(p, x, prec)`.
pub fn tan1(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    let mut p1 = p.ring.zero();
    for precx in giant_steps(prec) {
        let tmp = p.sub(&within(p, rs_atan(&p1, x, precx)));
        let t = plus(&rs_square(&p1, x, precx), 1);
        p1 = p1.add(&rs_mul(&tmp, &t, x, precx));
    }
    p1
}

/// `rs_tan(p, x, prec)`.
pub fn rs_tan(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    if let Some(c) = constant_term(p, x) {
        let v = split(p, c, &[C::Tan], true);
        let c = &v.values[0];
        let t2 = rs_tan(&v.p.sub(&v.c), x, prec);
        let t = rs_series_inversion(&plus(&c.mul(&t2).neg(), 1), x, prec);
        return rs_mul(&c.add(&t2), &t, x, prec);
    }
    if p.ring.ngens() == 1 {
        tan1(p, x, prec)
    } else {
        rs_fun(p, rs_tan, x, prec)
    }
}

/// `rs_cot(p, x, prec)`.
pub fn rs_cot(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    let (i, m) = check_series_var(p, x, "cot");
    let prec1 = prec + 2 * m;
    let (c, s) = rs_cos_sin(p, x, prec1);
    let (c, s) = (c.expect("a dict"), s.expect("a dict"));
    if s.ring != p.ring && !s.is_zero() {
        // (x is no generator of the ring with the new symbols)
        value_error("tuple.index(x): x not in tuple");
    }
    let s = rs_series_inversion(&mul_xin(&s, i, -m), x, prec1);
    let res = mul_xin(&rs_mul(&c, &s, x, prec1), i, -m);
    rs_trunc(&res, x, prec)
}

/// `tan(p/2)`, its square t2 and `1/(1 + t2)`.
fn half_tangent(p: &PolyElem, x: &Symbol, prec: i64) -> (PolyElem, PolyElem, PolyElem) {
    let t = rs_tan(&div(p, &int(2)), x, prec);
    let t2 = rs_square(&t, x, prec);
    let p1 = rs_series_inversion(&plus(&t2, 1), x, prec);
    (t, t2, p1)
}

/// The coefficients `1/n` with 0 between them: `n` grows by `step(k)` for
/// k = 2, 4, .... below `prec + 2`.
fn alternating(r: &Arc<PolyRing>, prec: i64, step: impl Fn(i64) -> i64) -> Vec<Obj> {
    let mut n = Int::ONE;
    let mut c = Vec::new();
    for k in (2..prec + 2).step_by(2) {
        c.push(obj(&reciprocal(r, &n)));
        c.push(int(0));
        n = n * Int::from(step(k));
    }
    c
}

/// `rs_sin(p, x, prec)`.
pub fn rs_sin(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    let r = &p.ring;
    if p.is_zero() {
        return r.zero();
    }
    if let Some(c) = constant_term(p, x) {
        let v = split(p, c, &[C::Sin, C::Cos], true);
        let (cos, sin) = both(&v, rs_cos_sin, x, prec);
        return sin.mul(&v.values[1]).add(&cos.mul(&v.values[0]));
    }
    if p.d.len() > 20 && r.ngens() == 1 {
        let (t, _, p1) = half_tangent(p, x, prec);
        return rs_mul(&p1, &scaled(&t, 2), x, prec);
    }
    let mut c = vec![int(0)];
    c.extend(alternating(r, prec, |k| -k * (k + 1)));
    rs_series_from_list(p, &c, x, prec, true)
}

/// `rs_cos(p, x, prec)`.
pub fn rs_cos(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    let r = &p.ring;
    if let Some(c) = constant_term(p, x) {
        let v = split(p, c, &[C::Sin, C::Cos], true);
        let (cos, sin) = both(&v, rs_cos_sin, x, prec);
        return cos.mul(&v.values[1]).sub(&sin.mul(&v.values[0]));
    }
    if p.d.len() > 20 && r.ngens() == 1 {
        let (_, t2, p1) = half_tangent(p, x, prec);
        return rs_mul(&p1, &plus(&t2.neg(), 1), x, prec);
    }
    let c = alternating(r, prec, |k| -k * (k - 1));
    rs_series_from_list(p, &c, x, prec, true)
}

type Pair = (Option<PolyElem>, Option<PolyElem>);

/// `f(p - c, x, prec)` for a function that gives two series.
fn both(
    v: &Split,
    f: fn(&PolyElem, &Symbol, i64) -> Pair,
    x: &Symbol,
    prec: i64,
) -> (PolyElem, PolyElem) {
    let (a, b) = f(&v.p.sub(&v.c), x, prec);
    (a.expect("a series"), b.expect("a series"))
}

/// `rs_cos_sin(p, x, prec)`.
pub fn rs_cos_sin(p: &PolyElem, x: &Symbol, prec: i64) -> Pair {
    rs_is_puiseux(p, x);
    let r = &p.ring;
    let pair = |a, b| (Some(a), Some(b));
    if p.is_zero() {
        return pair(r.zero(), r.zero());
    }
    if let Some(c) = constant_term(p, x) {
        let v = split(p, c, &[C::Sin, C::Cos], true);
        let (cos, sin) = both(&v, rs_cos_sin, x, prec);
        let (t1, t2) = (&v.values[0], &v.values[1]);
        return pair(cos.mul(t2).sub(&sin.mul(t1)), cos.mul(t1).add(&sin.mul(t2)));
    }
    if p.d.len() > 20 && r.ngens() == 1 {
        let (t, t2, p1) = half_tangent(p, x, prec);
        return pair(
            rs_mul(&p1, &plus(&t2.neg(), 1), x, prec),
            rs_mul(&p1, &scaled(&t, 2), x, prec),
        );
    }
    if prec <= 0 {
        value_error("not enough values to unpack (expected 2, got 0)");
    }
    let c = alternating(r, prec, |k| -k * (k - 1));
    let mut sines = alternating(r, prec, |k| -k * (k + 1));
    sines.pop();
    sines.insert(0, int(0));
    pair(
        rs_series_from_list(p, &c, x, prec, true),
        rs_series_from_list(p, &sines, x, prec, true),
    )
}

/// `rs_atanh(p, x, prec)`.
pub fn rs_atanh(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    let value = constant_term(p, x).and_then(|c| split(p, c, &[C::Atanh], false).values.pop());
    let dp = rs_diff(p, x);
    let p1 = plus(&rs_square(p, x, prec).neg(), 1);
    let p1 = rs_series_inversion(&p1, x, prec - 1);
    let p1 = rs_mul(&dp, &p1, x, prec - 1);
    add_constant(rs_integrate(&p1, x), value)
}

/// `rs_asinh(p, x, prec)`.
pub fn rs_asinh(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    let value = constant_term(p, x).and_then(|c| split(p, c, &[C::Asinh], false).values.pop());
    let dp = rs_diff(p, x);
    let denom = plus(&rs_square(p, x, prec), 1);
    let p1 = rs_nth_root(&denom, -2, x, prec - 1);
    let p1 = rs_mul(&dp, &p1, x, prec - 1);
    add_constant(rs_integrate(&p1, x), value)
}

/// `rs_exp(p, x, prec)` and its inverse, for hyperbolic functions.
fn exponentials(p: &PolyElem, x: &Symbol, prec: i64) -> (PolyElem, PolyElem) {
    let t = rs_exp(p, x, prec);
    let t1 = rs_series_inversion(&t, x, prec);
    (t, t1)
}

/// `rs_sinh(p, x, prec)`.
pub fn rs_sinh(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    if p.is_zero() {
        return p.ring.zero();
    }
    if let Some(c) = constant_term(p, x) {
        let v = split(p, c, &[C::Sinh, C::Cosh], true);
        let (cosh, sinh) = both(&v, rs_cosh_sinh, x, prec);
        return sinh.mul(&v.values[1]).add(&cosh.mul(&v.values[0]));
    }
    let (t, t1) = exponentials(p, x, prec);
    div(&t.sub(&t1), &int(2))
}

/// `rs_cosh(p, x, prec)`.
pub fn rs_cosh(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    if p.is_zero() {
        return p.ring.zero();
    }
    if let Some(c) = constant_term(p, x) {
        let v = split(p, c, &[C::Sinh, C::Cosh], true);
        let (cosh, sinh) = both(&v, rs_cosh_sinh, x, prec);
        return cosh.mul(&v.values[1]).add(&sinh.mul(&v.values[0]));
    }
    let (t, t1) = exponentials(p, x, prec);
    div(&t.add(&t1), &int(2))
}

/// `rs_cosh_sinh(p, x, prec)`.
pub fn rs_cosh_sinh(p: &PolyElem, x: &Symbol, prec: i64) -> Pair {
    rs_is_puiseux(p, x);
    let pair = |a, b| (Some(a), Some(b));
    if p.is_zero() {
        return pair(p.ring.zero(), p.ring.zero());
    }
    if let Some(c) = constant_term(p, x) {
        let v = split(p, c, &[C::Sinh, C::Cosh], true);
        let (cosh, sinh) = both(&v, rs_cosh_sinh, x, prec);
        let (t1, t2) = (&v.values[0], &v.values[1]);
        return pair(
            cosh.mul(t2).add(&sinh.mul(t1)),
            sinh.mul(t2).add(&cosh.mul(t1)),
        );
    }
    let (t, t1) = exponentials(p, x, prec);
    pair(div(&t.add(&t1), &int(2)), div(&t.sub(&t1), &int(2)))
}

/// `_tanh(p, x, prec)`.
pub fn tanh1(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    let mut p1 = p.ring.zero();
    for precx in giant_steps(prec) {
        let tmp = p.sub(&within(p, rs_atanh(&p1, x, precx)));
        let t = plus(&rs_square(&p1, x, prec).neg(), 1);
        p1 = p1.add(&rs_mul(&tmp, &t, x, precx));
    }
    p1
}

/// `rs_tanh(p, x, prec)`.
pub fn rs_tanh(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    rs_is_puiseux(p, x);
    if let Some(c) = constant_term(p, x) {
        let v = split(p, c, &[C::Tanh], true);
        let c = &v.values[0];
        let t1 = rs_tanh(&v.p.sub(&v.c), x, prec);
        let t = rs_series_inversion(&plus(&c.mul(&t1), 1), x, prec);
        return rs_mul(&c.add(&t1), &t, x, prec);
    }
    if p.ring.ngens() == 1 {
        tanh1(p, x, prec)
    } else {
        rs_fun(p, tanh1, x, prec)
    }
}

/// `f(p, x, prec)`.
pub type Function = fn(&PolyElem, &Symbol, i64) -> PolyElem;

/// The function `name(p, x, prec)`.
pub fn function(name: &str) -> Option<Function> {
    Some(match name {
        "rs_trunc" => rs_trunc,
        "rs_square" => rs_square,
        "_series_inversion1" => series_inversion1,
        "rs_series_inversion" => rs_series_inversion,
        "rs_log" => rs_log,
        "rs_LambertW" => rs_lambertw,
        "_exp1" => exp1,
        "rs_exp" => rs_exp,
        "_atan" => |p, x, prec| atan_series(p, x, prec, -1),
        "rs_atan" => rs_atan,
        "rs_asin" => rs_asin,
        "_tan1" => tan1,
        "rs_tan" => rs_tan,
        "rs_cot" => rs_cot,
        "rs_sin" => rs_sin,
        "rs_cos" => rs_cos,
        "_atanh" => |p, x, prec| atan_series(p, x, prec, 1),
        "rs_atanh" => rs_atanh,
        "rs_asinh" => rs_asinh,
        "rs_sinh" => rs_sinh,
        "rs_cosh" => rs_cosh,
        "_tanh" => tanh1,
        "rs_tanh" => rs_tanh,
        "rs_newton" => rs_newton,
        _ => return None,
    })
}

// ----- sums and products of roots -----

/// `rs_newton(p, x, prec)`: the power sums of the roots.
pub fn rs_newton(p: &PolyElem, x: &Symbol, prec: i64) -> PolyElem {
    let i = var(&p.ring, x);
    if p.ring.ngens() != 1 && !p.is_zero() {
        // (`_invert_monoms` gives monomials with one exponent)
        if i > 0 {
            raise(ErrorKind::IndexError, "tuple index out of range");
        }
        not_implemented("No constant term in series");
    }
    let p1 = invert_monoms(p);
    let p2 = rs_series_inversion(&p1, x, prec);
    let p3 = rs_mul(&p1.diff(i), &p2, x, prec);
    plus(&p3.mul(&p.ring.gen_at(i)).neg(), p.degree(0))
}

/// `rs_hadamard_exp(p1, inverse)`.
pub fn rs_hadamard_exp(p1: &PolyElem, inverse: bool) -> PolyElem {
    let r = &p1.ring;
    let k = &r.domain;
    if !k.is_qq() {
        not_implemented("");
    }
    let mut p = r.zero();
    for (m, c) in p1.d.iter() {
        if m[0] < 0 {
            not_ported("ifac of a negative number");
        }
        let n = (2..=m[0]).fold(Int::ONE, |n, i| n * Int::from(i));
        let n = k.from_int(&n);
        let v = if inverse {
            k.mul(c, &n)
        } else {
            k.truediv(c, &n)
        };
        p.d.insert(m.clone(), v);
    }
    p
}

/// `rs_compose_add(p1, p2)`: the polynomial of the sums of the roots.
pub fn rs_compose_add(p1: &PolyElem, p2: &PolyElem) -> PolyElem {
    let r = &p1.ring;
    let x = &r.symbols[0];
    if p1.is_zero() || p2.is_zero() {
        // (-oo is no precision)
        not_ported("rs_compose_add of 0");
    }
    let prec = p1.degree(0) * p2.degree(0) + 1;
    let e = |p: &PolyElem| rs_hadamard_exp(&rs_newton(p, x, prec), false);
    let np3 = rs_hadamard_exp(&rs_mul(&e(p1), &e(p2), x, prec), true);
    let Some(c) = np3.d.get(&vec![0]) else {
        raise(ErrorKind::KeyError, "(0,)");
    };
    let rest = np3.neg().add_ground(c);
    let q = rs_integrate(&div(&rest, &obj(&r.gen_at(0))), x);
    let q = invert_monoms(&rs_exp(&q, x, prec));
    let q = q.primitive().1;
    let dp = p1.degree(0) * p2.degree(0) - q.degree(0);
    if dp == 0 {
        return q;
    }
    q.mul(&r.gen_at(0).pow(dp))
}

// ----- series of expressions -----

/// `sring(expr, domain=QQ, expand=False, series=True)`, or without a
/// domain.
fn series_ring(e: &Expr, domain: Option<Dom>) -> (Arc<PolyRing>, PolyElem) {
    let opt = Options {
        domain,
        expand: Some(false),
        series: Some(true),
        ..Options::default()
    };
    let (r, mut v, _) = sring(std::slice::from_ref(e), &opt);
    (r, v.pop().expect("one"))
}

/// The symbols that stand for their own roots in a series: `x**n` is the
/// symbol itself for each of these `(x, n)`.
struct Scale {
    /// The `n` of the variable of the series.
    a: i64,
    roots: Vec<(Expr, Int)>,
}

/// `R(e)`, which knows no fractional exponents.
fn in_ring(r: &Arc<PolyRing>, e: &Expr, scale: &Scale) -> PolyElem {
    fn whole(e: &Expr, roots: &[(Expr, Int)]) -> bool {
        let of = |x: &Expr| roots.iter().find(|(y, _)| x == y).map(|(_, n)| n);
        if let Some(n) = of(e) {
            return n.is_one();
        }
        if e.is_Pow() {
            return match (of(e.arg(0)), e.arg(1).as_int()) {
                (Some(n), Some(k)) => k.py_mod(n).is_ok_and(|r| r.is_zero()),
                _ => whole(e.arg(0), roots),
            };
        }
        !(e.is_Add() || e.is_Mul()) || e.args().iter().all(|a| whole(a, roots))
    }
    if !whole(e, &scale.roots) {
        value_error("expected an expression convertible to a polynomial");
    }
    ring_from_expr(r, e)
}

/// `rs_min_pow(expr, series_rs, a)`: the least exponent of `a`.
fn rs_min_pow(e: &Expr, series_rs: &PolyElem, a: &Expr, scale: &Scale) -> i64 {
    let mut n = 2;
    loop {
        let series = expr_series(e, series_rs, a, n, scale);
        if !series.is_zero() {
            return low_degree(&series, var(&series.ring, &wrap(a)));
        }
        n *= 2;
        if n > 1 << 10 {
            not_ported("rs_min_pow of a series that stays 0");
        }
    }
}

/// `_convert_func[str(f)]`.
fn converted(e: &Expr) -> Function {
    match e.class_name().to_string().as_str() {
        "sin" => rs_sin,
        "cos" => rs_cos,
        "exp" => rs_exp,
        "tan" => rs_tan,
        "log" => rs_log,
        "atan" => rs_atan,
        "sinh" => rs_sinh,
        "cosh" => rs_cosh,
        "tanh" => rs_tanh,
        name => raise(ErrorKind::KeyError, name),
    }
}

/// `R(a)` for the symbol of the series, by its symbol.
fn generator(r: &Arc<PolyRing>, a: &Expr) -> Symbol {
    ring_from_expr(r, a);
    wrap(a)
}

/// `_rs_series(expr, series_rs, a, prec)`. `prec` counts powers of the
/// variable itself, not of the root that `a` stands for.
fn expr_series(e: &Expr, series_rs: &PolyElem, a: &Expr, prec: i64, scale: &Scale) -> PolyElem {
    let args = e.args();
    let r = &series_rs.ring;
    let functions = |e: &Expr| has(e, &[Pattern::Tag(Tag::Function)]);
    if !args.iter().any(functions) && !e.is_Function() {
        return series_rs.clone();
    }
    if !has(e, &[Pattern::Expr(a.clone())]) {
        return series_rs.clone();
    }
    if e.is_Function() {
        if args.len() > 1 {
            not_implemented("");
        }
        let arg = &args[0];
        let (r1, series) = series_ring(arg, Some(Dom::QQ));
        let inner = expr_series(arg, &series, a, prec, scale);
        let r = compose(&compose(r, &r1), &inner.ring);
        let inner = inner.set_ring(&r);
        let f = converted(e);
        return f(&inner, &generator(&r, a), prec * scale.a);
    }
    if e.is_Mul() {
        let mut r = r.clone();
        for arg in args.iter().filter(|a| !a.is_Number()) {
            r = compose(&r, &series_ring(arg, None).0);
        }
        let of: Vec<PolyElem> = args.iter().map(|a| ring_from_expr(&r, a)).collect();
        let pows: Vec<i64> = args
            .iter()
            .zip(&of)
            .map(|(e, p)| rs_min_pow(e, p, a, scale))
            .collect();
        let sum: i64 = pows.iter().sum();
        let mut series = r.one();
        for (arg, m) in args.iter().zip(&pows) {
            // (the ceiling)
            let prec = prec + (m - sum + scale.a - 1).div_euclid(scale.a);
            let term = expr_series(arg, &in_ring(&r, arg, scale), a, prec, scale);
            r = compose(&r, &term.ring);
            series = series.set_ring(&r).mul(&term.set_ring(&r));
        }
        return rs_trunc(&series, &generator(&r, a), prec * scale.a);
    }
    if e.is_Add() {
        let mut r = r.clone();
        let mut series = r.zero();
        for arg in args {
            let term = expr_series(arg, &in_ring(&r, arg, scale), a, prec, scale);
            r = compose(&r, &term.ring);
            series = series.set_ring(&r).add(&term.set_ring(&r));
        }
        return series;
    }
    if e.is_Pow() {
        let (base, exp) = (e.arg(0), e.arg(1));
        let r = compose(r, &series_ring(base, Some(Dom::QQ)).0);
        let inner = expr_series(base, &in_ring(&r, base, scale), a, prec, scale);
        let x = generator(&inner.ring, a);
        let small = |n: &Int| {
            n.as_i64()
                .unwrap_or_else(|| not_ported("an exponent past 64 bits"))
        };
        let Some(exp) = exp.as_rational() else {
            value_error(format!("{exp} is not an integer"));
        };
        return rs_pow_rational(
            &inner,
            small(exp.numer()),
            small(exp.denom()),
            &x,
            prec * scale.a,
        );
    }
    if e.is_a(Tag::Expr) && crate::simplify::constant::is_constant(e, &[]) == Some(true) {
        return series_ring(e, Some(Dom::QQ)).1;
    }
    not_implemented("")
}

/// `rs_series(expr, a, prec)`.
pub fn rs_series(e: &Expr, a: &Expr, prec: i64) -> PolyElem {
    let scale = Scale {
        a: 1,
        roots: vec![],
    };
    scaled_series(e, a, prec, &scale)
}

/// `rs_series(expr, a, prec).as_expr()` for an `expr` with fractional powers
/// of symbols; `None` if it has none. The series is made in roots of the
/// symbols, so that all exponents are integers.
pub fn rs_series_in_roots(e: &Expr, a: &Expr, prec: i64) -> Option<Expr> {
    let mut roots: Vec<(Expr, Int)> = vec![];
    find_roots(e, &mut roots);
    if roots.is_empty() {
        return None;
    }
    let scale = (roots.iter().find(|(x, _)| x == a)).map_or(1, |(_, n)| {
        (n.as_i64()).unwrap_or_else(|| not_ported("an exponent past 64 bits"))
    });
    let up: Vec<_> = (roots.iter())
        .map(|(x, n)| (x.clone(), Rational::from(n.clone())))
        .collect();
    let down: Vec<_> = (roots.iter())
        .map(|(x, n)| {
            (
                x.clone(),
                Rational::new(Int::ONE, n.clone()).expect("not 0"),
            )
        })
        .collect();
    let series = scaled_series(&with_powers(e, &up), a, prec, &Scale { a: scale, roots });
    Some(with_powers(&poly_as_expr(&series, None), &down))
}

/// The symbols with fractional exponents, with their common denominators.
fn find_roots(e: &Expr, out: &mut Vec<(Expr, Int)>) {
    if e.is_Pow()
        && e.arg(0).is_Symbol()
        && let Some(q) = e.arg(1).as_rational()
        && !q.is_integer()
    {
        match out.iter_mut().find(|(x, _)| x == e.arg(0)) {
            Some((_, n)) => *n = n.lcm(q.denom()),
            None => out.push((e.arg(0).clone(), q.denom().clone())),
        }
    }
    e.args().iter().for_each(|a| find_roots(a, out));
}

/// `e` with `x**(n*k)` in place of `x**k` for each of these `(x, n)`.
fn with_powers(e: &Expr, powers: &[(Expr, Rational)]) -> Expr {
    let power = |q: &Rational| Expr::rational(q.numer().clone(), q.denom().clone());
    let of = |x: &Expr| powers.iter().find(|(y, _)| x == y).map(|(_, n)| n);
    if let Some(n) = of(e) {
        return e.pow(&power(n));
    }
    if e.is_Pow()
        && let (Some(n), Some(k)) = (of(e.arg(0)), e.arg(1).as_rational())
    {
        return e.arg(0).pow(&power(&(n * &k)));
    }
    if e.args().is_empty() {
        return e.clone();
    }
    let args = e.args().iter().map(|a| with_powers(a, powers)).collect();
    rebuild(e, args)
}

fn scaled_series(e: &Expr, a: &Expr, prec: i64, scale: &Scale) -> PolyElem {
    let (mut r, series) = series_ring(e, Some(Dom::QQ));
    let x = wrap(a);
    if !r.symbols.contains(&x) {
        r = add_gens(&r, std::slice::from_ref(&x));
    }
    let start = series.set_ring(&r);
    let series = expr_series(e, &start, a, prec, scale);
    let degree = |p: &PolyElem| {
        if p.is_zero() {
            not_ported("rs_series that is 0 up to the precision");
        }
        p.degree(var(&p.ring, &x))
    };
    let whole = prec * scale.a;
    let got = degree(&series) + scale.a;
    if got >= whole {
        return rs_trunc(&series, &x, whole);
    }
    // (the loop over `more` always ends in its first round)
    let mut p1 = expr_series(e, &series, a, prec + 1, scale);
    let new = degree(&p1) + scale.a;
    if new != got {
        let quotient = (whole - got) as f64 / (new - got) as f64;
        let mut prec_do = (prec as f64 + quotient).ceil() as i64;
        p1 = expr_series(e, &series, a, prec_do, scale);
        while degree(&p1) + scale.a < whole {
            p1 = expr_series(e, &series, a, prec_do, scale);
            prec_do *= 2;
            if prec_do > 1 << 12 {
                not_ported("rs_series that needs this precision");
            }
        }
    }
    rs_trunc(&p1, &x, whole)
}
