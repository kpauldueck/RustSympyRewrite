//! `sympy.polys.modulargcd`: greatest common divisors by reduction modulo
//! primes and by evaluation.
//!
//! SymPy takes the evaluation points at random. The results do not depend on
//! them, as each is confirmed by division. (The order 0, 1, 2, ... would
//! meet the same unlucky points for every prime and never end.)

use std::cell::Cell;
use std::cmp::Ordering;
use std::sync::Arc;

use rsympy_num::Int;

use crate::densebasic::Terms;
use crate::domain::Dom;
use crate::el::{El, Obj};
use crate::error::{Kind, not_ported, raise};
use crate::fields::FracElem;
use crate::galoistools as gf;
use crate::monomials::Monom;
use crate::rings::{PolyElem, PolyRing, Value};

/// `(h, cff, cfg)`: the gcd and the cofactors.
pub type Gcd = (PolyElem, PolyElem, PolyElem);

/// `ModularGCDFailed` as it is caught inside of this module.
struct Failed;

const NONZERO: &str = "a divisor that is not 0";

thread_local! {
    /// The state of the points' generator (splitmix64).
    static STATE: Cell<u64> = const { Cell::new(0) };
}

/// `random.sample(points, 1)[0]` for the points 0, ..., p - 1 until none is
/// left.
struct Points(Vec<i64>);

impl Points {
    fn below(p: i64) -> Points {
        Points((0..p).collect())
    }
}

impl Iterator for Points {
    type Item = i64;
    fn next(&mut self) -> Option<i64> {
        if self.0.is_empty() {
            return None;
        }
        let state = STATE.get().wrapping_add(0x9e37_79b9_7f4a_7c15);
        STATE.set(state);
        let z = (state ^ (state >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        let i = (z ^ (z >> 31)) % self.0.len() as u64;
        Some(self.0.swap_remove(i as usize))
    }
}

fn nextprime(p: i64) -> i64 {
    rsympy_ntheory::nextprime(&Int::from(p))
        .as_i64()
        .expect("a small prime")
}

fn int(a: &El) -> &Int {
    match a {
        El::Int(n) => n,
        _ => not_ported("a modular gcd over this domain"),
    }
}

/// `n % p` for a small p.
fn modulo(n: &Int, p: i64) -> Int {
    n.py_mod(&Int::from(p)).expect(NONZERO)
}

/// The next prime that divides no `bad`.
fn next_good(mut p: i64, bad: &Int) -> i64 {
    loop {
        p = nextprime(p);
        if !modulo(bad, p).is_zero() {
            return p;
        }
    }
}

/// `f.trunc_ground(p)` for a Python int p: coefficients that are polynomials
/// themselves are truncated in turn.
pub fn trunc(f: &PolyElem, p: &Int) -> PolyElem {
    let p_el = El::Int(p.clone());
    if f.ring.domain.is_zz() {
        return f.trunc_ground(&p_el);
    }
    let terms = f.d.iter().map(|(m, c)| {
        let c = match c {
            El::Poly(c) => El::Poly(Box::new(trunc(c, p))),
            c => f.ring.domain.pymod(c, &f.ring.domain.from_int(p)),
        };
        (m.clone(), c)
    });
    f.ring.from_terms(terms.collect::<Vec<_>>())
}

fn tr(f: &PolyElem, p: i64) -> PolyElem {
    trunc(f, &Int::from(p))
}

fn scaled(f: &PolyElem, n: &Int) -> PolyElem {
    f.mul_ground(&f.ring.domain.from_int(n))
}

/// `f.mul_monom((n, 0, ...))`, n at the place i.
fn shifted(f: &PolyElem, i: usize, n: i64) -> PolyElem {
    let terms = f.d.iter().map(|(m, c)| {
        let mut m = m.clone();
        m[i] += n;
        (m, c.clone())
    });
    f.ring.from_terms(terms.collect::<Vec<_>>())
}

/// `ring.clone(symbols=ring.symbols[-1])`.
fn last_ring(r: &PolyRing) -> Arc<PolyRing> {
    r.with_symbols(vec![r.symbols[r.ngens() - 1].clone()])
}

/// The values of a dense polynomial over ZZ as ints.
fn dense(f: &PolyElem) -> Vec<Int> {
    f.to_dense().iter().map(|c| int(c).clone()).collect()
}

fn from_dense(r: &Arc<PolyRing>, f: Vec<Int>) -> PolyElem {
    r.from_dense(&f.into_iter().map(El::Int).collect::<Vec<_>>())
}

fn ground(v: Value) -> El {
    match v {
        Value::Ground(c) => c,
        Value::Poly(_) => not_ported("evaluation in several generators"),
    }
}

/// `f.evaluate(i, a)` in the smaller ring.
fn at(f: &PolyElem, i: usize, a: i64) -> PolyElem {
    match f.evaluate(i, &f.ring.domain.from_i64(a)) {
        Value::Poly(p) => p,
        Value::Ground(_) => not_ported("evaluation in one generator"),
    }
}

/// `f.evaluate(0, a) % p` in one generator.
fn value(f: &PolyElem, a: i64, p: i64) -> Int {
    modulo(int(&ground(f.evaluate(0, &El::int(a)))), p)
}

// ----- over the integers -----

/// `_trivial_gcd(f, g)`: the gcd if one of them is 0.
fn trivial_gcd(f: &PolyElem, g: &PolyElem) -> Option<Gcd> {
    let r = &f.ring;
    let k = &r.domain;
    let (zero, one) = (r.zero(), r.one());
    let negative = |f: &PolyElem| k.cmp(&f.lc(), &k.zero()) == Ordering::Less;
    match (f.is_zero(), g.is_zero()) {
        (true, true) => Some((zero.clone(), zero.clone(), zero)),
        (true, false) if negative(g) => Some((g.neg(), zero, one.neg())),
        (true, false) => Some((g.clone(), zero, one)),
        (false, true) if negative(f) => Some((f.neg(), one.neg(), zero)),
        (false, true) => Some((f.clone(), one, zero)),
        (false, false) => None,
    }
}

/// `_gf_gcd(fp, gp, p)`: the monic gcd of univariate polynomials modulo p.
fn gf_gcd(fp: &PolyElem, gp: &PolyElem, p: i64) -> PolyElem {
    let k = &fp.ring.domain;
    let p_el = El::int(p);
    let (mut fp, mut gp) = (fp.clone(), gp.clone());
    while !gp.is_zero() {
        let mut rem = fp;
        let deg = gp.degree(0);
        let lcinv = k.invert(&gp.lc(), &p_el);
        while rem.degree(0) >= deg {
            let c = k.mul(&lcinv, &rem.lc());
            let t = shifted(&gp, 0, rem.degree(0) - deg).mul_ground(&c);
            rem = tr(&rem.sub(&t), p);
        }
        fp = gp;
        gp = rem;
    }
    let lcinv = k.invert(&fp.lc(), &p_el);
    tr(&fp.mul_ground(&lcinv), p)
}

/// `_degree_bound_univariate(f, g)`.
fn degree_bound_univariate(f: &PolyElem, g: &PolyElem) -> i64 {
    let gamma = f.ring.domain.gcd(&f.lc(), &g.lc());
    let p = next_good(1, int(&gamma));
    gf_gcd(&tr(f, p), &tr(g, p), p).degree(0)
}

/// `crt([p, q], [a, b], symmetric=True)[0]`.
fn crt(p: &Int, q: &Int, a: &Int, b: &Int) -> Int {
    let k = Dom::ZZ;
    let el = |n: &Int| El::Int(n.clone());
    // a + p*((b - a)/p mod q)
    let inv = k.invert(&el(&p.py_mod(q).expect(NONZERO)), &el(q));
    let t = (&(b - a) * int(&inv)).py_mod(q).expect(NONZERO);
    let m = p * q;
    let v = (a + &(p * &t)).py_mod(&m).expect(NONZERO);
    if &v + &v > m { &v - &m } else { v }
}

/// `_chinese_remainder_reconstruction_univariate(hp, hq, p, q)`.
pub fn chinese_remainder_univariate(hp: &PolyElem, hq: &PolyElem, p: &Int, q: &Int) -> PolyElem {
    let r = &hp.ring;
    let n = hp.degree(0);
    r.from_terms((0..=n).map(|i| {
        let m = vec![i];
        let c = crt(p, q, int(&hp.coeff(&m)), int(&hq.coeff(&m)));
        (m, El::Int(c))
    }))
}

/// What the contents of f and g leave, and the gcd of the contents.
struct Contents {
    cf: Int,
    cg: Int,
    ch: Int,
}

impl Contents {
    fn of(f: &PolyElem, g: &PolyElem) -> (Contents, PolyElem, PolyElem) {
        let (cf, f) = f.primitive();
        let (cg, g) = g.primitive();
        let ch = Dom::ZZ.gcd(&cf, &cg);
        let c = Contents {
            cf: int(&cf).clone(),
            cg: int(&cg).clone(),
            ch: int(&ch).clone(),
        };
        (c, f, g)
    }

    fn quotients(&self, ch: &Int) -> (Int, Int) {
        (
            self.cf.floor_div(ch).expect(NONZERO),
            self.cg.floor_div(ch).expect(NONZERO),
        )
    }

    /// The result if f and g are relatively prime.
    fn trivial(&self, f: &PolyElem, g: &PolyElem) -> Gcd {
        let (a, b) = self.quotients(&self.ch);
        let h = f.ring.ground_new(El::Int(self.ch.clone()));
        (h, scaled(f, &a), scaled(g, &b))
    }

    /// The result if `h` divides both.
    fn check(&self, f: &PolyElem, g: &PolyElem, h: &PolyElem) -> Option<Gcd> {
        let (fquo, frem) = f.div(h);
        let (gquo, grem) = g.div(h);
        if !frem.is_zero() || !grem.is_zero() {
            return None;
        }
        let ch = if int(&h.lc()).is_negative() {
            -&self.ch
        } else {
            self.ch.clone()
        };
        let (a, b) = self.quotients(&ch);
        Some((scaled(h, &ch), scaled(&fquo, &a), scaled(&gquo, &b)))
    }
}

/// The gcd's images modulo primes put together: `hlastm` modulo `m`.
struct Images {
    m: Int,
    last: Option<PolyElem>,
}

impl Images {
    fn new() -> Images {
        Images {
            m: Int::ONE,
            last: None,
        }
    }

    /// Takes the image `hp` modulo `p`; the polynomial if it did not change.
    fn add(
        &mut self,
        hp: PolyElem,
        p: i64,
        crt: fn(&PolyElem, &PolyElem, &Int, &Int) -> PolyElem,
    ) -> Option<PolyElem> {
        let p = Int::from(p);
        let Some(last) = &self.last else {
            self.m = p;
            self.last = Some(hp);
            return None;
        };
        let hm = crt(&hp, last, &p, &self.m);
        self.m = &self.m * &p;
        if hm == *last {
            return Some(hm);
        }
        self.last = Some(hm);
        None
    }
}

/// `assert f.ring == g.ring and f.ring.domain.is_ZZ`.
fn check_rings(f: &PolyElem, g: &PolyElem) {
    if f.ring != g.ring || !f.ring.domain.is_zz() {
        raise(Kind::AssertionError, "");
    }
}

/// `modgcd_univariate(f, g)`.
pub fn modgcd_univariate(f: &PolyElem, g: &PolyElem) -> Gcd {
    check_rings(f, g);
    if let Some(r) = trivial_gcd(f, g) {
        return r;
    }
    let (contents, f, g) = Contents::of(f, g);
    let mut bound = degree_bound_univariate(&f, &g);
    if bound == 0 {
        return contents.trivial(&f, &g);
    }
    let gamma = f.ring.domain.gcd(&f.lc(), &g.lc());
    let mut images = Images::new();
    let mut p = 1;
    loop {
        p = next_good(p, int(&gamma));
        let hp = gf_gcd(&tr(&f, p), &tr(&g, p), p);
        let deg = hp.degree(0);
        if deg > bound {
            continue;
        }
        if deg < bound {
            images = Images::new();
            bound = deg;
            continue;
        }
        let hp = tr(&hp.mul_ground(&gamma), p);
        let Some(hm) = images.add(hp, p, chinese_remainder_univariate) else {
            continue;
        };
        let h = hm.quo_ground(&hm.content());
        if let Some(r) = contents.check(&f, &g, &h) {
            return r;
        }
    }
}

/// `_primitive(f, p)`: the content and the primitive part as a polynomial in
/// all generators but the last, modulo p.
pub fn primitive(f: &PolyElem, p: i64) -> (PolyElem, PolyElem) {
    let r = &f.ring;
    let k = r.ngens();
    let yring = last_ring(r);
    let mut coeffs: rsympy_num::PyDict<Monom, PolyElem> = rsympy_num::PyDict::new();
    for (m, c) in f.d.iter() {
        let (head, y) = (m[..k - 1].to_vec(), m[k - 1]);
        if !coeffs.contains_key(&head) {
            coeffs.insert(head.clone(), yring.zero());
        }
        let of = coeffs.get_mut(&head).expect("just made");
        of.d.insert(vec![y], c.clone());
    }
    let p_int = Int::from(p);
    let mut cont = Vec::new();
    for c in coeffs.values() {
        let c = gf::gf_trunc(&dense(c), &p_int);
        cont = gf::gf_gcd(&cont, &c, &p_int);
    }
    let contf = tr(&from_dense(&yring, cont), p);
    let quo = f.quo(&contf.set_ring(r));
    (contf, quo)
}

/// `_deg(f)`: the degree of f as a polynomial in all generators but the last.
pub fn deg_but_last(f: &PolyElem) -> Monom {
    let k = f.ring.ngens();
    let mut deg = vec![0; k - 1];
    for m in f.d.keys() {
        if m[..k - 1] > deg[..] {
            deg = m[..k - 1].to_vec();
        }
    }
    deg
}

/// `_LC(f)`: the leading coefficient of f as a polynomial in all generators
/// but the last.
pub fn lc_last(f: &PolyElem) -> PolyElem {
    let k = f.ring.ngens();
    let deg = deg_but_last(f);
    let terms = f.d.iter().filter(|(m, _)| m[..k - 1] == deg[..]);
    last_ring(&f.ring).from_terms(terms.map(|(m, c)| (vec![m[k - 1]], c.clone())))
}

/// `_swap(f, i)`: the generator i moved to the front.
fn swap(f: &PolyElem, i: usize) -> PolyElem {
    let mut p = f.ring.zero();
    for (m, c) in f.d.iter() {
        let mut m = m.clone();
        let e = m.remove(i);
        m.insert(0, e);
        p.d.insert(m, c.clone());
    }
    p
}

/// `_degree_bound_bivariate(f, g)`.
fn degree_bound_bivariate(f: &PolyElem, g: &PolyElem) -> (i64, i64) {
    let bad = bad_primes(f, g, 2);
    let p = next_good(1, &bad);
    let (contfp, fp) = primitive(&tr(f, p), p);
    let (contgp, gp) = primitive(&tr(g, p), p);
    let ycontbound = gf_gcd(&contfp, &contgp, p).degree(0);
    let delta = gf_gcd(&lc_last(&fp), &lc_last(&gp), p);
    for a in 0..p {
        if value(&delta, a, p).is_zero() {
            continue;
        }
        let hpa = gf_gcd(&tr(&at(&fp, 1, a), p), &tr(&at(&gp, 1, a), p), p);
        return (hpa.degree(0), ycontbound);
    }
    (fp.degree(0).min(gp.degree(0)), ycontbound)
}

/// The product of the gcds of the leading coefficients for the generators
/// in turn as the first one.
fn bad_primes(f: &PolyElem, g: &PolyElem, n: usize) -> Int {
    (0..n).fold(Int::ONE, |b, i| {
        let c = Dom::ZZ.gcd(&swap(f, i).lc(), &swap(g, i).lc());
        &b * int(&c)
    })
}

/// `_chinese_remainder_reconstruction_multivariate(hp, hq, p, q)`.
pub fn chinese_remainder_multivariate(hp: &PolyElem, hq: &PolyElem, p: &Int, q: &Int) -> PolyElem {
    let r = &hp.ring;
    let k = &r.domain;
    let zero = k.zero();
    let one = |a: &El, b: &El| match (a, b) {
        (El::Poly(a), El::Poly(b)) => {
            El::Poly(Box::new(chinese_remainder_multivariate(a, b, p, q)))
        }
        (a, b) => El::Int(crt(p, q, int(a), int(b))),
    };
    let mut hpq = r.zero();
    for (m, c) in hp.d.iter() {
        hpq.d
            .insert(m.clone(), one(c, hq.d.get(m).unwrap_or(&zero)));
    }
    for (m, c) in hq.d.iter() {
        if !hp.d.contains_key(m) {
            hpq.d.insert(m.clone(), one(&zero, c));
        }
    }
    hpq
}

/// `_interpolate_multivariate(evalpoints, hpeval, ring, i, p, ground)`.
fn interpolate(
    points: &[i64],
    values: &[&PolyElem],
    ring: &Arc<PolyRing>,
    i: usize,
    p: i64,
    in_ground: bool,
) -> PolyElem {
    let k = &ring.domain;
    let y = match k {
        Dom::Poly(r) if in_ground => ring.ground_new(El::Poly(Box::new(r.gen_at(i)))),
        _ => ring.gen_at(i),
    };
    let mut hp = ring.zero();
    for (&a, hpa) in points.iter().zip(values) {
        let mut numer = ring.one();
        let mut denom = Int::ONE;
        for &b in points {
            if b != a {
                numer = numer.mul(&y.add_ground(&k.from_i64(-b)));
                denom = &denom * &Int::from(a - b);
            }
        }
        let denom = Dom::ZZ.invert(&El::Int(denom), &El::int(p));
        let coeff = scaled(&numer, int(&denom));
        hp = hp.add(&hpa.set_ring(ring).mul(&coeff));
    }
    tr(&hp, p)
}

/// `modgcd_bivariate(f, g)`.
pub fn modgcd_bivariate(f: &PolyElem, g: &PolyElem) -> Gcd {
    check_rings(f, g);
    if let Some(r) = trivial_gcd(f, g) {
        return r;
    }
    let ring = &f.ring;
    let (contents, f, g) = Contents::of(f, g);
    let (mut xbound, mut ycontbound) = degree_bound_bivariate(&f, &g);
    if xbound == 0 && ycontbound == 0 {
        return contents.trivial(&f, &g);
    }
    let (fswap, gswap) = (swap(&f, 1), swap(&g, 1));
    let (degyf, degyg) = (fswap.degree(0), gswap.degree(0));
    let (mut ybound, xcontbound) = degree_bound_bivariate(&fswap, &gswap);
    if ybound == 0 && xcontbound == 0 {
        return contents.trivial(&f, &g);
    }
    let gamma1 = Dom::ZZ.gcd(&f.lc(), &g.lc());
    let bad = bad_primes(&f, &g, 2);
    let mut images = Images::new();
    let mut p = 1;
    'primes: loop {
        p = next_good(p, &bad);
        let (contfp, fp) = primitive(&tr(&f, p), p);
        let (contgp, gp) = primitive(&tr(&g, p), p);
        let conthp = gf_gcd(&contfp, &contgp, p);
        let deg = conthp.degree(0);
        if deg > ycontbound {
            continue;
        }
        if deg < ycontbound {
            images = Images::new();
            ycontbound = deg;
            continue;
        }
        let delta = gf_gcd(&lc_last(&fp), &lc_last(&gp), p);
        let count = (degyf - contfp.degree(0))
            .min(degyg - contgp.degree(0))
            .min(ybound - ycontbound + delta.degree(0))
            + 1;
        if p < count {
            continue;
        }
        let mut points = Vec::new();
        let mut values = Vec::new();
        for a in 0..p {
            let deltaa = value(&delta, a, p);
            if deltaa.is_zero() {
                continue;
            }
            let hpa = gf_gcd(&tr(&at(&fp, 1, a), p), &tr(&at(&gp, 1, a), p), p);
            let deg = hpa.degree(0);
            if deg > xbound {
                continue;
            }
            if deg < xbound {
                images = Images::new();
                xbound = deg;
                continue 'primes;
            }
            points.push(a);
            values.push(tr(&scaled(&hpa, &deltaa), p));
            if points.len() as i64 == count {
                break;
            }
        }
        if (points.len() as i64) < count {
            continue;
        }
        let values: Vec<&PolyElem> = values.iter().collect();
        let hp = interpolate(&points, &values, ring, 1, p, false);
        let hp = primitive(&hp, p).1.mul(&conthp.set_ring(ring));
        let deg = hp.degree(1);
        if deg > ybound {
            continue;
        }
        if deg < ybound {
            images = Images::new();
            ybound = deg;
            continue;
        }
        let hp = tr(&hp.mul_ground(&gamma1), p);
        let Some(hm) = images.add(hp, p, chinese_remainder_multivariate) else {
            continue;
        };
        let h = hm.quo_ground(&hm.content());
        if let Some(r) = contents.check(&f, &g, &h) {
            return r;
        }
    }
}

/// `_modgcd_multivariate_p(f, g, p, degbound, contbound)`.
fn multivariate_p(
    f: &PolyElem,
    g: &PolyElem,
    p: i64,
    degbound: &mut [i64],
    contbound: &mut [i64],
) -> Result<Option<PolyElem>, Failed> {
    let ring = &f.ring;
    let k = ring.ngens();
    // whether a degree is too great, or a lower bound was found
    let compare = |deg: i64, bound: &mut i64| match deg.cmp(bound) {
        Ordering::Greater => Ok(false),
        Ordering::Less => {
            *bound = deg;
            Err(Failed)
        }
        Ordering::Equal => Ok(true),
    };
    if k == 1 {
        let h = tr(&gf_gcd(f, g, p), p);
        return Ok(compare(h.degree(0), &mut degbound[0])?.then_some(h));
    }
    let (degyf, degyg) = (f.degree(k - 1), g.degree(k - 1));
    let (contf, f) = primitive(f, p);
    let (contg, g) = primitive(g, p);
    let conth = gf_gcd(&contf, &contg, p);
    if !compare(conth.degree(0), &mut contbound[k - 1])? {
        return Ok(None);
    }
    let delta = gf_gcd(&lc_last(&f), &lc_last(&g), p);
    let mut evaltest = delta.clone();
    for i in 0..k - 1 {
        let t = gf_gcd(&lc_last(&swap(&f, i)), &lc_last(&swap(&g, i)), p);
        evaltest = evaltest.mul(&t);
    }
    let count = (degyf - contf.degree(0))
        .min(degyg - contg.degree(0))
        .min(degbound[k - 1] - contbound[k - 1] + delta.degree(0))
        + 1;
    if p < count {
        return Ok(None);
    }
    let mut failures = 0;
    let mut points = Vec::new();
    let mut values = Vec::new();
    for a in Points::below(p) {
        if value(&evaltest, a, p).is_zero() {
            continue;
        }
        let deltaa = value(&delta, a, p);
        let (fa, ga) = (tr(&at(&f, k - 1, a), p), tr(&at(&g, k - 1, a), p));
        let Some(ha) = multivariate_p(&fa, &ga, p, degbound, contbound)? else {
            failures += 1;
            if failures > points.len() {
                return Ok(None);
            }
            continue;
        };
        if ha.is_ground() {
            return Ok(Some(tr(&conth.set_ring(ring), p)));
        }
        points.push(a);
        values.push(tr(&scaled(&ha, &deltaa), p));
        if points.len() as i64 == count {
            let values: Vec<&PolyElem> = values.iter().collect();
            let h = interpolate(&points, &values, ring, k - 1, p, false);
            let h = primitive(&h, p).1.mul(&conth.set_ring(ring));
            let good = compare(h.degree(k - 1), &mut degbound[k - 1])?;
            return Ok(good.then_some(h));
        }
    }
    Ok(None)
}

/// `modgcd_multivariate(f, g)`.
pub fn modgcd_multivariate(f: &PolyElem, g: &PolyElem) -> Gcd {
    check_rings(f, g);
    if let Some(r) = trivial_gcd(f, g) {
        return r;
    }
    STATE.set(0);
    let (contents, f, g) = Contents::of(f, g);
    let gamma = Dom::ZZ.gcd(&f.lc(), &g.lc());
    let bad = bad_primes(&f, &g, f.ring.ngens());
    let mut degbound: Vec<i64> = f
        .degrees()
        .into_iter()
        .zip(g.degrees())
        .map(|(a, b)| a.min(b))
        .collect();
    let mut contbound = degbound.clone();
    let mut images = Images::new();
    let mut p = 1;
    loop {
        p = next_good(p, &bad);
        let hp = multivariate_p(&tr(&f, p), &tr(&g, p), p, &mut degbound, &mut contbound);
        let hp = match hp {
            Err(Failed) => {
                images = Images::new();
                continue;
            }
            Ok(None) => continue,
            Ok(Some(hp)) => tr(&hp.mul_ground(&gamma), p),
        };
        let Some(hm) = images.add(hp, p, chinese_remainder_multivariate) else {
            continue;
        };
        if let Some(r) = contents.check(&f, &g, &hm.primitive().1) {
            return r;
        }
    }
}

// ----- over algebraic fields -----

/// `_rational_function_reconstruction(c, p, m)`: `a/b = c` modulo m and p.
fn rational_function(c: &PolyElem, p: i64, m: &PolyElem) -> Option<FracElem> {
    let ring = &c.ring;
    let p_int = Int::from(p);
    let deg = m.degree(0);
    let n = deg.div_euclid(2);
    let d = deg - n - 1;
    let (mut r0, mut s0) = (m.clone(), ring.zero());
    let (mut r1, mut s1) = (c.clone(), ring.one());
    while r1.degree(0) > n {
        let quo = gf::gf_div(&dense(&r0), &dense(&r1), &p_int).0;
        let quo = from_dense(ring, quo);
        let next = |a: &PolyElem, b: &PolyElem| tr(&a.sub(&quo.mul(b)), p);
        let (r2, s2) = (next(&r0, &r1), next(&s0, &s1));
        (r0, r1) = (r1, r2);
        (s0, s1) = (s1, s2);
    }
    let (mut a, mut b) = (r1, s1);
    if b.degree(0) > d || !gf_gcd(&b, m, p).is_one() {
        return None;
    }
    if *int(&b.lc()) != Int::ONE {
        let inv = Dom::ZZ.invert(&b.lc(), &El::int(p));
        a = tr(&a.mul_ground(&inv), p);
        b = tr(&b.mul_ground(&inv), p);
    }
    let f = FracElem::new(&a, &b);
    (!f.is_zero()).then_some(f)
}

/// `coeff.drop_to_ground(k)` for the last generator k: polynomials in it by
/// the exponents of the others.
fn by_last(c: &PolyElem) -> rsympy_num::PyDict<Monom, PolyElem> {
    let yring = last_ring(&c.ring);
    let k = c.ring.ngens() - 1;
    let mut parts = rsympy_num::PyDict::new();
    for (m, v) in c.d.iter() {
        let head = m[..k].to_vec();
        if !parts.contains_key(&head) {
            parts.insert(head.clone(), yring.zero());
        }
        let part: &mut PolyElem = parts.get_mut(&head).expect("just made");
        part.d.insert(vec![m[k]], v.clone());
    }
    parts
}

/// The coefficients of a polynomial over `ZZ[t1, ..., tk]` as fractions in
/// tk, by the exponents: those of the polynomial and those of the other t.
type Fractions = Vec<(Monom, Vec<(Monom, FracElem)>)>;

/// `_rational_reconstruction_func_coeffs(hm, p, m, ring, k)`.
fn rational_function_coeffs(hm: &PolyElem, p: i64, m: &PolyElem) -> Option<Fractions> {
    let coeffs = hm.d.iter().map(|(monom, c)| {
        let parts = by_last(c.as_poly());
        let parts = parts
            .iter()
            .map(|(mon, c)| Some((mon.clone(), rational_function(c, p, m)?)));
        Some((monom.clone(), parts.collect::<Option<Vec<_>>>()?))
    });
    coeffs.collect()
}

/// `h.mul_ground(den)` with polynomials as coefficients again: `ring(...)`.
fn cleared(h: &Fractions, den: &PolyElem, ring: &Arc<PolyRing>) -> PolyElem {
    let Dom::Poly(tring) = &ring.domain else {
        not_ported("a modular gcd over this domain");
    };
    let mut out = ring.zero();
    for (monom, parts) in h {
        let mut c = tring.zero();
        for (mon, f) in parts {
            let f = FracElem::new(&f.numer.mul(den), &f.denom);
            if !f.denom.is_one() {
                // (SymPy cannot convert the expression: it depends on the
                // random points)
                not_ported("a denominator that is left in a modular gcd");
            }
            for (t, v) in f.numer.d.iter() {
                let mut m = mon.clone();
                m.push(t[0]);
                c.d.insert(m, v.clone());
            }
        }
        if !c.is_zero() {
            out.d.insert(monom.clone(), El::Poly(Box::new(c)));
        }
    }
    out
}

/// `_gf_gcdex(f, g, p)`: `s` and the gcd.
fn gf_gcdex(f: &PolyElem, g: &PolyElem, p: i64) -> (PolyElem, PolyElem) {
    let (s, _, h) = gf::gf_gcdex(&dense(f), &dense(g), &Int::from(p));
    (from_dense(&f.ring, s), from_dense(&f.ring, h))
}

/// `_trunc(f, minpoly, p)`.
fn reduce(f: &PolyElem, minpoly: &PolyElem, p: i64) -> PolyElem {
    let ring = &f.ring;
    let by = [
        minpoly.set_ring(ring),
        ring.ground_new(ring.domain.from_i64(p)),
    ];
    tr(&tr(f, p).rem(&by), p)
}

/// `ring.dmp_LC(f)`: the coefficient of the greatest power of the first
/// generator.
fn lc_first(f: &PolyElem) -> PolyElem {
    let ring = f.ring.drop_gen(0);
    let deg = f.degree(0);
    let terms = f.d.iter().filter(|(m, _)| m[0] == deg);
    ring.from_terms(terms.map(|(m, c)| (m[1..].to_vec(), c.clone())))
}

/// `_euclidean_algorithm(f, g, minpoly, p)`.
fn euclidean(f: &PolyElem, g: &PolyElem, minpoly: &PolyElem, p: i64) -> Option<PolyElem> {
    let ring = &f.ring;
    let mut f = reduce(f, minpoly, p);
    let mut g = reduce(g, minpoly, p);
    while !g.is_zero() {
        let mut rem = f;
        let deg = g.degree(0);
        let (lcinv, gcd) = gf_gcdex(&lc_first(&g), minpoly, p);
        if !gcd.is_one() {
            return None;
        }
        while rem.degree(0) >= deg {
            let quo = lcinv.mul(&lc_first(&rem)).set_ring(ring);
            let t = shifted(&g, 0, rem.degree(0) - deg).mul(&quo);
            rem = reduce(&rem.sub(&t), minpoly, p);
        }
        f = g;
        g = rem;
    }
    let inv = gf_gcdex(&lc_first(&f), minpoly, p).0.set_ring(ring);
    Some(reduce(&f.mul(&inv), minpoly, p))
}

/// `_trial_division(f, h, minpoly, p)`: whether the remainder is 0.
fn divides(h: &PolyElem, f: &PolyElem, minpoly: &PolyElem, p: Option<i64>) -> bool {
    let ring = &f.ring;
    let truncated = |f: PolyElem| match p {
        Some(p) => tr(&f, p),
        None => f,
    };
    let minpoly = minpoly.set_ring(ring);
    let degh = h.degree(0);
    let degm = minpoly.degree(1);
    let lch = lc_last(h).set_ring(ring);
    let lcm = minpoly.lc();
    let mut rem = f.clone();
    while !rem.is_zero() && rem.degree(0) >= degh {
        let lcrem = lc_last(&rem).set_ring(ring);
        let t = shifted(h, 0, rem.degree(0) - degh).mul(&lcrem);
        rem = truncated(rem.mul(&lch).sub(&t));
        while !rem.is_zero() && rem.degree(1) >= degm {
            // the leading coefficient in the second generator
            let deg = rem.degree(1);
            let lead = rem.d.iter().filter(|(m, _)| m[1] == deg);
            let lead = ring.from_terms(lead.map(|(m, c)| (vec![m[0], 0], c.clone())));
            let t = shifted(&minpoly, 1, deg - degm).mul(&lead);
            rem = truncated(rem.mul_ground(&lcm).sub(&t));
        }
    }
    rem.is_zero()
}

/// `_evaluate_ground(f, i, a)`: a generator of the domain evaluated. In SymPy
/// the coefficients that become 0 stay.
fn evaluate_ground(f: &PolyElem, i: usize, a: i64) -> PolyElem {
    let mut f = evaluate_raw(f, i, a);
    f.strip_zero();
    f
}

fn evaluate_raw(f: &PolyElem, i: usize, a: i64) -> PolyElem {
    let Dom::Poly(tring) = &f.ring.domain else {
        not_ported("a modular gcd over this domain");
    };
    let k = if tring.ngens() == 1 {
        tring.domain.clone()
    } else {
        Dom::Poly(tring.drop_gen(i))
    };
    let a = tring.domain.from_i64(a);
    let terms = f.d.iter().map(|(m, c)| {
        let c = match c.as_poly().evaluate(i, &a) {
            Value::Ground(c) => c,
            Value::Poly(p) => El::Poly(Box::new(p)),
        };
        (m.clone(), c)
    });
    f.ring.with_domain(k).raw(terms.collect())
}

/// Whether `f.rem([g, p])` is a KeyError in SymPy, for univariate f and g with
/// coefficients 0: a term that comes out as 0 is deleted without a look if it
/// is there.
fn rem_fails(f: &PolyElem, g: &PolyElem) -> bool {
    let k = &f.ring.domain;
    let deg = g.degree(0);
    let lc = g.coeff(&vec![deg]);
    let mut d = f.d.clone();
    while let Some(m) = d.keys().map(|m| m[0]).max() {
        let c = d[&vec![m]].clone();
        if m < deg || k.pymod(&c, &lc).truthy() {
            // moved to the remainder, or removed as a multiple of p
            d.remove(&vec![m]);
            continue;
        }
        let q = k.quo(&c, &lc);
        for (e, cg) in g.d.iter() {
            let at = vec![m - deg + e[0]];
            let old = d.get(&at).cloned();
            let new = k.sub(&old.clone().unwrap_or_else(|| k.zero()), &k.mul(&q, cg));
            if new.truthy() {
                d.insert(at, new);
            } else if old.is_none() {
                return true;
            } else {
                d.remove(&at);
            }
        }
    }
    false
}

/// The leading monomial with the domain's generators as further ones.
fn full_lm(h: &PolyElem, k: usize) -> Monom {
    let deg = h.degree(0);
    let mut lm = vec![0; k];
    if k > 0 {
        for (m, c) in h.d.iter() {
            let c = c.as_poly().lm();
            if m[0] == deg && c > lm {
                lm = c;
            }
        }
    }
    lm.insert(0, deg);
    lm
}

/// `_func_field_modgcd_p(f, g, minpoly, p)`.
fn func_field_p(f: &PolyElem, g: &PolyElem, minpoly: &PolyElem, p: i64) -> Option<PolyElem> {
    let ring = &f.ring;
    let Dom::Poly(tring) = &ring.domain else {
        return euclidean(f, g, minpoly, p);
    };
    let k = tring.ngens();
    let gamma = lc_first(f).mul(&lc_first(g));
    let delta = minpoly.lc();
    let mut failures = 1;
    let mut found: Vec<(i64, PolyElem, Monom)> = Vec::new();
    let zero_mod = |v: Value| match v {
        Value::Ground(c) => modulo(int(&c), p).is_zero(),
        Value::Poly(c) => tr(&c, p).is_zero(),
    };
    // SymPy fails at some points: what it does depends on which it takes
    let fails = |a: i64| {
        !zero_mod(delta.as_poly().evaluate(k - 1, &El::int(a)))
            && rem_fails(
                &evaluate_raw(&gamma, k - 1, a),
                &evaluate_raw(minpoly, k - 1, a),
            )
    };
    if (0..p).any(fails) {
        not_ported("a modular gcd that fails at some random points");
    }
    let last = last_ring(tring);
    for a in Points::below(p) {
        if zero_mod(delta.as_poly().evaluate(k - 1, &El::int(a))) {
            continue;
        }
        let gammaa = evaluate_ground(&gamma, k - 1, a);
        let minpolya = evaluate_ground(minpoly, k - 1, a);
        let r = &gammaa.ring;
        let p_el = r.ground_new(r.domain.from_i64(p));
        if gammaa.rem(&[minpolya.clone(), p_el]).is_zero() {
            continue;
        }
        let fa = evaluate_ground(f, k - 1, a);
        let ga = evaluate_ground(g, k - 1, a);
        let Some(ha) = func_field_p(&fa, &ga, &minpolya, p) else {
            failures += 1;
            if failures > found.len() + 1 {
                return None;
            }
            continue;
        };
        if is_one(&ha) {
            return Some(ha.set_ring(ring));
        }
        let lm = full_lm(&ha, k - 1);
        let mut points = vec![a];
        let mut values = vec![&ha];
        let mut m = last.one();
        for (b, hb, lmb) in &found {
            if *lmb == lm {
                points.push(*b);
                values.push(hb);
                m = m.mul(&last.gen_at(0).add_ground(&El::int(-b)));
            }
        }
        let m = tr(&m, p);
        let h = interpolate(&points, &values, ring, k - 1, p, true);
        let h = rational_function_coeffs(&h, p, &m);
        found.push((a, ha, lm));
        let Some(h) = h else {
            continue;
        };
        let mut den = vec![Int::ONE];
        for f in h.iter().flat_map(|(_, parts)| parts) {
            den = gf::gf_lcm(&den, &dense(&f.1.denom), &Int::from(p));
        }
        let den = tr(&from_dense(&last, den), p);
        let h = tr(&cleared(&h, &den, ring), p);
        if divides(&h, f, minpoly, Some(p)) && divides(&h, g, minpoly, Some(p)) {
            return Some(h);
        }
    }
    None
}

/// `h == 1`, the 1 possibly in a domain of polynomials.
fn is_one(h: &PolyElem) -> bool {
    *h == h.ring.one()
}

/// `_integer_rational_reconstruction(c, m, domain)`.
fn integer_rational(c: &Int, m: &Int) -> Option<El> {
    let c = if c.is_negative() { c + m } else { c.clone() };
    // int(r) >= sqrt(m/2)
    let great = |r: &Int| {
        let r2 = r * r;
        &r2 + &r2 >= *m
    };
    let (mut r0, mut s0) = (m.clone(), Int::ZERO);
    let (mut r1, mut s1) = (c, Int::ONE);
    while great(&r1) {
        let quo = r0.floor_div(&r1).expect(NONZERO);
        let (r2, s2) = (&r0 - &(&quo * &r1), &s0 - &(&quo * &s1));
        (r0, r1) = (r1, r2);
        (s0, s1) = (s1, s2);
    }
    if great(&s1) || s1.is_zero() || r1.is_zero() {
        return None;
    }
    let k = Dom::QQ;
    Some(k.truediv(&k.from_int(&r1), &k.from_int(&s1)))
}

/// `_rational_reconstruction_int_coeffs(hm, m, ring)`.
fn rational_int_coeffs(hm: &PolyElem, m: &Int, ring: &Arc<PolyRing>) -> Option<PolyElem> {
    let mut h = ring.zero();
    for (monom, c) in hm.d.iter() {
        let c = match (&ring.domain, c) {
            (Dom::Poly(r), El::Poly(c)) => El::Poly(Box::new(rational_int_coeffs(c, m, r)?)),
            (_, c) => integer_rational(int(c), m)?,
        };
        if !c.truthy() {
            return None;
        }
        h.d.insert(monom.clone(), c);
    }
    Some(h)
}

/// `_func_field_modgcd_m(f, g, minpoly)`: the gcd over
/// `Q(t1, ..., tk)[z]/(minpoly)` of f and g from `Z[t1, ..., tk][x, z]`.
pub fn func_field_modgcd_m(f: &PolyElem, g: &PolyElem, minpoly: &PolyElem) -> PolyElem {
    STATE.set(0);
    let ring = &f.ring;
    let (k, qq) = match &ring.domain {
        Dom::Poly(r) => (r.ngens(), Dom::Poly(r.with_domain(r.domain.get_field()))),
        k => (0, k.get_field()),
    };
    let qq_ring = ring.with_domain(qq);
    let (cf, f) = f.primitive();
    let (cg, g) = g.primitive();
    let gamma = lc_first(&f).mul(&lc_first(&g));
    let delta = minpoly.lc();
    let mut p = 1;
    let mut found: Vec<(i64, PolyElem, Monom)> = Vec::new();
    loop {
        p = nextprime(p);
        if tr(&gamma, p).is_zero() {
            continue;
        }
        let bad = match &delta {
            El::Poly(d) => tr(d, p).is_zero(),
            d => modulo(int(d), p).is_zero(),
        };
        if bad {
            continue;
        }
        let Some(hp) = func_field_p(&tr(&f, p), &tr(&g, p), &tr(minpoly, p), p) else {
            continue;
        };
        if is_one(&hp) {
            return ring.one();
        }
        let lm = full_lm(&hp, k);
        let mut hm = hp.clone();
        let mut m = Int::from(p);
        for (q, hq, lmq) in &found {
            if *lmq == lm {
                let q = Int::from(*q);
                hm = chinese_remainder_multivariate(hq, &hm, &q, &m);
                m = &m * &q;
            }
        }
        found.push((p, hp, lm));
        let Some(hm) = rational_int_coeffs(&hm, &m, &qq_ring) else {
            continue;
        };
        let h = if k == 0 {
            hm.clear_denoms().1
        } else {
            let zz = Dom::ZZ;
            let den = hm.d.values().fold(zz.one(), |den, c| {
                zz.lcm(&den, &c.as_poly().clear_denoms().0)
            });
            scaled(&hm, int(&den))
        };
        let h = h.set_ring(ring).primitive().1;
        if divides(&h, &f.mul_ground(&cf), minpoly, None)
            && divides(&h, &g.mul_ground(&cg), minpoly, None)
        {
            return h;
        }
    }
}

/// `domain(rep)` as the coefficients of an algebraic number.
fn algebraic(a: &El) -> &[El] {
    match a {
        El::Alg(v) => v,
        _ => not_ported("a modular gcd over this domain"),
    }
}

/// `_to_ZZ_poly(f, ring)`: the algebraic number as another generator.
pub fn to_zz_poly(f: &PolyElem, ring: &Arc<PolyRing>) -> PolyElem {
    let (zz, qq) = (Dom::ZZ, Dom::QQ);
    let coeffs = || f.d.values().flat_map(algebraic);
    let den = coeffs().fold(zz.one(), |den, c| zz.lcm(&den, &qq.denom(c)));
    let den = qq.convert_from(&den, &zz);
    let mut out = ring.zero();
    for (monom, coeff) in f.d.iter() {
        let coeff = algebraic(coeff);
        for (i, c) in coeff.iter().enumerate() {
            if !c.truthy() {
                continue;
            }
            let c = zz.convert_from(&qq.mul(c, &den), &qq);
            let c = match &ring.domain {
                Dom::Poly(r) => El::Poly(Box::new(r.term_new(monom[1..].to_vec(), c))),
                _ => c,
            };
            let m = vec![monom[0], (coeff.len() - i - 1) as i64];
            put(&mut out, m, c);
        }
    }
    out
}

/// `f_[m] += c`; an entry stays if it becomes 0.
fn put(f: &mut PolyElem, m: Monom, c: El) {
    let k = f.ring.domain.clone();
    let c = match f.d.get(&m) {
        Some(old) => k.add(old, &c),
        None => c,
    };
    f.d.insert(m, c);
}

/// `_to_ANP_poly(f, ring)`.
pub fn to_anp_poly(f: &PolyElem, ring: &Arc<PolyRing>) -> PolyElem {
    let Dom::Alg(field) = &ring.domain else {
        not_ported("a modular gcd over this domain");
    };
    let mut out = ring.zero();
    let mut term = |m: Monom, c: &El, z: i64| {
        if z + 1 >= field.modulus.len() as i64 {
            not_ported("an algebraic number that is not reduced");
        }
        let mut v = vec![Dom::QQ.convert_from(c, &Dom::ZZ)];
        v.resize(z as usize + 1, Dom::QQ.zero());
        let v = crate::densebasic::dup_strip(v);
        put(&mut out, m, El::Alg(v));
    };
    for (monom, coeff) in f.d.iter() {
        match coeff {
            El::Poly(c) => {
                for (mon, c) in c.d.iter() {
                    let mut m = vec![monom[0]];
                    m.extend(mon);
                    term(m, c, monom[1]);
                }
            }
            c => term(vec![monom[0]], c, monom[1]),
        }
    }
    out
}

/// `_primitive_in_x0(f)`.
fn primitive_in_x0(f: &PolyElem, z: &Obj) -> (PolyElem, PolyElem) {
    let ring = f.ring.drop_gen(0);
    let mut parts: rsympy_num::PyDict<i64, Terms> = rsympy_num::PyDict::new();
    for (m, c) in f.d.iter() {
        if !parts.contains_key(&m[0]) {
            parts.insert(m[0], Terms::new());
        }
        let part = parts.get_mut(&m[0]).expect("just made");
        part.insert(m[1..].to_vec(), c.clone());
    }
    let mut cont = ring.zero();
    for part in parts.values() {
        cont = func_field_modgcd(&cont, &ring.raw(part.clone()), z).0;
        if is_one(&cont) {
            return (cont, f.clone());
        }
    }
    let quo = f.quo(&cont.set_ring(&f.ring));
    (cont, quo)
}

/// `func_field_modgcd(f, g)` over an algebraic field; `z` is the new symbol
/// for its generator.
pub fn func_field_modgcd(f: &PolyElem, g: &PolyElem, z: &Obj) -> Gcd {
    let ring = &f.ring;
    let n = ring.ngens();
    let Dom::Alg(field) = &ring.domain else {
        raise(Kind::AssertionError, "");
    };
    if *ring != g.ring {
        raise(Kind::AssertionError, "");
    }
    if let Some(r) = trivial_gcd(f, g) {
        return r;
    }
    // Z[x1, ..., x_(n-1)][x0, z]
    let k = if n == 1 {
        Dom::ZZ
    } else {
        Dom::Poly(ring.drop_gen(0).with_domain(Dom::ZZ))
    };
    let zz_ring = ring
        .with_symbols(vec![ring.symbols[0].clone(), z.clone()])
        .with_domain(k.clone());
    let deg = field.modulus.len() as i64 - 1;
    let modulus = field.modulus.iter().enumerate().map(|(i, c)| {
        let c = Dom::ZZ.convert_from(c, &Dom::QQ);
        (vec![deg - i as i64], k.convert_from(&c, &Dom::ZZ))
    });
    let minpoly = zz_ring.drop_gen(0).from_terms(modulus.collect::<Vec<_>>());
    let gcd = |f: &PolyElem, g: &PolyElem| {
        let (f, g) = (to_zz_poly(f, &zz_ring), to_zz_poly(g, &zz_ring));
        to_anp_poly(&func_field_modgcd_m(&f, &g, &minpoly), ring)
    };
    let (h, f, g) = if n == 1 {
        (gcd(f, g), f.clone(), g.clone())
    } else {
        let (contf, f1) = primitive_in_x0(f, z);
        let (contg, g1) = primitive_in_x0(g, z);
        let conth = func_field_modgcd(&contf, &contg, z).0;
        let h = primitive_in_x0(&gcd(&f1, &g1), z).1;
        let times = |f: &PolyElem, c: &PolyElem| f.mul(&c.set_ring(ring));
        (times(&h, &conth), times(&f1, &contf), times(&g1, &contg))
    };
    let h = h.quo_ground(&h.lc());
    let (cff, cfg) = (f.quo(&h), g.quo(&h));
    (h, cff, cfg)
}
