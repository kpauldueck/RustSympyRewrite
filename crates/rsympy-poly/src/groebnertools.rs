//! `sympy.polys.groebnertools`: Groebner bases by the improved Buchberger
//! algorithm (the default) and by F5B.
//!
//! SymPy keeps indices and pairs of them in sets, and takes them out in the
//! order of the hash table. A reduced Groebner basis over a field is unique,
//! so that order does not show; here it is the order of insertion.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::sync::Arc;

use crate::config::query;
use crate::el::{El, Name, Obj};
use crate::error::{Kind, catch, raise};
use crate::monomials::*;
use crate::orderings::Order;
use crate::packed;
use crate::rings::{PolyElem, PolyRing};

/// `groebner(seq, ring, method)`; `None` asks the configuration.
pub fn groebner(seq: &[PolyElem], ring: &Arc<PolyRing>, method: Option<&str>) -> Vec<PolyElem> {
    let method = method.map_or_else(|| query(|c| c.groebner.clone()), str::to_string);
    let algorithm: fn(&[PolyElem], &Arc<PolyRing>) -> Vec<PolyElem> = match method.as_str() {
        "buchberger" => buchberger,
        "f5b" => f5b,
        _ => raise(
            Kind::ValueError,
            format!(
                "'{method}' is not a valid Groebner bases algorithm \
                 (valid are 'buchberger' and 'f5b')"
            ),
        ),
    };
    if ring.domain.is_field() {
        return algorithm(seq, ring);
    }
    let Ok(field) = catch(&[Kind::DomainError], || ring.domain.get_field()) else {
        raise(
            Kind::DomainError,
            format!("Cannot compute a Groebner basis over {:?}", ring.domain),
        )
    };
    let over = ring.with_domain(field);
    let seq: Vec<PolyElem> = seq.iter().map(|s| s.set_ring(&over)).collect();
    let basis = algorithm(&seq, &over);
    let back = basis.iter().map(|g| g.clear_denoms().1.set_ring(ring));
    back.collect()
}

/// `[BW] page 203`: each polynomial reduced by those before it, until
/// nothing changes.
fn reduce_initial(f: &[PolyElem], after: impl Fn(PolyElem) -> PolyElem) -> Vec<PolyElem> {
    let mut f1 = f.to_vec();
    loop {
        let f = std::mem::take(&mut f1);
        for (i, p) in f.iter().enumerate() {
            let r = p.rem(&f[..i]);
            if !r.is_zero() {
                f1.push(after(r));
            }
        }
        if f == f1 {
            return f;
        }
    }
}

/// The state of `_buchberger`: the polynomials, by index, with their
/// leading monomials.
struct Buchberger<'a> {
    order: &'a Order,
    f: Vec<PolyElem>,
    lm: Vec<Monom>,
    index: HashMap<PolyElem, usize>,
}

impl Buchberger<'_> {
    fn sort_by_lm(&self, v: &mut [usize]) {
        v.sort_by(|a, b| self.order.cmp(&self.lm[*a], &self.lm[*b]));
    }

    /// `normal(g, J)`: the index of the normal form of `g`, a new
    /// polynomial or one that is there already; `None` if it is 0.
    fn normal(&mut self, g: &PolyElem, js: &[usize]) -> Option<usize> {
        let divisors: Vec<PolyElem> = js.iter().map(|j| self.f[*j].clone()).collect();
        let h = g.rem(&divisors);
        if h.is_zero() {
            return None;
        }
        let h = h.monic();
        if let Some(i) = self.index.get(&h) {
            return Some(*i);
        }
        let i = self.f.len();
        self.lm.push(h.lm());
        self.f.push(h.clone());
        self.index.insert(h, i);
        Some(i)
    }

    /// `update(G, B, ih)`: G and the critical pairs B with the polynomial
    /// `ih` taken in; [BW] page 230.
    fn update(&self, g: Vec<usize>, b: Vec<(usize, usize)>, ih: usize) -> Bases {
        let lm = |i: usize| &self.lm[i];
        let mh = lm(ih);
        // filter new pairs (h, g), g in G
        let mut c = g.clone();
        let mut d: Vec<(usize, usize)> = Vec::new();
        while let Some(ig) = c.pop() {
            let lcm_hg = monomial_lcm(mh, lm(ig));
            let divides = |ip: usize| monomial_divides(&monomial_lcm(mh, lm(ip)), &lcm_hg);
            // HT(h) and HT(g) disjoint: mh*mg == LCMhg
            if monomial_mul(mh, lm(ig)) == lcm_hg
                || !c.iter().any(|i| divides(*i)) && !d.iter().any(|p| divides(p.1))
            {
                d.push((ih, ig));
            }
        }
        let disjoint = |i: usize| monomial_mul(mh, lm(i)) == monomial_lcm(mh, lm(i));
        let e = d.into_iter().filter(|(_, ig)| !disjoint(*ig));
        // filter old pairs
        let mut b_new: Vec<(usize, usize)> = b
            .into_iter()
            .filter(|&(i1, i2)| {
                let lcm12 = monomial_lcm(lm(i1), lm(i2));
                // if HT(h) does not divide lcm(HT(g1), HT(g2))
                !monomial_divides(mh, &lcm12)
                    || monomial_lcm(lm(i1), mh) == lcm12
                    || monomial_lcm(lm(i2), mh) == lcm12
            })
            .collect();
        for pair in e {
            if !b_new.contains(&pair) {
                b_new.push(pair);
            }
        }
        // filter polynomials
        let mut g_new: Vec<usize> = g
            .into_iter()
            .filter(|ig| !monomial_divides(mh, lm(*ig)) && *ig != ih)
            .collect();
        g_new.push(ih);
        (g_new, b_new)
    }
}

/// The basis so far, and the critical pairs.
type Bases = (Vec<usize>, Vec<(usize, usize)>);

/// `_buchberger(f, ring)`: GROEBNERNEWS2 in [BW] page 232.
fn buchberger(f: &[PolyElem], ring: &Arc<PolyRing>) -> Vec<PolyElem> {
    if f.is_empty() {
        return vec![];
    }
    let pairs: Vec<_> = f.iter().map(PolyElem::pairs).collect();
    // (SymPy divides by a zero that is not the last one)
    let zero = f[..f.len() - 1].iter().any(PolyElem::is_zero);
    if !zero && let Some(basis) = packed::groebner(&pairs, &ring.order, &ring.domain) {
        let raw = |terms: Vec<_>| ring.raw(terms.into_iter().collect());
        let mut basis: Vec<PolyElem> = basis.into_iter().map(raw).collect();
        let other = |g: &PolyElem| f.iter().any(|f| f == g && !f.d.keys().eq(g.d.keys()));
        if basis.iter().any(other) {
            // input that needed no reduction keeps the order of its terms
            let f = reduce_initial(f, |r| r.monic());
            for g in &mut basis {
                if let Some(f) = f.iter().find(|f| *f == g) {
                    *g = f.clone();
                }
            }
        }
        return basis;
    }
    let f = reduce_initial(f, |r| r.monic());
    let order = &ring.order;
    let mut s = Buchberger {
        order,
        lm: f.iter().map(PolyElem::lm).collect(),
        index: f.iter().cloned().zip(0..).collect(),
        f,
    };
    let (mut g, mut cp): Bases = (vec![], vec![]);
    // select p with minimum monomial according to the monomial ordering
    let mut start: Vec<usize> = (0..s.f.len()).collect();
    s.sort_by_lm(&mut start);
    for ih in start {
        (g, cp) = s.update(g, cp, ih);
    }
    loop {
        // the pair with minimum LCM(LM(f), LM(g))
        let lcms = cp
            .iter()
            .map(|(a, b)| monomial_lcm(&s.lm[*a], &s.lm[*b]))
            .enumerate();
        let Some((at, _)) = lcms.min_by(|a, b| order.cmp(&a.1, &b.1)) else {
            break;
        };
        let (i1, i2) = cp.remove(at);
        let h = spoly(&s.f[i1], &s.f[i2]);
        // ordering divisors is on average more efficient [Cox] page 111
        let mut g1 = g.clone();
        s.sort_by_lm(&mut g1);
        if let Some(i) = s.normal(&h, &g1) {
            (g, cp) = s.update(g, cp, i);
        }
    }
    // now G is a Groebner basis; reduce it
    let mut reduced: Vec<usize> = Vec::new();
    for ig in &g {
        let others: Vec<usize> = g.iter().copied().filter(|i| i != ig).collect();
        let p = s.f[*ig].clone();
        if let Some(i) = s.normal(&p, &others)
            && !reduced.contains(&i)
        {
            reduced.push(i);
        }
    }
    s.sort_by_lm(&mut reduced);
    reduced.iter().rev().map(|i| s.f[*i].clone()).collect()
}

/// `spoly(p1, p2, ring)`: the S-polynomial of two monic polynomials.
pub fn spoly(p1: &PolyElem, p2: &PolyElem) -> PolyElem {
    let (m1, m2) = (p1.lm(), p2.lm());
    let lcm = monomial_lcm(&m1, &m2);
    let one = p1.ring.domain.one();
    let s1 = p1.mul_term(&monomial_ldiv(&lcm, &m1), &one);
    s1.sub(&p2.mul_term(&monomial_ldiv(&lcm, &m2), &one))
}

// ----- F5B -----

/// A signature `(monomial, index)`.
pub type Sig = (Monom, i64);

/// `sig_cmp(u, v, order)`, as `-1` is `Less`; equal ones are `Greater`.
pub fn sig_cmp(u: &Sig, v: &Sig, order: &Order) -> Ordering {
    if u.1 > v.1 || u.1 == v.1 && order.cmp(&u.0, &v.0).is_lt() {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

/// Compares `sig_key(s, order)` with `sig_key(t, order)`.
fn sig_key_cmp(s: &Sig, t: &Sig, order: &Order) -> Ordering {
    t.1.cmp(&s.1).then_with(|| order.cmp(&s.0, &t.0))
}

/// `sig_mult(s, m)`.
pub fn sig_mult(s: &Sig, m: &[i64]) -> Sig {
    (monomial_mul(&s.0, m), s.1)
}

/// A labeled polynomial `(signature, polynomial, number)`.
#[derive(Clone, Debug, PartialEq)]
pub struct Lbp {
    pub sign: Sig,
    pub poly: PolyElem,
    pub num: i64,
}

/// `lbp_sub(f, g)`: with the signature and number of the greater one.
pub fn lbp_sub(f: &Lbp, g: &Lbp) -> Lbp {
    let less = sig_cmp(&f.sign, &g.sign, &f.poly.ring.order).is_lt();
    let max = if less { g } else { f };
    Lbp {
        sign: max.sign.clone(),
        poly: f.poly.sub(&g.poly),
        num: max.num,
    }
}

/// `lbp_mul_term(f, cx)`.
pub fn lbp_mul_term(f: &Lbp, (m, c): &(Monom, El)) -> Lbp {
    Lbp {
        sign: sig_mult(&f.sign, m),
        poly: f.poly.mul_term(m, c),
        num: f.num,
    }
}

/// `lbp_cmp(f, g)` of the signatures and numbers.
fn lbp_cmp(f: (&Sig, i64), g: (&Sig, i64), order: &Order) -> Ordering {
    if sig_cmp(f.0, g.0, order).is_lt() || f.0 == g.0 && f.1 > g.1 {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

/// A critical pair `(Sign(um*f), um, f, Sign(vm*g), vm, g)`: the
/// S-polynomial is `um*f - vm*g`, and `um*f` is the greater one.
#[derive(Clone, Debug)]
pub struct CriticalPair {
    pub first: Half,
    pub second: Half,
}

/// One product of a [`CriticalPair`].
#[derive(Clone, Debug)]
pub struct Half {
    pub sign: Sig,
    pub term: (Monom, El),
    pub f: Arc<Lbp>,
}

/// `critical_pair(f, g, ring)`.
pub fn critical_pair(f: &Arc<Lbp>, g: &Arc<Lbp>, ring: &PolyRing) -> CriticalPair {
    let k = &ring.domain;
    let (ltf, ltg) = (f.poly.lt(), g.poly.lt());
    let lcm = monomial_lcm(&ltf.0, &ltg.0);
    let half = |f: &Arc<Lbp>, lt: &(Monom, El)| {
        // term_div(lt, ltf, domain), whose leading coefficient is 1
        let term = (monomial_ldiv(&lcm, &lt.0), k.quo(&k.one(), &lt.1));
        Half {
            sign: sig_mult(&f.sign, &term.0),
            term,
            f: f.clone(),
        }
    };
    let (a, b) = (half(f, &ltf), half(g, &ltg));
    // in proper order, such that the S-polynomial is just
    // u_first * f_first - u_second * f_second
    if lbp_cmp((&a.sign, f.num), (&b.sign, g.num), &f.poly.ring.order).is_lt() {
        CriticalPair {
            first: b,
            second: a,
        }
    } else {
        CriticalPair {
            first: a,
            second: b,
        }
    }
}

/// Compares two pairs by `cp_key(c, ring)`.
fn cp_key_cmp(c: &CriticalPair, d: &CriticalPair, order: &Order) -> Ordering {
    let half = |a: &Half, b: &Half| {
        sig_key_cmp(&a.sign, &b.sign, order).then_with(|| b.f.num.cmp(&a.f.num))
    };
    half(&c.first, &d.first).then_with(|| half(&c.second, &d.second))
}

/// `s_poly(cp)`.
pub fn s_poly(cp: &CriticalPair) -> Lbp {
    let product = |h: &Half| lbp_mul_term(&h.f, &h.term);
    lbp_sub(&product(&cp.first), &product(&cp.second))
}

/// `is_rewritable_or_comparable(sign, num, B)`: whether the signature and
/// number show that a labeled polynomial is redundant.
pub fn is_rewritable_or_comparable<'a>(
    sign: &Sig,
    num: i64,
    b: impl IntoIterator<Item = &'a Lbp>,
) -> bool {
    b.into_iter().any(|h| {
        sign.1 < h.sign.1 && monomial_divides(&h.poly.lm(), &sign.0)
            || sign.1 == h.sign.1 && num < h.num && monomial_divides(&h.sign.0, &sign.0)
    })
}

fn redundant<'a>(cp: &CriticalPair, b: impl IntoIterator<Item = &'a Lbp> + Clone) -> bool {
    is_rewritable_or_comparable(&cp.first.sign, cp.first.f.num, b.clone())
        || is_rewritable_or_comparable(&cp.second.sign, cp.second.f.num, b)
}

/// `f5_reduce(f, B)`: reduces `f` by the members of B with smaller
/// signatures.
pub fn f5_reduce<'a>(f: &Lbp, b: impl IntoIterator<Item = &'a Lbp>) -> Lbp {
    let b: Vec<(&Lbp, (Monom, El))> = b
        .into_iter()
        .filter(|h| !h.poly.is_zero())
        .map(|h| (h, h.poly.lt()))
        .collect();
    let ring = &f.poly.ring;
    let k = &ring.domain;
    let mut f = f.clone();
    while !f.poly.is_zero() {
        let lt = f.poly.lt();
        let next = b.iter().find_map(|(h, lth)| {
            let m = monomial_div(&lt.0, &lth.0)?;
            if !sig_cmp(&sig_mult(&h.sign, &m), &f.sign, &ring.order).is_lt() {
                return None;
            }
            Some(lbp_sub(&f, &lbp_mul_term(h, &(m, k.quo(&lt.1, &lth.1)))))
        });
        match next {
            Some(g) if g != f => f = g,
            _ => break,
        }
    }
    f
}

/// `_f5b(F, ring)`: the algorithm F5B of Yao Sun and Dingkang Wang.
fn f5b(f: &[PolyElem], ring: &Arc<PolyRing>) -> Vec<PolyElem> {
    let order = &ring.order;
    let f = reduce_initial(f, |r| r);
    // basis
    let mut b: Vec<Arc<Lbp>> = f
        .into_iter()
        .zip(1..)
        .map(|(poly, i)| {
            Arc::new(Lbp {
                sign: (ring.zero_monom(), i),
                poly,
                num: i,
            })
        })
        .collect();
    b.sort_by(|p, q| order.cmp(&q.poly.lm(), &p.poly.lm()));
    // critical pairs
    let mut cp: Vec<CriticalPair> = Vec::new();
    for (i, p) in b.iter().enumerate() {
        cp.extend(b[i + 1..].iter().map(|q| critical_pair(p, q, ring)));
    }
    let sort = |v: &mut Vec<CriticalPair>| v.sort_by(|c, d| cp_key_cmp(d, c, order));
    sort(&mut cp);
    let mut k = b.len() as i64;
    while let Some(pair) = cp.pop() {
        // discard redundant critical pairs:
        if redundant(&pair, b.iter().map(|p| &**p)) {
            continue;
        }
        let p = f5_reduce(&s_poly(&pair), b.iter().map(|p| &**p));
        if p.poly.is_zero() {
            continue;
        }
        let p = Arc::new(Lbp {
            poly: p.poly.monic(),
            num: k + 1,
            sign: p.sign,
        });
        // remove old critical pairs, that become redundant when adding p:
        cp.retain(|c| !redundant(c, [&*p]));
        // only add new critical pairs that are not made redundant by p:
        let new = b.iter().filter(|g| !g.poly.is_zero());
        let new = new.map(|g| critical_pair(&p, g, ring));
        cp.extend(new.filter(|c| !redundant(c, [&*p])));
        // (other sorting methods/selection strategies were not as successful)
        sort(&mut cp);
        // insert p into B:
        let m = p.poly.lm();
        let at = b
            .iter()
            .position(|q| order.cmp(&m, &q.poly.lm()).is_gt())
            .unwrap_or(b.len());
        b.insert(at, p);
        k += 1;
    }
    // reduce Groebner basis:
    let h = b.iter().map(|g| g.poly.monic()).collect();
    let mut h = red_groebner(h);
    h.sort_by(|p, q| order.cmp(&q.lm(), &p.lm()));
    h
}

/// `red_groebner(G, ring)`: the reduced Groebner basis, from
/// [BW] page 216.
pub fn red_groebner(g: Vec<PolyElem>) -> Vec<PolyElem> {
    let mut f = g;
    let mut h: Vec<PolyElem> = Vec::new();
    while let Some(f0) = f.pop() {
        let lm = f0.lm();
        if !f.iter().chain(&h).any(|p| monomial_divides(&p.lm(), &lm)) {
            h.push(f0);
        }
    }
    // reduction(H)
    let others = |i: usize| [&h[..i], &h[i + 1..]].concat();
    let reduced = h.iter().enumerate().map(|(i, p)| p.rem(&others(i)));
    let nonzero = reduced.filter(|p| !p.is_zero());
    nonzero.map(|p| p.monic()).collect()
}

/// `is_groebner(G, ring)`.
pub fn is_groebner(g: &[PolyElem]) -> bool {
    let pairs = g.iter().enumerate();
    pairs
        .flat_map(|(i, p)| g[i + 1..].iter().map(move |q| (p, q)))
        .all(|(p, q)| spoly(p, q).rem(g).is_zero())
}

/// `is_minimal(G, ring)`, or `is_reduced(G, ring)`: every coefficient is
/// monic, and no leading monomial divides another one (or any term of
/// another polynomial).
pub fn is_minimal(g: &[PolyElem], ring: &PolyRing, reduced: bool) -> bool {
    let one = ring.domain.one();
    g.iter().enumerate().all(|(i, p)| {
        let others = g.iter().enumerate().filter(|(j, _)| *j != i);
        let mut others = others.map(|(_, h)| h.lm());
        let monoms = if reduced {
            p.d.keys().cloned().collect()
        } else {
            vec![p.lm()]
        };
        p.lc() == one && others.all(|h| !monoms.iter().any(|m| monomial_divides(&h, m)))
    })
}

fn same_rings(f: &PolyElem, g: &PolyElem) {
    if f.ring != g.ring {
        raise(Kind::ValueError, "Values should be equal");
    }
}

/// `groebner_lcm(f, g)`: from the basis of `t*f` and `(1 - t)*g`.
pub fn groebner_lcm(f: &PolyElem, g: &PolyElem) -> PolyElem {
    same_rings(f, g);
    let ring = &f.ring;
    let k = &ring.domain;
    if f.is_zero() || g.is_zero() {
        return ring.zero();
    }
    if f.d.len() <= 1 && g.d.len() <= 1 {
        return ring.term_new(monomial_lcm(&f.lm(), &g.lm()), k.lcm(&f.lc(), &g.lc()));
    }
    let ((fc, f), (gc, g)) = (f.primitive(), g.primitive());
    let lcm = k.lcm(&fc, &gc);
    let with = |n: i64, m: &[i64]| [&[n], m].concat();
    let f_terms = f.terms(None).into_iter().map(|(m, c)| (with(1, &m), c));
    let g_terms = g.terms(None);
    let g_terms = g_terms
        .iter()
        .map(|(m, c)| (with(0, m), c.clone()))
        .chain(g_terms.iter().map(|(m, c)| (with(1, m), k.neg(c))));
    let mut symbols = vec![Obj::new(Name("_t".into()))];
    symbols.extend(ring.symbols.iter().cloned());
    let t_ring = PolyRing::new(symbols, k.clone(), Order::Lex);
    let pair = [t_ring.from_terms(f_terms), t_ring.from_terms(g_terms)];
    let basis = groebner(&pair, &t_ring, None);
    let independent = |h: &&PolyElem| h.d.keys().all(|m| m[0] == 0);
    let Some(h) = basis.iter().find(independent) else {
        raise(Kind::IndexError, "list index out of range");
    };
    let terms = h.d.iter().map(|(m, c)| (m[1..].to_vec(), k.mul(c, &lcm)));
    ring.from_terms(terms)
}

/// `groebner_gcd(f, g)`.
pub fn groebner_gcd(f: &PolyElem, g: &PolyElem) -> PolyElem {
    same_rings(f, g);
    let k = &f.ring.domain;
    if k.is_field() {
        return f.mul(g).quo(&groebner_lcm(f, g)).monic();
    }
    let ((fc, f), (gc, g)) = (f.primitive(), g.primitive());
    let h = f.mul(&g).quo(&groebner_lcm(&f, &g));
    h.mul_ground(&k.gcd(&fc, &gc))
}
