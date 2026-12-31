//! `sympy.polys.rings`: sparse polynomials.
//!
//! A [`PolyElem`] is a dict from exponents to coefficients, as in SymPy, and
//! the functions insert and delete entries in SymPy's order, because the
//! order of the terms shows (`list(p.items())`, and what is built from it).

use rsympy_num::HashMap;
use std::cmp::Ordering;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use rsympy_ntheory::multinomial_coefficients;
use rsympy_num::{Int, PyDict};

use crate::coprime::coprime;
use crate::densebasic::{self as db, NINF, Terms};
use crate::domain::Dom;
use crate::el::{Dmp, El, Obj};
use crate::error::{Kind, catch, raise, zero_division};
use crate::euclidtools as et;
use crate::kernels;
use crate::monomials::*;
use crate::orderings::Order;
use crate::packed;

/// `PolyRing(symbols, domain, order)`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct PolyRing {
    pub symbols: Vec<Obj>,
    pub domain: Dom,
    pub order: Order,
}

/// `PolyElement`.
#[derive(Debug, Clone)]
pub struct PolyElem {
    pub ring: Arc<PolyRing>,
    pub d: Terms,
}

impl PartialEq for PolyElem {
    fn eq(&self, other: &PolyElem) -> bool {
        if self.d.is_empty() || other.d.is_empty() {
            return self.d.len() == other.d.len();
        }
        same_ring(&self.ring, &other.ring) && self.d == other.d
    }
}
impl Eq for PolyElem {}

impl Hash for PolyElem {
    fn hash<H: Hasher>(&self, h: &mut H) {
        // the order of the terms does not matter
        let mut sum = 0u64;
        for (m, c) in self.d.iter() {
            let mut one = std::hash::DefaultHasher::new();
            m.hash(&mut one);
            c.hash(&mut one);
            sum = sum.wrapping_add(one.finish());
        }
        sum.hash(h);
    }
}

fn same_ring(a: &Arc<PolyRing>, b: &Arc<PolyRing>) -> bool {
    Arc::ptr_eq(a, b) || a == b
}

/// Methods of a ring; its elements hold it, so they take the `Arc`.
impl PolyRing {
    /// `PolyRing(symbols, domain, order)`.
    pub fn new(symbols: Vec<Obj>, domain: Dom, order: Order) -> Arc<PolyRing> {
        if domain.symbols().iter().any(|s| symbols.contains(s)) {
            raise(
                Kind::GeneratorsError,
                "polynomial ring and it's ground domain share generators",
            );
        }
        Arc::new(PolyRing {
            symbols,
            domain,
            order,
        })
    }

    pub fn ngens(&self) -> usize {
        self.symbols.len()
    }

    /// `clone(domain=domain)`.
    pub fn with_domain(&self, domain: Dom) -> Arc<PolyRing> {
        PolyRing::new(self.symbols.clone(), domain, self.order.clone())
    }

    /// `clone(symbols=symbols)`.
    pub fn with_symbols(&self, symbols: Vec<Obj>) -> Arc<PolyRing> {
        PolyRing::new(symbols, self.domain.clone(), self.order.clone())
    }

    pub fn zero_monom(&self) -> Monom {
        vec![0; self.ngens()]
    }

    pub fn monomial_basis(&self, i: usize) -> Monom {
        let mut m = self.zero_monom();
        m[i] = 1;
        m
    }

    pub fn zero(self: &Arc<Self>) -> PolyElem {
        PolyElem {
            ring: self.clone(),
            d: Terms::new(),
        }
    }

    pub fn one(self: &Arc<Self>) -> PolyElem {
        self.ground(self.domain.one())
    }

    /// The polynomial with these terms, zero coefficients and all.
    pub fn raw(self: &Arc<Self>, d: Terms) -> PolyElem {
        PolyElem {
            ring: self.clone(),
            d,
        }
    }

    fn ground(self: &Arc<Self>, c: El) -> PolyElem {
        self.term(self.zero_monom(), c)
    }

    fn term(self: &Arc<Self>, m: Monom, c: El) -> PolyElem {
        self.from_terms([(m, c)])
    }

    /// `ground_new(coeff)`, for an element of the ground domain.
    pub fn ground_new(self: &Arc<Self>, c: El) -> PolyElem {
        self.ground(c)
    }

    /// `term_new(monom, coeff)`.
    pub fn term_new(self: &Arc<Self>, m: Monom, c: El) -> PolyElem {
        self.term(m, c)
    }

    pub fn gen_at(self: &Arc<Self>, i: usize) -> PolyElem {
        self.term(self.monomial_basis(i), self.domain.one())
    }

    pub fn gens(self: &Arc<Self>) -> Vec<PolyElem> {
        (0..self.ngens()).map(|i| self.gen_at(i)).collect()
    }

    /// `from_dict(element)`, for elements of the ground domain.
    pub fn from_terms(self: &Arc<Self>, terms: impl IntoIterator<Item = (Monom, El)>) -> PolyElem {
        self.raw(terms.into_iter().filter(|(_, c)| c.truthy()).collect())
    }

    /// `from_dict(element, orig_domain)`.
    pub fn from_dict(self: &Arc<Self>, terms: &Terms, k0: &Dom) -> PolyElem {
        self.from_terms(
            terms
                .iter()
                .map(|(m, c)| (m.clone(), self.domain.convert(c, k0))),
        )
    }

    /// `from_list(element)`: from a dense polynomial.
    pub fn from_dense(self: &Arc<Self>, f: &[El]) -> PolyElem {
        self.raw(db::dmp_to_dict(f, self.ngens() - 1))
    }

    /// `drop(i)`: the ring without generator i.
    pub fn drop_gen(&self, i: usize) -> Arc<PolyRing> {
        let mut symbols = self.symbols.clone();
        symbols.remove(i);
        self.with_symbols(symbols)
    }

    /// `symmetric_poly(n)`.
    pub fn symmetric_poly(self: &Arc<Self>, n: usize) -> PolyElem {
        if n > self.ngens() {
            raise(
                Kind::ValueError,
                format!("Cannot generate symmetric polynomial of order {n}"),
            );
        }
        fn go(m: &mut Monom, from: usize, left: usize, out: &mut Vec<Monom>) {
            if left == 0 {
                return out.push(m.clone());
            }
            for i in from..m.len() + 1 - left {
                m[i] = 1;
                go(m, i + 1, left - 1, out);
                m[i] = 0;
            }
        }
        let mut monoms = vec![];
        go(&mut self.zero_monom(), 0, n, &mut monoms);
        self.from_terms(monoms.into_iter().map(|m| (m, self.domain.one())))
    }
}

/// `polys[0].deflate(*polys[1:])`.
pub fn deflate(polys: &[PolyElem]) -> (Monom, Vec<PolyElem>) {
    let gcd = |a: i64, b: i64| Int::from(a).gcd(&Int::from(b)).as_i64().expect("small");
    let ring = &polys[0].ring;
    let mut j = ring.zero_monom();
    for m in polys.iter().flat_map(|p| p.d.keys()) {
        for (j, e) in j.iter_mut().zip(m) {
            *j = gcd(*j, *e);
        }
    }
    for j in &mut j {
        *j = (*j).max(1);
    }
    if j.iter().all(|j| *j == 1) {
        return (j, polys.to_vec());
    }
    let down = |p: &PolyElem| {
        let terms = p.d.iter().map(|(m, c)| {
            let m = m.iter().zip(&j).map(|(e, j)| e.div_euclid(*j));
            (m.collect(), c.clone())
        });
        ring.raw(terms.collect())
    };
    let v = polys.iter().map(down).collect();
    (j, v)
}

/// The result of an evaluation: an element of the ground domain once no
/// generator is left.
#[derive(Debug, Clone)]
pub enum Value {
    Poly(PolyElem),
    Ground(El),
}

impl PolyElem {
    fn dom(&self) -> &Dom {
        &self.ring.domain
    }

    fn map(&self, h: impl Fn(&El) -> El) -> PolyElem {
        self.ring
            .raw(self.d.iter().map(|(m, c)| (m.clone(), h(c))).collect())
    }

    pub fn is_zero(&self) -> bool {
        self.d.is_empty()
    }

    pub fn is_ground(&self) -> bool {
        self.d.is_empty() || (self.d.len() == 1 && self.d.keys().all(|m| m.iter().all(|e| *e == 0)))
    }

    pub fn is_one(&self) -> bool {
        *self == self.ring.one()
    }

    pub fn is_monomial(&self) -> bool {
        self.d.is_empty() || (self.d.len() == 1 && self.dom().is_one(&self.lc()))
    }

    /// `dict(p)` in Python's comparison: `(len(p), p.terms())`.
    pub fn sort_cmp(&self, other: &PolyElem, ring: &PolyRing) -> Ordering {
        self.d.len().cmp(&other.d.len()).then_with(|| {
            let (a, b) = (self.terms(None), other.terms(None));
            a.iter()
                .zip(&b)
                .map(|((m, c), (n, e))| {
                    m.cmp(n).then_with(|| {
                        if c == e {
                            Ordering::Equal
                        } else {
                            ring.domain.cmp(c, e)
                        }
                    })
                })
                .find(|c| c.is_ne())
                .unwrap_or(Ordering::Equal)
        })
    }

    // ----- terms -----

    /// `leading_expv()`.
    pub fn leading_expv(&self) -> Option<&Monom> {
        let o = &self.ring.order;
        self.d
            .keys()
            .reduce(|a, b| if o.cmp(b, a).is_gt() { b } else { a })
    }

    fn at(&self, m: &Monom) -> El {
        self.d.get(m).cloned().unwrap_or_else(|| self.dom().zero())
    }

    /// `coeff(monom)`: 0 for a monomial that is not there.
    pub fn coeff(&self, m: &Monom) -> El {
        self.at(m)
    }

    /// `LC`.
    pub fn lc(&self) -> El {
        match self.leading_expv() {
            Some(m) => self.at(m),
            None => self.dom().zero(),
        }
    }

    /// `LM`.
    pub fn lm(&self) -> Monom {
        self.leading_expv()
            .cloned()
            .unwrap_or_else(|| self.ring.zero_monom())
    }

    /// `LT`.
    pub fn lt(&self) -> (Monom, El) {
        let m = self.lm();
        let c = self.at(&m);
        (m, c)
    }

    /// `const()`.
    pub fn constant(&self) -> El {
        self.at(&self.ring.zero_monom())
    }

    /// `terms(order)`: from the greatest monomial down.
    pub fn terms(&self, order: Option<&Order>) -> Vec<(Monom, El)> {
        let o = order.unwrap_or(&self.ring.order);
        let mut v: Vec<(Monom, El)> = self.d.iter().map(|(m, c)| (m.clone(), c.clone())).collect();
        v.sort_by(|a, b| o.cmp(&b.0, &a.0));
        v
    }

    /// `degree(x)` for the generator i.
    pub fn degree(&self, i: usize) -> i64 {
        self.d.keys().map(|m| m[i]).max().unwrap_or(NINF)
    }

    pub fn degrees(&self) -> Vec<i64> {
        (0..self.ring.ngens()).map(|i| self.degree(i)).collect()
    }

    pub fn tail_degree(&self, i: usize) -> i64 {
        self.d.keys().map(|m| m[i]).min().unwrap_or(NINF)
    }

    // ----- arithmetic -----

    /// `p[m] = p.get(m, 0) + c`, without the entry if that is 0.
    fn put_sum(&mut self, m: Monom, c: &El) {
        let k = &self.ring.domain;
        match self.d.get_mut(&m) {
            Some(old) => {
                let sum = k.add(old, c);
                if sum.truthy() {
                    *old = sum;
                } else {
                    self.d.remove(&m);
                }
            }
            None => {
                let c = k.add(&k.zero(), c);
                if c.truthy() {
                    self.d.insert(m, c);
                }
            }
        }
    }

    /// `p[m] = p.get(m, 0) - c`, without the entry if that is 0.
    fn put_difference(&mut self, m: Monom, c: &El) {
        let k = &self.ring.domain;
        let c = k.sub(self.d.get(&m).unwrap_or(&k.zero()), c);
        if c.truthy() {
            self.d.insert(m, c);
        } else {
            self.d.remove(&m);
        }
    }

    pub(crate) fn strip_zero(&mut self) {
        let dead: Vec<Monom> = self
            .d
            .iter()
            .filter(|(_, c)| !c.truthy())
            .map(|(m, _)| m.clone())
            .collect();
        for m in dead {
            self.d.remove(&m);
        }
    }

    pub fn add(&self, other: &PolyElem) -> PolyElem {
        let mut p = self.clone();
        p.add_in_place(other);
        p
    }

    /// `self + other`, in the memory of `self`.
    pub(crate) fn add_in_place(&mut self, other: &PolyElem) {
        for (m, c) in other.d.iter() {
            self.put_sum(m.clone(), c);
        }
    }

    pub fn sub(&self, other: &PolyElem) -> PolyElem {
        let mut p = self.clone();
        let k = other.dom().clone();
        for (m, c) in other.d.iter() {
            p.put_sum(m.clone(), &k.neg(c));
        }
        p
    }

    pub fn neg(&self) -> PolyElem {
        self.map(|c| self.dom().neg(c))
    }

    /// `p + c` for c in the ground domain.
    pub fn add_ground(&self, c: &El) -> PolyElem {
        let mut p = self.clone();
        if c.truthy() {
            p.put_sum(self.ring.zero_monom(), c);
        }
        p
    }

    fn put_products(&mut self, m: Monom, c: El) {
        rsympy_num::limit::tick();
        let k = &self.ring.domain;
        match self.d.get_mut(&m) {
            Some(old) => *old = k.add(old, &c),
            None => {
                self.d.insert(m, c);
            }
        }
    }

    pub fn mul(&self, other: &PolyElem) -> PolyElem {
        rsympy_num::limit::tick();
        if self.is_zero() || other.is_zero() {
            return self.ring.zero();
        }
        let k = self.dom();
        let (f, g): (Vec<_>, Vec<_>) = (self.d.iter().collect(), other.d.iter().collect());
        if let Some(terms) = kernels::sparse_product(&f, Some(&g), k) {
            return self.ring.raw(terms);
        }
        if let Some(mut sums) = Sums::new(&[self, other], 1) {
            let (a, b) = (sums.pack(self), sums.pack(other));
            for (m, a) in &a {
                for (n, b) in &b {
                    sums.add_product(k, m + n, a, b);
                }
            }
            return sums.finish(&self.ring);
        }
        let mut p = self.ring.zero();
        for (m, a) in self.d.iter() {
            for (n, b) in other.d.iter() {
                p.put_products(monomial_mul(m, n), k.mul(a, b));
            }
        }
        p.strip_zero();
        p
    }

    /// `square()`.
    pub fn square(&self) -> PolyElem {
        let k = self.dom();
        let f: Vec<_> = self.d.iter().collect();
        if let Some(terms) = kernels::sparse_product(&f, None, k) {
            return self.ring.raw(terms);
        }
        if let Some(mut sums) = Sums::new(&[self], 2) {
            let terms = sums.pack(self);
            for (i, (m, a)) in terms.iter().enumerate() {
                for (n, b) in &terms[..i] {
                    sums.add_product(k, m + n, a, b);
                }
            }
            let two = k.from_i64(2);
            for (_, c) in &mut sums.terms {
                *c = k.mul(c, &two);
            }
            for (m, a) in &terms {
                sums.add_term(k, m + m, k.pow(a, 2));
            }
            return sums.finish(&self.ring);
        }
        let mut p = self.ring.zero();
        let terms: Vec<(&Monom, &El)> = self.d.iter().collect();
        for (i, (m, a)) in terms.iter().enumerate() {
            for (n, b) in &terms[..i] {
                p.put_products(monomial_mul(m, n), k.mul(a, b));
            }
        }
        let two = k.from_i64(2);
        for (_, c) in p.d.iter_mut() {
            *c = k.mul(c, &two);
        }
        for (m, a) in &terms {
            p.put_products(monomial_mul(m, m), k.pow(a, 2));
        }
        p.strip_zero();
        p
    }

    /// `p**n`.
    pub fn pow(&self, n: i64) -> PolyElem {
        if n < 0 {
            raise(
                Kind::ValueError,
                format!("exponent must be a non-negative integer, got {n}"),
            );
        }
        if n == 0 {
            if self.is_zero() {
                raise(Kind::ValueError, "0**0");
            }
            return self.ring.one();
        }
        let k = self.dom();
        if self.d.len() == 1 {
            let (m, c) = self.d.iter().next().expect("one term");
            let c = if *c == k.one() {
                c.clone()
            } else {
                k.pow(c, n)
            };
            return self
                .ring
                .raw([(monomial_pow(m, n), c)].into_iter().collect());
        }
        match n {
            1 => self.clone(),
            2 => self.square(),
            3 => self.mul(&self.square()),
            _ if self.d.len() <= 5 => self.pow_multinomial(n),
            _ => self.pow_generic(n),
        }
    }

    fn pow_generic(&self, mut n: i64) -> PolyElem {
        let (mut p, mut c) = (self.ring.one(), self.clone());
        loop {
            if n & 1 == 1 {
                p = p.mul(&c);
                n -= 1;
                if n == 0 {
                    return p;
                }
            }
            c = c.square();
            n /= 2;
        }
    }

    fn pow_multinomial(&self, n: i64) -> PolyElem {
        let k = self.dom();
        if let Some(terms) = packed::pow(&self.pairs(), n, k) {
            return self.ring.raw(terms.into_iter().collect());
        }
        let mut p = self.ring.zero();
        for (e, mc) in multinomial_coefficients(self.d.len(), n).iter() {
            let (mut m, mut c) = (self.ring.zero_monom(), k.from_int(mc));
            for (e, (n, b)) in e.iter().zip(self.d.iter()) {
                if *e != 0 {
                    m = monomial_mulpow(&m, n, *e);
                    c = k.mul(&c, &k.pow(b, *e));
                }
            }
            p.put_sum(m, &c);
        }
        p
    }

    /// `_term_div()`: the quotient of two terms, if there is one.
    fn term_div(&self, a: (&Monom, &El), b: (&Monom, &El)) -> Option<(Monom, El)> {
        let k = self.dom();
        let m = monomial_div(a.0, b.0)?;
        if !k.is_field() && k.pymod(a.1, b.1).truthy() {
            return None;
        }
        Some((m, k.quo(a.1, b.1)))
    }

    /// The terms in their order.
    pub(crate) fn pairs(&self) -> Vec<(&Monom, &El)> {
        self.d.iter().collect()
    }

    fn check_divisors(&self, fv: &[PolyElem]) {
        if fv.iter().any(PolyElem::is_zero) {
            zero_division();
        }
    }

    /// `self -= c*x**m * g`.
    fn sub_poly_monom(&mut self, g: &PolyElem, m: &Monom, c: &El) {
        let c = self.dom().neg(c);
        for (n, b) in g.d.iter() {
            let t = self.dom().mul(b, &c);
            self.put_sum(monomial_mul(n, m), &t);
        }
    }

    /// `div(fv)` for a list of divisors.
    pub fn div_list(&self, fv: &[PolyElem]) -> (Vec<PolyElem>, PolyElem) {
        self.check_divisors(fv);
        let mut r = self.ring.zero();
        if self.is_zero() {
            return (vec![], r);
        }
        if fv.iter().any(|f| !same_ring(&f.ring, &self.ring)) {
            raise(Kind::ValueError, "self and f must have the same ring");
        }
        let gs: Vec<_> = fv.iter().map(PolyElem::pairs).collect();
        if let Some((qv, r)) = packed::div(&self.pairs(), &gs, &self.ring.order, self.dom()) {
            let raw = |t: Vec<_>| self.ring.raw(t.into_iter().collect());
            return (qv.into_iter().map(raw).collect(), raw(r));
        }
        let mut qv = vec![self.ring.zero(); fv.len()];
        let mut p = self.clone();
        let lts: Vec<(Monom, El)> = fv.iter().map(PolyElem::lt).collect();
        while let Some(m) = p.leading_expv() {
            let m = m.clone();
            let c = p.at(&m);
            let hit = lts
                .iter()
                .enumerate()
                .find_map(|(i, (n, b))| Some((i, self.term_div((&m, &c), (n, b))?)));
            match hit {
                Some((i, (n, q))) => {
                    p.sub_poly_monom(&fv[i], &n, &q);
                    qv[i].put_sum(n, &q);
                }
                None => {
                    p.d.remove(&m);
                    r.put_sum(m, &c);
                }
            }
        }
        (qv, r)
    }

    pub fn div(&self, g: &PolyElem) -> (PolyElem, PolyElem) {
        let (q, r) = self.div_list(std::slice::from_ref(g));
        (q.into_iter().next().unwrap_or_else(|| self.ring.zero()), r)
    }

    /// `rem(G)`.
    pub fn rem(&self, g: &[PolyElem]) -> PolyElem {
        self.check_divisors(g);
        let gs: Vec<_> = g.iter().map(PolyElem::pairs).collect();
        if let Some((_, r)) = packed::div(&self.pairs(), &gs, &self.ring.order, self.dom()) {
            return self.ring.raw(r.into_iter().collect());
        }
        let lts: Vec<(Monom, El)> = g.iter().map(PolyElem::lt).collect();
        let (mut f, mut r) = (self.clone(), self.ring.zero());
        while let Some(m) = f.leading_expv() {
            let m = m.clone();
            let c = f.at(&m);
            let hit = lts
                .iter()
                .zip(g)
                .find_map(|((n, b), g)| Some((g, self.term_div((&m, &c), (n, b))?)));
            match hit {
                Some((g, (n, q))) => {
                    for (e, b) in g.d.iter() {
                        f.put_difference(monomial_mul(e, &n), &self.dom().mul(&q, b));
                    }
                }
                None => {
                    f.d.remove(&m);
                    r.put_sum(m, &c);
                }
            }
        }
        r
    }

    pub fn quo(&self, g: &PolyElem) -> PolyElem {
        self.div(g).0
    }

    pub fn exquo(&self, g: &PolyElem) -> PolyElem {
        let (q, r) = self.div(g);
        if r.is_zero() {
            q
        } else {
            crate::densearith::exact_failed()
        }
    }

    pub fn mul_ground(&self, c: &El) -> PolyElem {
        if !c.truthy() {
            return self.ring.zero();
        }
        self.map(|a| self.dom().mul(a, c))
    }

    pub fn mul_term(&self, m: &Monom, c: &El) -> PolyElem {
        if !c.truthy() {
            return self.ring.zero();
        }
        let k = self.dom();
        let terms = self
            .d
            .iter()
            .map(|(n, a)| (monomial_mul(n, m), k.mul(a, c)));
        self.ring.raw(terms.collect())
    }

    /// `quo_ground(x)`: over a ring, terms that x does not divide go.
    pub fn quo_ground(&self, x: &El) -> PolyElem {
        let k = self.dom();
        if !x.truthy() {
            zero_division();
        }
        if self.is_zero() || *x == k.one() {
            return self.clone();
        }
        if k.is_field() {
            return self.map(|c| k.quo(c, x));
        }
        let terms = self.d.iter().filter(|(_, c)| !k.pymod(c, x).truthy());
        self.ring
            .raw(terms.map(|(m, c)| (m.clone(), k.floordiv(c, x))).collect())
    }

    /// `quo_term((monom, coeff))`.
    pub fn quo_term(&self, m: &Monom, c: &El) -> PolyElem {
        if !c.truthy() {
            zero_division();
        }
        if m.iter().all(|e| *e == 0) {
            return self.quo_ground(c);
        }
        let terms = self.d.iter().filter_map(|t| self.term_div(t, (m, c)));
        self.ring.raw(terms.collect())
    }

    /// `trunc_ground(p)`.
    pub fn trunc_ground(&self, p: &El) -> PolyElem {
        let k = self.dom();
        let mut r = self.map(|c| {
            let c = k.pymod(c, p);
            match (&c, p) {
                (El::Int(c), El::Int(p)) => El::Int(crate::galoistools::gf_int(c, p)),
                _ => c,
            }
        });
        r.strip_zero();
        r
    }

    // ----- content -----

    pub fn content(&self) -> El {
        let k = self.dom();
        self.d.values().fold(k.zero(), |g, c| k.gcd(&g, c))
    }

    pub fn primitive(&self) -> (El, PolyElem) {
        let c = self.content();
        if c == self.dom().zero() {
            return (c, self.clone());
        }
        let p = self.quo_ground(&c);
        (c, p)
    }

    pub fn monic(&self) -> PolyElem {
        if self.is_zero() {
            return self.clone();
        }
        self.quo_ground(&self.lc())
    }

    pub fn max_norm(&self) -> El {
        let k = self.dom();
        crate::densearith::max_el(self.d.values().map(|c| k.abs(c)), k).unwrap_or_else(|| k.zero())
    }

    pub fn l1_norm(&self) -> El {
        let k = self.dom();
        self.d.values().fold(k.zero(), |s, c| k.add(&s, &k.abs(c)))
    }

    /// `clear_denoms()`: the denominator in the associated ring, and the
    /// polynomial times it, in this ring still.
    pub fn clear_denoms(&self) -> (El, PolyElem) {
        let k = self.dom();
        if !k.is_field() || !k.has_assoc_ring() {
            return (k.one(), self.clone());
        }
        let k1 = k.get_ring();
        let common = self
            .d
            .values()
            .fold(k1.one(), |l, c| k1.lcm(&l, &k.denom(c)));
        let up = k.convert_from(&common, &k1);
        let p = self.map(|c| k.mul(c, &up));
        (common, p)
    }

    /// `set_ring(new_ring)`.
    pub fn set_ring(&self, ring: &Arc<PolyRing>) -> PolyElem {
        if same_ring(&self.ring, ring) {
            return self.clone();
        }
        if self.ring.symbols == ring.symbols {
            return ring.from_dict(&self.d, self.dom());
        }
        let monoms = reorder(
            &self.d.keys().collect::<Vec<_>>(),
            &self.ring.symbols,
            &ring.symbols,
        );
        let terms: Terms = monoms.into_iter().zip(self.d.values().cloned()).collect();
        ring.from_dict(&terms, self.dom())
    }

    pub fn to_dense(&self) -> Dmp {
        db::dmp_from_dict(&self.d, self.ring.ngens() - 1, self.dom())
    }

    // ----- gcd -----

    /// `inflate(J)`.
    pub fn inflate(&self, j: &[i64]) -> PolyElem {
        let terms = self
            .d
            .iter()
            .map(|(m, c)| (m.iter().zip(j).map(|(e, j)| e * j).collect(), c.clone()));
        self.ring.raw(terms.collect())
    }

    pub fn gcd(&self, g: &PolyElem) -> PolyElem {
        self.cofactors(g).0
    }

    pub fn lcm(&self, g: &PolyElem) -> PolyElem {
        let k = self.dom();
        if k.is_field() {
            return self.mul(g).quo(&self.gcd(g)).monic();
        }
        let ((fc, f), (gc, g)) = (self.primitive(), g.primitive());
        let c = k.lcm(&fc, &gc);
        f.mul(&g).quo(&f.gcd(&g)).mul_ground(&c)
    }

    /// `cofactors(g)`: the gcd h, `f/h` and `g/h`.
    pub fn cofactors(&self, g: &PolyElem) -> (PolyElem, PolyElem, PolyElem) {
        if self.is_zero() && g.is_zero() {
            let zero = self.ring.zero();
            return (zero.clone(), zero.clone(), zero);
        }
        if self.is_zero() {
            return self.gcd_zero(g);
        }
        if g.is_zero() {
            let (h, cg, cf) = g.gcd_zero(self);
            return (h, cf, cg);
        }
        if self.d.len() == 1 {
            return self.gcd_monom(g);
        }
        if g.d.len() == 1 {
            let (h, cg, cf) = g.gcd_monom(self);
            return (h, cf, cg);
        }
        let (j, mut fg) = deflate(&[self.clone(), g.clone()]);
        let (g, f) = (fg.pop().expect("two"), fg.pop().expect("two"));
        let (h, cf, cg) = f.gcd_main(&g);
        (h.inflate(&j), cf.inflate(&j), cg.inflate(&j))
    }

    fn gcd_zero(&self, g: &PolyElem) -> (PolyElem, PolyElem, PolyElem) {
        let (one, zero) = (self.ring.one(), self.ring.zero());
        if self.dom().is_nonnegative(&g.lc()) {
            (g.clone(), zero, one)
        } else {
            (g.neg(), zero, one.neg())
        }
    }

    fn gcd_monom(&self, g: &PolyElem) -> (PolyElem, PolyElem, PolyElem) {
        let k = self.dom();
        let (mf, cf) = self.d.iter().next().expect("one term");
        let (mut m, mut c) = (mf.clone(), cf.clone());
        for (mg, cg) in g.d.iter() {
            m = monomial_gcd(&m, mg);
            c = k.gcd(&c, cg);
        }
        let part = |p: &PolyElem| {
            let terms =
                p.d.iter()
                    .map(|(n, b)| (monomial_ldiv(n, &m), k.quo(b, &c)));
            self.ring.raw(terms.collect())
        };
        let (cff, cfg) = (part(self), part(g));
        let h = self.ring.raw([(m, c)].into_iter().collect());
        (h, cff, cfg)
    }

    /// `_gcd(g)`.
    fn gcd_main(&self, g: &PolyElem) -> (PolyElem, PolyElem, PolyElem) {
        let k = self.dom();
        if k.is_zz() {
            return heugcd(self, g);
        }
        if !k.is_qq() {
            let u = self.ring.ngens() - 1;
            let (h, a, b) = et::dmp_inner_gcd(&self.to_dense(), &g.to_dense(), u, k);
            let back = |f: Dmp| self.ring.from_dense(&f);
            return (back(h), back(a), back(b));
        }
        let zz = &Dom::ZZ;
        let new_ring = self.ring.with_domain(Dom::ZZ);
        let ((cf, f), (cg, g)) = (self.clear_denoms(), g.clear_denoms());
        let (h, cff, cfg) = heugcd(&f.set_ring(&new_ring), &g.set_ring(&new_ring));
        let h = h.set_ring(&self.ring);
        let c = h.lc();
        let up = |f: &PolyElem, d: &El| {
            f.set_ring(&self.ring)
                .mul_ground(&k.quo(&c, &k.convert_from(d, zz)))
        };
        let (cff, cfg) = (up(&cff, &cf), up(&cfg, &cg));
        (h.monic(), cff, cfg)
    }

    /// The second and third of [`cofactors`](Self::cofactors), both perhaps
    /// with the other sign.
    pub(crate) fn without_gcd(&self, g: &PolyElem) -> (PolyElem, PolyElem) {
        let k = self.dom();
        if k.is_zz()
            && self.ring.ngens() > 1
            && self.d.len().min(g.d.len()) > 1
            && self.d.len() + g.d.len() > 8
            && coprime(self, g)
        {
            let c = k.gcd(&self.content(), &g.content());
            // (in the order in which the division by the gcd gives them)
            let part = |f: &PolyElem| {
                let terms = f.terms(None).into_iter();
                self.ring
                    .raw(terms.map(|(m, a)| (m, k.quo(&a, &c))).collect())
            };
            return (part(self), part(g));
        }
        let (_, p, q) = self.cofactors(g);
        (p, q)
    }

    /// `cancel(g)`: `f/g` in lowest terms.
    pub fn cancel(&self, g: &PolyElem) -> (PolyElem, PolyElem) {
        let ring = &self.ring;
        if self.is_zero() {
            return (self.clone(), ring.one());
        }
        let k = self.dom();
        let (p, q) = if k.is_field() && k.has_assoc_ring() {
            let k1 = k.get_ring();
            let new_ring = ring.with_domain(k1.clone());
            let ((cq, f), (cp, g)) = (self.clear_denoms(), g.clear_denoms());
            let (p, q) = f.set_ring(&new_ring).without_gcd(&g.set_ring(&new_ring));
            let (_, cp, cq) = k1.cofactors(&cp, &cq);
            let up = |f: PolyElem, c: &El| f.set_ring(ring).mul_ground(&k.convert_from(c, &k1));
            (up(p, &cp), up(q, &cq))
        } else {
            self.without_gcd(g)
        };
        let u = k.canonical_unit(&q.lc());
        if u == k.one() {
            (p, q)
        } else if u == k.neg(&k.one()) {
            (p.neg(), q.neg())
        } else {
            (p.mul_ground(&u), q.mul_ground(&u))
        }
    }

    pub fn half_gcdex(&self, g: &PolyElem) -> (PolyElem, PolyElem) {
        let u = self.ring.ngens() - 1;
        let (s, h) = et::dmp_half_gcdex(&self.to_dense(), &g.to_dense(), u, self.dom());
        (self.ring.from_dense(&s), self.ring.from_dense(&h))
    }

    pub fn gcdex(&self, g: &PolyElem) -> (PolyElem, PolyElem, PolyElem) {
        let u = self.ring.ngens() - 1;
        let (s, t, h) = et::dmp_gcdex(&self.to_dense(), &g.to_dense(), u, self.dom());
        let back = |f: Dmp| self.ring.from_dense(&f);
        (back(s), back(t), back(h))
    }

    // ----- calculus and substitution -----

    /// `diff(x)` for the generator i. (A coefficient that becomes 0 in a
    /// finite field stays, as in SymPy.)
    pub fn diff(&self, i: usize) -> PolyElem {
        let k = self.dom();
        let terms = self.d.iter().filter(|(m, _)| m[i] != 0).map(|(m, c)| {
            let mut n = m.clone();
            n[i] -= 1;
            (n, k.mul(c, &k.from_i64(m[i])))
        });
        self.ring.raw(terms.collect())
    }

    /// The value for generator i, with its exponent removed (`evaluate`) or
    /// 0 (`subs`).
    fn plug(&self, i: usize, a: &El, ring: &Arc<PolyRing>, drop: bool) -> PolyElem {
        let k = self.dom();
        let mut p = ring.zero();
        for (m, c) in self.d.iter() {
            let c = k.mul(c, &k.pow(a, m[i]));
            let mut n = m.clone();
            if drop {
                n.remove(i);
            } else {
                n[i] = 0;
            }
            if let Some(old) = p.d.get_mut(&n) {
                let sum = k.add(&c, old);
                if sum.truthy() {
                    *old = sum;
                } else {
                    p.d.remove(&n);
                }
            } else if c.truthy() {
                p.d.insert(n, c);
            }
        }
        p
    }

    /// `evaluate(x, a)` for the generator i.
    pub fn evaluate(&self, i: usize, a: &El) -> Value {
        if self.ring.ngens() == 1 {
            return Value::Ground(self.eval_univariate(a));
        }
        Value::Poly(self.plug(i, a, &self.ring.drop_gen(i), true))
    }

    fn eval_univariate(&self, a: &El) -> El {
        let k = self.dom();
        self.d
            .iter()
            .fold(k.zero(), |r, (m, c)| k.add(&r, &k.mul(c, &k.pow(a, m[0]))))
    }

    /// `subs(x, a)` for the generator i.
    pub fn subs(&self, i: usize, a: &El) -> PolyElem {
        if self.ring.ngens() == 1 {
            return self.ring.ground_new(self.eval_univariate(a));
        }
        self.plug(i, a, &self.ring, false)
    }

    /// `compose(replacements)`: polynomials for the generators.
    pub fn compose(&self, with: &[(usize, PolyElem)]) -> PolyElem {
        let mut out = self.ring.zero();
        for (m, c) in self.d.iter() {
            let (mut m, mut p) = (m.clone(), self.ring.one());
            for (i, g) in with {
                let n = std::mem::take(&mut m[*i]);
                if n != 0 {
                    p = p.mul(&g.pow(n));
                }
            }
            out = out.add(&p.mul_term(&m, c));
        }
        out
    }

    /// `coeff_wrt(x, deg)` for the generator i.
    pub fn coeff_wrt(&self, i: usize, deg: i64) -> PolyElem {
        let terms = self.d.iter().filter(|(m, _)| m[i] == deg).map(|(m, c)| {
            let mut m = m.clone();
            m[i] = 0;
            (m, c.clone())
        });
        self.ring.from_terms(terms)
    }

    /// `pdiv(g, x)` for the generator i. (As in SymPy, the quotient starts
    /// as the index of x.)
    pub fn pdiv(&self, g: &PolyElem, i: usize) -> (PolyElem, PolyElem) {
        let (df, dg) = (self.degree(i), g.degree(i));
        if dg < 0 {
            zero_division();
        }
        let start = self.dom().from_i64(i as i64);
        let (mut q, mut r, mut dr) = (self.ring.ground_new(start), self.clone(), df);
        if df < dg {
            return (q, r);
        }
        let mut n = df - dg + 1;
        let lc_g = g.coeff_wrt(i, dg);
        let xp = self.ring.gen_at(i);
        loop {
            let lc_r = r.coeff_wrt(i, dr);
            let xj = xp.pow(dr - dg);
            n -= 1;
            q = q.mul(&lc_g).add(&lc_r.mul(&xj));
            r = r.mul(&lc_g).sub(&g.mul(&lc_r).mul(&xj));
            dr = r.degree(i);
            if dr < dg {
                break;
            }
        }
        let c = lc_g.pow(n);
        (q.mul(&c), r.mul(&c))
    }

    /// `prem(g, x)` for the generator i.
    pub fn prem(&self, g: &PolyElem, i: usize) -> PolyElem {
        self.pdiv(g, i).1
    }

    /// `subresultants(g, x)`; `None` stands for the integers SymPy returns
    /// (`[0, 0]` or `[f, 1]`) if a polynomial is zero.
    pub fn subresultants(&self, g: &PolyElem, i: usize) -> Option<Vec<PolyElem>> {
        let (mut f, mut g) = (self.clone(), g.clone());
        if f.degree(i) < g.degree(i) {
            std::mem::swap(&mut f, &mut g);
        }
        if f.is_zero() || g.is_zero() {
            return None;
        }
        let mut m = g.degree(i);
        let mut d = f.degree(i) - m;
        let mut rs = vec![f.clone(), g.clone()];
        let mut h = f.prem(&g, i);
        if d % 2 == 0 {
            h = h.neg();
        }
        let mut lc = g.coeff_wrt(i, m);
        let mut c = lc.pow(d).neg();
        while !h.is_zero() {
            let e = h.degree(i);
            rs.push(h.clone());
            d = m - e;
            m = e;
            (f, g) = (g, h);
            let b = lc.neg().mul(&c.pow(d));
            h = f.prem(&g, i).exquo(&b);
            lc = g.coeff_wrt(i, m);
            c = if d > 1 {
                lc.neg().pow(d).exquo(&c.pow(d - 1))
            } else {
                lc.neg()
            };
        }
        Some(rs)
    }

    /// `symmetrize()`: the symmetric part in terms of the elementary
    /// symmetric polynomials, and the rest.
    pub fn symmetrize(&self) -> (PolyElem, PolyElem, Vec<PolyElem>) {
        let ring = &self.ring;
        let n = ring.ngens();
        let mut f = self.clone();
        if n == 0 {
            return (f, ring.zero(), vec![]);
        }
        let polys: Vec<PolyElem> = (1..=n).map(|i| ring.symmetric_poly(i)).collect();
        let mut powers: HashMap<(usize, i64), PolyElem> = HashMap::default();
        let mut symmetric = ring.zero();
        while !f.is_zero() {
            let mut best: Option<(i64, Monom, El)> = None;
            for (m, c) in f.terms(None) {
                if m.windows(2).all(|w| w[0] >= w[1]) {
                    let height = m
                        .iter()
                        .enumerate()
                        .map(|(i, e)| (n - i) as i64 * e)
                        .max()
                        .expect("n > 0");
                    if best.as_ref().is_none_or(|b| height > b.0) {
                        best = Some((height, m, c));
                    }
                }
            }
            let Some((_, m, c)) = best else { break };
            let e: Monom = (0..n)
                .map(|i| m[i] - m.get(i + 1).copied().unwrap_or(0))
                .collect();
            let mut product = ring.ground_new(c.clone());
            for (i, e) in e.iter().enumerate() {
                let p = powers.entry((i, *e)).or_insert_with(|| polys[i].pow(*e));
                product = product.mul(p);
            }
            symmetric = symmetric.add(&ring.term_new(e, c));
            f = f.sub(&product);
        }
        (symmetric, f, polys)
    }
}

/// The terms of a product while they add up: a dict whose keys are
/// monomials packed into one integer, so that they multiply by `+`.
struct Sums {
    ngens: usize,
    bits: u32,
    terms: Vec<(u128, El)>,
    /// Open addressing: 1 + positions in `terms`, or 0.
    table: Vec<u32>,
}

impl Sums {
    /// `None` if the exponents of a product of these (`times` as high
    /// again) do not fit.
    fn new(factors: &[&PolyElem], times: i64) -> Option<Sums> {
        let ngens = factors[0].ring.ngens();
        if ngens > 128 {
            return None;
        }
        let mut top = 1;
        for f in factors {
            let mut most = 0;
            for e in f.d.keys().flatten() {
                if *e < 0 {
                    return None;
                }
                most = most.max(*e);
            }
            top += most.checked_mul(times)?;
        }
        let bits = i64::BITS - top.leading_zeros();
        if bits as usize * ngens > 128 {
            return None;
        }
        Some(Sums {
            ngens,
            bits,
            terms: vec![],
            table: vec![0; 64],
        })
    }

    fn pack<'a>(&self, p: &'a PolyElem) -> Vec<(u128, &'a El)> {
        let one = |m: &Monom| m.iter().fold(0, |k, e| k << (self.bits % 128) | *e as u128);
        p.d.iter().map(|(m, c)| (one(m), c)).collect()
    }

    fn slot(&self, m: u128) -> usize {
        let h = (m as u64 ^ ((m >> 64) as u64).rotate_left(23)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let mask = self.table.len() - 1;
        let mut s = (h >> 32) as usize & mask;
        while self.table[s] != 0 && self.terms[self.table[s] as usize - 1].0 != m {
            s = (s + 1) & mask;
        }
        s
    }

    fn insert(&mut self, slot: usize, m: u128, c: El) {
        self.terms.push((m, c));
        self.table[slot] = u32::try_from(self.terms.len()).expect("fewer than 2**32 terms");
        if self.terms.len() * 2 > self.table.len() {
            self.table = vec![0; self.table.len() * 4];
            for i in 0..self.terms.len() {
                let s = self.slot(self.terms[i].0);
                self.table[s] = i as u32 + 1;
            }
        }
    }

    fn add_term(&mut self, k: &Dom, m: u128, c: El) {
        let s = self.slot(m);
        match self.table[s] {
            0 => self.insert(s, m, c),
            i => {
                let old = &mut self.terms[i as usize - 1].1;
                *old = k.add(old, &c);
            }
        }
    }

    fn add_product(&mut self, k: &Dom, m: u128, a: &El, b: &El) {
        self.add_term(k, m, k.mul(a, b));
    }

    /// The sums that are not 0, in the order they came up.
    fn finish(self, ring: &Arc<PolyRing>) -> PolyElem {
        let (n, bits) = (self.ngens as u32, self.bits);
        let mask = (1u128 << bits) - 1;
        let unpack = |m: u128| {
            (0..n)
                .rev()
                .map(|i| (m >> (i * bits) & mask) as i64)
                .collect()
        };
        ring.from_terms(self.terms.into_iter().map(|(m, c)| (unpack(m), c)))
    }
}

/// `_dict_reorder(rep, gens, new_gens)`: the monomials for the new
/// generators.
pub fn reorder<G: PartialEq>(monoms: &[&Monom], gens: &[G], new_gens: &[G]) -> Vec<Monom> {
    let at: Vec<Option<usize>> = new_gens
        .iter()
        .map(|g| gens.iter().position(|h| h == g))
        .collect();
    let out = monoms
        .iter()
        .map(|m| at.iter().map(|j| j.map_or(0, |j| m[j])).collect())
        .collect();
    for i in 0..gens.len() {
        if !at.contains(&Some(i)) && monoms.iter().any(|m| m[i] != 0) {
            raise(Kind::GeneratorsError, "unable to drop generators");
        }
    }
    out
}

/// `heugcd(f, g)`: the heuristic gcd in `ZZ[X]`.
pub fn heugcd(f: &PolyElem, g: &PolyElem) -> (PolyElem, PolyElem, PolyElem) {
    let (k, ring) = (&Dom::ZZ, &f.ring);
    if ring.order == Order::Lex
        && !f.is_zero()
        && !g.is_zero()
        && let Some([h, a, b]) = crate::heugcd::gcd_in_ring(&f.d, &g.d)
    {
        return (ring.raw(h), ring.raw(a), ring.raw(b));
    }
    let gcd = k.gcd(&f.content(), &g.content());
    let (f, g) = (f.quo_ground(&gcd), g.quo_ground(&gcd));
    let int = |e: El| e.as_int().clone();
    let mut x = et::heu_start(
        &int(f.max_norm()),
        &int(g.max_norm()),
        &int(f.lc()),
        &int(g.lc()),
    );
    let up = |h: PolyElem| h.mul_ground(&gcd);
    for _ in 0..et::HEU_GCD_MAX {
        let at = El::Int(x.clone());
        let parts = match (f.evaluate(0, &at), g.evaluate(0, &at)) {
            (Value::Ground(a), Value::Ground(b)) if a.truthy() && b.truthy() => {
                let (h, a, b) = k.cofactors(&a, &b);
                Some((Value::Ground(h), Value::Ground(a), Value::Ground(b)))
            }
            (Value::Poly(a), Value::Poly(b)) if !a.is_zero() && !b.is_zero() => {
                let (h, a, b) = heugcd(&a, &b);
                Some((Value::Poly(h), Value::Poly(a), Value::Poly(b)))
            }
            _ => None,
        };
        if let Some((h, cff, cfg)) = parts {
            let h = interpolate(h, &x, ring).primitive().1;
            let (a, r) = f.div(&h);
            if r.is_zero() {
                let (b, r) = g.div(&h);
                if r.is_zero() {
                    return (up(h), a, b);
                }
            }
            let cff = interpolate(cff, &x, ring);
            let (h, r) = f.div(&cff);
            if r.is_zero() {
                let (b, r) = g.div(&h);
                if r.is_zero() {
                    return (up(h), cff, b);
                }
            }
            let cfg = interpolate(cfg, &x, ring);
            let (h, r) = g.div(&cfg);
            if r.is_zero() {
                let (a, r) = f.div(&h);
                if r.is_zero() {
                    return (up(h), a, cfg);
                }
            }
        }
        x = et::heu_next(&x);
    }
    raise(Kind::HeuristicGCDFailed, "no luck")
}

/// `_gcd_interpolate(h, x, ring)`.
fn interpolate(h: Value, x: &Int, ring: &Arc<PolyRing>) -> PolyElem {
    let mut f = ring.zero();
    let mut i = 0;
    match h {
        Value::Ground(h) => {
            let mut h = h.as_int().clone();
            while !h.is_zero() {
                let g = crate::galoistools::gf_int(&h.py_mod(x).expect("x > 0"), x);
                h = (&h - &g).floor_div(x).expect("x > 0");
                if !g.is_zero() {
                    f.d.insert(vec![i], El::Int(g));
                }
                i += 1;
            }
        }
        Value::Poly(mut h) => {
            let xe = El::Int(x.clone());
            while !h.is_zero() {
                let g = h.trunc_ground(&xe);
                h = h.sub(&g).quo_ground(&xe);
                for (m, c) in g.d {
                    f.d.insert([&[i], &m[..]].concat(), c);
                }
                i += 1;
            }
        }
    }
    if Dom::ZZ.is_negative(&f.lc()) {
        f.neg()
    } else {
        f
    }
}

/// `catch` for conversions that may fail.
pub fn converted<T>(f: impl FnOnce() -> T) -> Option<T> {
    catch(&[Kind::CoercionFailed, Kind::GeneratorsError], f).ok()
}

/// The terms of a polynomial as a dict in SymPy's sense.
pub type TermDict = PyDict<Monom, El>;
