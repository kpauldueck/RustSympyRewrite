//! Factors over ZZ from the factors modulo a prime: Hensel's lemma and the
//! search for the products that divide.
//!
//! The lifted factors are the only monic ones modulo `p**l` that belong to
//! the given ones, so how they are found does not show. They are first
//! lifted as far as a machine word goes, which is enough for most
//! polynomials; what is found then counts if a bound for the coefficients
//! of its factors shows that it has none.

use rsympy_num::Int;

use crate::densetools::dup_primitive;
use crate::domain::Dom;
use crate::el::{Dup, El};
use crate::kernels::by_packing;
use crate::zp::{Zp, Zpoly, strip};

/// Polynomials modulo a power of a prime, from the leading coefficient
/// down.
trait Ring {
    type Poly: Clone;
    fn of(&self, f: &[Int]) -> Self::Poly;
    fn ints(&self, f: &Self::Poly) -> Vec<Int>;
    fn add(&self, f: &Self::Poly, g: &Self::Poly) -> Self::Poly;
    fn sub(&self, f: &Self::Poly, g: &Self::Poly) -> Self::Poly;
    fn mul(&self, f: &Self::Poly, g: &Self::Poly) -> Self::Poly;
    /// The division by a monic polynomial.
    fn div(&self, f: &Self::Poly, g: &Self::Poly) -> (Self::Poly, Self::Poly);
}

impl Ring for Zp {
    type Poly = Zpoly;
    fn of(&self, f: &[Int]) -> Zpoly {
        self.trunc(f)
    }
    fn ints(&self, f: &Zpoly) -> Vec<Int> {
        crate::zp::ints(f)
    }
    fn add(&self, f: &Zpoly, g: &Zpoly) -> Zpoly {
        self.add(f, g)
    }
    fn sub(&self, f: &Zpoly, g: &Zpoly) -> Zpoly {
        self.sub(f, g)
    }
    fn mul(&self, f: &Zpoly, g: &Zpoly) -> Zpoly {
        self.mul(f, g)
    }
    fn div(&self, f: &Zpoly, g: &Zpoly) -> (Zpoly, Zpoly) {
        let (q, r) = self.div(f, g);
        (strip(q), r)
    }
}

/// Arithmetic modulo a large number.
struct Large {
    m: Int,
    bits: u64,
}

impl Large {
    fn new(m: &Int) -> Large {
        Large {
            bits: m.bit_length(),
            m: m.clone(),
        }
    }

    fn reduce(&self, f: Vec<Int>) -> Vec<Int> {
        let mut f: Vec<Int> = f
            .into_iter()
            .map(|c| {
                if !c.is_negative() && c < self.m {
                    c
                } else {
                    c.py_mod(&self.m).expect("m > 1")
                }
            })
            .collect();
        let zeros = f.iter().take_while(|c| c.is_zero()).count();
        f.drain(..zeros);
        f
    }

    fn join(&self, f: &[Int], g: &[Int], op: impl Fn(&Int, &Int) -> Int) -> Vec<Int> {
        let n = f.len().max(g.len());
        let (a, b) = (n - f.len(), n - g.len());
        let at = |f: &[Int], d: usize, i: usize| if i < d { Int::ZERO } else { f[i - d].clone() };
        self.reduce((0..n).map(|i| op(&at(f, a, i), &at(g, b, i))).collect())
    }
}

impl Ring for Large {
    type Poly = Vec<Int>;
    fn of(&self, f: &[Int]) -> Vec<Int> {
        self.reduce(f.to_vec())
    }
    fn ints(&self, f: &Vec<Int>) -> Vec<Int> {
        f.clone()
    }
    fn add(&self, f: &Vec<Int>, g: &Vec<Int>) -> Vec<Int> {
        self.join(f, g, |a, b| a + b)
    }
    fn sub(&self, f: &Vec<Int>, g: &Vec<Int>) -> Vec<Int> {
        self.join(f, g, |a, b| a - b)
    }
    fn mul(&self, f: &Vec<Int>, g: &Vec<Int>) -> Vec<Int> {
        if f.is_empty() || g.is_empty() {
            return vec![];
        }
        let n = f.len().min(g.len());
        let bits = 2 * self.bits + u64::from(usize::BITS - n.leading_zeros());
        self.reduce(by_packing(f, g, bits))
    }
    fn div(&self, f: &Vec<Int>, g: &Vec<Int>) -> (Vec<Int>, Vec<Int>) {
        if f.len() < g.len() {
            return (vec![], f.clone());
        }
        let mut r = f.clone();
        let end = f.len() + 1 - g.len();
        for i in 0..end {
            let c = r[i].py_mod(&self.m).expect("m > 1");
            if !c.is_zero() {
                let minus = -&c;
                for (o, b) in r[i + 1..].iter_mut().zip(&g[1..]) {
                    o.add_in_place(&(&minus * b));
                }
            }
            r[i] = c;
        }
        let rest = r.split_off(end);
        (self.reduce(r), self.reduce(rest))
    }
}

/// A product of the factors, split in two halves `g*h` with `s*g + t*h = 1`.
enum Tree {
    Leaf(Vec<Int>),
    Node(Box<Node>),
}

struct Node {
    g: Vec<Int>,
    h: Vec<Int>,
    s: Vec<Int>,
    t: Vec<Int>,
    left: Tree,
    right: Tree,
}

/// The tree for monic factors modulo p, and their product.
fn tree(z: &Zp, factors: &[Zpoly]) -> (Tree, Zpoly) {
    if let [f] = factors {
        return (Tree::Leaf(crate::zp::ints(f)), f.clone());
    }
    let (a, b) = factors.split_at(factors.len() / 2);
    let ((left, g), (right, h)) = (tree(z, a), tree(z, b));
    let (s, t, _) = z.gcdex(&g, &h);
    let product = z.mul(&g, &h);
    let [g, h, s, t] = [g, h, s, t].map(|f| crate::zp::ints(&f));
    let node = Node {
        g,
        h,
        s,
        t,
        left,
        right,
    };
    (Tree::Node(Box::new(node)), product)
}

/// Lifts the factorization of the monic `f` from a modulus to a multiple of
/// it that divides its square. `last`: no other step follows.
fn step<R: Ring>(k: &R, tree: &mut Tree, f: &R::Poly, last: bool) {
    let node = match tree {
        Tree::Leaf(g) => {
            *g = k.ints(f);
            return;
        }
        Tree::Node(node) => &mut **node,
    };
    let [mut g, mut h, s, t] = [&node.g, &node.h, &node.s, &node.t].map(|f| k.of(f));
    let e = k.sub(f, &k.mul(&g, &h));
    let (q, r) = k.div(&k.mul(&s, &e), &h);
    g = k.add(&g, &k.add(&k.mul(&t, &e), &k.mul(&q, &g)));
    h = k.add(&h, &r);
    if !last {
        let b = k.add(&k.mul(&s, &g), &k.mul(&t, &h));
        let b = k.sub(&b, &k.of(&[Int::ONE]));
        let (c, d) = k.div(&k.mul(&s, &b), &h);
        node.s = k.ints(&k.sub(&s, &d));
        node.t = k.ints(&k.sub(&t, &k.add(&k.mul(&t, &b), &k.mul(&c, &g))));
    }
    step(k, &mut node.left, &g, last);
    step(k, &mut node.right, &h, last);
    (node.g, node.h) = (k.ints(&g), k.ints(&h));
}

/// The factorization of a polynomial modulo a power of a prime.
struct Lift<'a> {
    f: &'a [Int],
    tree: Tree,
    p: Int,
    /// The power.
    at: u64,
}

impl Lift<'_> {
    /// Goes on to `p**to`; `last` if no other step will follow.
    fn to(&mut self, to: u64, last: bool) {
        let mut stops = vec![to];
        while self.at > 0 && stops[stops.len() - 1] > 2 * self.at {
            stops.push(stops[stops.len() - 1].div_ceil(2));
        }
        while let Some(at) = stops.pop() {
            if at <= self.at {
                continue;
            }
            let last = last && stops.is_empty();
            let m = self.p.pow(at);
            let inv = crate::domain::zz_invert(&self.f[0], &m);
            if let Some(z) = Zp::new(&m) {
                let inv = inv.as_u64().expect("less than m");
                let f = z.mul_ground(&z.trunc(self.f), inv);
                step(&z, &mut self.tree, &f, last);
            } else {
                let k = Large::new(&m);
                let f: Vec<Int> = self.f.iter().map(|c| c * &inv).collect();
                step(&k, &mut self.tree, &k.reduce(f), last);
            }
            self.at = at;
        }
    }

    fn factors(&self) -> Vec<Vec<Int>> {
        fn walk(tree: &Tree, out: &mut Vec<Vec<Int>>) {
            match tree {
                Tree::Leaf(f) => out.push(f.clone()),
                Tree::Node(n) => {
                    walk(&n.left, out);
                    walk(&n.right, out);
                }
            }
        }
        let mut out = vec![];
        walk(&self.tree, &mut out);
        out
    }
}

/// The monic factors of `f` modulo `p**l` that are the given monic ones
/// modulo p.
pub fn lift(z: &Zp, f: &[Int], factors: &[Zpoly], l: u64) -> Vec<Vec<Int>> {
    let mut lift = Lift {
        f,
        tree: tree(z, factors).0,
        p: Int::from(z.p),
        at: if l == 1 { 0 } else { 1 },
    };
    lift.to(l, true);
    lift.factors()
}

/// Twice a bound for the coefficients of `lc(f)/lc(g)*g`, for factors `g`
/// of `f` of at most half its degree (Mignotte).
fn needed(f: &[Int]) -> Int {
    let e = (f.len() as u64 - 1) / 2;
    let middle = (0..e / 2).fold(Int::ONE, |b, i| {
        (b * Int::from(e - i)).div_exact(&Int::from(i + 1))
    });
    let square = f.iter().fold(Int::ZERO, |s, c| s + c * c);
    let norm = square.isqrt().expect("a sum of squares") + Int::ONE;
    Int::from(2) * middle * norm
}

/// The next k-subset of 0..n in lexicographic order.
fn next_subset(at: &mut [usize], n: usize) -> bool {
    let k = at.len();
    for i in (0..k).rev() {
        if at[i] < n - k + i {
            at[i] += 1;
            for j in i + 1..k {
                at[j] = at[j - 1] + 1;
            }
            return true;
        }
    }
    false
}

/// Products of the lifted factors.
enum Products {
    Word(Zp, Vec<Zpoly>),
    Large(Large, Vec<Vec<Int>>),
}

impl Products {
    fn new(m: &Int, factors: Vec<Vec<Int>>) -> Products {
        match Zp::new(m) {
            Some(z) => {
                let words = factors.iter().map(|f| z.trunc(f)).collect();
                Products::Word(z, words)
            }
            None => Products::Large(Large::new(m), factors),
        }
    }

    fn degree(&self, i: usize) -> usize {
        match self {
            Products::Word(_, f) => f[i].len() - 1,
            Products::Large(_, f) => f[i].len() - 1,
        }
    }

    /// `c` times the constant coefficients, from `-m/2` to `m/2`.
    fn constant(&self, c: &Int, which: &[usize]) -> Int {
        match self {
            Products::Word(z, f) => {
                let start = z.trunc(std::slice::from_ref(c));
                let r = which
                    .iter()
                    .fold(start.first().copied().unwrap_or(0), |r, &i| {
                        z.times(r, f[i][f[i].len() - 1])
                    });
                symmetric(r, z.p)
            }
            Products::Large(k, f) => {
                let r = which.iter().fold(c.clone(), |r, &i| {
                    (r * &f[i][f[i].len() - 1]).py_mod(&k.m).expect("m > 1")
                });
                let r = r.py_mod(&k.m).expect("m > 1");
                if &r + &r > k.m { r - &k.m } else { r }
            }
        }
    }

    fn product(&self, c: &Int, which: &[usize]) -> Vec<Int> {
        match self {
            Products::Word(z, f) => {
                let start = z.trunc(std::slice::from_ref(c));
                let h = which.iter().fold(start, |h, &i| z.mul(&h, &f[i]));
                h.into_iter().map(|c| symmetric(c, z.p)).collect()
            }
            Products::Large(k, f) => {
                let h = which.iter().fold(vec![c.clone()], |h, &i| k.mul(&h, &f[i]));
                let sym = |c: Int| if &c + &c > k.m { c - &k.m } else { c };
                k.reduce(h).into_iter().map(sym).collect()
            }
        }
    }
}

fn symmetric(c: u64, m: u64) -> Int {
    if c <= m / 2 {
        Int::from(c)
    } else {
        Int::from(c as i64 - m as i64)
    }
}

fn ints(f: &[El]) -> Vec<Int> {
    f.iter().map(|c| c.as_int().clone()).collect()
}

/// The factors of a primitive square-free `f`, in the order of
/// `dup_zz_zassenhaus`: by the number of factors modulo m they are made
/// of. Nothing, if m is too small to be sure.
fn search(f: &[El], all: &Products, m: &Int) -> Option<Vec<Dup>> {
    let k = &Dom::ZZ;
    let n = match all {
        Products::Word(_, f) => f.len(),
        Products::Large(_, f) => f.len(),
    };
    let sure = needed(&ints(f)) < *m;
    let proven = |g: &[El], parts: usize| sure || parts == 1 || needed(&ints(g)) < *m;
    let mut left: Vec<usize> = (0..n).collect();
    let (mut f, mut factors, mut s) = (f.to_vec(), vec![], 1);
    'sizes: while 2 * s <= left.len() {
        let mut at: Vec<usize> = (0..s).collect();
        let lc = f[0].as_int().clone();
        let end = &lc * f[f.len() - 1].as_int();
        loop {
            let chosen: Vec<usize> = at.iter().map(|&i| left[i]).collect();
            let degree: usize = chosen.iter().map(|&i| all.degree(i)).sum();
            let others = || -> Vec<usize> {
                let other = |i: &usize| !chosen.contains(i);
                left.iter().copied().filter(other).collect()
            };
            // the half of the smaller degree has the smaller coefficients
            let low = 2 * degree < f.len();
            let which = if low { chosen.clone() } else { others() };
            let c = all.constant(&lc, &which);
            let divides = if c.is_zero() {
                end.is_zero()
            } else {
                end.div_rem_trunc(&c).is_ok_and(|(_, r)| r.is_zero())
            };
            if divides {
                let g: Dup = all.product(&lc, &which).into_iter().map(El::Int).collect();
                let mut g = dup_primitive(&g, k).1;
                // (a leading coefficient over m/2 wraps around)
                if g.first()
                    .is_some_and(|c| k.is_negative(c) != lc.is_negative())
                {
                    g = crate::densearith::dup_neg(&g, k);
                }
                let (q, r) = crate::densearith::dup_div(&f, &g, k);
                if r.is_empty() && !g.is_empty() {
                    let (g, h) = if low { (g, q) } else { (q, g) };
                    if !proven(&g, s) {
                        return None;
                    }
                    left = others();
                    factors.push(dup_primitive(&g, k).1);
                    f = dup_primitive(&h, k).1;
                    continue 'sizes;
                }
            }
            if !next_subset(&mut at, left.len()) {
                break;
            }
        }
        s += 1;
    }
    if !proven(&f, left.len()) {
        return None;
    }
    factors.push(f);
    Some(factors)
}

/// The factors over ZZ of a primitive square-free `f` from its monic ones
/// modulo p. `irreducible` is asked before the numbers get large.
pub fn factors(
    f: &[El],
    z: &Zp,
    modular: &[Zpoly],
    irreducible: impl FnOnce() -> bool,
) -> Vec<Dup> {
    if modular.len() == 1 {
        return vec![f.to_vec()];
    }
    let c = ints(f);
    let (p, enough) = (Int::from(z.p), needed(&c));
    let mut lift = Lift {
        f: &c,
        tree: tree(z, modular).0,
        p: p.clone(),
        at: 1,
    };
    // the largest powers in a word, and the one that is always enough
    let (mut word, mut l, mut m) = (1, 1, p.clone());
    while m <= enough {
        m = &m * &p;
        l += 1;
    }
    let mut w = &p * &p;
    while Zp::new(&w).is_some() {
        w = &w * &p;
        word += 1;
    }
    if l > word && modular.len() <= 10 {
        lift.to(word, false);
        let m = p.pow(word);
        if let Some(found) = search(f, &Products::new(&m, lift.factors()), &m) {
            return found;
        }
    }
    if l > word && irreducible() {
        return vec![f.to_vec()];
    }
    lift.to(l, true);
    let all = Products::new(&m, lift.factors());
    search(f, &all, &m).expect("m is large enough")
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::densearith::dmp_expand;
    use crate::factortools::{dup_zz_factor, dup_zz_factor_sqf};
    use crate::kernels::tests::Dice;

    /// Products of random polynomials come apart, whatever the size of
    /// their coefficients, and what comes out does not come apart again.
    #[test]
    fn factors_of_products() {
        let k = &Dom::ZZ;
        let mut dice = Dice(0x0dd_ba11_c0de_f00d);
        for round in 0..600 {
            let parts = 1 + dice.below(4);
            let size = [2, 8, 40, 90][dice.below(4)];
            let len = [4, 8, 14][round % 3];
            let fs: Vec<Dup> = (0..parts)
                .map(|_| {
                    loop {
                        let f = dice.dmp(k, 0, len, size, 1);
                        if f.len() > 1 {
                            break f;
                        }
                    }
                })
                .collect();
            let f = dmp_expand(&fs, 0, k);
            let (c, found) = dup_zz_factor(&f);
            let mut all = vec![vec![c]];
            for (g, n) in &found {
                all.extend(std::iter::repeat_n(g.clone(), *n as usize));
                assert_eq!(dup_zz_factor_sqf(g).1, std::slice::from_ref(g), "{g:?}");
            }
            assert_eq!(dmp_expand(&all, 0, k), f);
            assert!(found.iter().map(|(_, n)| n).sum::<i64>() >= parts as i64);
        }
    }
}
