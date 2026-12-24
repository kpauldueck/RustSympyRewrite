//! `sympy.polys.fglmtools`: a Groebner basis of a zero-dimensional ideal
//! converted from one monomial order to another.

use std::sync::Arc;

use crate::el::El;
use crate::error::{Kind, raise};
use crate::monomials::*;
use crate::orderings::Order;
use crate::rings::{PolyElem, PolyRing};
use crate::domain::Dom;

type Matrix = Vec<Vec<El>>;

/// `_incr_k(m, k)`.
fn incr_k(m: &[i64], k: usize) -> Monom {
    let mut m = m.to_vec();
    m[k] += 1;
    m
}

/// `matrix_fglm(F, ring, O_to)`: the reduced Groebner basis `f` of a
/// zero-dimensional ideal for the order `to`.
pub fn matrix_fglm(f: &[PolyElem], ring: &Arc<PolyRing>, to: &Order) -> Vec<PolyElem> {
    let k = &ring.domain;
    let ngens = ring.ngens();
    let ring_to = PolyRing::new(ring.symbols.clone(), k.clone(), to.clone());
    let old_basis = basis(f, ring);
    let n = old_basis.len();
    let m = representing_matrices(&old_basis, f, ring);
    // V contains the normalforms (wrt O_from) of S
    let mut s = vec![ring.zero_monom()];
    let mut v = vec![unit(0, n, k)];
    let mut g: Vec<PolyElem> = Vec::new();
    // (i, j) corresponds to x_i * S[j]
    let sort = |l: &mut Vec<(usize, usize)>, s: &[Monom]| {
        l.sort_by(|a, b| to.cmp(&incr_k(&s[b.1], b.0), &incr_k(&s[a.1], a.0)));
    };
    let mut l: Vec<(usize, usize)> = (0..ngens).map(|i| (i, 0)).collect();
    sort(&mut l, &s);
    let mut p: Matrix = (0..n).map(|i| unit(i, n, k)).collect();
    while let Some(t) = l.pop() {
        let own = s.len();
        let w = matrix_mul(&m[t.0], &v[t.1], k);
        let lambda = matrix_mul(&p, &w, k);
        let monom = incr_k(&s[t.1], t.0);
        if lambda[own.min(n)..].iter().all(|c| !c.truthy()) {
            // there is a linear combination of v by V
            let lt = ring.term_new(monom, k.one());
            let rest = ring.from_terms(s.iter().cloned().zip(lambda));
            let h = lt.sub(&rest).set_ring(&ring_to);
            if !h.is_zero() {
                g.push(h);
            }
        } else {
            // v is linearly independent from V
            update(own, &lambda, &mut p, k);
            s.push(monom);
            v.push(w);
            l.extend((0..ngens).map(|i| (i, own)));
            sort(&mut l, &s);
        }
        l.retain(|(i, j)| {
            let m = incr_k(&s[*j], *i);
            g.iter().all(|g| !monomial_divides(&g.lm(), &m))
        });
    }
    let mut g: Vec<PolyElem> = g.iter().map(PolyElem::monic).collect();
    g.sort_by(|a, b| to.cmp(&b.lm(), &a.lm()));
    g
}

/// The i-th unit vector.
fn unit(i: usize, n: usize, k: &Dom) -> Vec<El> {
    let mut v = vec![k.zero(); n];
    v[i] = k.one();
    v
}

/// `_matrix_mul(M, v)`.
fn matrix_mul(m: &Matrix, v: &[El], k: &Dom) -> Vec<El> {
    let dot = |row: &Vec<El>| {
        let products = row.iter().zip(v).map(|(a, b)| k.mul(a, b));
        products.fold(k.zero(), |s, c| k.add(&s, &c))
    };
    m.iter().map(dot).collect()
}

/// `_update(s, _lambda, P)`: `P` such that `P*v` is the unit vector `s`.
fn update(s: usize, lambda: &[El], p: &mut Matrix, k: &Dom) {
    let at = (s..lambda.len())
        .find(|j| lambda[*j].truthy())
        .expect("a linearly independent vector");
    let pivot = p[at].clone();
    for (r, row) in p.iter_mut().enumerate().filter(|(r, _)| *r != at) {
        for (c, d) in row.iter_mut().zip(&pivot) {
            *c = k.sub(c, &k.truediv(&k.mul(d, &lambda[r]), &lambda[at]));
        }
    }
    p[at] = pivot.iter().map(|c| k.truediv(c, &lambda[at])).collect();
    p.swap(at, s);
}

/// `_representing_matrices(basis, G, ring)`: the matrices of the linear maps
/// `m -> x_i*m`.
pub fn representing_matrices(
    basis: &[Monom],
    g: &[PolyElem],
    ring: &Arc<PolyRing>,
) -> Vec<Matrix> {
    let k = &ring.domain;
    let matrix = |i: usize| {
        let mut m = vec![vec![k.zero(); basis.len()]; basis.len()];
        for (column, v) in basis.iter().enumerate() {
            let r = ring.term_new(incr_k(v, i), k.one()).rem(g);
            for (monom, c) in r.d.iter() {
                let Some(row) = basis.iter().position(|b| b == monom) else {
                    raise(Kind::ValueError, format!("{monom:?} is not in list"));
                };
                m[row][column] = c.clone();
            }
        }
        m
    };
    (0..ring.ngens()).map(matrix).collect()
}

/// `_basis(G, ring)`: the monomials that no leading monomial of `G`
/// divides, a basis of `K[X_1, ..., X_n]/(G)`.
fn basis(g: &[PolyElem], ring: &Arc<PolyRing>) -> Vec<Monom> {
    let leading: Vec<Monom> = g.iter().map(PolyElem::lm).collect();
    let mut candidates = vec![ring.zero_monom()];
    let mut basis: Vec<Monom> = Vec::new();
    while let Some(t) = candidates.pop() {
        let new = (0..ring.ngens()).map(|k| incr_k(&t, k));
        candidates.extend(new.filter(|m| !leading.iter().any(|l| monomial_divides(l, m))));
        candidates.sort_by(|a, b| ring.order.cmp(b, a));
        // (SymPy meets a monomial several times, and drops it at the end)
        candidates.dedup();
        if !basis.contains(&t) {
            basis.push(t);
        }
    }
    basis.sort_by(|a, b| ring.order.cmp(a, b));
    basis
}
