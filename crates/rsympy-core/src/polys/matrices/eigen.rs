//! `sympy/polys/matrices/eigen.py`: eigenvectors over a domain.
//!
//! An eigenvalue that is no element of the domain `K` is the generator `l`
//! of the field `K[l]/(minpoly)` (`FiniteExtension(minpoly)`), and the
//! elements of its eigenvectors are polynomials in `l` of a lower degree.

use rsympy_poly::densearith::{dup_mul, dup_rem, dup_sub};
use rsympy_poly::euclidtools::dup_invert;
use rsympy_poly::factortools::dup_factor_list;
use rsympy_poly::{Dom, El};

use super::DomainMatrix;

/// Eigenvectors for an eigenvalue in the domain.
pub struct Rational {
    pub value: El,
    pub multiplicity: i64,
    /// One in each row.
    pub vectors: DomainMatrix,
}

/// Eigenvectors for all the roots of one irreducible polynomial.
pub struct Algebraic {
    pub minpoly: Vec<El>,
    pub multiplicity: i64,
    /// Each element a polynomial in the eigenvalue.
    pub vectors: Vec<Vec<Vec<El>>>,
}

/// `dom_eigenvects(A)`.
pub fn dom_eigenvects(a: &DomainMatrix) -> (Vec<Rational>, Vec<Algebraic>) {
    let k = a.domain();
    let n = a.shape().0;
    let (_, factors) = dup_factor_list(&a.charpoly(), k);
    let (mut rational, mut algebraic) = (vec![], vec![]);
    for (base, multiplicity) in factors {
        if let [lead, last] = &base[..] {
            let value = k.truediv(&k.neg(last), lead);
            let shift = DomainMatrix::diag(&vec![value.clone(); n], k, None).to_dense();
            rational.push(Rational {
                value,
                multiplicity,
                vectors: a.minus(&shift).nullspace(true),
            });
        } else {
            algebraic.push(Algebraic {
                vectors: algebraic_nullspace(a, &base, k),
                minpoly: base,
                multiplicity,
            });
        }
    }
    (rational, algebraic)
}

/// The null space of `A - l` over `K[l]/(minpoly)`, a row for each vector,
/// with a 1 in the place of the free variable.
fn algebraic_nullspace(a: &DomainMatrix, minpoly: &[El], k: &Dom) -> Vec<Vec<Vec<El>>> {
    if !k.is_field() {
        crate::error::raise(
            crate::error::ErrorKind::DMNotAField,
            "Cannot normalize vectors over a non-field",
        );
    }
    let mul = |x: &[El], y: &[El]| dup_rem(&dup_mul(x, y, k), minpoly, k);
    let constant = |e: El| if e.truthy() { vec![e] } else { vec![] };
    let l = [k.one(), k.zero()];
    let mut m: Vec<Vec<Vec<El>>> = a
        .to_list()
        .into_iter()
        .map(|row| row.into_iter().map(constant).collect())
        .collect();
    for (i, row) in m.iter_mut().enumerate() {
        row[i] = dup_sub(&row[i], &l, k);
    }
    let n = m.len();
    let mut pivots: Vec<usize> = vec![];
    for j in 0..n {
        let i = pivots.len();
        let Some(p) = (i..n).find(|p| !m[*p][j].is_empty()) else {
            continue;
        };
        m.swap(i, p);
        let inv = dup_invert(&m[i][j], minpoly, k);
        let pivot: Vec<Vec<El>> = m[i].iter().map(|e| mul(e, &inv)).collect();
        for (r, row) in m.iter_mut().enumerate() {
            if r == i || row[j].is_empty() {
                continue;
            }
            let f = row[j].clone();
            for (e, p) in row.iter_mut().zip(&pivot) {
                *e = dup_sub(e, &mul(&f, p), k);
            }
        }
        m[i] = pivot;
        pivots.push(j);
    }
    (0..n)
        .filter(|j| !pivots.contains(j))
        .map(|j| {
            let mut v = vec![vec![]; n];
            v[j] = vec![k.one()];
            for (row, p) in m.iter().zip(&pivots) {
                v[*p] = dup_sub(&[], &row[j], k);
            }
            v
        })
        .collect()
}
