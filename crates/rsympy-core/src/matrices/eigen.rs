//! `sympy.matrices.eigen`: eigenvalues, and eigenvectors of matrices of
//! rational numbers. Eigenvectors over other domains, and those for irrational
//! eigenvalues (which SymPy finds over an extension of QQ), are not ported.

use rsympy_num::Rational;
use rsympy_poly::{Dom, El};

use super::{Mat, reductions};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::polys::Poly;
use crate::polys::constructor::construct_domain;
use crate::polys::options::Options;
use crate::polys::polyroots::{RootsOptions, multiple, roots_expr, roots_list};
use crate::py::PyDict;
use crate::univariate::rational_roots;

/// The entries of a square matrix over ZZ or QQ.
fn rationals(m: &Mat, what: &str) -> Vec<Vec<Rational>> {
    let entry = |i: usize, j: usize| match m.get(i, j).as_rational() {
        Some(r) => r,
        None => not_ported(format!("{what} of a matrix that is not rational")),
    };
    let row = |i: usize| (0..m.cols()).map(|j| entry(i, j)).collect();
    (0..m.rows()).map(row).collect()
}

/// `M.charpoly()`: the coefficients of `det(l - M)`, the constant term
/// first (by Faddeev and LeVerrier; the polynomial is the same).
fn charpoly(a: &[Vec<Rational>]) -> Vec<Rational> {
    let n = a.len();
    let zero = || Rational::from(0);
    let mut coeffs = vec![Rational::from(1)];
    let mut m = vec![vec![zero(); n]; n];
    for k in 1..=n {
        // M = A*M + c*I, c the last coefficient
        let mut next = vec![vec![zero(); n]; n];
        for (i, row) in a.iter().enumerate() {
            for (t, x) in row.iter().enumerate().filter(|(_, x)| !x.is_zero()) {
                for j in 0..n {
                    next[i][j] = &next[i][j] + &(x * &m[t][j]);
                }
            }
            next[i][i] = &next[i][i] + coeffs.last().expect("one");
        }
        m = next;
        // c = -trace(A*M)/k
        let mut trace = zero();
        for (i, row) in a.iter().enumerate() {
            for (j, x) in row.iter().enumerate() {
                trace = &trace + &(x * &m[j][i]);
            }
        }
        let k = Rational::from(k as i64);
        coeffs.push(-trace.div(&k).expect("not zero"));
    }
    coeffs.reverse();
    coeffs
}

/// `M.eigenvals(multiple=False)`: `_eigenvals_dict`, and for each block the
/// list `_eigenvals_list` makes.
fn eigenvals_of_blocks(m: &Mat) -> Vec<PyDict<Expr, i64>> {
    if m.is_empty() {
        return vec![];
    }
    if !m.is_square() {
        raise(
            ErrorKind::NonSquareMatrixError,
            "the matrix must be a square matrix.",
        );
    }
    if m.flat().iter().any(|x| x.as_rational().is_none()) {
        return eigenvals_over_domains(m);
    }
    let entries = rationals(m, "eigenvals");
    let blocks = m.strongly_connected_components();
    let eigenvals = |b: Vec<usize>| {
        // Fast path for a 1x1 block:
        if let [i] = b[..] {
            return [(m.get(i, i), 1)].into_iter().collect();
        }
        let row = |i: &usize| b.iter().map(|j| entries[*i][*j].clone()).collect();
        let block: Vec<Vec<Rational>> = b.iter().map(row).collect();
        let coeffs: Vec<Expr> = charpoly(&block)
            .into_iter()
            .rev()
            .map(|r| Expr::from_rational(&r))
            .collect();
        let eigs = roots_list(&coeffs, &RootsOptions::default());
        if eigs.iter().map(|(_, n)| *n).sum::<i64>() != b.len() as i64 {
            not_ported("eigenvals: charpoly.all_roots()");
        }
        eigs
    };
    blocks.into_iter().map(eigenvals).collect()
}

/// `ddm_berk(M, K)`: the coefficients of `det(l - M)`, the first one 1, by
/// the algorithm of Berkowitz. (`sdm_berk`, for matrices with many zeros,
/// does the same without the zeros.)
fn ddm_berk(m: &[Vec<El>], k: &Dom) -> Vec<El> {
    let n = m.len();
    if n == 0 {
        return vec![k.one()];
    }
    let minus_a = k.neg(&m[0][0]);
    if n == 1 {
        return vec![k.one(), minus_a];
    }
    let dot = |x: &[El], y: &[El]| {
        let terms = (x.iter().zip(y))
            .filter(|(p, q)| !k.is_zero(p) && !k.is_zero(q))
            .map(|(p, q)| k.mul(p, q));
        terms.fold(k.zero(), |sum, t| k.add(&sum, &t))
    };
    let r = &m[0][1..];
    let a: Vec<Vec<El>> = m[1..].iter().map(|row| row[1..].to_vec()).collect();
    let q = ddm_berk(&a, k);
    // the first column of the Toeplitz matrix
    let mut t = vec![k.one(), minus_a];
    let mut anc: Vec<El> = m[1..].iter().map(|row| row[0].clone()).collect();
    for i in 2..=n {
        if i > 2 {
            anc = a.iter().map(|row| dot(row, &anc)).collect();
        }
        t.push(k.neg(&dot(r, &anc)));
    }
    let at = |i: usize| {
        let row: Vec<El> = (0..n)
            .map(|j| if j <= i { t[i - j].clone() } else { k.zero() })
            .collect();
        dot(&row, &q)
    };
    (0..=n).map(at).collect()
}

/// `block.charpoly()`, over the domain that holds the entries.
fn charpoly_over_domain(block: &Mat) -> Poly {
    let n = block.rows();
    let flat = block.flat();
    let options = Options::default();
    let given: Vec<Expr> = (flat.iter().filter(|x| !x.is_cls(C::Zero)).cloned()).collect();
    let (k, elements) = construct_domain(&given, &options);
    if matches!(k, Dom::RR(_) | Dom::CC(_)) {
        not_ported("charpoly over an inexact domain");
    }
    let mut elements = elements.into_iter();
    let mut at = |x: &Expr| match x.is_cls(C::Zero) {
        true => k.zero(),
        false => elements.next().expect("one for each"),
    };
    let flat: Vec<El> = flat.iter().map(&mut at).collect();
    let rows: Vec<Vec<El>> = flat.chunks(n).map(<[El]>::to_vec).collect();
    let x = crate::symbol::dummy(Some("lambda"), &[]);
    let p = Poly::from_list(ddm_berk(&rows, &k), &k, &Options::with_gens(&[x]));
    Poly { pure: true, ..p }
}

/// [`eigenvals_of_blocks`] for entries that are not all rational.
fn eigenvals_over_domains(m: &Mat) -> Vec<PyDict<Expr, i64>> {
    let floats = m.flat().iter().any(|x| x.has_cls(C::Float));
    if floats {
        not_ported("eigenvals of a matrix with Floats");
    }
    let eigenvals = |b: Vec<usize>| {
        let block = m.extract(&b, &b);
        let p = charpoly_over_domain(&block);
        let k = p.dom().clone();
        let eigs = roots_expr(p, &RootsOptions::default());
        if eigs.iter().map(|(_, n)| *n).sum::<i64>() != b.len() as i64 {
            if !matches!(k, Dom::Poly(_) | Dom::Frac(_) | Dom::EX(_)) {
                not_ported("eigenvals: charpoly.all_roots()");
            }
            raise(
                ErrorKind::MatrixError,
                "It is not always possible to express the eigenvalues of a matrix of size \
                 5x5 or higher in radicals.",
            );
        }
        eigs
    };
    let blocks = m.strongly_connected_components();
    blocks.into_iter().map(eigenvals).collect()
}

impl Mat {
    /// `self.eigenvals()`.
    pub fn eigenvals(&self) -> PyDict<Expr, i64> {
        let mut all_eigs: PyDict<Expr, i64> = PyDict::new();
        for eigs in eigenvals_of_blocks(self) {
            for (k, v) in eigs.iter() {
                let n = all_eigs.get(k).copied().unwrap_or(0);
                all_eigs.insert(k.clone(), n + v);
            }
        }
        all_eigs
    }

    /// `self.eigenvals(multiple=True)`.
    pub fn eigenvals_list(&self) -> Vec<Expr> {
        let blocks = eigenvals_of_blocks(self);
        blocks.iter().flat_map(multiple).collect()
    }

    /// `self.eigenvects()`: (eigenvalue, multiplicity, eigenvectors), by
    /// `_eigenvects_DOM`.
    pub fn eigenvects(&self) -> Vec<(Expr, i64, Vec<Mat>)> {
        if !self.is_square() {
            not_ported("eigenvects of a matrix that is not square");
        }
        let coeffs = charpoly(&rationals(self, "eigenvects"));
        let Some(roots) = rational_roots(&coeffs) else {
            not_ported("eigenvects for irrational eigenvalues");
        };
        let mut eigenvals: Vec<(Expr, i64)> = roots
            .into_iter()
            .map(|(r, n)| (Expr::from_rational(&r), n as i64))
            .collect();
        crate::compare::py_sort_by(&mut eigenvals, |a, b| {
            let key = |e: &Expr| crate::compare::default_sort_key(e, None);
            crate::compare::key_lt(&key(&a.0), &key(&b.0))
        });
        let eigenspace = |val: &Expr| {
            let mut m = self.clone();
            for i in 0..m.rows() {
                m.set(i, i, crate::ops::sub(&m.get(i, i), val));
            }
            m.nullspace(reductions::ISZERO)
        };
        let vects = |(val, n): (Expr, i64)| {
            let v = eigenspace(&val);
            (val, n, v)
        };
        eigenvals.into_iter().map(vects).collect()
    }
}
