//! `matrices/eigen.py`: eigenvalues, eigenvectors, diagonal and Jordan
//! forms, definiteness and singular values.

use super::determinant::find_reasonable_pivot;
use super::reductions::{ISZERO, SIMPLIFY, has_float};
use super::{Dom, Mat, MatClass, domains, non_square, simp, special};
use crate::assume::{fuzzy_and, fuzzy_or};
use crate::compare::{default_sort_key, key_eq, key_lt, py_sort_by, py_sort_by_reverse};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{minmax, misc};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::polys::matrices::eigen::{dom_eigenvects, dom_eigenvects_to_sympy};
use crate::polys::poly::Poly;
use crate::polys::polyroots::{RootsOptions, multiple, preprocess_roots, roots};
use crate::py::PyDict;

/// The keyword arguments of `eigenvals` and `eigenvects`.
#[derive(Clone)]
pub struct EigenOptions<'a> {
    pub error_when_incomplete: bool,
    /// The default is False for `eigenvals`, and for `eigenvects` something
    /// between True and False: `None`.
    pub simplify: Option<bool>,
    /// A function given as `simplify`.
    pub simpfunc: Option<&'a dyn Fn(&Expr) -> Expr>,
    pub rational: bool,
    pub roots: RootsOptions<'a>,
}

impl Default for EigenOptions<'_> {
    fn default() -> Self {
        EigenOptions {
            error_when_incomplete: true,
            simplify: None,
            simpfunc: None,
            rational: false,
            roots: RootsOptions::default(),
        }
    }
}

/// `(eigenvalue, multiplicity, basis)`.
pub type Eigenvects = Vec<(Expr, i64, Vec<Mat>)>;

const ERROR_MESSAGE: &str = "It is not always possible to express the eigenvalues of a matrix of \
     size 5x5 or higher in radicals. We have CRootOf, but domains other than the rationals are \
     not currently supported. If there are no symbols in the matrix, it should still be \
     possible to compute numeric approximations of the eigenvalues using M.evalf().eigenvals() \
     or M.charpoly().nroots().";

fn sqrt(e: &Expr) -> Expr {
    misc::sqrt(e, None)
}

/// Sorts by `default_sort_key` of the value and then of the multiplicity:
/// the order of `(value, multiplicity, ...)` tuples.
fn sort_pairs<T>(v: &mut [(Expr, i64, T)]) {
    py_sort_by(v, |a, b| {
        let (x, y) = (default_sort_key(&a.0, None), default_sort_key(&b.0, None));
        key_lt(&x, &y) || key_eq(&x, &y) && a.1 < b.1
    });
}

/// `sorted(v, key=default_sort_key)`.
fn sorted_values(v: impl IntoIterator<Item = Expr>) -> Vec<Expr> {
    let mut v: Vec<Expr> = v.into_iter().collect();
    crate::compare::sorted_default(&mut v);
    v
}

/// `charpoly.all_roots(...)` as far as it decides anything here: no root in
/// radicals is missing from `roots`, so the rest are `CRootOf`s, or the
/// domain is not supported and there is a `NotImplementedError` (`None`).
fn all_roots(p: &Poly) -> Option<std::convert::Infallible> {
    use rsympy_poly::Dom as K;
    if matches!(p.dom(), K::Alg(_) | K::ZZI | K::QQI) {
        not_ported("Poly.all_roots over an algebraic field");
    }
    let p = if p.dom().is_exact() {
        p.clone()
    } else {
        p.to_exact()
    };
    let (_, q) = preprocess_roots(&p);
    if q.dom().is_zz() {
        not_ported("CRootOf");
    }
    None
}

impl Mat {
    /// `M._rep.domain in (ZZ, QQ)`.
    fn over_rationals(&self) -> bool {
        self.rep.dom() != Dom::EXRAW
    }

    /// Whether SymPy hands the matrix to mpmath.
    fn is_numeric(&self) -> bool {
        !self.over_rationals() && has_float_inside(self) && self.flat().iter().all(Expr::is_number)
    }

    /// The eigenvalues of each strongly connected block, as `add` gets them.
    fn block_eigenvals(
        &self,
        o: &EigenOptions,
        as_list: bool,
        add: &mut dyn FnMut(PyDict<Expr, i64>),
    ) {
        for b in self.strongly_connected_components() {
            if self.over_rationals() && b.len() == 1 {
                let mut one = PyDict::new();
                one.insert(self.get(b[0], b[0]), 1);
                add(one);
                continue;
            }
            let block = self.extract(&b, &b);
            let charpoly = block.charpoly(&crate::symbol::symbol("lambda"), o.simpfunc);
            let opts = RootsOptions {
                multiple: as_list,
                ..o.roots.clone()
            };
            let mut eigs = roots(&charpoly.expr(), &[], &opts);
            if eigs.values().sum::<i64>() != block.rows() as i64 {
                let None = all_roots(&charpoly);
                if o.error_when_incomplete {
                    raise(ErrorKind::MatrixError, ERROR_MESSAGE);
                }
                eigs = PyDict::new();
            }
            add(eigs);
        }
    }

    /// What `eigenvals` does before anything else; `None` if there are none.
    fn eigenvals_input(&self, o: &EigenOptions) -> Option<()> {
        if self.is_empty() {
            return None;
        }
        if !self.is_square() {
            raise(
                ErrorKind::NonSquareMatrixError,
                format!(
                    "{} must be a square matrix.",
                    crate::printing::str::sstr(&self.to_expr())
                ),
            );
        }
        if o.rational && has_float_inside(self) && !self.is_numeric() {
            not_ported("nsimplify");
        }
        Some(())
    }

    fn eigen_simplify(o: &EigenOptions) -> Option<impl Fn(&Expr) -> Expr> {
        let f = o.simpfunc;
        (o.simplify == Some(true) || f.is_some()).then_some(move |e: &Expr| match f {
            Some(f) => f(e),
            None => simp::simplify(e),
        })
    }

    /// `self.eigenvals(**o)`: each eigenvalue with its multiplicity.
    pub fn eigenvals(&self, o: &EigenOptions) -> PyDict<Expr, i64> {
        let mut all: PyDict<Expr, i64> = PyDict::new();
        if self.eigenvals_input(o).is_none() {
            return all;
        }
        let count = |all: &mut PyDict<Expr, i64>, k: &Expr, v: i64| {
            *all.setdefault_with(k.clone(), || 0) += v;
        };
        if self.is_numeric() {
            for x in super::numeric::eigenvals(self) {
                count(&mut all, &x, 1);
            }
            return all;
        }
        self.block_eigenvals(o, false, &mut |eigs| {
            for (k, v) in eigs.iter() {
                count(&mut all, k, *v);
            }
        });
        match Mat::eigen_simplify(o) {
            Some(f) => {
                let mut out = PyDict::new();
                for (k, v) in all.iter() {
                    out.insert(f(k), *v);
                }
                out
            }
            None => all,
        }
    }

    /// `self.eigenvals(multiple=True, **o)`.
    pub fn eigenvals_list(&self, o: &EigenOptions) -> Vec<Expr> {
        let mut all = Vec::new();
        if self.eigenvals_input(o).is_none() {
            return all;
        }
        if self.is_numeric() {
            return super::numeric::eigenvals(self);
        }
        self.block_eigenvals(o, true, &mut |eigs| all.extend(multiple(&eigs)));
        match Mat::eigen_simplify(o) {
            Some(f) => all.iter().map(f).collect(),
            None => all,
        }
    }

    /// `M - M.eye(M.rows)*x`.
    fn minus_scalar(&self, x: &Expr) -> Mat {
        self.sub(&special::eye(self.cls, self.rows(), self.rows()).scalar_mul(x))
    }

    /// `_eigenspace(M, eigenval)`.
    fn eigenspace(&self, eigenval: &Expr) -> Vec<Mat> {
        // (with `simplify` SymPy asks once more, and gets the same)
        let v = self.minus_scalar(eigenval).nullspace(ISZERO, SIMPLIFY);
        if v.is_empty() {
            raise(
                ErrorKind::NotImplementedError,
                format!(
                    "Can't evaluate eigenvector for eigenvalue {}",
                    crate::printing::str::sstr(eigenval)
                ),
            );
        }
        v
    }

    /// `_eigenvects_DOM(M)`.
    fn eigenvects_dom(&self) -> Option<Eigenvects> {
        let dm = self.domain_matrix(false, &domains::algebraic_options());
        if dm.domain().is_ex() {
            return None;
        }
        let l = crate::symbol::dummy(Some("lambda"), &[]);
        let (rational, algebraic) = dom_eigenvects(&dm.to_dense(), &l);
        let found = dom_eigenvects_to_sympy(&rational, &algebraic, &RootsOptions::default());
        let mut v: Eigenvects = found
            .into_iter()
            .map(|(value, multiplicity, vects)| {
                let col = |v: Vec<Expr>| Mat::new(self.cls, v.len(), 1, v);
                (value, multiplicity, vects.into_iter().map(col).collect())
            })
            .collect();
        py_sort_by(&mut v, |a, b| {
            key_lt(&default_sort_key(&a.0, None), &default_sort_key(&b.0, None))
        });
        Some(v)
    }

    /// `self.eigenvects(**o)`.
    pub fn eigenvects(&self, o: &EigenOptions) -> Eigenvects {
        if has_float_inside(self) {
            if self.flat().iter().all(Expr::is_number) {
                return super::numeric::eigenvects(self);
            }
            not_ported("nsimplify");
        }
        let ret = self.eigenvects_dom().unwrap_or_else(|| {
            let o = EigenOptions {
                rational: false,
                simplify: None,
                simpfunc: None,
                ..o.clone()
            };
            let mut v: Vec<(Expr, i64, ())> = self
                .eigenvals(&o)
                .iter()
                .map(|(k, n)| (k.clone(), *n, ()))
                .collect();
            sort_pairs(&mut v);
            v.into_iter()
                .map(|(val, n, ())| {
                    let vects = self.eigenspace(&val);
                    (val, n, vects)
                })
                .collect()
        });
        let Some(f) = Mat::eigen_simplify(o) else {
            return ret;
        };
        let clean = |v: Mat| {
            let g = crate::polys::polytools::gcd_or_lcm_list(
                &v.flat(),
                &crate::polys::options::Options::default(),
                true,
                true,
            );
            v.scalar_div(&g.0.as_expr()).applyfunc(&mut |e| f(e))
        };
        ret.into_iter()
            .map(|(val, n, es)| (val, n, es.into_iter().map(clean).collect()))
            .collect()
    }

    /// `self.left_eigenvects(**o)`.
    pub fn left_eigenvects(&self, o: &EigenOptions) -> Eigenvects {
        let v = self.transpose().eigenvects(o);
        v.into_iter()
            .map(|(val, n, es)| (val, n, es.iter().map(Mat::transpose).collect()))
            .collect()
    }

    /// `_is_diagonalizable_with_eigen(M, reals_only)`.
    fn is_diagonalizable_with_eigen(&self, reals_only: bool) -> (bool, Eigenvects) {
        if !self.is_square() {
            return (false, Vec::new());
        }
        let eigenvecs = self.eigenvects(&EigenOptions {
            simplify: Some(true),
            ..EigenOptions::default()
        });
        let ok = eigenvecs.iter().all(|(val, n, basis)| {
            !(reals_only && val.is_real() != Some(true)) && *n == basis.len() as i64
        });
        (ok, eigenvecs)
    }

    /// `self.is_diagonalizable(reals_only)`.
    pub fn is_diagonalizable(&self, reals_only: bool) -> bool {
        if !self.is_square() {
            return false;
        }
        let all =
            |f: &dyn Fn(&Expr) -> Option<bool>| self.flat().iter().all(|e| f(e) == Some(true));
        if all(&Expr::is_real) && self.is_symmetric(true) {
            return true;
        }
        if all(&Expr::is_complex) && self.is_hermitian() == Some(true) {
            return true;
        }
        self.is_diagonalizable_with_eigen(reals_only).0
    }

    /// `self.diagonalize(reals_only, sort, normalize)`.
    pub fn diagonalize(&self, reals_only: bool, sort: bool, normalize: bool) -> (Mat, Mat) {
        if !self.is_square() {
            non_square();
        }
        let (ok, mut eigenvecs) = self.is_diagonalizable_with_eigen(reals_only);
        if !ok {
            raise(ErrorKind::MatrixError, "Matrix is not diagonalizable");
        }
        if sort {
            sort_pairs(&mut eigenvecs);
        }
        let mut diag = Vec::new();
        let mut p_cols = Vec::new();
        for (val, n, basis) in eigenvecs {
            diag.extend((0..n).map(|_| val.clone()));
            p_cols.extend(basis);
        }
        if normalize {
            for v in &mut p_cols {
                *v = v.scalar_div(&v.norm(super::properties::Ord::None));
            }
        }
        (Mat::hstack(self.cls, &p_cols), diag_of(self.cls, &diag))
    }

    /// `self.singular_values()`.
    pub fn singular_values(&self) -> Vec<Expr> {
        let h = self.adjoint();
        let square = if self.rows() >= self.cols() {
            h.matmul(self)
        } else {
            self.matmul(&h)
        };
        let mut vals = Vec::new();
        for (k, n) in square.eigenvals(&EigenOptions::default()).iter() {
            vals.extend((0..*n).map(|_| sqrt(k)));
        }
        while vals.len() < self.cols() {
            vals.push(s::zero());
        }
        py_sort_by_reverse(&mut vals, |a, b| {
            key_lt(&default_sort_key(a, None), &default_sort_key(b, None))
        });
        vals
    }

    /// `self.singular_value_decomposition()`: `U, S, V`.
    pub fn singular_value_decomposition(&self) -> (Mat, Mat, Mat) {
        let h = self.adjoint();
        let tall = self.rows() >= self.cols();
        let square = if tall {
            h.matmul(self)
        } else {
            self.matmul(&h)
        };
        let (v, d) = square.diagonalize(false, false, false);
        let n = d.rows();
        let ranked: Vec<usize> = (0..n)
            .filter(|i| d.get(*i, *i).is_zero() != Some(true))
            .collect();
        let v = v.extract(&(0..n).collect::<Vec<_>>(), &ranked);
        let roots: Vec<Mat> = (ranked.iter())
            .map(|i| Mat::new(d.cls, 1, 1, vec![sqrt(&d.get(*i, *i))]))
            .collect();
        let d = super::special::block_diag(d.cls, &roots);
        let (v, _) = v.qr(true);
        let left = if tall { self } else { &h };
        let u = left.matmul(&v).matmul(&d.inv(None, false));
        if tall { (u, d, v) } else { (v, d, u) }
    }

    /// `self.condition_number()`.
    pub fn condition_number(&self) -> Expr {
        if self.is_empty() {
            return s::zero();
        }
        let v = self.singular_values();
        ops::div(&minmax::max(v.clone()), &minmax::min(v))
    }

    // ----- Householder -----

    /// `_bidiagonal_decmp_hholder(M)`; the outer matrices are only made if
    /// they are wanted (`_eval_bidiag_hholder`).
    fn bidiagonal_hholder(&self, outer: bool) -> (Mat, Mat, Mat) {
        let (m, n) = self.shape();
        let mut a = self.as_mutable();
        let cls = a.cls;
        let eye = |n| special::eye(cls, n, n);
        let (mut u, mut v) = (eye(m), eye(n));
        let reflection = |x: &Mat| {
            let (v, bet) = householder_vector(x);
            let v_h = v.adjoint();
            eye(x.rows()).sub(&v.scalar_rmul(&bet).matmul(&v_h))
        };
        let larger = |n: usize, at: usize, hh: &Mat| {
            let mut t = special::eye(hh.cls, n, n);
            t.copyin(at, at, hh);
            t
        };
        let mut steps = Vec::new();
        for i in 0..m.min(n) {
            let hh = reflection(&a.block(i..m, i..i + 1));
            let part = hh.matmul(&a.block(i..m, i..n));
            a.copyin(i, i, &part);
            steps.push((true, i, hh));
            if i + 3 <= n {
                let hh = reflection(&a.block(i..i + 1, i + 1..n).transpose());
                let part = a.block(i..m, i + 1..n).matmul(&hh);
                a.copyin(i, i + 1, &part);
                steps.push((false, i + 1, hh));
            }
        }
        if outer {
            for (left, at, hh) in &steps {
                if *left {
                    u = u.matmul(&larger(m, *at, hh));
                } else {
                    v = larger(n, *at, hh).matmul(&v);
                }
            }
        }
        (u, a, v)
    }

    /// `self.bidiagonal_decomposition(upper)`.
    pub fn bidiagonal_decomposition(&self, upper: bool) -> [Mat; 3] {
        if upper {
            let (u, b, v) = self.bidiagonal_hholder(true);
            return [u, b, v];
        }
        let (u, b, v) = self.adjoint().bidiagonal_hholder(true);
        [v.adjoint(), b.adjoint(), u.adjoint()]
    }

    /// `self.bidiagonalize(upper)`.
    pub fn bidiagonalize(&self, upper: bool) -> Mat {
        if upper {
            self.bidiagonal_hholder(false).1
        } else {
            self.adjoint().bidiagonal_hholder(false).1.adjoint()
        }
    }

    // ----- definiteness -----

    /// `M`, or `M + M.H` if it is not hermitian; `None` if it is not
    /// square.
    fn hermitian_part(&self) -> Option<Mat> {
        if self.is_hermitian() == Some(true) {
            return Some(self.clone());
        }
        self.is_square().then(|| self.add(&self.adjoint()))
    }

    /// `self.is_positive_definite`.
    pub fn is_positive_definite(&self) -> Option<bool> {
        let Some(mut m) = self.hermitian_part() else {
            return Some(false);
        };
        let fuzzy = m.fuzzy_positive_definite();
        if fuzzy.is_some() {
            return fuzzy;
        }
        // _is_positive_definite_GE(M)
        m = m.as_mutable();
        let size = m.rows();
        for i in 0..size {
            let is_positive = m.get(i, i).is_positive();
            if is_positive != Some(true) {
                return is_positive;
            }
            for j in i + 1..size {
                let row = m.block(j..j + 1, i + 1..size).scalar_rmul(&m.get(i, i));
                let above = m.block(i..i + 1, i + 1..size).scalar_rmul(&m.get(j, i));
                m.copyin(j, i + 1, &row.sub(&above));
            }
        }
        Some(true)
    }

    /// `self.is_positive_semidefinite`.
    pub fn is_positive_semidefinite(&self) -> Option<bool> {
        let m = self.hermitian_part();
        let Some(m) = m else {
            return Some(false);
        };
        // _fuzzy_positive_semidefinite(M)
        let diagonals = fuzzy_and((0..m.rows()).map(|i| m.get(i, i).is_nonnegative()));
        if diagonals == Some(false) {
            return Some(false);
        }
        if diagonals == Some(true) && m.is_diagonally_dominant(false) == Some(true) {
            return Some(true);
        }
        m.is_positive_semidefinite_cholesky()
    }

    /// `_is_positive_semidefinite_cholesky(M)`.
    pub fn is_positive_semidefinite_cholesky(&self) -> Option<bool> {
        let mut m = self.as_mutable();
        let (rows, cols) = m.shape();
        for k in 0..rows {
            let diags: Vec<Expr> = (k..rows).map(|i| m.get(i, i)).collect();
            let found = find_reasonable_pivot(&diags, ISZERO, SIMPLIFY);
            if found.assumed_nonzero {
                return None;
            }
            let Some((pivot, val)) = found.at else {
                for i in k + 1..rows {
                    for j in k..cols {
                        match m.get(i, j).is_zero() {
                            None => return None,
                            Some(false) => return Some(false),
                            Some(true) => {}
                        }
                    }
                }
                return Some(true);
            };
            let here = m.get(k, k);
            if here.is_negative() == Some(true) || val.is_negative() == Some(true) {
                return Some(false);
            }
            if here.is_nonnegative() != Some(true) || val.is_nonnegative() != Some(true) {
                return None;
            }
            if pivot > 0 {
                m.col_swap(k, k + pivot);
                m.row_swap(k, k + pivot);
            }
            let root = sqrt(&m.get(k, k));
            m.set(k, k, root.clone());
            let row = m.block(k..k + 1, k + 1..cols).scalar_div(&root);
            m.copyin(k, k + 1, &row);
            let rest = m.block(k + 1..rows, k + 1..cols);
            m.copyin(k + 1, k + 1, &rest.sub(&row.adjoint().matmul(&row)));
        }
        m.get(rows - 1, cols - 1).is_nonnegative()
    }

    /// `self.is_indefinite`.
    pub fn is_indefinite(&self) -> Option<bool> {
        if self.is_hermitian() == Some(true) {
            let eigen = self.eigenvals(&EigenOptions::default());
            let any_positive = fuzzy_or(eigen.keys().map(Expr::is_positive));
            let any_negative = fuzzy_or(eigen.keys().map(Expr::is_negative));
            return fuzzy_and([any_positive, any_negative]);
        }
        if self.is_square() {
            return self.add(&self.adjoint()).is_indefinite();
        }
        Some(false)
    }

    // ----- the Jordan form -----

    /// `self.jordan_form(calc_transform=False)`.
    pub fn jordan_matrix(&self) -> Mat {
        self.jordan(false).1
    }

    /// `self.jordan_form()`: the transformation and the form.
    pub fn jordan_form(&self) -> (Mat, Mat) {
        let (p, j) = self.jordan(true);
        (p.expect("asked for"), j)
    }

    fn jordan(&self, calc_transform: bool) -> (Option<Mat>, Mat) {
        if !self.is_square() {
            raise(
                ErrorKind::NonSquareMatrixError,
                "Only square matrices have Jordan forms",
            );
        }
        if has_float_inside(self) {
            not_ported("nsimplify");
        }
        let inconsistent = |what: &str| -> ! {
            raise(
                ErrorKind::MatrixError,
                format!(
                    "SymPy had encountered an inconsistent result while computing Jordan \
                     block{what}: {}",
                    crate::printing::str::sstr(&self.to_expr())
                ),
            )
        };
        let mut cache: Powers = PyDict::new();
        let eigs = self.eigenvals(&EigenOptions::default());
        let values = sorted_values(eigs.keys().cloned());
        if eigs.len() == self.cols() {
            let jordan = diag_of(self.cls, &values);
            let basis = calc_transform.then(|| {
                let vects: Vec<Mat> = values
                    .iter()
                    .map(|eig| {
                        let null = self.eig_mat(&mut cache, eig, 1).nullspace(ISZERO, SIMPLIFY);
                        null.into_iter().next().unwrap_or_else(|| {
                            raise(ErrorKind::IndexError, "list index out of range")
                        })
                    })
                    .collect();
                Mat::hstack(self.cls, &vects)
            });
            return (basis, jordan);
        }
        let mut structure: Vec<(Expr, usize)> = Vec::new();
        for eig in &values {
            let algebraic = eigs[eig];
            // nullity_chain(eig, algebraic_multiplicity)
            let nullity = |cache: &mut Powers, i| {
                self.cols() as i64 - self.eig_mat(cache, eig, i).rank(ISZERO, SIMPLIFY) as i64
            };
            let mut d = vec![0];
            let mut n = nullity(&mut cache, 1);
            let mut i = 2;
            while n != *d.last().expect("not empty") {
                d.push(n);
                if n == algebraic {
                    break;
                }
                n = nullity(&mut cache, i);
                i += 1;
                if n < *d.last().expect("not empty") || n > algebraic {
                    inconsistent("");
                }
            }
            // blocks_from_nullity_chain(d)
            let mut sizes: Vec<i64> = (1..d.len().max(1) - 1)
                .map(|n| 2 * d[n] - d[n - 1] - d[n + 1])
                .collect();
            let last = d.len() - 1;
            sizes.push(if last > 0 {
                d[last] - d[last - 1]
            } else {
                d[0]
            });
            for (i, num) in sizes.iter().enumerate().rev() {
                structure.extend((0..*num).map(|_| (eig.clone(), i + 1)));
            }
        }
        if structure.iter().map(|(_, size)| size).sum::<usize>() != self.rows() {
            inconsistent(". ");
        }
        let blocks: Vec<Mat> = structure
            .iter()
            .map(|(eig, size)| special::jordan_block(self.cls, *size, eig, false))
            .collect();
        let jordan = special::block_diag(self.cls, &blocks);
        if !calc_transform {
            return (None, jordan);
        }
        let mut basis = Vec::new();
        for eig in &values {
            let mut eig_basis: Vec<Mat> = Vec::new();
            for (_, size) in structure.iter().filter(|(e, _)| e == eig) {
                let big = self
                    .eig_mat(&mut cache, eig, *size)
                    .nullspace(ISZERO, SIMPLIFY);
                let mut small = self
                    .eig_mat(&mut cache, eig, size - 1)
                    .nullspace(ISZERO, SIMPLIFY);
                small.extend(eig_basis.iter().cloned());
                let vec = self.pick_vec(&small, &big);
                let new: Vec<Mat> = (0..*size)
                    .map(|i| self.eig_mat(&mut cache, eig, i).matmul(&vec))
                    .collect();
                eig_basis.extend(new.iter().cloned());
                basis.extend(new.into_iter().rev());
            }
        }
        (Some(Mat::hstack(self.cls, &basis)), jordan)
    }

    /// `eig_mat(val, pow)`: `(M - val*I)**pow`, from the power before if
    /// that is there.
    fn eig_mat(&self, cache: &mut Powers, val: &Expr, pow: usize) -> Mat {
        if let Some(m) = cache.get(&(val.clone(), pow)) {
            return m.clone();
        }
        let before = pow
            .checked_sub(1)
            .and_then(|p| cache.get(&(val.clone(), p)))
            .cloned();
        let m = match before {
            Some(m) => m.matmul(&cache[&(val.clone(), 1)]),
            None => {
                let eye = special::eye(self.cls, self.rows(), self.rows());
                let m = self.sub(&eye.scalar_rmul(val));
                m.pow(&Expr::integer(pow as i64), None)
            }
        };
        cache.insert((val.clone(), pow), m.clone());
        m
    }

    /// `pick_vec(small_basis, big_basis)`.
    fn pick_vec(&self, small: &[Mat], big: &[Mat]) -> Mat {
        if small.is_empty() {
            return big
                .first()
                .cloned()
                .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"));
        }
        for v in big {
            let mut all = small.to_vec();
            all.push(v.clone());
            let (_, pivots) = Mat::hstack(self.cls, &all).echelon_form(ISZERO, SIMPLIFY);
            if pivots.last() == Some(&small.len()) {
                return v.clone();
            }
        }
        not_ported("jordan_form: no vector outside of the smaller space")
    }
}

/// `(M - val*I)**pow` by `(val, pow)`.
type Powers = PyDict<(Expr, usize), Mat>;

/// `cls.diag(*values)` of numbers.
pub(super) fn diag_of(cls: MatClass, values: &[Expr]) -> Mat {
    let n = values.len();
    Mat::from_fn(cls, n, n, |i, j| {
        if i == j { values[i].clone() } else { s::zero() }
    })
}

/// `M.has(Float)`.
pub(super) fn has_float_inside(m: &Mat) -> bool {
    has_float(m) || m.has(&[crate::basic::Pattern::Class(C::Float)])
}

/// `_householder_vector(x)`.
fn householder_vector(x: &Mat) -> (Mat, Expr) {
    use super::properties::Ord;
    if x.cols() != 1 {
        raise(ErrorKind::ValueError, "Input must be a column matrix");
    }
    let mut v_plus = x.clone();
    let mut v_minus = x.clone();
    let first = x.get(0, 0);
    let q = ops::div(&first, &ops::abs(&first));
    let norm_x = x.norm(Ord::None);
    v_plus.set(0, 0, ops::add(&first, &ops::mul(&q, &norm_x)));
    v_minus.set(0, 0, ops::sub(&first, &ops::mul(&q, &norm_x)));
    let rest = x.block(1..x.rows(), 0..1).norm(Ord::None);
    if super::sdm::is_zero_value(&rest) {
        let mut v = x.clone();
        v.set(0, 0, s::one());
        return (v, s::zero());
    }
    let smaller = crate::relational::less_than(&v_plus.norm(Ord::None), &v_minus.norm(Ord::None));
    let v = if smaller.truthy() { v_plus } else { v_minus };
    let v = v.scalar_div(&v.get(0, 0));
    let bet = ops::reflected::div(&Expr::integer(2), &v.norm(Ord::None).powi(2));
    (v, bet)
}
