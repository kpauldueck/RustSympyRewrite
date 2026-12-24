//! `sympy.polys.matrices`: matrices whose entries are elements of a domain.
//!
//! A [`DomainMatrix`] is a [`DDM`] (rows of elements) or an [`SDM`] (dicts
//! of them). SymPy's third kind, DFM, needs python-flint and does not exist
//! with the ground types that rsympy copies.
//!
//! The matrices of `sympy.matrices` keep their entries in one of these
//! (`_rep`), and `to_dm` in [`crate::matrices`] is the way over.

pub mod ddm;
pub mod eigen;
pub mod keys;
pub mod linsolve;
pub mod lll;
pub mod normalforms;
pub mod rref;
pub mod sdm;

use rsympy_num::Int;
use rsympy_poly::densearith::{dup_mul, dup_mul_ground, dup_quo_ground};
use rsympy_poly::densebasic::dup_convert;
use rsympy_poly::densetools::{dmp_clear_denoms, dup_content, dup_primitive, dup_transform};
use rsympy_poly::el::Dup;
use rsympy_poly::factortools::{dup_factor_list, sort_factors};
use rsympy_poly::{Dom, El};

pub use ddm::DDM;
pub use sdm::SDM;

use super::domains::{ex, exraw_domain, name};
use crate::error::{ErrorKind, not_ported, raise};
use crate::py::PyDict;

/// `bool(a)` of an element: an element of EXRAW is an expression, and has
/// that one's truth.
pub fn is_truthy(k: &Dom, a: &El) -> bool {
    if k.is_exraw() {
        crate::parsing::Obj::Expr(ex(a)).truthy()
    } else {
        a.truthy()
    }
}

/// `K.sum(items)`.
pub(crate) fn sum(k: &Dom, items: Vec<El>) -> El {
    if k.is_exraw() {
        sdm::exraw_sum(&items)
    } else {
        k.sum(&items)
    }
}

/// The two formats.
#[derive(Clone, Debug)]
pub enum Rep {
    Dense(DDM),
    Sparse(SDM),
}

/// Calls a method that both formats have.
macro_rules! both {
    ($self:expr, $m:ident => $e:expr) => {
        match $self {
            Rep::Dense($m) => $e,
            Rep::Sparse($m) => $e,
        }
    };
}

/// The same where the result has the format of the matrix.
macro_rules! rep {
    ($self:expr, $m:ident => $e:expr) => {
        match $self {
            Rep::Dense($m) => DomainMatrix::dense($e),
            Rep::Sparse($m) => DomainMatrix::sparse($e),
        }
    };
}

/// A `DomainMatrix`.
#[derive(Clone, Debug)]
pub struct DomainMatrix {
    pub rep: Rep,
}

impl PartialEq for DomainMatrix {
    /// `A == B`: also the same domain and format.
    fn eq(&self, other: &DomainMatrix) -> bool {
        self.domain() == other.domain()
            && match (&self.rep, &other.rep) {
                (Rep::Dense(a), Rep::Dense(b)) => a == b,
                (Rep::Sparse(a), Rep::Sparse(b)) => a == b,
                _ => false,
            }
    }
}

/// `to_flat_nz()`'s data: the places of the elements and the shape.
type Places = (Vec<(usize, usize)>, (usize, usize));
/// Factors with their multiplicities.
pub type Factors = Vec<(Dup, i64)>;

fn not_square(what: &str) -> ! {
    raise(ErrorKind::DMNonSquareMatrixError, what)
}

fn not_a_field() -> ! {
    raise(ErrorKind::DMNotAField, "Not a field")
}

/// `Aij**-1` of a pivot, a GaussianRational in ZZ_I.
fn pivot_inverse(k: &Dom, a: &El) -> El {
    if matches!(k, Dom::ZZI) {
        not_ported("a row reduction in ZZ_I (rational entries)");
    }
    k.pow(a, -1)
}

impl DomainMatrix {
    pub fn dense(m: DDM) -> DomainMatrix {
        DomainMatrix { rep: Rep::Dense(m) }
    }

    pub fn sparse(m: SDM) -> DomainMatrix {
        DomainMatrix {
            rep: Rep::Sparse(m),
        }
    }

    /// `DomainMatrix(rows, shape, domain)`.
    pub fn new(rows: Vec<Vec<El>>, shape: (usize, usize), domain: &Dom) -> DomainMatrix {
        DomainMatrix::dense(DDM::new(rows, shape, domain))
    }

    pub fn shape(&self) -> (usize, usize) {
        both!(&self.rep, m => m.shape())
    }

    pub fn domain(&self) -> &Dom {
        both!(&self.rep, m => &m.domain)
    }

    pub fn is_sparse(&self) -> bool {
        matches!(self.rep, Rep::Sparse(_))
    }

    /// `self.rep.fmt`.
    pub fn fmt(&self) -> &'static str {
        if self.is_sparse() { "sparse" } else { "dense" }
    }

    pub fn getitem(&self, i: i64, j: i64) -> El {
        both!(&self.rep, m => m.getitem(i, j))
    }

    pub fn setitem(&mut self, i: i64, j: i64, value: El) {
        both!(&mut self.rep, m => m.setitem(i, j, value));
    }

    pub fn extract_slice(&self, ri: &[usize], ci: &[usize]) -> DomainMatrix {
        rep!(&self.rep, m => m.extract_slice(ri, ci))
    }

    pub fn extract(&self, rows: &[i64], cols: &[i64]) -> DomainMatrix {
        rep!(&self.rep, m => m.extract(rows, cols))
    }

    fn sub_matrix(&self, rows: &[usize], cols: &[usize]) -> DomainMatrix {
        let v = |s: &[usize]| s.iter().map(|i| *i as i64).collect::<Vec<_>>();
        self.extract(&v(rows), &v(cols))
    }

    pub fn convert_to(&self, k: &Dom) -> DomainMatrix {
        rep!(&self.rep, m => m.convert_to(k))
    }

    /// `self.to_sympy()`: over EXRAW.
    pub fn to_sympy(&self) -> DomainMatrix {
        self.convert_to(&exraw_domain())
    }

    pub fn to_field(&self) -> DomainMatrix {
        self.convert_to(&self.domain().get_field())
    }

    /// `self.rep.to_dod()`.
    pub fn to_dod(&self) -> sdm::Rows {
        self.to_sdm().map
    }

    /// `str(self.rep)`, with the text of each element.
    pub fn text(&self, item: &dyn Fn(&El) -> String) -> String {
        both!(&self.rep, m => m.text(item))
    }

    pub fn to_ddm(&self) -> DDM {
        match &self.rep {
            Rep::Dense(m) => m.clone(),
            Rep::Sparse(m) => m.to_ddm(),
        }
    }

    pub fn to_sdm(&self) -> SDM {
        match &self.rep {
            Rep::Dense(m) => SDM::from_ddm(m),
            Rep::Sparse(m) => m.clone(),
        }
    }

    pub fn to_sparse(&self) -> DomainMatrix {
        DomainMatrix::sparse(self.to_sdm())
    }

    pub fn to_dense(&self) -> DomainMatrix {
        DomainMatrix::dense(self.to_ddm())
    }

    fn with_fmt(self, sparse: bool) -> DomainMatrix {
        match (sparse, self.is_sparse()) {
            (true, false) => self.to_sparse(),
            (false, true) => self.to_dense(),
            _ => self,
        }
    }

    /// `DomainMatrix._unify_domain(*matrices)` and, with `sparse`, one
    /// format for matrices that have both.
    pub fn unify_all(v: Vec<DomainMatrix>, sparse: Option<bool>) -> Vec<DomainMatrix> {
        let mut domains: Vec<&Dom> = Vec::new();
        for m in &v {
            if !domains.contains(&m.domain()) {
                domains.push(m.domain());
            }
        }
        let mut v = match domains[..] {
            [_] => v,
            _ => {
                let k = domains[1..]
                    .iter()
                    .fold(domains[0].clone(), |a, b| a.unify(b));
                v.iter().map(|m| m.convert_to(&k)).collect()
            }
        };
        if let Some(sparse) = sparse
            && v.iter().any(|m| m.is_sparse() != v[0].is_sparse())
        {
            v = v.into_iter().map(|m| m.with_fmt(sparse)).collect();
        }
        v
    }

    /// `A.unify(B, fmt=...)`.
    pub fn unify(&self, b: &DomainMatrix, sparse: Option<bool>) -> (DomainMatrix, DomainMatrix) {
        let mut v = DomainMatrix::unify_all(vec![self.clone(), b.clone()], sparse);
        let b = v.pop().expect("two");
        (v.pop().expect("two"), b)
    }

    pub fn to_list(&self) -> Vec<Vec<El>> {
        self.to_ddm().list
    }

    /// The elements that are not zero, and where they are.
    pub fn to_flat_nz(&self) -> (Vec<El>, Places) {
        let items: Vec<((usize, usize), El)> = self.items();
        let (places, elements) = items.into_iter().unzip();
        (elements, (places, self.shape()))
    }

    /// `self.from_flat_nz(elements, data, domain)`.
    pub fn from_flat_nz(&self, elements: Vec<El>, data: &Places, k: &Dom) -> DomainMatrix {
        let dok = data.0.iter().copied().zip(elements);
        DomainMatrix::sparse(SDM::from_dok(dok, data.1, k)).with_fmt(self.is_sparse())
    }

    /// `self.iter_items()`.
    pub fn items(&self) -> Vec<((usize, usize), El)> {
        both!(&self.rep, m => m.iter_items().map(|(p, e)| (p, e.clone())).collect())
    }

    pub fn nnz(&self) -> usize {
        both!(&self.rep, m => m.nnz())
    }

    pub fn transpose(&self) -> DomainMatrix {
        rep!(&self.rep, m => m.transpose())
    }

    pub fn is_zero_matrix(&self) -> bool {
        match &self.rep {
            Rep::Dense(m) => m.is_zero_matrix(),
            Rep::Sparse(m) => m.map.is_empty(),
        }
    }

    pub fn is_upper(&self) -> bool {
        both!(&self.rep, m => m.is_upper())
    }

    pub fn is_lower(&self) -> bool {
        both!(&self.rep, m => m.is_lower())
    }

    pub fn is_diagonal(&self) -> bool {
        match &self.rep {
            Rep::Dense(m) => m.is_upper() && m.is_lower(),
            Rep::Sparse(m) => m.is_diagonal(),
        }
    }

    pub fn diagonal(&self) -> Vec<El> {
        both!(&self.rep, m => m.diagonal())
    }

    pub fn is_square(&self) -> bool {
        let (m, n) = self.shape();
        m == n
    }

    pub fn rank(&self) -> usize {
        self.rref(None).1.len()
    }

    /// `A.hstack(*B)`.
    pub fn hstack(&self, others: &[DomainMatrix]) -> DomainMatrix {
        self.stack(others, self.is_sparse(), true)
    }

    /// `A.vstack(*B)`.
    pub fn vstack(&self, others: &[DomainMatrix]) -> DomainMatrix {
        self.stack(others, false, false)
    }

    fn stack(&self, others: &[DomainMatrix], sparse: bool, beside: bool) -> DomainMatrix {
        let mut v = vec![self.clone()];
        v.extend(others.iter().cloned());
        let v = DomainMatrix::unify_all(v, Some(sparse));
        match &v[0].rep {
            Rep::Dense(a) => {
                let b: Vec<&DDM> = v[1..].iter().map(DomainMatrix::as_ddm).collect();
                DomainMatrix::dense(if beside { a.hstack(&b) } else { a.vstack(&b) })
            }
            Rep::Sparse(a) => {
                let b: Vec<&SDM> = v[1..].iter().map(DomainMatrix::as_sdm).collect();
                DomainMatrix::sparse(if beside { a.hstack(&b) } else { a.vstack(&b) })
            }
        }
    }

    fn as_ddm(&self) -> &DDM {
        match &self.rep {
            Rep::Dense(m) => m,
            Rep::Sparse(_) => unreachable!("a dense matrix"),
        }
    }

    fn as_sdm(&self) -> &SDM {
        match &self.rep {
            Rep::Sparse(m) => m,
            Rep::Dense(_) => unreachable!("a sparse matrix"),
        }
    }

    pub fn applyfunc(&self, f: &mut dyn FnMut(&El) -> El, domain: &Dom) -> DomainMatrix {
        rep!(&self.rep, m => m.applyfunc(f, domain))
    }

    /// `a._check(op, b, ashape, bshape)`.
    fn check(&self, op: &str, b: &DomainMatrix, same: bool) {
        if self.domain() != b.domain() {
            raise(
                ErrorKind::DMDomainError,
                format!(
                    "Domain mismatch: {} {op} {}",
                    name(self.domain()),
                    name(b.domain())
                ),
            );
        }
        if !same {
            raise(
                ErrorKind::DMShapeError,
                format!("Shape mismatch: {:?} {op} {:?}", self.shape(), b.shape()),
            );
        }
        if self.is_sparse() != b.is_sparse() {
            raise(
                ErrorKind::DMFormatError,
                format!("Format mismatch: {} {op} {}", self.fmt(), b.fmt()),
            );
        }
    }

    fn binary(
        &self,
        b: &DomainMatrix,
        dense: fn(&DDM, &DDM) -> DDM,
        sparse: fn(&SDM, &SDM) -> SDM,
    ) -> DomainMatrix {
        match (&self.rep, &b.rep) {
            (Rep::Dense(a), Rep::Dense(b)) => DomainMatrix::dense(dense(a, b)),
            (Rep::Sparse(a), Rep::Sparse(b)) => DomainMatrix::sparse(sparse(a, b)),
            _ => unreachable!("matrices of one format"),
        }
    }

    /// `A.add(B)`: matrices of one domain and format.
    pub fn add(&self, b: &DomainMatrix) -> DomainMatrix {
        self.check("+", b, self.shape() == b.shape());
        self.binary(b, DDM::add, SDM::add)
    }

    pub fn sub(&self, b: &DomainMatrix) -> DomainMatrix {
        self.check("-", b, self.shape() == b.shape());
        self.binary(b, DDM::sub, SDM::sub)
    }

    pub fn matmul(&self, b: &DomainMatrix) -> DomainMatrix {
        self.check("*", b, self.shape().1 == b.shape().0);
        self.binary(b, DDM::matmul, SDM::matmul)
    }

    pub fn mul_elementwise(&self, b: &DomainMatrix) -> DomainMatrix {
        if self.domain() != b.domain() {
            raise(ErrorKind::AssertionError, "");
        }
        if self.is_sparse() != b.is_sparse() {
            crate::error::not_ported("mul_elementwise of a dense and a sparse matrix");
        }
        self.binary(b, DDM::mul_elementwise, SDM::mul_elementwise)
    }

    pub fn neg(&self) -> DomainMatrix {
        rep!(&self.rep, m => m.neg())
    }

    /// `A.mul(b)`: with an element of the domain.
    pub fn mul(&self, b: &El) -> DomainMatrix {
        rep!(&self.rep, m => m.mul(b))
    }

    pub fn rmul(&self, b: &El) -> DomainMatrix {
        rep!(&self.rep, m => m.rmul(b))
    }

    /// `A._scalarmul(lamda, reverse)`.
    pub fn scalarmul(&self, lamda: &El, reverse: bool) -> DomainMatrix {
        let k = self.domain();
        if *lamda == k.zero() {
            DomainMatrix::zeros(self.shape(), k)
        } else if *lamda == k.one() {
            self.clone()
        } else if reverse {
            self.rmul(lamda)
        } else {
            self.mul(lamda)
        }
    }

    /// `A / lamda` with an element of `k`.
    pub fn div(&self, lamda: &El, k: &Dom) -> DomainMatrix {
        let a = self.to_field();
        let domain = a.domain().unify(k);
        let a = if domain == *a.domain() {
            a
        } else {
            a.convert_to(&domain)
        };
        let lamda = domain.convert_from(lamda, k);
        if lamda == domain.zero() {
            raise(ErrorKind::ZeroDivisionError, "");
        }
        if lamda == domain.one() {
            return a;
        }
        // (`1 / lamda.element`: ANP has no __rtruediv__)
        if matches!(domain, Dom::Alg(_)) {
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for /: 'int' and 'ANP'",
            );
        }
        a.mul(&domain.truediv(&domain.one(), &lamda))
    }

    /// `A * B`, `A + B` and `A - B` of matrices that need not match.
    pub fn times(&self, b: &DomainMatrix) -> DomainMatrix {
        let (a, b) = self.unify(b, Some(false));
        a.matmul(&b)
    }

    pub fn plus(&self, b: &DomainMatrix) -> DomainMatrix {
        let (a, b) = self.unify(b, Some(false));
        a.add(&b)
    }

    pub fn minus(&self, b: &DomainMatrix) -> DomainMatrix {
        let (a, b) = self.unify(b, Some(false));
        a.sub(&b)
    }

    pub fn pow(&self, n: &Int) -> DomainMatrix {
        if !self.is_square() {
            not_square("Power of a nonsquare matrix");
        }
        if n.is_negative() {
            raise(ErrorKind::NotImplementedError, "Negative powers");
        }
        if n.is_zero() {
            return DomainMatrix::eye(self.shape(), self.domain());
        }
        if n.is_one() {
            return self.clone();
        }
        if n.is_even() {
            let half = self.pow(&n.floor_div(&Int::from(2)).expect("2"));
            return half.times(&half);
        }
        self.times(&self.pow(&(n - &Int::ONE)))
    }

    pub fn scc(&self) -> Vec<Vec<usize>> {
        if !self.is_square() {
            not_square("Matrix must be square for scc");
        }
        match &self.rep {
            Rep::Sparse(m) => m.scc(),
            Rep::Dense(m) => SDM::from_ddm(m).scc(),
        }
    }

    /// The domain of the denominators.
    fn ring(&self) -> Dom {
        let k0 = self.domain();
        if k0.has_assoc_ring() {
            k0.get_ring()
        } else {
            k0.clone()
        }
    }

    /// `self.clear_denoms(convert)`: the common denominator, an element of
    /// `self.ring()`, and the matrix without it.
    pub fn clear_denoms(&self, convert: bool) -> ((El, Dom), DomainMatrix) {
        let (elems, data) = self.to_flat_nz();
        let (k0, k1) = (self.domain(), self.ring());
        let (den, elems) = dmp_clear_denoms(&elems, 0, k0, Some(&k1), convert);
        let num = self.from_flat_nz(elems, &data, if convert { &k1 } else { k0 });
        ((den, k1), num)
    }

    /// `self.clear_denoms_rowwise(convert)`.
    pub fn clear_denoms_rowwise(&self, convert: bool) -> (DomainMatrix, DomainMatrix) {
        let (k0, k1) = (self.domain(), self.ring());
        let mut diagonals = vec![k0.one(); self.shape().0];
        let mut dod = Vec::new();
        let mut rows: PyDict<usize, Vec<(usize, El)>> = PyDict::new();
        for ((i, j), e) in self.items() {
            rows.setdefault_with(i, Vec::new).push((j, e));
        }
        for (i, row) in rows.iter() {
            let elems: Vec<El> = row.iter().map(|(_, e)| e.clone()).collect();
            let (den, elems) = dmp_clear_denoms(&elems, 0, k0, Some(&k1), convert);
            diagonals[*i] = den;
            dod.extend(row.iter().zip(elems).map(|((j, _), e)| ((*i, *j), e)));
        }
        // (an empty row keeps K0.one, also in a matrix over K1)
        let den = DomainMatrix::diag(&diagonals, &k1, None);
        let num = self.from_dok_like(dod, if convert { &k1 } else { k0 });
        (den, num)
    }

    /// `self.from_dod_like(dod, domain)`.
    pub fn from_dok_like(&self, dok: Vec<((usize, usize), El)>, k: &Dom) -> DomainMatrix {
        match self.rep {
            Rep::Dense(_) => DomainMatrix::dense(DDM::from_dok(dok, self.shape(), k)),
            Rep::Sparse(_) => DomainMatrix::sparse(SDM::from_dok(dok, self.shape(), k)),
        }
    }

    /// `self.cancel_denom(denom)`.
    pub fn cancel_denom(&self, denom: &El) -> (DomainMatrix, El) {
        let k = self.domain();
        if k.is_zero(denom) {
            raise(ErrorKind::ZeroDivisionError, "denominator is zero");
        }
        if k.is_one(denom) {
            return (self.clone(), denom.clone());
        }
        let (mut elements, data) = self.to_flat_nz();
        let mut denom = denom.clone();
        let u = if k.is_negative(&denom) {
            k.neg(&k.one())
        } else {
            k.canonical_unit(&denom)
        };
        let content = dup_content(&elements, k);
        let common = k.gcd(&content, &denom);
        if !k.is_one(&content) && !k.is_one(&common) {
            elements = dup_quo_ground(&elements, &common, k);
            denom = k.quo(&denom, &common);
        }
        if !k.is_one(&u) {
            elements = dup_mul_ground(&elements, &u, k);
            denom = k.mul(&u, &denom);
        } else if k.is_one(&common) {
            return (self.clone(), denom);
        }
        (self.from_flat_nz(elements, &data, k), denom)
    }

    /// `self.cancel_denom_elementwise(denom)`.
    pub fn cancel_denom_elementwise(&self, denom: &El) -> (DomainMatrix, DomainMatrix) {
        let k = self.domain();
        if k.is_zero(denom) {
            raise(ErrorKind::ZeroDivisionError, "denominator is zero");
        }
        if k.is_one(denom) {
            return (
                self.clone(),
                DomainMatrix::dense(DDM::ones(self.shape(), k)),
            );
        }
        let (elements, data) = self.to_flat_nz();
        if elements.is_empty() {
            // gcds, numers, denoms = zip(*[])
            raise(ErrorKind::ValueError, "not enough values to unpack");
        }
        let (numers, denoms) = elements
            .iter()
            .map(|e| {
                let (_, n, d) = k.cofactors(e, denom);
                (n, d)
            })
            .unzip();
        (
            self.from_flat_nz(numers, &data, k),
            self.from_flat_nz(denoms, &data, k),
        )
    }

    pub fn content(&self) -> El {
        dup_content(&self.to_flat_nz().0, self.domain())
    }

    pub fn primitive(&self) -> (El, DomainMatrix) {
        let (elements, data) = self.to_flat_nz();
        let (content, prims) = dup_primitive(&elements, self.domain());
        (content, self.from_flat_nz(prims, &data, self.domain()))
    }

    fn check_field(&self) {
        if !self.domain().is_field() {
            not_a_field();
        }
    }

    pub fn columnspace(&self) -> DomainMatrix {
        self.check_field();
        let (_, pivots) = self.rref(None);
        self.sub_matrix(&(0..self.shape().0).collect::<Vec<_>>(), &pivots)
    }

    pub fn rowspace(&self) -> DomainMatrix {
        self.check_field();
        let (_, pivots) = self.rref(None);
        let all = |n: usize| (0..n).collect::<Vec<_>>();
        self.sub_matrix(&all(pivots.len()), &all(self.shape().1))
    }

    pub fn nullspace(&self, divide_last: bool) -> DomainMatrix {
        let k = self.domain();
        if divide_last && !k.is_field() {
            raise(
                ErrorKind::DMNotAField,
                "Cannot normalize vectors over a non-field",
            );
        }
        let (rref, pivots) = if divide_last {
            self.rref(None)
        } else {
            let (mut rref, den, pivots) = self.rref_den(None, true);
            let u = k.canonical_unit(&den);
            if u != k.one() {
                rref = rref.scalarmul(&u, false);
            }
            (rref, pivots)
        };
        rref.nullspace_from_rref(Some(&pivots))
    }

    pub fn nullspace_from_rref(&self, pivots: Option<&[usize]>) -> DomainMatrix {
        rep!(&self.rep, m => m.nullspace_from_rref(pivots).0)
    }

    pub fn inv(&self) -> DomainMatrix {
        self.check_field();
        if !self.is_square() {
            not_square("");
        }
        DomainMatrix::dense(self.to_ddm().inv()).with_fmt(self.is_sparse())
    }

    pub fn det(&self) -> El {
        if !self.is_square() {
            not_square("");
        }
        self.to_ddm().det()
    }

    /// `self.adj_det()`: the adjugate and the determinant.
    pub fn adj_det(&self) -> (DomainMatrix, El) {
        let (m, _) = self.shape();
        let eye = DomainMatrix::eye((m, m), self.domain());
        let (adj, det) = self.solve_den_charpoly(&eye, None, false);
        (adj.with_fmt(self.is_sparse()), det)
    }

    pub fn inv_den(&self, method: Option<&str>) -> (DomainMatrix, El) {
        let eye = DomainMatrix::eye(self.shape(), self.domain());
        self.solve_den(&eye, method)
    }

    pub fn solve_den(&self, b: &DomainMatrix, method: Option<&str>) -> (DomainMatrix, El) {
        if self.shape().0 != b.shape().0 {
            raise(ErrorKind::DMShapeError, "Matrix equation shape mismatch.");
        }
        match method {
            Some("charpoly") if !self.is_square() => {
                not_square("method='charpoly' requires a square matrix.")
            }
            Some("charpoly") => self.solve_den_charpoly(b, None, true),
            None | Some("rref") => self.solve_den_rref(b),
            _ => raise(
                ErrorKind::DMBadInputError,
                "method should be 'rref' or 'charpoly'",
            ),
        }
    }

    pub fn solve_den_rref(&self, b: &DomainMatrix) -> (DomainMatrix, El) {
        let (m, n) = self.shape();
        if m != b.shape().0 {
            raise(ErrorKind::DMShapeError, "Matrix equation shape mismatch.");
        }
        if m < n {
            raise(ErrorKind::DMShapeError, "Underdetermined matrix equation.");
        }
        let (rref, denom, pivots) = self.hstack(std::slice::from_ref(b)).rref_den(None, true);
        if pivots.len() != n || pivots.last().is_some_and(|p| *p >= n) {
            raise(
                ErrorKind::DMNonInvertibleMatrixError,
                "Non-unique solution.",
            );
        }
        let cols: Vec<usize> = (n..rref.shape().1).collect();
        let x = rref.extract_slice(&(0..n).collect::<Vec<_>>(), &cols);
        (x, denom)
    }

    pub fn solve_den_charpoly(
        &self,
        b: &DomainMatrix,
        cp: Option<Vec<El>>,
        check: bool,
    ) -> (DomainMatrix, El) {
        // (the matrix itself is not converted)
        let (_, b) = self.unify(b, None);
        if !self.is_square() {
            not_square("Matrix must be square");
        }
        if self.shape().0 != b.shape().0 {
            raise(
                ErrorKind::DMShapeError,
                "Matrix and vector must have the same number of rows",
            );
        }
        let (f, det) = self.adj_poly_det(cp);
        if check && !is_truthy(self.domain(), &det) {
            raise(
                ErrorKind::DMNonInvertibleMatrixError,
                "Matrix is not invertible",
            );
        }
        (self.eval_poly_mul(&f, &b), det)
    }

    /// `self.adj_poly_det(cp)`: a polynomial whose value at the matrix is
    /// its adjugate, and the determinant.
    pub fn adj_poly_det(&self, cp: Option<Vec<El>>) -> (Vec<El>, El) {
        let k = self.domain();
        if !self.is_square() {
            not_square("Matrix must be square");
        }
        let mut cp = cp.unwrap_or_else(|| self.charpoly());
        let odd = cp.len() % 2 == 1;
        let Some(last) = cp.pop() else {
            raise(ErrorKind::IndexError, "list index out of range")
        };
        if odd {
            (cp.iter().map(|c| k.neg(c)).collect(), last)
        } else {
            let det = k.neg(&last);
            (cp, det)
        }
    }

    /// `self.eval_poly(p)`.
    pub fn eval_poly(&self, p: &[El]) -> DomainMatrix {
        if !self.is_square() {
            not_square("Matrix must be square");
        }
        let k = self.domain();
        let Some((first, rest)) = p.split_first() else {
            return DomainMatrix::zeros(self.shape(), k);
        };
        self.check_scalar();
        let eye = DomainMatrix::eye(self.shape(), k);
        rest.iter().fold(eye.scalarmul(first, true), |v, c| {
            self.times(&v).plus(&eye.scalarmul(c, true))
        })
    }

    /// `c * self` for an element `c`: `Expression.__mul__` sympifies the
    /// matrix, which fails.
    fn check_scalar(&self) {
        if self.domain().is_ex() {
            raise(ErrorKind::TypeError, "'method' object is not iterable");
        }
    }

    /// `self.eval_poly_mul(p, B)`.
    pub fn eval_poly_mul(&self, p: &[El], b: &DomainMatrix) -> DomainMatrix {
        if !self.is_square() {
            not_square("Matrix must be square");
        }
        if b.shape().0 != self.shape().1 {
            raise(ErrorKind::DMShapeError, "Matrices are not aligned");
        }
        if self.domain() != b.domain() {
            raise(
                ErrorKind::DMDomainError,
                "Matrices must have the same domain",
            );
        }
        let Some((first, rest)) = p.split_first() else {
            return DomainMatrix::zeros(b.shape(), b.domain());
        };
        self.check_scalar();
        rest.iter().fold(b.scalarmul(first, true), |v, c| {
            self.times(&v).plus(&b.scalarmul(c, true))
        })
    }

    pub fn lu(&self) -> (DomainMatrix, DomainMatrix, Vec<(usize, usize)>) {
        self.check_field();
        let (l, u, swaps) = self.to_ddm().lu();
        let own = |m| DomainMatrix::dense(m).with_fmt(self.is_sparse());
        (own(l), own(u), swaps)
    }

    pub fn qr(&self) -> (DomainMatrix, DomainMatrix) {
        let (q, r) = self.to_ddm().qr();
        let own = |m| DomainMatrix::dense(m).with_fmt(self.is_sparse());
        (own(q), own(r))
    }

    pub fn lu_solve(&self, rhs: &DomainMatrix) -> DomainMatrix {
        if self.shape().0 != rhs.shape().0 {
            raise(ErrorKind::DMShapeError, "Shape");
        }
        self.check_field();
        if !self.is_sparse() && rhs.is_sparse() {
            // DDM._check passes, and the list of rows is a dict
            crate::error::not_ported("DomainMatrix.lu_solve of a dense and a sparse matrix");
        }
        DomainMatrix::dense(self.to_ddm().lu_solve(&rhs.to_ddm())).with_fmt(self.is_sparse())
    }

    pub fn fflu(&self) -> [DomainMatrix; 4] {
        self.to_ddm()
            .fflu()
            .map(|m| DomainMatrix::dense(m).with_fmt(self.is_sparse()))
    }

    /// `A._solve(b)`: a solution, and the nullspace.
    pub fn solve(&self, b: &DomainMatrix) -> (DomainMatrix, DomainMatrix) {
        if self.shape().0 != b.shape().0 {
            raise(ErrorKind::DMShapeError, "Shape");
        }
        if self.domain() != b.domain() || !self.domain().is_field() {
            not_a_field();
        }
        let (rref, _) = self.hstack(std::slice::from_ref(b)).rref(None);
        let particular = rep!(&rref.rep, m => m.particular());
        let (m, n) = rref.shape();
        let all = |n: usize| (0..n).collect::<Vec<_>>();
        let left = rref.extract_slice(&all(m), &all(n - 1));
        let nullspace = rep!(&left.rep, m => m.nullspace().0);
        (particular, nullspace)
    }

    /// `self.charpoly()`.
    pub fn charpoly(&self) -> Vec<El> {
        let k = self.domain();
        let mut cp = vec![k.one()];
        for (f, mult) in self.charpoly_factor_blocks() {
            for _ in 0..mult {
                cp = dup_mul(&cp, &f, k);
            }
        }
        cp
    }

    pub fn charpoly_factor_list(&self) -> Factors {
        let k = self.domain();
        let mut out = Vec::new();
        for (f, mult) in self.charpoly_factor_blocks() {
            for (g, m) in dup_factor_list(&f, k).1 {
                out.push((g, mult * m));
            }
        }
        collect_factors(out, k)
    }

    pub fn charpoly_factor_blocks(&self) -> Factors {
        if !self.is_square() {
            not_square("not square");
        }
        let blocks = self
            .scc()
            .iter()
            .map(|c| (self.sub_matrix(c, c).charpoly_base(), 1))
            .collect();
        collect_factors(blocks, self.domain())
    }

    pub fn charpoly_base(&self) -> Vec<El> {
        let k = self.domain();
        let n = self.shape().0;
        if n == 0 {
            raise(ErrorKind::ZeroDivisionError, "division by zero");
        }
        let density = self.nnz() as f64 / (n * n) as f64;
        let m = self.clone().with_fmt(density < 0.5);
        if !(k.is_field() && k.has_assoc_ring()) {
            return m.charpoly_berk();
        }
        let ((d, ring), m) = m.clear_denoms(true);
        let cp = dup_convert(&m.charpoly_berk(), &ring, k);
        // K_f.one/d
        let q = k.truediv(&k.one(), &k.convert_from(&d, &ring));
        dup_transform(&cp, &[k.one(), k.zero()], &[q], k)
    }

    pub fn charpoly_berk(&self) -> Vec<El> {
        both!(&self.rep, m => m.charpoly())
    }

    pub fn eye(shape: (usize, usize), domain: &Dom) -> DomainMatrix {
        DomainMatrix::sparse(SDM::eye(shape, domain))
    }

    pub fn diag(diagonal: &[El], domain: &Dom, shape: Option<(usize, usize)>) -> DomainMatrix {
        let shape = shape.unwrap_or((diagonal.len(), diagonal.len()));
        DomainMatrix::sparse(SDM::diag(diagonal, domain, shape))
    }

    /// `DomainMatrix.zeros(shape, domain)`, sparse whatever `fmt` says.
    pub fn zeros(shape: (usize, usize), domain: &Dom) -> DomainMatrix {
        DomainMatrix::sparse(SDM::zeros(shape, domain))
    }

    /// `A.unify_eq(B)`.
    pub fn unify_eq(&self, b: &DomainMatrix) -> bool {
        if self.shape() != b.shape() {
            return false;
        }
        if self.domain() == b.domain() {
            return self == b;
        }
        let (a, b) = self.unify(b, None);
        a == b
    }
}

/// `_collect_factors(factors_list)`.
fn collect_factors(list: Factors, k: &Dom) -> Factors {
    let mut factors: PyDict<Dup, i64> = PyDict::new();
    for (f, e) in list {
        *factors.setdefault_with(f, || 0) += e;
    }
    let mut out: Factors = factors.iter().map(|(f, e)| (f.clone(), *e)).collect();
    sort_factors(&mut out, k);
    out
}
