//! `sympy/polys/matrices`: matrices whose entries are elements of a domain.
//!
//! - [`ddm`]: `DDM`, dense, with the algorithms of `dense.py`.
//! - [`sdm`]: `SDM`, sparse.
//! - [`DomainMatrix`]: either of them, with `rref.py`.
//! - [`normalforms`], [`lll`], [`eigen`]: the files of those names.
//!
//! SymPy has a third form (`DFM`) that needs python-flint; the answers here
//! are those of SymPy without it, and `to_dfm_or_ddm` gives the `DDM`.

#![allow(clippy::needless_range_loop)] // (the loops of SymPy's code)

use std::borrow::Cow;

use rsympy_poly::densearith::{dup_mul, dup_mul_ground, dup_quo_ground};
use rsympy_poly::densetools::{dmp_clear_denoms, dup_content, dup_primitive, dup_transform};
use rsympy_poly::factortools::{dup_factor_list, sort_factors};
use rsympy_poly::{Dom, El, matrices as kernels};

use crate::error::{ErrorKind, not_ported, raise};
use crate::polys::domains::truthy;

pub mod ddm;
pub mod eigen;
pub mod lll;
pub mod normalforms;
mod rref;
pub mod sdm;

use ddm::{Ddm, Rows};
use sdm::Sdm;

/// `(rows, columns)`.
pub type Shape = (usize, usize);

fn shape_text(s: Shape) -> String {
    format!("({}, {})", s.0, s.1)
}

/// `DDM._check` and the first half of `DomainMatrix._check`.
fn check(a: &Dom, op: &str, b: &Dom, same_shape: bool, shapes: impl FnOnce() -> (String, String)) {
    if a != b {
        let (a, b) = (
            crate::polys::domains::name(a),
            crate::polys::domains::name(b),
        );
        raise(
            ErrorKind::DMDomainError,
            format!("Domain mismatch: {a} {op} {b}"),
        );
    }
    if !same_shape {
        let (a, b) = shapes();
        raise(
            ErrorKind::DMShapeError,
            format!("Shape mismatch: {a} {op} {b}"),
        );
    }
}

/// Whether `e` is of another type than the elements of `k`. (Python lets
/// `int`s stand in a matrix over QQ.)
pub fn elements_differ(e: &El, k: &Dom) -> bool {
    std::mem::discriminant(e) != std::mem::discriminant(&k.zero())
}

/// Whether a matrix over `k` may hold `e` although it is no element of `k`:
/// it can only be compared and written then.
pub fn tolerated(e: &El, k: &Dom) -> bool {
    matches!((k, e), (Dom::QQ, El::Int(_)) | (Dom::ZZ, El::Rat(_)))
}

/// The place that the Python index `i` has in a list of `n`.
pub fn place(i: i64, n: usize) -> Option<usize> {
    let n = i64::try_from(n).expect("a length");
    let i = if i < 0 { i + n } else { i };
    (0..n).contains(&i).then_some(i as usize)
}

/// `rep`: the matrix in one of its two forms.
#[derive(Clone, Debug)]
pub enum Rep {
    Dense(Ddm),
    Sparse(Sdm),
}

/// `fmt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Fmt {
    Dense,
    Sparse,
}

/// The two forms' method of one name, each giving its own form.
macro_rules! each {
    ($rep:expr, $m:ident => $e:expr) => {
        match $rep {
            Rep::Dense($m) => $e,
            Rep::Sparse($m) => $e,
        }
    };
}

/// A `DomainMatrix`.
#[derive(Clone, Debug)]
pub struct DomainMatrix {
    pub rep: Rep,
}

impl From<Ddm> for DomainMatrix {
    fn from(m: Ddm) -> Self {
        DomainMatrix { rep: Rep::Dense(m) }
    }
}

impl From<Sdm> for DomainMatrix {
    fn from(m: Sdm) -> Self {
        DomainMatrix {
            rep: Rep::Sparse(m),
        }
    }
}

impl PartialEq for DomainMatrix {
    /// `A == B`: a dense matrix equals no sparse one.
    fn eq(&self, other: &Self) -> bool {
        self.domain() == other.domain()
            && match (&self.rep, &other.rep) {
                (Rep::Dense(a), Rep::Dense(b)) => a == b,
                (Rep::Sparse(a), Rep::Sparse(b)) => a == b,
                _ => false,
            }
    }
}

/// The nonzero elements and where they are (`to_flat_nz`).
pub type Places = Vec<(usize, usize)>;

/// `(factor, multiplicity)`.
pub type Factors = Vec<(Vec<El>, i64)>;

impl DomainMatrix {
    pub fn domain(&self) -> &Dom {
        each!(&self.rep, m => &m.domain)
    }

    /// Whether every element is one of the domain.
    pub fn is_pure(&self) -> bool {
        let k = self.domain();
        match &self.rep {
            Rep::Dense(m) => !m.rows.iter().flatten().any(|e| elements_differ(e, k)),
            Rep::Sparse(m) => {
                let mut rows = m.map.values();
                !rows.any(|r| r.values().any(|e| elements_differ(e, k)))
            }
        }
    }

    pub fn shape(&self) -> Shape {
        each!(&self.rep, m => m.shape)
    }

    pub fn fmt(&self) -> Fmt {
        match self.rep {
            Rep::Dense(_) => Fmt::Dense,
            Rep::Sparse(_) => Fmt::Sparse,
        }
    }

    // ----- making them -----

    /// `DomainMatrix(rows, shape, domain)` with a list of lists.
    pub fn dense(rows: Rows, shape: Shape, domain: &Dom) -> Self {
        Ddm::new(rows, shape, domain).into()
    }

    pub fn from_dok(
        items: impl IntoIterator<Item = ((usize, usize), El)>,
        shape: Shape,
        domain: &Dom,
    ) -> Self {
        Sdm::from_dok(items, shape, domain).into()
    }

    pub fn eye(shape: Shape, domain: &Dom) -> Self {
        Sdm::eye(shape, domain).into()
    }

    pub fn zeros(shape: Shape, domain: &Dom) -> Self {
        Sdm::zeros(shape, domain).into()
    }

    pub fn ones(shape: Shape, domain: &Dom) -> Self {
        Ddm::ones(shape, domain).into()
    }

    pub fn diag(diagonal: &[El], domain: &Dom, shape: Option<Shape>) -> Self {
        Sdm::diag(diagonal, domain, shape).into()
    }

    // ----- the two forms -----

    pub fn to_ddm(&self) -> Ddm {
        match &self.rep {
            Rep::Dense(m) => m.clone(),
            Rep::Sparse(m) => m.to_ddm(),
        }
    }

    pub fn to_sdm(&self) -> Sdm {
        match &self.rep {
            Rep::Dense(m) => m.to_sdm(),
            Rep::Sparse(m) => m.clone(),
        }
    }

    pub fn to_dense(&self) -> Self {
        self.to_ddm().into()
    }

    pub fn to_sparse(&self) -> Self {
        self.to_sdm().into()
    }

    pub fn to_fmt(&self, fmt: Fmt) -> Self {
        match fmt {
            Fmt::Dense => self.to_dense(),
            Fmt::Sparse => self.to_sparse(),
        }
    }

    pub fn to_list(&self) -> Rows {
        match &self.rep {
            Rep::Dense(m) => m.rows.clone(),
            Rep::Sparse(m) => m.to_list(),
        }
    }

    /// `to_flat_nz()` without the shape.
    pub fn to_flat_nz(&self) -> (Vec<El>, Places) {
        let (places, elements) = match &self.rep {
            Rep::Dense(m) => {
                let mut out: (Vec<_>, Vec<_>) = (vec![], vec![]);
                for (i, r) in m.rows.iter().enumerate() {
                    for (j, e) in r.iter().enumerate() {
                        if truthy(&m.domain, e) {
                            out.0.push((i, j));
                            out.1.push(e.clone());
                        }
                    }
                }
                out
            }
            Rep::Sparse(m) => m.items().into_iter().unzip(),
        };
        (elements, places)
    }

    /// `from_flat_nz(elements, (places, self.shape), domain)`, in the form of
    /// `self`.
    pub fn from_flat_nz(&self, elements: Vec<El>, places: &[(usize, usize)], domain: &Dom) -> Self {
        let items = places.iter().copied().zip(elements);
        DomainMatrix::from_dok(items, self.shape(), domain).to_fmt(self.fmt())
    }

    /// `rep.getitem(i, j)`.
    pub fn get(&self, i: usize, j: usize) -> El {
        match &self.rep {
            Rep::Dense(m) => m.rows[i][j].clone(),
            Rep::Sparse(m) => m.get(i, j),
        }
    }

    /// `self[rows, cols]` with two slices.
    pub fn extract_slice(&self, rows: &[usize], cols: &[usize]) -> Self {
        match &self.rep {
            Rep::Dense(m) => m.select(rows, cols).into(),
            Rep::Sparse(m) => m.extract_slice(rows, cols).into(),
        }
    }

    pub fn extract(&self, rows: &[i64], cols: &[i64]) -> Self {
        each!(&self.rep, m => m.extract(rows, cols).into())
    }

    fn extract_places(&self, rows: &[usize], cols: &[usize]) -> Self {
        let ints = |v: &[usize]| v.iter().map(|i| *i as i64).collect::<Vec<_>>();
        self.extract(&ints(rows), &ints(cols))
    }

    pub fn transpose(&self) -> Self {
        each!(&self.rep, m => m.transpose().into())
    }

    // ----- domains -----

    pub fn convert_to(&self, k: &Dom) -> Self {
        each!(&self.rep, m => m.convert_to(k).into())
    }

    pub fn to_field(&self) -> Self {
        self.convert_to(&self.domain().get_field())
    }

    pub fn to_sympy(&self) -> Self {
        self.convert_to(&crate::polys::domains::exraw_domain())
    }

    /// `_unify_domain(*matrices)`.
    pub fn unify_domain<'a>(matrices: &[&'a DomainMatrix]) -> Vec<Cow<'a, DomainMatrix>> {
        let first = matrices[0].domain();
        if matrices.iter().all(|m| m.domain() == first) {
            return matrices.iter().map(|m| Cow::Borrowed(*m)).collect();
        }
        let k = matrices[1..]
            .iter()
            .fold(first.clone(), |k, m| k.unify(m.domain()));
        let convert = |m: &&DomainMatrix| Cow::Owned(m.convert_to(&k));
        matrices.iter().map(convert).collect()
    }

    /// `matrices[0].unify(*matrices[1:], fmt=fmt)`.
    pub fn unify_all<'a>(
        matrices: &[&'a DomainMatrix],
        fmt: Option<Fmt>,
    ) -> Vec<Cow<'a, DomainMatrix>> {
        let all = DomainMatrix::unify_domain(matrices);
        match fmt {
            Some(fmt) if all.iter().any(|m| m.fmt() != all[0].fmt()) => {
                all.iter().map(|m| Cow::Owned(m.to_fmt(fmt))).collect()
            }
            _ => all,
        }
    }

    // ----- arithmetic -----

    fn check(&self, op: &str, b: &Self, same: bool) {
        check(self.domain(), op, b.domain(), same, || {
            (shape_text(self.shape()), shape_text(b.shape()))
        });
        if self.fmt() != b.fmt() {
            let name = |f| match f {
                Fmt::Dense => "dense",
                Fmt::Sparse => "sparse",
            };
            raise(
                ErrorKind::DMFormatError,
                format!(
                    "Format mismatch: {} {op} {}",
                    name(self.fmt()),
                    name(b.fmt())
                ),
            );
        }
    }

    pub fn add(&self, b: &Self) -> Self {
        self.check("+", b, self.shape() == b.shape());
        match (&self.rep, &b.rep) {
            (Rep::Dense(a), Rep::Dense(b)) => a.add(b).into(),
            (Rep::Sparse(a), Rep::Sparse(b)) => a.add(b).into(),
            _ => unreachable!("one form"),
        }
    }

    pub fn sub(&self, b: &Self) -> Self {
        self.check("-", b, self.shape() == b.shape());
        match (&self.rep, &b.rep) {
            (Rep::Dense(a), Rep::Dense(b)) => a.sub(b).into(),
            (Rep::Sparse(a), Rep::Sparse(b)) => a.sub(b).into(),
            _ => unreachable!("one form"),
        }
    }

    pub fn neg(&self) -> Self {
        each!(&self.rep, m => m.neg().into())
    }

    /// `mul(b)`: times an element of the domain.
    pub fn mul(&self, b: &El) -> Self {
        each!(&self.rep, m => m.mul(b).into())
    }

    /// `rmul(b)`: an element of the domain times this.
    pub fn rmul(&self, b: &El) -> Self {
        each!(&self.rep, m => m.rmul(b).into())
    }

    pub fn matmul(&self, b: &Self) -> Self {
        self.check("*", b, self.shape().1 == b.shape().0);
        match (&self.rep, &b.rep) {
            (Rep::Dense(a), Rep::Dense(b)) => a.matmul(b).into(),
            (Rep::Sparse(a), Rep::Sparse(b)) => a.matmul(b).into(),
            _ => unreachable!("one form"),
        }
    }

    fn scale(&self, b: &El, reverse: bool) -> Self {
        let k = self.domain();
        if *b == k.zero() {
            DomainMatrix::zeros(self.shape(), k)
        } else if *b == k.one() {
            self.clone()
        } else if reverse {
            self.rmul(b)
        } else {
            self.mul(b)
        }
    }

    pub fn scalarmul(&self, b: &El) -> Self {
        self.scale(b, false)
    }

    pub fn rscalarmul(&self, b: &El) -> Self {
        self.scale(b, true)
    }

    pub fn mul_elementwise(&self, b: &Self) -> Self {
        if self.domain() != b.domain() {
            raise(ErrorKind::AssertionError, "");
        }
        match (&self.rep, &b.rep) {
            (Rep::Dense(a), Rep::Dense(b)) => a.mul_elementwise(b).into(),
            (Rep::Sparse(a), Rep::Sparse(b)) => a.mul_elementwise(b).into(),
            _ => crate::error::not_ported("mul_elementwise of a dense and a sparse matrix"),
        }
    }

    /// Both as `A <op> B` has them.
    fn operands<'a>(&'a self, b: &'a Self) -> (Cow<'a, Self>, Cow<'a, Self>) {
        let mut v = DomainMatrix::unify_all(&[self, b], Some(Fmt::Dense));
        let b = v.pop().expect("two");
        (v.pop().expect("two"), b)
    }

    /// `A + B`.
    pub fn plus(&self, b: &Self) -> Self {
        let (a, b) = self.operands(b);
        a.add(&b)
    }

    /// `A - B`.
    pub fn minus(&self, b: &Self) -> Self {
        let (a, b) = self.operands(b);
        a.sub(&b)
    }

    /// `A * B`.
    pub fn times(&self, b: &Self) -> Self {
        let (a, b) = self.operands(b);
        a.matmul(&b)
    }

    /// `A / DomainScalar(b, k)`.
    pub fn div(&self, b: &El, k: &Dom) -> Self {
        if let (Dom::ZZ, Dom::ZZ, El::Int(d)) = (self.domain(), k, b)
            && !d.is_zero()
            && !d.is_one()
        {
            // what the steps below come to, with one gcd an element
            let over = |e: &El| match e {
                El::Int(n) => {
                    El::Rat(rsympy_num::Rational::new(n.clone(), d.clone()).expect("d is nonzero"))
                }
                _ => unreachable!("an element of ZZ"),
            };
            return match &self.rep {
                Rep::Dense(m) => {
                    let mut m = m.map(over);
                    m.domain = Dom::QQ;
                    m.into()
                }
                Rep::Sparse(m) => Sdm::new(m.map(&Dom::QQ, over), m.shape, &Dom::QQ).into(),
            };
        }
        let field = self.to_field();
        let unified = field.domain().unify(k);
        let a = field.convert_to(&unified);
        let b = unified.convert_from(b, k);
        if b == unified.zero() {
            raise(ErrorKind::ZeroDivisionError, "");
        }
        if b == unified.one() {
            return a;
        }
        a.mul(&unified.truediv(&unified.one(), &b))
    }

    /// `A.pow(n)`.
    pub fn pow(&self, n: i64) -> Self {
        let (rows, cols) = self.shape();
        if rows != cols {
            raise(
                ErrorKind::DMNonSquareMatrixError,
                "Power of a nonsquare matrix",
            );
        }
        match n {
            ..0 => raise(ErrorKind::NotImplementedError, "Negative powers"),
            0 => DomainMatrix::eye((rows, rows), self.domain()),
            1 => self.clone(),
            n if n % 2 == 1 => self.times(&self.pow(n - 1)),
            n => {
                let half = self.pow(n / 2);
                half.times(&half)
            }
        }
    }

    pub fn hstack(&self, others: &[&Self]) -> Self {
        self.stack(others, self.fmt(), true)
    }

    pub fn vstack(&self, others: &[&Self]) -> Self {
        self.stack(others, Fmt::Dense, false)
    }

    fn stack(&self, others: &[&Self], fmt: Fmt, across: bool) -> Self {
        let mut all = vec![self];
        all.extend(others);
        let all = DomainMatrix::unify_all(&all, Some(fmt));
        match &all[0].rep {
            Rep::Dense(a) => {
                let rest: Vec<&Ddm> = all[1..]
                    .iter()
                    .filter_map(|m| match &m.rep {
                        Rep::Dense(m) => Some(m),
                        Rep::Sparse(_) => None,
                    })
                    .collect();
                if across {
                    a.hstack(&rest).into()
                } else {
                    a.vstack(&rest).into()
                }
            }
            Rep::Sparse(a) => {
                let rest: Vec<&Sdm> = all[1..]
                    .iter()
                    .filter_map(|m| match &m.rep {
                        Rep::Sparse(m) => Some(m),
                        Rep::Dense(_) => None,
                    })
                    .collect();
                if across {
                    a.hstack(&rest).into()
                } else {
                    a.vstack(&rest).into()
                }
            }
        }
    }

    // ----- what they are -----

    pub fn nnz(&self) -> usize {
        each!(&self.rep, m => m.nnz())
    }

    pub fn is_zero_matrix(&self) -> bool {
        match &self.rep {
            Rep::Dense(m) => m.is_zero_matrix(),
            Rep::Sparse(m) => m.map.is_empty(),
        }
    }

    pub fn is_upper(&self) -> bool {
        each!(&self.rep, m => m.is_upper())
    }

    pub fn is_lower(&self) -> bool {
        each!(&self.rep, m => m.is_lower())
    }

    pub fn is_diagonal(&self) -> bool {
        self.is_upper() && self.is_lower()
    }

    pub fn is_square(&self) -> bool {
        self.shape().0 == self.shape().1
    }

    pub fn diagonal(&self) -> Vec<El> {
        each!(&self.rep, m => m.diagonal())
    }

    fn square(&self, message: &str) -> usize {
        if !self.is_square() {
            raise(ErrorKind::DMNonSquareMatrixError, message.to_string());
        }
        self.shape().0
    }

    fn field(&self, message: &str) {
        if !self.domain().is_field() {
            raise(ErrorKind::DMNotAField, message.to_string());
        }
    }

    pub fn scc(&self) -> Vec<Vec<usize>> {
        self.square("Matrix must be square for scc");
        match &self.rep {
            Rep::Dense(m) => m.to_sdm().scc(),
            Rep::Sparse(m) => m.scc(),
        }
    }

    // ----- denominators and common factors -----

    /// The associated ring if there is one.
    fn ring(&self) -> Dom {
        let k = self.domain();
        if k.has_assoc_ring() {
            k.get_ring()
        } else {
            k.clone()
        }
    }

    /// `clear_denoms(convert)`: `(den, num)`, `den` in the ring.
    pub fn clear_denoms(&self, convert: bool) -> ((El, Dom), Self) {
        let (elements, places) = self.to_flat_nz();
        let (k0, k1) = (self.domain().clone(), self.ring());
        let (den, elements) = dmp_clear_denoms(&elements, 0, &k0, Some(&k1), convert);
        let num = self.from_flat_nz(elements, &places, if convert { &k1 } else { &k0 });
        ((den, k1), num)
    }

    /// `clear_denoms_rowwise(convert)`: `(den, num)`, `den` a diagonal
    /// matrix over the ring.
    pub fn clear_denoms_rowwise(&self, convert: bool) -> (Self, Self) {
        let (k0, k1) = (self.domain().clone(), self.ring());
        // (a zero row has the 1 of the field)
        let mut diagonal = vec![k0.one(); self.shape().0];
        let mut touched = vec![false; self.shape().0];
        let mut items = vec![];
        let sdm = match &self.rep {
            Rep::Sparse(m) => Cow::Borrowed(m),
            Rep::Dense(m) => Cow::Owned(m.to_sdm()),
        };
        for (i, row) in sdm.map.iter() {
            let elements: Vec<El> = row.values().cloned().collect();
            let (den, elements) = dmp_clear_denoms(&elements, 0, &k0, Some(&k1), convert);
            diagonal[*i] = den;
            touched[*i] = true;
            items.extend(row.keys().map(|j| (*i, *j)).zip(elements));
        }
        if k0 != k1 {
            for (e, touched) in diagonal.iter_mut().zip(touched) {
                if !touched {
                    // SymPy leaves the field's 1 in the matrix over the ring
                    *e = k1.one();
                }
            }
        }
        let num = DomainMatrix::from_dok(items, self.shape(), if convert { &k1 } else { &k0 });
        (
            DomainMatrix::diag(&diagonal, &k1, None),
            num.to_fmt(self.fmt()),
        )
    }

    /// `cancel_denom(denom)`.
    pub fn cancel_denom(&self, denom: &El) -> (Self, El) {
        let k = self.domain();
        if k.is_zero(denom) {
            raise(ErrorKind::ZeroDivisionError, "denominator is zero");
        } else if k.is_one(denom) {
            return (self.clone(), denom.clone());
        }
        let (mut elements, places) = self.to_flat_nz();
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
        (self.from_flat_nz(elements, &places, k), denom)
    }

    /// `cancel_denom_elementwise(denom)`: `(numers, denoms)`.
    pub fn cancel_denom_elementwise(&self, denom: &El) -> (Self, Self) {
        let k = self.domain();
        if k.is_zero(denom) {
            raise(ErrorKind::ZeroDivisionError, "denominator is zero");
        } else if k.is_one(denom) {
            return (self.clone(), DomainMatrix::ones(self.shape(), k));
        }
        let (elements, places) = self.to_flat_nz();
        if elements.is_empty() {
            raise(
                ErrorKind::ValueError,
                "not enough values to unpack (expected 3, got 0)",
            );
        }
        let (numers, denoms) = elements
            .iter()
            .map(|e| {
                let (_, n, d) = k.cofactors(e, denom);
                (n, d)
            })
            .unzip();
        (
            self.from_flat_nz(numers, &places, k),
            self.from_flat_nz(denoms, &places, k),
        )
    }

    pub fn content(&self) -> El {
        dup_content(&self.to_flat_nz().0, self.domain())
    }

    pub fn primitive(&self) -> (El, Self) {
        let k = self.domain();
        let (elements, places) = self.to_flat_nz();
        let (content, prims) = dup_primitive(&elements, k);
        (content, self.from_flat_nz(prims, &places, k))
    }

    // ----- reduced row echelon form -----

    /// `rref()`.
    pub fn rref(&self) -> (Self, Vec<usize>) {
        rref::rref(self, "auto")
    }

    pub fn rref_with(&self, method: &str) -> (Self, Vec<usize>) {
        rref::rref(self, method)
    }

    /// `rref_den()`: `(rref, den, pivots)`, the matrix not divided by `den`.
    pub fn rref_den(&self) -> (Self, El, Vec<usize>) {
        rref::rref_den(self, "auto", true)
    }

    pub fn rref_den_with(&self, method: &str, keep_domain: bool) -> (Self, El, Vec<usize>) {
        rref::rref_den(self, method, keep_domain)
    }

    pub fn rank(&self) -> usize {
        self.rref().1.len()
    }

    pub fn columnspace(&self) -> Self {
        self.field("Not a field");
        let rows: Vec<usize> = (0..self.shape().0).collect();
        self.extract_places(&rows, &self.rref().1)
    }

    pub fn rowspace(&self) -> Self {
        self.field("Not a field");
        let rows: Vec<usize> = (0..self.rank()).collect();
        let cols: Vec<usize> = (0..self.shape().1).collect();
        self.extract_places(&rows, &cols)
    }

    pub fn nullspace(&self, divide_last: bool) -> Self {
        let k = self.domain();
        if divide_last {
            self.field("Cannot normalize vectors over a non-field");
            let (rref, pivots) = self.rref();
            return rref.nullspace_from_rref(Some(&pivots));
        }
        let (mut rref, den, pivots) = self.rref_den();
        // the sign of the denominator goes into the matrix
        let u = k.canonical_unit(&den);
        if u != k.one() {
            rref = rref.scalarmul(&u);
        }
        rref.nullspace_from_rref(Some(&pivots))
    }

    pub fn nullspace_from_rref(&self, pivots: Option<&[usize]>) -> Self {
        each!(&self.rep, m => m.nullspace_from_rref(pivots).0.into())
    }

    // ----- inverse, determinant, equations -----

    pub fn inv(&self) -> Self {
        self.field("Not a field");
        self.square("");
        match &self.rep {
            Rep::Dense(m) => m.inv().into(),
            Rep::Sparse(m) => m.to_ddm().inv().to_sdm().into(),
        }
    }

    pub fn det(&self) -> El {
        self.square("");
        match &self.rep {
            Rep::Dense(m) => m.det(),
            Rep::Sparse(m) => m.to_ddm().det(),
        }
    }

    /// `adj_det()`: `(adjugate, determinant)`.
    pub fn adj_det(&self) -> (Self, El) {
        let m = self.shape().0;
        let eye = DomainMatrix::eye((m, m), self.domain());
        let (adj, det) = self.solve_den_charpoly(&eye, None, false);
        match self.fmt() {
            Fmt::Dense => (adj.to_dense(), det),
            Fmt::Sparse => (adj, det),
        }
    }

    /// `inv_den(method)`: `(inverse times den, den)`.
    pub fn inv_den(&self, method: Option<&str>) -> (Self, El) {
        self.solve_den(&DomainMatrix::eye(self.shape(), self.domain()), method)
    }

    pub fn solve_den(&self, b: &Self, method: Option<&str>) -> (Self, El) {
        if self.shape().0 != b.shape().0 {
            raise(ErrorKind::DMShapeError, "Matrix equation shape mismatch.");
        }
        match method.unwrap_or("rref") {
            "rref" => self.solve_den_rref(b),
            "charpoly" => {
                self.square("method='charpoly' requires a square matrix.");
                self.solve_den_charpoly(b, None, true)
            }
            _ => raise(
                ErrorKind::DMBadInputError,
                "method should be 'rref' or 'charpoly'",
            ),
        }
    }

    pub fn solve_den_rref(&self, b: &Self) -> (Self, El) {
        let (m, n) = self.shape();
        if m != b.shape().0 {
            raise(ErrorKind::DMShapeError, "Matrix equation shape mismatch.");
        }
        if m < n {
            raise(ErrorKind::DMShapeError, "Underdetermined matrix equation.");
        }
        let (rref, den, pivots) = self.hstack(&[b]).rref_den();
        if pivots.len() != n || pivots.last().is_some_and(|p| *p >= n) {
            raise(
                ErrorKind::DMNonInvertibleMatrixError,
                "Non-unique solution.",
            );
        }
        let rows: Vec<usize> = (0..n).collect();
        let cols: Vec<usize> = (n..rref.shape().1).collect();
        (rref.extract_slice(&rows, &cols), den)
    }

    /// `solve_den_charpoly(b, cp, check)`.
    pub fn solve_den_charpoly(&self, b: &Self, cp: Option<&[El]>, check: bool) -> (Self, El) {
        let unified = DomainMatrix::unify_domain(&[self, b]);
        let b = &unified[1];
        let m = self.square("Matrix must be square");
        if b.shape().0 != m {
            raise(
                ErrorKind::DMShapeError,
                "Matrix and vector must have the same number of rows",
            );
        }
        let (f, det) = self.adj_poly_det(cp);
        if check && !det.truthy() {
            raise(
                ErrorKind::DMNonInvertibleMatrixError,
                "Matrix is not invertible",
            );
        }
        (self.eval_poly_mul(&f, b), det)
    }

    /// `adj_poly_det(cp)`: the adjugate as a polynomial in the matrix, and
    /// the determinant.
    pub fn adj_poly_det(&self, cp: Option<&[El]>) -> (Vec<El>, El) {
        self.square("Matrix must be square");
        let k = self.domain();
        let cp = cp.map_or_else(|| self.charpoly(), <[El]>::to_vec);
        let (last, rest) = cp.split_last().expect("a polynomial");
        if cp.len() % 2 == 1 {
            (rest.iter().map(|c| k.neg(c)).collect(), last.clone())
        } else {
            (rest.to_vec(), k.neg(last))
        }
    }

    /// `eval_poly(p)`: the polynomial at this matrix.
    pub fn eval_poly(&self, p: &[El]) -> Self {
        self.square("Matrix must be square");
        let Some((first, rest)) = p.split_first() else {
            return DomainMatrix::zeros(self.shape(), self.domain());
        };
        self.check_scalar();
        let eye = DomainMatrix::eye(self.shape(), self.domain());
        self.horner(eye.rscalarmul(first), rest, &eye)
    }

    /// `c * self` for an element `c`: `Expression.__mul__` sympifies the
    /// matrix, which fails.
    fn check_scalar(&self) {
        if matches!(self.domain(), Dom::EX(_)) {
            raise(ErrorKind::TypeError, "'method' object is not iterable");
        }
    }

    /// `eval_poly_mul(p, B)`: `p(self)*B`.
    pub fn eval_poly_mul(&self, p: &[El], b: &Self) -> Self {
        let n = self.square("Matrix must be square");
        if b.shape().0 != n {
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
        self.horner(b.rscalarmul(first), rest, b)
    }

    /// `m = self*m + c*b` for every `c`.
    fn horner(&self, m: Self, coeffs: &[El], b: &Self) -> Self {
        let composite = self.domain().is_composite();
        coeffs.iter().fold(m, |m, c| {
            if composite && !c.truthy() {
                // (0 times anything is a 0 of the ring, no matrix)
                raise(ErrorKind::TypeError, "unsupported operand type(s) for +");
            }
            self.times(&m).plus(&b.rscalarmul(c))
        })
    }

    pub fn lu(&self) -> (Self, Self, Vec<(usize, usize)>) {
        self.field("Not a field");
        let (l, u, swaps) = self.to_ddm().lu();
        (self.like(l), self.like(u), swaps)
    }

    /// The matrix in the form of `self`.
    fn like(&self, m: Ddm) -> Self {
        match self.fmt() {
            Fmt::Dense => m.into(),
            Fmt::Sparse => m.to_sdm().into(),
        }
    }

    pub fn qr(&self) -> (Self, Self) {
        let (q, r) = self.to_ddm().qr();
        (self.like(q), self.like(r))
    }

    pub fn lu_solve(&self, rhs: &Self) -> Self {
        if self.shape().0 != rhs.shape().0 {
            raise(ErrorKind::DMShapeError, "Shape");
        }
        self.field("Not a field");
        if self.fmt() == Fmt::Dense
            && let Rep::Sparse(b) = &rhs.rep
        {
            self.lu_solve_rows(b);
        }
        self.like(self.to_ddm().lu_solve(&rhs.to_ddm()))
    }

    /// What `DDM.lu_solve` does with an `SDM`, whose rows are in a dict where
    /// it expects lists: returns if that makes no difference.
    fn lu_solve_rows(&self, b: &Sdm) {
        let (m, n) = self.shape();
        let swapped = !self.to_ddm().lu().2.is_empty();
        if swapped && m >= n && b.map.len() == m {
            raise(ErrorKind::TypeError, "'int' object is not subscriptable");
        }
        if swapped || b.nnz() != m * b.shape.1 {
            not_ported("DomainMatrix.lu_solve of a dense and a sparse matrix");
        }
    }

    /// `(P, L, D, U)`.
    pub fn fflu(&self) -> [Self; 4] {
        self.to_ddm().fflu().map(|m| self.like(m))
    }

    /// `_solve(b)`: `(particular, nullspace)`.
    pub fn solve(&self, b: &Self) -> (Self, Self) {
        if self.shape().0 != b.shape().0 {
            raise(ErrorKind::DMShapeError, "Shape");
        }
        if self.domain() != b.domain() || !self.domain().is_field() {
            raise(ErrorKind::DMNotAField, "Not a field");
        }
        let (rref, _) = self.hstack(&[b]).rref();
        let (rows, cols) = rref.shape();
        let all = |n: usize| (0..n).collect::<Vec<usize>>();
        let left = rref.extract_slice(&all(rows), &all(cols - 1));
        (rref.particular(), left.rep_nullspace())
    }

    fn particular(&self) -> Self {
        match &self.rep {
            Rep::Dense(m) => m.to_sdm().particular().to_ddm().into(),
            Rep::Sparse(m) => m.particular().into(),
        }
    }

    /// `rep.nullspace()`.
    fn rep_nullspace(&self) -> Self {
        each!(&self.rep, m => m.nullspace().0.into())
    }

    // ----- characteristic polynomial -----

    pub fn charpoly(&self) -> Vec<El> {
        self.product_of_blocks(Self::charpoly_base)
    }

    /// `charpoly()`, where the terms of an element that is a polynomial may
    /// be in another order.
    pub fn charpoly_in_any_order(&self) -> Vec<El> {
        self.product_of_blocks(|block| {
            let quick = || {
                let rows = block.to_ddm().rows;
                crate::matrices::detpoly::charpoly(&rows)
                    .or_else(|| kernels::charpoly_of_polynomials(&rows, block.domain()))
            };
            match block.domain() {
                Dom::Poly(_) => quick().unwrap_or_else(|| block.charpoly_base()),
                _ => block.charpoly_base(),
            }
        })
    }

    fn product_of_blocks(&self, base: impl Fn(&Self) -> Vec<El>) -> Vec<El> {
        let k = self.domain();
        let mut cp = vec![k.one()];
        for (f, n) in self.factor_blocks(base) {
            for _ in 0..n {
                cp = dup_mul(&cp, &f, k);
            }
        }
        cp
    }

    /// `charpoly_factor_list()`: the irreducible factors.
    pub fn charpoly_factor_list(&self) -> Factors {
        let k = self.domain();
        let mut out = vec![];
        for (f, n) in self.charpoly_factor_blocks() {
            let (_, factors) = dup_factor_list(&f, k);
            out.extend(factors.into_iter().map(|(g, m)| (g, m * n)));
        }
        collect_factors(out, k)
    }

    /// `charpoly_factor_blocks()`: a factor for each strongly connected
    /// component.
    pub fn charpoly_factor_blocks(&self) -> Factors {
        self.factor_blocks(Self::charpoly_base)
    }

    fn factor_blocks(&self, base: impl Fn(&Self) -> Vec<El>) -> Factors {
        self.square("not square");
        let block = |v: Vec<usize>| (base(&self.extract_places(&v, &v)), 1);
        collect_factors(self.scc().into_iter().map(block).collect(), self.domain())
    }

    pub fn charpoly_base(&self) -> Vec<El> {
        let k = self.domain();
        let (nnz, n) = (self.nnz(), self.shape().0);
        if n == 0 {
            raise(ErrorKind::ZeroDivisionError, "division by zero");
        }
        // (the density is below a half)
        let m = self.to_fmt(if 2 * nnz < n * n {
            Fmt::Sparse
        } else {
            Fmt::Dense
        });
        if !(k.is_field() && k.has_assoc_ring()) {
            return m.charpoly_berk();
        }
        let ((d, ring), m) = m.clear_denoms(true);
        let cp: Vec<El> = m
            .charpoly_berk()
            .iter()
            .map(|c| k.convert_from(c, &ring))
            .collect();
        let q = [k.truediv(&k.one(), &k.convert_from(&d, &ring))];
        dup_transform(&cp, &[k.one(), k.zero()], &q, k)
    }

    pub fn charpoly_berk(&self) -> Vec<El> {
        each!(&self.rep, m => m.charpoly())
    }

    // ----- lattices -----

    pub fn lll(&self, delta: &rsympy_num::Rational) -> Self {
        self.like(lll::reduce(&self.to_ddm(), delta, false).0)
    }

    pub fn lll_transform(&self, delta: &rsympy_num::Rational) -> (Self, Self) {
        let (y, t) = lll::reduce(&self.to_ddm(), delta, true);
        (self.like(y), self.like(t.expect("asked for")))
    }

    /// `unify_eq(B)`.
    pub fn unify_eq(&self, b: &Self) -> bool {
        if self.shape() != b.shape() {
            return false;
        }
        let v = DomainMatrix::unify_domain(&[self, b]);
        v[0] == v[1]
    }
}

/// `_collect_factors(factors_list)`.
fn collect_factors(factors: Factors, k: &Dom) -> Factors {
    let mut out: Factors = vec![];
    for (f, n) in factors {
        match out.iter_mut().find(|(g, _)| *g == f) {
            Some((_, m)) => *m += n,
            None => out.push((f, n)),
        }
    }
    sort_factors(&mut out, k);
    out
}
