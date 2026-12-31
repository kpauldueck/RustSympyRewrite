//! `sympy.matrices`: explicit matrices and matrix expressions.
//!
//! An explicit matrix is a [`Mat`]: one of SymPy's four classes and an
//! [`Sdm`]. An immutable one is also an [`Expr`] (`Data::Matrix` holds the
//! [`Mat`], `args` the rows, columns and entries), so it can sit inside
//! other expressions; a mutable one only exists as a [`Mat`], and becomes an
//! immutable one wherever SymPy sympifies it.
//!
//! What a method does in place is done on `&mut Mat`; the callers that need
//! Python's object identity (`parsing::matobj`) share a `RefCell<Mat>`.
//!
//! The simplifying steps in the algorithms are in [`simp`].

pub mod arith;
pub mod basics;
pub mod decompositions;
pub mod definite;
pub mod determinant;
pub(crate) mod detpoly;
pub mod domains;
pub mod eigen;
pub mod expressions;
pub mod functions;
pub mod inverse;
pub(crate) mod numeric;
pub mod operators;
pub mod properties;
pub mod reductions;
pub mod sdm;
pub mod simp;
pub mod solvers;
pub mod special;

use std::sync::Arc;

use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;

pub use sdm::{Dom, Sdm};

/// The usable matrix classes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MatClass {
    /// `Matrix`, `MutableDenseMatrix`.
    Dense,
    /// `ImmutableMatrix`, `ImmutableDenseMatrix`.
    ImmutableDense,
    /// `SparseMatrix`, `MutableSparseMatrix`.
    Sparse,
    /// `ImmutableSparseMatrix`.
    ImmutableSparse,
    /// `MutableRepMatrix`, the base of the two mutable ones.
    Rep,
}

impl MatClass {
    pub const ALL: [MatClass; 5] = [
        MatClass::Dense,
        MatClass::ImmutableDense,
        MatClass::Sparse,
        MatClass::ImmutableSparse,
        MatClass::Rep,
    ];

    pub fn name(self) -> &'static str {
        match self {
            MatClass::Dense => "MutableDenseMatrix",
            MatClass::ImmutableDense => "ImmutableDenseMatrix",
            MatClass::Sparse => "MutableSparseMatrix",
            MatClass::ImmutableSparse => "ImmutableSparseMatrix",
            MatClass::Rep => "MutableRepMatrix",
        }
    }

    pub fn from_name(name: &str) -> Option<MatClass> {
        MatClass::ALL.into_iter().find(|c| c.name() == name)
    }

    pub fn is_sparse(self) -> bool {
        matches!(self, MatClass::Sparse | MatClass::ImmutableSparse)
    }

    pub fn is_mutable(self) -> bool {
        matches!(self, MatClass::Dense | MatClass::Sparse | MatClass::Rep)
    }

    /// `_class_priority`.
    pub fn priority(self) -> i32 {
        match self {
            MatClass::Sparse | MatClass::Rep => 3,
            MatClass::Dense => 4,
            MatClass::ImmutableDense => 8,
            MatClass::ImmutableSparse => 9,
        }
    }

    /// `_op_priority`, times 1000.
    pub fn op_priority(self) -> i32 {
        match self {
            MatClass::ImmutableDense => 10_001,
            _ => 10_010,
        }
    }

    /// `classof(A, B)`.
    pub fn of(self, other: MatClass) -> MatClass {
        if self.priority() > other.priority() {
            self
        } else {
            other
        }
    }

    /// The class of `m.as_immutable()`.
    pub fn immutable(self) -> MatClass {
        if self.is_sparse() {
            MatClass::ImmutableSparse
        } else {
            MatClass::ImmutableDense
        }
    }

    /// The class of `m.as_mutable()`.
    pub fn mutable(self) -> MatClass {
        match self {
            MatClass::Rep => MatClass::Rep,
            _ if self.is_sparse() => MatClass::Sparse,
            _ => MatClass::Dense,
        }
    }
}

/// An explicit matrix.
#[derive(Clone, Debug)]
pub struct Mat {
    pub cls: MatClass,
    pub rep: Sdm,
    /// Whether `rows` and `cols` are `Integer`s, not Python's ints: the
    /// constructor takes them from a matrix expression as they are. (What
    /// is computed from such a matrix is taken to have ints.)
    pub integer_size: bool,
}

/// The [`Mat`] of an immutable matrix's node. It says nothing that `args`
/// does not (but for the order of the stored entries and the domain), so it
/// takes no part in comparisons.
#[derive(Clone)]
pub(crate) struct MatData(pub(crate) Arc<Mat>);

impl PartialEq for MatData {
    fn eq(&self, other: &MatData) -> bool {
        self.0.rep.equal(&other.0.rep)
    }
}

impl MatData {
    /// The hash of the node: `RepMatrix.__eq__` ignores the class, so the
    /// dense and the sparse class share it.
    pub(crate) fn node_hash(&self) -> u64 {
        use std::hash::{Hash, Hasher};
        let rep = &self.0.rep;
        let entries = rep.items().fold(0u64, |acc, (at, e)| {
            let mut h = crate::expr::FxHasher::default();
            (at, e).hash(&mut h);
            acc.wrapping_add(h.finish())
        });
        let mut h = crate::expr::FxHasher::default();
        (
            C::ImmutableDenseMatrix as u16,
            rep.rows(),
            rep.cols(),
            entries,
        )
            .hash(&mut h);
        h.finish()
    }
}

impl Eq for MatData {}

impl std::hash::Hash for MatData {
    fn hash<H: std::hash::Hasher>(&self, _: &mut H) {}
}

impl PartialEq for Mat {
    /// `RepMatrix.__eq__`: the class does not matter.
    fn eq(&self, other: &Mat) -> bool {
        self.rep.equal(&other.rep)
    }
}

impl Mat {
    pub fn rows(&self) -> usize {
        self.rep.rows()
    }

    pub fn cols(&self) -> usize {
        self.rep.cols()
    }

    pub fn shape(&self) -> (usize, usize) {
        (self.rep.rows(), self.rep.cols())
    }

    pub fn is_square(&self) -> bool {
        self.rep.rows() == self.rep.cols()
    }

    /// `len(self)`.
    pub fn len(&self) -> usize {
        self.rep.rows() * self.rep.cols()
    }

    /// Whether the domain is ZZ or QQ.
    pub fn is_number_domain(&self) -> bool {
        self.rep.dom() != sdm::Dom::EXRAW
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn from_rep(cls: MatClass, rep: Sdm) -> Mat {
        Mat {
            cls,
            rep,
            integer_size: false,
        }
    }

    /// `cls._new(rows, cols, flat_list)`.
    pub fn new(cls: MatClass, rows: usize, cols: usize, flat: Vec<Expr>) -> Mat {
        assert_eq!(flat.len(), rows * cols);
        if flat.iter().any(|e| !e.is_a(Tag::Expr)) {
            crate::ctx::warn_deprecated();
        }
        let rep = if cls.is_sparse() {
            // SparseRepMatrix._handle_creation_inputs leaves out the zeros
            let items = flat
                .into_iter()
                .enumerate()
                .filter(|(_, e)| !sdm::is_zero_value(e))
                .map(|(n, e)| ((n / cols, n % cols), e))
                .collect();
            Sdm::from_items(rows, cols, items)
        } else {
            Sdm::from_flat(rows, cols, flat)
        };
        Mat {
            cls,
            rep,
            integer_size: false,
        }
    }

    /// `cls._new(rows, cols, entry)` with a function of the indices.
    pub fn from_fn(
        cls: MatClass,
        rows: usize,
        cols: usize,
        mut entry: impl FnMut(usize, usize) -> Expr,
    ) -> Mat {
        rsympy_num::limit::room_of::<Expr>(rows.saturating_mul(cols));
        let mut flat = Vec::with_capacity(rows * cols);
        for i in 0..rows {
            for j in 0..cols {
                rsympy_num::limit::tick();
                flat.push(entry(i, j));
            }
        }
        Mat::new(cls, rows, cols, flat)
    }

    /// `self._new(rows, cols, ...)`.
    pub fn like(&self, rows: usize, cols: usize, entry: impl FnMut(usize, usize) -> Expr) -> Mat {
        Mat::from_fn(self.cls, rows, cols, entry)
    }

    /// `cls._eval_from_dok(rows, cols, dok)`.
    pub fn from_dok(
        cls: MatClass,
        rows: usize,
        cols: usize,
        dok: Vec<((usize, usize), Expr)>,
    ) -> Mat {
        Mat {
            cls,
            rep: Sdm::from_items(rows, cols, dok),
            integer_size: false,
        }
    }

    /// `typ(self)`: another class with the same entries. The entries choose
    /// the domain again.
    pub fn convert(&self, cls: MatClass) -> Mat {
        Mat::from_dok(cls, self.rows(), self.cols(), self.todok())
    }

    /// `self.as_immutable()`.
    pub fn as_immutable(&self) -> Mat {
        match self.cls {
            MatClass::Dense => Mat {
                cls: MatClass::ImmutableDense,
                rep: self.rep.clone(),
                integer_size: self.integer_size,
            },
            // (a `Rep` has none in SymPy: this is for our own trees)
            MatClass::Sparse | MatClass::Rep => self.convert(self.cls.immutable()),
            _ => self.clone(),
        }
    }

    /// `self.as_mutable()`.
    pub fn as_mutable(&self) -> Mat {
        if matches!(self.cls, MatClass::Sparse | MatClass::Rep) {
            return self.clone(); // MutableRepMatrix.as_mutable
        }
        self.convert(self.cls.mutable())
    }

    /// `self[i, j]` with indices in range.
    pub fn get(&self, i: usize, j: usize) -> Expr {
        self.rep.get(i, j)
    }

    /// `self[n]`: row after row.
    pub fn nth(&self, n: usize) -> Expr {
        self.rep.get(n / self.cols(), n % self.cols())
    }

    /// `self[i, j] = e`.
    pub fn set(&mut self, i: usize, j: usize, e: Expr) {
        if !e.is_a(Tag::Expr) {
            crate::ctx::warn_deprecated();
        }
        self.rep.set(i, j, e);
    }

    /// `self.flat()`.
    pub fn flat(&self) -> Vec<Expr> {
        self.rep.to_flat()
    }

    /// `self.tolist()`.
    pub fn tolist(&self) -> Vec<Vec<Expr>> {
        (0..self.rows())
            .map(|i| (0..self.cols()).map(|j| self.get(i, j)).collect())
            .collect()
    }

    /// `self.todok()`: the nonzero entries in storage order.
    pub fn todok(&self) -> Vec<((usize, usize), Expr)> {
        self.rep.items().map(|(k, e)| (k, e.clone())).collect()
    }

    /// `self.values()`.
    pub fn values(&self) -> Vec<Expr> {
        self.rep.items().map(|(_, e)| e.clone()).collect()
    }

    /// The matrix as a SymPy object: `sympify(self)`, which makes a mutable
    /// one immutable.
    pub fn to_expr(&self) -> Expr {
        if self.cls.is_mutable() {
            return self.as_immutable().to_expr();
        }
        let (r, c) = (
            Expr::integer(self.rows() as i64),
            Expr::integer(self.cols() as i64),
        );
        let (cls, entries) = if self.cls == MatClass::ImmutableDense {
            (
                C::ImmutableDenseMatrix,
                crate::containers::tuple(self.flat()),
            )
        } else {
            let pairs = self
                .rep
                .items()
                .map(|((i, j), e)| {
                    let key = crate::containers::tuple(vec![
                        Expr::integer(i as i64),
                        Expr::integer(j as i64),
                    ]);
                    crate::containers::tuple(vec![key, e.clone()])
                })
                .collect();
            (C::ImmutableSparseMatrix, crate::containers::dict(pairs))
        };
        Expr::make(
            cls,
            Data::Matrix(MatData(Arc::new(self.clone()))),
            vec![r, c, entries],
        )
    }
}

#[doc(hidden)]
impl Expr {
    /// The matrix, when this is an `ImmutableDenseMatrix` or
    /// `ImmutableSparseMatrix` (`isinstance(self, MatrixBase)`).
    pub fn as_mat(&self) -> Option<&Mat> {
        match self.data() {
            Data::Matrix(m) => Some(&m.0),
            _ => None,
        }
    }
}

/// `sum(items)`: Python's, which starts with 0.
pub(crate) fn py_sum(items: impl IntoIterator<Item = Expr>) -> Expr {
    let mut items = items.into_iter();
    let Some(first) = items.next() else {
        return s::zero();
    };
    items.fold(crate::ops::reflected::add(&s::zero(), &first), |a, b| {
        crate::ops::add(&a, &b)
    })
}

pub(crate) fn shape_error(what: impl Into<String>) -> ! {
    raise(ErrorKind::ShapeError, what)
}

pub(crate) fn non_square() -> ! {
    raise(ErrorKind::NonSquareMatrixError, "")
}

pub(crate) fn non_invertible() -> ! {
    raise(
        ErrorKind::NonInvertibleMatrixError,
        "Matrix det == 0; not invertible.",
    )
}
