//! Shapes, parts and entry-by-entry operations of explicit matrices.

use super::{Mat, MatClass, non_square, sdm, shape_error};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;

impl Mat {
    /// `self.transpose()`.
    pub fn transpose(&self) -> Mat {
        Mat::from_rep(self.cls, self.rep.transpose())
    }

    /// `self.conjugate()`.
    pub fn conjugate(&self) -> Mat {
        if self.rep.dom() != super::Dom::EXRAW {
            return self.clone();
        }
        Mat::from_rep(self.cls, self.rep.applyfunc(Expr::conjugate))
    }

    /// `self.adjoint()`, `self.H`.
    pub fn adjoint(&self) -> Mat {
        self.transpose().applyfunc(&mut Expr::adjoint)
    }

    /// `abs(self)`.
    pub fn abs(&self) -> Mat {
        Mat::from_rep(self.cls, self.rep.applyfunc(ops::abs))
    }

    /// `self.applyfunc(f)`. `f` is called on the entries that are stored,
    /// and for a dense matrix on zero when some are not.
    pub fn applyfunc(&self, f: &mut dyn FnMut(&Expr) -> Expr) -> Mat {
        let (rows, cols) = self.shape();
        let dok = self.todok();
        if self.cls.is_sparse() {
            let dok = dok
                .into_iter()
                .map(|(k, v)| (k, f(&v)))
                .filter(|(_, v)| sdm::nonzero(v))
                .collect();
            return Mat::from_dok(self.cls, rows, cols, dok);
        }
        let len = dok.len();
        let fdok: Vec<_> = dok.into_iter().map(|(k, v)| (k, f(&v))).collect();
        if len < rows * cols {
            let fzero = f(&s::zero());
            if !fzero.is_cls(crate::generated::ClassId::Zero) {
                let mut flat = vec![fzero; rows * cols];
                for ((i, j), v) in fdok {
                    flat[i * cols + j] = v;
                }
                return Mat::new(self.cls, rows, cols, flat);
            }
        }
        Mat::from_dok(self.cls, rows, cols, fdok)
    }

    /// `self.extract(rowsList, colsList)` with indices in range.
    pub fn extract(&self, rows: &[usize], cols: &[usize]) -> Mat {
        Mat::from_rep(self.cls, self.rep.extract(rows, cols))
    }

    /// `self[r0:r1, c0:c1]`.
    pub fn block(&self, rows: std::ops::Range<usize>, cols: std::ops::Range<usize>) -> Mat {
        self.extract(&rows.collect::<Vec<_>>(), &cols.collect::<Vec<_>>())
    }

    /// `self.row(i)`.
    pub fn row(&self, i: usize) -> Mat {
        self.block(i..i + 1, 0..self.cols())
    }

    /// `self.col(j)`.
    pub fn col(&self, j: usize) -> Mat {
        self.block(0..self.rows(), j..j + 1)
    }

    /// `self.reshape(rows, cols)`.
    pub fn reshape(&self, rows: usize, cols: usize) -> Mat {
        if self.len() != rows * cols {
            raise(ErrorKind::ValueError, "Invalid reshape parameters");
        }
        let dok = self
            .todok()
            .into_iter()
            .map(|((i, j), v)| {
                let n = i * self.cols() + j;
                ((n / cols, n % cols), v)
            })
            .collect();
        Mat::from_dok(self.cls, rows, cols, dok)
    }

    /// `self.row_join(other)`.
    pub fn row_join(&self, other: &Mat) -> Mat {
        if self.cols() == 0 && self.rows() != other.rows() {
            return Mat::new(self.cls, other.rows(), 0, vec![]).row_join(other);
        }
        if self.rows() != other.rows() {
            shape_error("The matrices have incompatible number of rows");
        }
        // RepMatrix._eval_row_join: self's class
        Mat::from_rep(self.cls, self.rep.hstack(&other.rep))
    }

    /// `self.col_join(other)`.
    pub fn col_join(&self, other: &Mat) -> Mat {
        if self.rows() == 0 && self.cols() != other.cols() {
            return Mat::new(self.cls, 0, other.cols(), vec![]).col_join(other);
        }
        if self.cols() != other.cols() {
            shape_error("The matrices have incompatible number of columns");
        }
        Mat::from_rep(self.cls, self.rep.vstack(&other.rep))
    }

    /// `cls.hstack(*args)`.
    pub fn hstack(cls: MatClass, args: &[Mat]) -> Mat {
        let Some((first, rest)) = args.split_first() else {
            return Mat::new(cls, 0, 0, vec![]);
        };
        rest.iter().fold(first.clone(), |a, b| a.row_join(b))
    }

    /// `cls.vstack(*args)`.
    pub fn vstack(cls: MatClass, args: &[Mat]) -> Mat {
        let Some((first, rest)) = args.split_first() else {
            return Mat::new(cls, 0, 0, vec![]);
        };
        rest.iter().fold(first.clone(), |a, b| a.col_join(b))
    }

    /// The index a deletion means: from the end when it is negative.
    fn place(i: i64, n: usize) -> usize {
        let k = if i < 0 { i + n as i64 } else { i };
        if !(0..n as i64).contains(&k) {
            raise(ErrorKind::IndexError, format!("{i} is out of range."));
        }
        k as usize
    }

    /// `self.col_del(col)`: a new matrix (a mutable one keeps it).
    pub fn col_del(&self, col: i64) -> Mat {
        let col = Mat::place(col, self.cols());
        let mut keep: Vec<usize> = (0..self.cols()).collect();
        keep.remove(col);
        let rows: Vec<usize> = (0..self.rows()).collect();
        if self.cls.is_mutable() {
            return self.extract(&rows, &keep);
        }
        self.like(self.rows(), keep.len(), |i, j| self.get(i, keep[j]))
    }

    /// `self.row_del(row)`.
    pub fn row_del(&self, row: i64) -> Mat {
        let row = Mat::place(row, self.rows());
        let mut keep: Vec<usize> = (0..self.rows()).collect();
        keep.remove(row);
        let cols: Vec<usize> = (0..self.cols()).collect();
        if self.cls.is_mutable() {
            return self.extract(&keep, &cols);
        }
        self.like(keep.len(), self.cols(), |i, j| self.get(keep[i], j))
    }

    /// Where an insertion goes.
    fn insertion(pos: i64, n: usize) -> usize {
        let pos = if pos < 0 { pos + n as i64 } else { pos };
        pos.clamp(0, n as i64) as usize
    }

    /// `self.col_insert(pos, other)`.
    pub fn col_insert(&self, pos: i64, other: &Mat) -> Mat {
        if self.is_empty() {
            return self.new_from(other);
        }
        let pos = Mat::insertion(pos, self.cols());
        if self.rows() != other.rows() {
            shape_error("The matrices have incompatible number of rows");
        }
        let rows = self.rows();
        if self.cls.is_mutable() {
            let other = other.convert(self.cls);
            let (a, b) = (
                self.block(0..rows, 0..pos),
                self.block(0..rows, pos..self.cols()),
            );
            return Mat::hstack(self.cls, &[a, other, b]);
        }
        let w = other.cols();
        self.like(rows, self.cols() + w, |i, j| {
            if j < pos {
                self.get(i, j)
            } else if j < pos + w {
                other.get(i, j - pos)
            } else {
                self.get(i, j - w)
            }
        })
    }

    /// `self.row_insert(pos, other)`.
    pub fn row_insert(&self, pos: i64, other: &Mat) -> Mat {
        if self.is_empty() {
            return self.new_from(other);
        }
        let pos = Mat::insertion(pos, self.rows());
        if self.cols() != other.cols() {
            shape_error("The matrices have incompatible number of columns");
        }
        let cols = self.cols();
        if self.cls.is_mutable() {
            let other = other.convert(self.cls);
            let (a, b) = (
                self.block(0..pos, 0..cols),
                self.block(pos..self.rows(), 0..cols),
            );
            return Mat::vstack(self.cls, &[a, other, b]);
        }
        let mut entries = self.flat();
        let at = pos * cols;
        entries.splice(at..at, other.flat());
        Mat::new(self.cls, self.rows() + other.rows(), cols, entries)
    }

    /// `self._new(other)`.
    pub fn new_from(&self, other: &Mat) -> Mat {
        if self.cls == MatClass::ImmutableDense && other.cls == self.cls {
            return other.clone();
        }
        other.convert(self.cls)
    }

    /// `self.diagonal(k)`.
    pub fn diagonal(&self, k: i64) -> Mat {
        let mut r = if k > 0 { 0 } else { -k };
        let mut c = if r != 0 { 0 } else { k };
        let (rows, cols) = (self.rows() as i64, self.cols() as i64);
        let mut rv = Vec::new();
        if r > rows || c > cols {
            // SymPy's loop only stops where an index equals the size.
            raise(ErrorKind::IndexError, "index out of range");
        }
        while r != rows && c != cols {
            rv.push(self.get(r as usize, c as usize));
            r += 1;
            c += 1;
        }
        if rv.is_empty() {
            raise(ErrorKind::ValueError, "The diagonal is out of range");
        }
        Mat::new(self.cls, 1, rv.len(), rv)
    }

    /// `self.trace()`.
    pub fn trace(&self) -> Expr {
        if !self.is_square() {
            non_square();
        }
        super::py_sum((0..self.rows()).map(|i| self.get(i, i)))
    }

    /// `self.vec()`.
    pub fn vec(&self) -> Mat {
        let rows = self.rows();
        self.like(self.len(), 1, |n, _| self.get(n % rows, n / rows))
    }

    /// `self._eval_vech(diagonal)`.
    pub fn vech(&self, diagonal: bool) -> Mat {
        let c = self.cols();
        let mut v = Vec::new();
        for j in 0..c {
            for i in (if diagonal { j } else { j + 1 })..c {
                v.push(self.get(i, j));
            }
        }
        Mat::new(self.cls, v.len(), 1, v)
    }

    /// `self.get_diag_blocks()`.
    pub fn get_diag_blocks(&self) -> Vec<Mat> {
        let mut out = Vec::new();
        let mut m = self.clone();
        'blocks: loop {
            let (rows, cols) = m.shape();
            if rows > 0 && cols == 0 {
                // M[i:, 0]
                raise(ErrorKind::IndexError, "Index out of range: a[0]");
            }
            for i in 1..=rows {
                let k = i.min(cols); // `M[:, :i]` and `M[:, i:]`
                let any = |b: Mat| b.values().iter().any(sdm::nonzero);
                if any(m.block(0..i, k..cols)) || any(m.block(i..rows, 0..k)) {
                    continue;
                }
                out.push(m.block(0..i, 0..k));
                if (rows, cols) != (i, k) {
                    m = m.block(i..rows, k..cols);
                    continue 'blocks;
                }
                break;
            }
            return out;
        }
    }

    /// `self.upper_triangular(k)`.
    pub fn upper_triangular(&self, k: i64) -> Mat {
        self.like(self.rows(), self.cols(), |i, j| {
            if i as i64 + k <= j as i64 {
                self.get(i, j)
            } else {
                s::zero()
            }
        })
    }

    /// `self.lower_triangular(k)`.
    pub fn lower_triangular(&self, k: i64) -> Mat {
        self.like(self.rows(), self.cols(), |i, j| {
            if i as i64 + k >= j as i64 {
                self.get(i, j)
            } else {
                s::zero()
            }
        })
    }

    /// `self.rot90(k)`.
    pub fn rot90(&self, k: i64) -> Mat {
        let rows: Vec<usize> = (0..self.rows()).collect();
        let cols: Vec<usize> = (0..self.cols()).collect();
        let back = |v: &[usize]| v.iter().rev().copied().collect::<Vec<_>>();
        match k.rem_euclid(4) {
            0 => self.clone(),
            1 => self.extract(&back(&rows), &cols).transpose(),
            2 => self.extract(&back(&rows), &back(&cols)),
            _ => self.extract(&rows, &back(&cols)).transpose(),
        }
    }

    /// `self.hat()`.
    pub fn hat(&self) -> Mat {
        if self.shape() != (3, 1) {
            shape_error("Dimensions incorrect, expected (3, 1)");
        }
        let [x, y, z] = [0, 1, 2].map(|i| self.nth(i));
        let (o, neg) = (s::zero(), ops::neg);
        let flat = vec![
            o.clone(),
            neg(&z),
            y.clone(),
            z,
            o.clone(),
            neg(&x),
            neg(&y),
            x,
            o,
        ];
        Mat::new(self.cls, 3, 3, flat)
    }

    /// `self.vee()`.
    pub fn vee(&self) -> Mat {
        if self.shape() != (3, 3) {
            shape_error("Dimensions incorrect, expected (3, 3)");
        }
        if self.is_anti_symmetric(true) != Some(true) {
            raise(ErrorKind::ValueError, "Matrix is not skew-symmetric");
        }
        let flat = vec![self.get(2, 1), self.get(0, 2), self.get(1, 0)];
        Mat::new(self.cls, 3, 1, flat)
    }

    // ----- elementary operations -----

    /// `_eval_row_op_multiply_row_by_const`, or of columns.
    pub fn op_scale(&self, by_row: bool, n: usize, k: &Expr) -> Mat {
        self.like(self.rows(), self.cols(), |i, j| {
            if (if by_row { i } else { j }) == n {
                ops::mul(k, &self.get(i, j))
            } else {
                self.get(i, j)
            }
        })
    }

    /// `_eval_row_op_swap`, or of columns.
    pub fn op_swap(&self, by_row: bool, a: usize, b: usize) -> Mat {
        let other = |n: usize| {
            if n == a {
                b
            } else if n == b {
                a
            } else {
                n
            }
        };
        self.like(self.rows(), self.cols(), |i, j| {
            if by_row {
                self.get(other(i), j)
            } else {
                self.get(i, other(j))
            }
        })
    }

    /// `_eval_row_op_add_multiple_to_other_row`, or of columns.
    pub fn op_add(&self, by_row: bool, n: usize, k: &Expr, m: usize) -> Mat {
        self.like(self.rows(), self.cols(), |i, j| {
            let e = self.get(i, j);
            if by_row && i == n {
                ops::add(&e, &ops::mul(k, &self.get(m, j)))
            } else if !by_row && j == n {
                ops::add(&e, &ops::mul(k, &self.get(i, m)))
            } else {
                e
            }
        })
    }

    // ----- in place -----

    /// `self.row_swap(i, j)`.
    pub fn row_swap(&mut self, i: usize, j: usize) {
        for k in 0..self.cols() {
            let (a, b) = (self.get(i, k), self.get(j, k));
            self.set(i, k, b);
            self.set(j, k, a);
        }
    }

    /// `self.col_swap(i, j)`.
    pub fn col_swap(&mut self, i: usize, j: usize) {
        for k in 0..self.rows() {
            let (a, b) = (self.get(k, i), self.get(k, j));
            self.set(k, i, b);
            self.set(k, j, a);
        }
    }

    /// `self[r0:, c0:] = value` for a value that fits (`copyin_matrix`).
    pub fn copyin(&mut self, r0: usize, c0: usize, value: &Mat) {
        for i in 0..value.rows() {
            for j in 0..value.cols() {
                self.set(r0 + i, c0 + j, value.get(i, j));
            }
        }
    }
}
