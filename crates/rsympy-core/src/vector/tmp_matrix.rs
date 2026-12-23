//! TEMPORARY: `sympy.matrices.immutable.ImmutableDenseMatrix`, as little of
//! it as a `CoordSys3D` needs. **Delete this file** when the matrices are
//! ported: `testing.rs`, `construct.rs`, `free_symbols.rs` and
//! `oracle/core_classes/vector.py` name it.
//!
//! The args are SymPy's: `(Integer(rows), Integer(cols), Tuple(*flat))`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;

/// `ImmutableDenseMatrix(rows, cols, flat)`.
pub fn matrix(rows: usize, cols: usize, flat: Vec<Expr>) -> Expr {
    if rows * cols != flat.len() {
        raise(
            ErrorKind::ValueError,
            "List length should be equal to rows*columns",
        );
    }
    if flat.iter().any(|x| !x.is_a(Tag::Expr) || is_matrix(x)) {
        not_ported("a matrix of other than expressions");
    }
    // (what equals zero is not stored)
    let flat = flat
        .into_iter()
        .map(|x| if x.truthy() { x } else { s::zero() })
        .collect();
    let n = |n: usize| Expr::integer(n as i64);
    Expr::make(
        C::ImmutableDenseMatrix,
        Data::None,
        vec![n(rows), n(cols), crate::construct::raw(C::Tuple, flat)],
    )
}

/// `ImmutableDenseMatrix(*args)` for the args of one.
pub fn from_args(args: &[Expr]) -> Expr {
    let size = |e: &Expr| {
        e.as_int()
            .and_then(|i| usize::try_from(i.as_i64()?).ok())
            .unwrap_or_else(|| not_ported("ImmutableDenseMatrix with these arguments"))
    };
    match args {
        [r, c, flat] if flat.is_cls(C::Tuple) => matrix(size(r), size(c), flat.args().to_vec()),
        _ => not_ported("ImmutableDenseMatrix with these arguments"),
    }
}

/// `isinstance(e, MatrixBase)`.
pub fn is_matrix(e: &Expr) -> bool {
    e.is_cls(C::ImmutableDenseMatrix)
}

/// `(m.rows, m.cols)`.
pub fn shape(m: &Expr) -> (usize, usize) {
    let n = |i: usize| m.arg(i).as_int().and_then(|n| n.as_i64()).expect("a size") as usize;
    (n(0), n(1))
}

/// `m.flat()`.
pub fn flat(m: &Expr) -> &[Expr] {
    m.arg(2).args()
}

/// `m[i, j]`.
pub fn get(m: &Expr, i: usize, j: usize) -> &Expr {
    &flat(m)[i * shape(m).1 + j]
}

/// `eye(n)`, immutable.
pub fn identity(n: usize) -> Expr {
    let entry = |i| {
        if i % (n + 1) == 0 {
            s::one()
        } else {
            s::zero()
        }
    };
    matrix(n, n, (0..n * n).map(entry).collect())
}

/// `m.T`.
pub fn transpose(m: &Expr) -> Expr {
    let (r, c) = shape(m);
    let v = (0..c).flat_map(|j| (0..r).map(move |i| get(m, i, j).clone()));
    matrix(c, r, v.collect())
}

/// `a * b` for two matrices: `sdm_matmul_exraw`.
pub fn mul(a: &Expr, b: &Expr) -> Expr {
    let ((r, n), (n2, c)) = (shape(a), shape(b));
    if n != n2 {
        not_ported("ShapeError: matrix size mismatch");
    }
    if flat(a).iter().chain(flat(b)).any(|x| {
        // (zero*x != zero, with zero a Python-free S.Zero)
        !ops::mul(&s::zero(), x).is_cls(C::Zero)
    }) {
        not_ported("a product of matrices with infinities");
    }
    let mut out = Vec::with_capacity(r * c);
    for i in 0..r {
        for j in 0..c {
            let terms = (0..n)
                .map(|k| (get(a, i, k), get(b, k, j)))
                .filter(|(x, y)| !x.is_cls(C::Zero) && !y.is_cls(C::Zero))
                .map(|(x, y)| ops::mul(x, y));
            out.push(crate::add::add(terms.collect()));
        }
    }
    matrix(r, c, out)
}

fn map(m: &Expr, f: impl Fn(&Expr) -> Expr) -> Expr {
    let (r, c) = shape(m);
    let g = |x: &Expr| if x.is_cls(C::Zero) { x.clone() } else { f(x) };
    matrix(r, c, flat(m).iter().map(g).collect())
}

/// `m * x` for a scalar.
pub fn scalar_mul(m: &Expr, x: &Expr) -> Expr {
    map(m, |a| ops::mul(a, x))
}

/// `a + b`.
pub fn add(a: &Expr, b: &Expr) -> Expr {
    if shape(a) != shape(b) {
        not_ported("ShapeError: matrix size mismatch");
    }
    let (r, c) = shape(a);
    let zero = |x: &Expr| x.is_cls(C::Zero);
    let sum = flat(a).iter().zip(flat(b)).map(|(x, y)| {
        if zero(x) {
            y.clone()
        } else if zero(y) {
            x.clone()
        } else {
            ops::add(x, y)
        }
    });
    matrix(r, c, sum.collect())
}

/// `m.inv()`, of an identity matrix only.
pub fn inverse(m: &Expr) -> Expr {
    if *m == identity(shape(m).0) {
        return m.clone();
    }
    not_ported("the inverse of a matrix")
}
