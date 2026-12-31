//! The smaller classes: `MatrixSymbol`, `MatrixElement`, `Transpose`,
//! `Adjoint`, `Inverse`, `Trace`, `Determinant`, `Permanent`, `DiagMatrix`,
//! `MatrixSlice`, `FunctionMatrix`, `DotProduct`,
//! `ElementwiseApplyFunction`, `MatrixSet`.

use super::*;

/// `MatrixSymbol(name, n, m)`, with the name as an expression.
pub fn matrix_symbol(name: &Expr, n: &Expr, m: &Expr) -> Expr {
    check_dim(m);
    check_dim(n);
    raw(C::MatrixSymbol, vec![name.clone(), n.clone(), m.clone()])
}

/// `MatrixElement(name, n, m)`.
pub fn matrix_element(name: &Expr, n: &Expr, m: &Expr) -> Expr {
    if let Some(mat) = name.as_mat() {
        if n.is_Integer() && m.is_Integer() {
            return getitem(name, n, m);
        }
        let _ = mat;
    } else if !matches!(crate::kind::kind(name), crate::kind::Kind::Matrix(_)) {
        raise(
            ErrorKind::TypeError,
            "First argument of MatrixElement should be a matrix",
        );
    }
    if is_matrix(name) && !valid_index(name, n, m) {
        raise(ErrorKind::IndexError, "indices out of range");
    }
    raw(C::MatrixElement, vec![name.clone(), n.clone(), m.clone()])
}

/// `Transpose(e)`.
pub fn transpose_node(e: &Expr) -> Expr {
    raw(C::MatTranspose, vec![e.clone()])
}

/// `Adjoint(e)`.
pub fn adjoint_node(e: &Expr) -> Expr {
    raw(C::MatAdjoint, vec![e.clone()])
}

fn square_matrix(e: &Expr, what: &str) {
    if !e.is_Matrix() {
        raise(ErrorKind::TypeError, format!("{what}: not a matrix"));
    }
    if is_square(e) == Some(false) {
        raise(
            ErrorKind::NonSquareMatrixError,
            format!("{what} of a non-square matrix"),
        );
    }
}

/// `Inverse(e)`.
pub fn inverse_node(e: &Expr) -> Expr {
    square_matrix(e, "Inverse");
    raw(C::MatInverse, vec![e.clone(), s::negative_one()])
}

/// `Trace(e)`.
pub fn trace_node(e: &Expr) -> Expr {
    square_matrix(e, "Trace");
    raw(C::MatTrace, vec![e.clone()])
}

/// `Determinant(e)`.
pub fn determinant(e: &Expr) -> Expr {
    square_matrix(e, "Determinant");
    raw(C::MatDeterminant, vec![e.clone()])
}

/// `Permanent(e)`.
pub fn permanent(e: &Expr) -> Expr {
    if !e.is_Matrix() {
        raise(
            ErrorKind::TypeError,
            format!("Input to Permanent, {e}, not a matrix"),
        );
    }
    raw(C::MatPermanent, vec![e.clone()])
}

/// `Trace._normalize()`.
pub fn trace_normalize(e: &Expr) -> Expr {
    use crate::compare::{default_sort_key, key_lt};
    let mut arg = e.arg(0).clone();
    if !arg.is_cls(C::MatMul) {
        return e.clone();
    }
    let min_by = |v: Vec<Expr>| {
        let keys: Vec<_> = v.iter().map(|a| default_sort_key(a, None)).collect();
        (1..keys.len()).fold(0, |best, i| {
            if key_lt(&keys[i], &keys[best]) {
                i
            } else {
                best
            }
        })
    };
    let bare = |a: &Expr| {
        if a.is_cls(C::MatTranspose) {
            a.arg(0).clone()
        } else {
            a.clone()
        }
    };
    let mut first = min_by(arg.args().iter().map(bare).collect());
    if arg.arg(first).is_cls(C::MatTranspose) {
        arg = doit(&transpose_node(&arg));
        first = min_by(arg.args().to_vec());
    }
    let mut v = arg.args()[first..].to_vec();
    v.extend_from_slice(&arg.args()[..first]);
    // MatMul.fromiter: MatMul(*args)
    trace_node(&mat_mul(v))
}

/// `DiagMatrix(vector)`.
pub fn diag_matrix(e: &Expr) -> Expr {
    shape(e);
    raw(C::DiagMatrix, vec![e.clone()])
}

pub(super) fn diag_matrix_doit(e: &Expr) -> Expr {
    let v = e.arg(0);
    if asks::diagonal(v) == Some(true) {
        return v.clone();
    }
    if let Some(m) = v.as_mat() {
        let n = m.rows().max(m.cols());
        let mut out = crate::matrices::special::eye(MatClass::Dense, n, n);
        for i in 0..n {
            if i >= m.len() {
                raise(ErrorKind::IndexError, "Index out of range");
            }
            out.set(i, i, m.nth(i));
        }
        return out.convert(m.cls).to_expr();
    }
    if v.is_cls(C::MatMul) {
        let (matrices, scalars): (Vec<Expr>, Vec<Expr>) =
            v.args().iter().cloned().partition(|a| a.is_Matrix());
        if !scalars.is_empty() {
            let c = scalars
                .into_iter()
                .reduce(|a, b| crate::mul::mul(vec![a, b]))
                .expect("a scalar");
            return ops::mul(&c, &doit(&diag_matrix(&doit(&mat_mul(matrices)))));
        }
    }
    if v.is_cls(C::MatTranspose) {
        return diag_matrix(v.arg(0));
    }
    diag_matrix(v)
}

/// A row or column key of `MatrixSlice`: `(start, stop, step)`, with `None`
/// where Python has it.
pub type Key = [Option<Expr>; 3];

/// `normalize(i, parentsize)` for a slice or a tuple.
fn normalize(key: Key, size: &Expr) -> [Expr; 3] {
    let [start, stop, step] = key;
    let negative = |e: Expr| {
        if is_true(&ops::lt(&e, &s::zero())) {
            ops::add(&e, size)
        } else {
            e
        }
    };
    let start = negative(start.unwrap_or_else(s::zero));
    let stop = negative(stop.unwrap_or_else(|| size.clone()));
    let step = step.filter(|e| !e.is_cls(C::Zero)).unwrap_or_else(s::one);
    let n = ops::mul(&ops::sub(&stop, &start), &step);
    if is_true(&ops::lt(&n, &s::one())) {
        raise(ErrorKind::IndexError, "");
    }
    [start, stop, step]
}

/// The key of a single index.
pub fn index_key(i: &Expr, size: &Expr) -> Key {
    let i = if is_true(&ops::lt(i, &s::zero())) {
        ops::add(i, size)
    } else {
        i.clone()
    };
    let end = ops::add(&i, &s::one());
    [Some(i), Some(end), Some(s::one())]
}

/// `MatrixSlice(parent, rowslice, colslice)`.
pub fn matrix_slice(parent: &Expr, row: Key, col: Key) -> Expr {
    let (r, c) = shape(parent);
    let row = normalize(row, &r);
    let col = normalize(col, &c);
    let out = |k: &[Expr; 3], n: &Expr| {
        is_true(&ops::lt(&k[0], &s::zero())) || is_true(&ops::lt(n, &k[1]))
    };
    if out(&row, &r) || out(&col, &c) {
        raise(ErrorKind::IndexError, "");
    }
    if parent.is_cls(C::MatrixSlice) {
        let compose = |a: &Expr, t: &[Expr; 3]| -> Key {
            let start = ops::add(a.arg(0), &ops::mul(&t[0], a.arg(2)));
            let step = ops::mul(a.arg(2), &t[2]);
            let stop = ops::add(a.arg(0), &ops::mul(a.arg(2), &t[1]));
            let past = ops::gt(&stop, a.arg(1));
            if is_true(&past) {
                raise(ErrorKind::IndexError, "");
            } else if !is_false(&past) {
                raise(
                    ErrorKind::TypeError,
                    "cannot determine truth value of Relational",
                );
            }
            [Some(start), Some(stop), Some(step)]
        };
        let (row, col) = (compose(parent.arg(1), &row), compose(parent.arg(2), &col));
        return matrix_slice(parent.arg(0), row, col);
    }
    raw(
        C::MatrixSlice,
        vec![
            parent.clone(),
            crate::containers::tuple(row.to_vec()),
            crate::containers::tuple(col.to_vec()),
        ],
    )
}

/// `MatrixSlice(parent, rowslice, colslice)` with SymPy objects.
pub(super) fn matrix_slice_of(parent: &Expr, row: &Expr, col: &Expr) -> Expr {
    let (r, c) = shape(parent);
    let key = |k: &Expr, n: &Expr| match k.args() {
        [a, b] if k.is_cls(C::Tuple) => [Some(a.clone()), Some(b.clone()), None],
        [a, b, d] if k.is_cls(C::Tuple) => [Some(a.clone()), Some(b.clone()), Some(d.clone())],
        _ if k.is_cls(C::Tuple) => not_ported("MatrixSlice with this Tuple"),
        _ => index_key(k, n),
    };
    matrix_slice(parent, key(row, &r), key(col, &c))
}

/// `FunctionMatrix(rows, cols, lamda)` for a `Lambda`.
pub fn function_matrix(r: &Expr, c: &Expr, f: &Expr) -> Expr {
    check_dim(r);
    check_dim(c);
    if !f.is_cls(C::Lambda) && !f.is_cls(C::IdentityFunction) {
        raise(
            ErrorKind::ValueError,
            format!("{f} should be compatible with SymPy function classes."),
        );
    }
    if !crate::functions::lambda::nargs(f).contains(2) {
        raise(
            ErrorKind::ValueError,
            format!("{f} should be able to accept 2 arguments."),
        );
    }
    raw(C::FunctionMatrix, vec![r.clone(), c.clone(), f.clone()])
}

/// `ElementwiseApplyFunction(function, expr)` for a `Lambda`.
pub fn elementwise(f: &Expr, e: &Expr) -> Expr {
    if !e.is_Matrix() {
        raise(
            ErrorKind::ValueError,
            format!("{e} must be a matrix instance."),
        );
    }
    if !f.is_cls(C::Lambda) && !f.is_cls(C::IdentityFunction) {
        raise(
            ErrorKind::ValueError,
            format!("{f} should be compatible with SymPy function classes."),
        );
    }
    if shape(e) == (s::one(), s::one()) {
        let r = crate::functions::lambda::call(f, std::slice::from_ref(e));
        if is_matrix(&r) {
            return r;
        }
    }
    if !crate::functions::lambda::nargs(f).contains(1) {
        raise(
            ErrorKind::ValueError,
            format!("{f} should be able to accept 1 arguments."),
        );
    }
    raw(C::ElementwiseApplyFunction, vec![f.clone(), e.clone()])
}

pub(super) fn elementwise_doit(e: &Expr, hints: &Hints) -> Expr {
    use crate::functions::lambda;
    let f = e.arg(0);
    let x = if is_deep(hints) {
        e.arg(1).doit(hints)
    } else {
        e.arg(1).clone()
    };
    if lambda::is_identity(f) {
        return x;
    }
    if let Some(m) = x.as_mat() {
        return m
            .applyfunc(&mut |v| lambda::call(f, std::slice::from_ref(v)))
            .to_expr();
    }
    if x.is_cls(C::ElementwiseApplyFunction) {
        // lambda x: self.function(expr.function(x)), as Lambda(d, ...)
        let both = |v: &Expr| lambda::call(f, &[lambda::call(x.arg(0), std::slice::from_ref(v))]);
        if shape(x.arg(1)) == (s::one(), s::one()) {
            let r = both(x.arg(1));
            if is_matrix(&r) {
                return r.doit(hints);
            }
        }
        let d = crate::symbol::dummy(Some("d"), &[]);
        return elementwise(&lambda::lambda(&d, &both(&d)), x.arg(1)).doit(hints);
    }
    e.clone()
}

/// `DotProduct(a, b)`.
pub fn dot_product(a: &Expr, b: &Expr) -> Expr {
    let bad = |what: &str| -> ! { raise(ErrorKind::TypeError, what) };
    if !a.is_Matrix() || !b.is_Matrix() {
        bad("Argument of DotProduct is not a matrix");
    }
    let (x, y) = (shape(a), shape(b));
    let vector = |x: &(Expr, Expr)| x.0.is_cls(C::One) || x.1.is_cls(C::One);
    if !vector(&x) || !vector(&y) {
        bad("Argument of DotProduct is not a vector");
    }
    if x != y && (x.0 != y.1 || x.1 != y.0) {
        bad("DotProduct arguments are not the same length");
    }
    raw(C::DotProduct, vec![a.clone(), b.clone()])
}

pub(super) fn dot_product_doit(e: &Expr) -> Expr {
    let (a, b) = (e.arg(0), e.arg(1));
    let (x, y) = (shape(a), shape(b));
    let row = x.0.is_cls(C::One);
    let product = match (x == y, row) {
        (true, true) => ops::mul(a, &transpose(b)),
        (true, false) => ops::mul(&transpose(a), b),
        (false, true) => ops::mul(a, b),
        (false, false) => ops::mul(&transpose(a), &transpose(b)),
    };
    getitem(&product, &s::zero(), &s::zero())
}

/// `MatrixSet(n, m, set)`.
pub fn matrix_set(n: &Expr, m: &Expr, set: &Expr) -> Expr {
    check_dim(n);
    check_dim(m);
    if !set.is_a(Tag::Set) {
        raise(
            ErrorKind::TypeError,
            format!("{set} should be an instance of Set."),
        );
    }
    raw(C::MatrixSet, vec![n.clone(), m.clone(), set.clone()])
}
