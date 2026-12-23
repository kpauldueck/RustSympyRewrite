//! Derivatives with respect to scalars: `ArrayDerivative` of a matrix
//! expression, and the `_eval_derivative` of the classes. A derivative with
//! respect to a matrix is worked out in [`crate::arrayexpr`].

use super::*;
use crate::functions::call;

/// `e.diff(v)`.
fn diff(e: &Expr, v: &Expr) -> Expr {
    match e.as_mat() {
        Some(m) if !is_matrix(v) => m.applyfunc(&mut |x| x.diff(v)).to_expr(),
        _ => e.diff(v),
    }
}

/// `m.diff(*variables)` of an explicit matrix.
pub(crate) fn diff_explicit(e: &Expr, variables: &[Expr]) -> Expr {
    match variables {
        [v] if v.is_Symbol() && !v.is_a(Tag::MatrixExpr) => diff(e, v),
        _ => not_ported("ArrayDerivative of an explicit matrix"),
    }
}

/// `ArrayDerivative._get_zero_with_shape_like(expr)`.
pub(crate) fn zero_like(e: &Expr) -> Expr {
    if !is_matrix(e) {
        raise(
            ErrorKind::RuntimeError,
            "Unable to determine shape of array-derivative.",
        );
    }
    let (r, c) = shape(e);
    special::zero_matrix(&r, &c)
}

/// `e.is_scalar`.
fn is_scalar(e: &Expr) -> bool {
    if !e.is_a(Tag::Expr) {
        let class = e.class_name();
        raise(
            ErrorKind::AttributeError,
            format!("'{class}' object has no attribute 'is_scalar'"),
        );
    }
    e.is_cls(C::DotProduct) || !is_matrix(e) && !e.is_cls(C::ArrayDerivative)
}

/// `ArrayDerivative._dispatch_eval_derivative_n_times(expr, v, count)`.
pub(crate) fn n_times(e: &Expr, v: &Expr, count: &Expr) -> Option<Expr> {
    if !count.is_Integer() || !count.p().is_positive() {
        return None;
    }
    let mut count = count.p();
    let mut e = e.clone();
    loop {
        e = match (is_scalar(&e), is_scalar(v)) {
            (true, true) => {
                let count = Expr::integer(count);
                return crate::derivative::eval_derivative_n_times(&e, v, &count);
            }
            (true, false) if is_matrix(v) => {
                if e.has(v) {
                    crate::arrayexpr::matrix_derivative(&e, v)
                } else {
                    zero_like(v)
                }
            }
            (false, true) if e.as_mat().is_some() => diff(&e, v),
            (false, true) if is_matrix(&e) => eval(&e, v)?,
            (false, false) if is_matrix(&e) && is_matrix(v) && e.has(v) => {
                crate::arrayexpr::matrix_derivative(&e, v)
            }
            _ => return None,
        };
        count = &count - &rsympy_num::Int::ONE;
        if !count.is_positive() {
            return Some(e);
        }
    }
}

/// `e._eval_derivative(v)` of a matrix expression, an element, a trace or a
/// determinant.
pub(crate) fn eval(e: &Expr, v: &Expr) -> Option<Expr> {
    if is_matrix(v) {
        not_ported("Derivative by a matrix (no ArrayDerivative)");
    }
    match e.cls() {
        C::MatrixElement => element(e, v),
        C::MatTrace if v.is_cls(C::MatrixElement) => {
            let sum = crate::functions::rewrite(e, "Sum", true, &Hints::default());
            Some(sum.diff(v))
        }
        C::MatTrace => {
            let r = doit(e);
            if r.is_cls(C::MatTrace) {
                raise(ErrorKind::NotImplementedError, "");
            }
            crate::derivative::eval_derivative(&r, v)
        }
        C::MatrixSymbol => {
            let (r, c) = shape(e);
            Some(special::zero_matrix(&r, &c))
        }
        C::MatTranspose => Some(match e.arg(0).as_mat() {
            Some(m) => m.applyfunc(&mut |x| x.diff(v)).to_expr(),
            None => return eval(e.arg(0), v),
        }),
        C::BlockMatrix => {
            let m = blockmatrix::blocks(e);
            Some(blockmatrix::block_matrix(&m.applyfunc(&mut |x| diff(x, v))))
        }
        C::HadamardProduct => {
            let args = e.args();
            let terms = (0..args.len())
                .map(|i| {
                    let mut factors = args.to_vec();
                    factors[i] = diff(&args[i], v);
                    hadamard::hadamard_product(factors)
                })
                .collect();
            Some(crate::add::add(terms))
        }
        C::ElementwiseApplyFunction => {
            let d = diff(e.arg(1), v);
            let f = crate::arrayexpr::function_fdiff(e);
            let outer = others::elementwise(&f, e.arg(1));
            Some(hadamard::hadamard_product(vec![d, outer]))
        }
        C::HadamardPower => {
            let (base, exp) = (e.arg(0), e.arg(1));
            let dexp = exp.diff(v);
            let x = crate::symbol::dummy(Some("d"), &[]);
            let log = crate::functions::lambda::lambda(&x, &crate::functions::log(&x));
            let logbase = others::elementwise(&log, base);
            let dlbase = diff(&logbase, v);
            let sum = ops::add(&ops::mul(&dexp, &logbase), &ops::mul(exp, &dlbase));
            Some(hadamard::hadamard_product(vec![sum, e.clone()]))
        }
        // Pow._eval_derivative adds a number to a matrix
        C::MatPow | C::MatInverse => {
            diff(e.arg(0), v);
            raise(ErrorKind::TypeError, "Mix of Matrix and Scalar symbols")
        }
        _ if is_matrix(e) && !e.has(v) => {
            let (r, c) = shape(e);
            Some(special::zero_matrix(&r, &c))
        }
        C::MatAdd => Some(mat_add(e.args().iter().map(|a| diff(a, v)).collect())),
        C::MatMul => {
            let args = e.args();
            let mut terms = Vec::new();
            for (i, a) in args.iter().enumerate() {
                let d = diff(a, v);
                if !is_zero_matrix(&d) && d.truthy() {
                    let factors = args[..i].iter().chain([&d]).chain(&args[i + 1..]);
                    terms.push(factors.fold(s::one(), |x, y| ops::mul(&x, y)));
                }
            }
            Some(crate::add::add(terms))
        }
        _ if is_matrix(e) => raise(
            ErrorKind::AttributeError,
            "'super' object has no attribute '_eval_derivative'",
        ),
        _ => not_ported(format!("{}._eval_derivative", e.class_name())),
    }
}

/// `MatrixElement._eval_derivative(v)`.
fn element(e: &Expr, v: &Expr) -> Option<Expr> {
    let (m, i, j) = (e.arg(0), e.arg(1), e.arg(2));
    if !v.is_cls(C::MatrixElement) {
        return Some(getitem(&diff(m, v), i, j));
    }
    let (rows, cols) = shape(m);
    if m == v.arg(0) {
        let delta = |a: &Expr, b: &Expr, n: &Expr| {
            let range = crate::containers::tuple(vec![s::zero(), ops::sub(n, &s::one())]);
            call(C::KroneckerDelta, vec![a.clone(), b.clone(), range])
        };
        return Some(ops::mul(
            &delta(i, v.arg(1), &rows),
            &delta(j, v.arg(2), &cols),
        ));
    }
    if m.is_cls(C::MatInverse) {
        let [k, l] = ["z1", "z2"].map(|name| crate::symbol::dummy(Some(name), &[]));
        let y = m.arg(0);
        let (rows, cols) = shape(y);
        let term = ops::mul(&getitem(m, i, &k), &getitem(y, &k, &l).diff(v));
        let term = ops::mul(&term, &getitem(m, &l, j));
        let range = |k: &Expr, n: &Expr| {
            crate::containers::tuple(vec![k.clone(), s::zero(), ops::sub(n, &s::one())])
        };
        let limits = [range(&k, &rows), range(&l, &cols)];
        let sum = crate::concrete::with_limits(C::Sum, &term, &limits);
        return Some(ops::neg(&sum));
    }
    if e.has(v.arg(0)) {
        return None;
    }
    Some(s::zero())
}
