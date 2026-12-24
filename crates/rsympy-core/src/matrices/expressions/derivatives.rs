//! Derivatives with respect to scalars: `ArrayDerivative` of a matrix
//! expression, and the `_eval_derivative` of the classes. A derivative with
//! respect to a matrix is an array expression, which waits for
//! `sympy.tensor.array`.

use super::*;
use crate::functions::call;

/// `e.diff(v)` of a matrix by a scalar.
fn diff(e: &Expr, v: &Expr) -> Expr {
    if !is_matrix(e) {
        return e.diff(v);
    }
    if let Some(m) = e.as_mat() {
        return m.applyfunc(&mut |x| x.diff(v)).to_expr();
    }
    // no free symbol of v is in e
    let free = e.free_symbols();
    if v.is_Symbol() && !free.contains(v) {
        let (r, c) = shape(e);
        return special::zero_matrix(&r, &c);
    }
    eval(e, v).unwrap_or_else(|| not_ported("an ArrayDerivative that stays unevaluated"))
}

/// `e.diff(*variables)` of a matrix expression.
pub(crate) fn diff_by(e: &Expr, variables: &[Expr]) -> Expr {
    match variables {
        [v] if v.is_Symbol() && !v.is_a(crate::generated::Tag::MatrixExpr) => diff(e, v),
        _ => not_ported("ArrayDerivative"),
    }
}

/// `e._eval_derivative(v)` of a matrix expression, an element, a trace or a
/// determinant.
pub(crate) fn eval(e: &Expr, v: &Expr) -> Option<Expr> {
    if is_matrix(v) {
        not_ported("ArrayDerivative");
    }
    match e.cls() {
        C::MatrixElement => element(e, v),
        C::MatrixSolve => Some(crate::codegen::matrix_nodes::eval_derivative(e, v)),
        C::MatTrace if !v.is_cls(C::MatrixElement) => {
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
        _ if e.as_mat().is_some() => {
            let m = e.as_mat().expect("checked");
            Some(m.applyfunc(&mut |x| x.diff(v)).to_expr())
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
        not_ported("the derivative of an element of an Inverse");
    }
    if e.has(v.arg(0)) {
        return None;
    }
    Some(s::zero())
}
