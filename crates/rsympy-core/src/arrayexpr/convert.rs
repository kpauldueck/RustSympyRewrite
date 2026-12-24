//! `sympy.tensor.array.expressions.from_matrix_to_array`.

use super::*;

/// The exponent as the length of a Python `range`, for a positive one.
fn times(exp: &Expr) -> usize {
    if !exp.is_Integer() {
        raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                exp.class_name()
            ),
        );
    }
    match exp.p().as_usize() {
        Some(n) if n <= 10_000 => n,
        _ => raise(ErrorKind::MemoryError, "too many factors"),
    }
}

fn is_positive(exp: &Expr) -> bool {
    mex::is_true(&ops::gt(exp, &s::zero()))
}

/// `Lambda(d, d**exp)`.
fn power(name: &str, exp: &Expr) -> Expr {
    let d = crate::symbol::dummy(Some(name), &[]);
    lambda::lambda(&d, &ops::pow(&d, exp))
}

/// `convert_matrix_to_array(expr)`.
pub(crate) fn convert_matrix_to_array(e: &Expr) -> Expr {
    let convert = |v: &[Expr]| -> Vec<Expr> { v.iter().map(convert_matrix_to_array).collect() };
    let args = e.args();
    match e.cls() {
        C::MatMul => {
            let (matrices, scalars): (Vec<Expr>, Vec<Expr>) =
                args.iter().cloned().partition(mex::is_matrix);
            let scalars = convert(&scalars);
            let mut factors = Vec::new();
            if !scalars.is_empty() {
                let scalar = tensor_product(scalars);
                if !is_one(&scalar) {
                    factors.push(scalar);
                }
            }
            factors.extend(convert(&matrices));
            let contracted = (1..matrices.len()).map(|i| vec![2 * i - 1, 2 * i]);
            contraction(&tensor_product(factors), contracted.collect())
        }
        C::MatAdd => array_add(convert(args)),
        C::MatTranspose => permute_dims(&convert_matrix_to_array(e.arg(0)), vec![1, 0]),
        C::MatTrace => {
            let inner = convert_matrix_to_array(e.arg(0));
            let last = known_shape(&inner).len() - 1;
            contraction(&inner, vec![vec![0, last]])
        }
        C::Mul => tensor_product(convert(args)),
        C::Pow => {
            let base = convert_matrix_to_array(e.arg(0));
            if !is_positive(e.arg(1)) {
                return e.clone();
            }
            tensor_product(vec![base; times(e.arg(1))])
        }
        C::MatPow | C::MatInverse => {
            let base = convert_matrix_to_array(e.arg(0));
            let exp = e.arg(1);
            if !exp.is_Integer() {
                return elementwise(&power("b", exp), &convert_matrix_to_array(&base));
            }
            if !is_positive(exp) {
                return e.clone();
            }
            let n = times(exp);
            if mex::is_matrix(&base) {
                return convert_matrix_to_array(&mex::mat_mul(vec![base; n]));
            }
            // MatMul takes an array for a scalar
            if n > 1 {
                attribute_error(&base, "as_base_exp");
            }
            base
        }
        C::HadamardProduct => {
            let n = args.len();
            let axes = |shift: usize| (0..n).map(|i| 2 * i + shift).collect();
            diagonal(&tensor_product(convert(args)), vec![axes(0), axes(1)])
        }
        C::HadamardPower => {
            let (base, exp) = (e.arg(0), e.arg(1));
            if exp.is_Integer() && is_positive(exp) {
                let factors = vec![base.clone(); times(exp)];
                return convert_matrix_to_array(&mex::hadamard::hadamard_product_new(factors));
            }
            elementwise(&power("d", exp), base)
        }
        C::KroneckerProduct => {
            let n = args.len();
            let p = (0..2 * n).map(|i| if i < n { 2 * i } else { 2 * (i - n) + 1 });
            let (r, c) = mex::shape(e);
            let product = tensor_product(convert(args));
            reshape(&permute_dims(&product, p.collect()), vec![r, c])
        }
        _ => e.clone(),
    }
}
