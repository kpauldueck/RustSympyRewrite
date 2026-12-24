//! `from_matrix_to_array.convert_matrix_to_array`.

use super::*;

fn holds(e: Expr) -> bool {
    e == s::true_()
}

/// `range(n)` for the exponent `n`.
fn times(n: &Expr) -> usize {
    match n.as_int() {
        Some(n) => n.as_usize().unwrap_or(0),
        None => raise(
            ErrorKind::TypeError,
            format!(
                "'{}' object cannot be interpreted as an integer",
                n.class_name()
            ),
        ),
    }
}

fn all(e: &Expr) -> Vec<Expr> {
    e.args().iter().map(convert_matrix_to_array).collect()
}

/// `convert_matrix_to_array(expr)`.
pub fn convert_matrix_to_array(e: &Expr) -> Expr {
    match e.cls() {
        C::MatMul => {
            let (args, scalars): (Vec<Expr>, Vec<Expr>) =
                e.args().iter().cloned().partition(mat::is_matrix);
            let mut factors = Vec::new();
            if !scalars.is_empty() {
                let scalar = tensor_product(scalars.iter().map(convert_matrix_to_array).collect());
                if !is_one(&scalar) {
                    factors.push(scalar);
                }
            }
            let n = args.len() as i64;
            factors.extend(args.iter().map(convert_matrix_to_array));
            let groups: Groups = (0..n - 1).map(|i| vec![2 * i + 1, 2 * i + 2]).collect();
            contraction(&tensor_product(factors), &groups)
        }
        C::MatAdd => array_add(all(e)),
        C::MatTranspose => permute_dims(&convert_matrix_to_array(e.arg(0)), &[1, 0]),
        C::MatTrace => {
            let x = convert_matrix_to_array(e.arg(0));
            let rank = known(shape(&x)).len() as i64;
            contraction(&x, &[vec![0, rank - 1]])
        }
        C::Mul => tensor_product(all(e)),
        C::Pow => {
            let base = convert_matrix_to_array(e.arg(0));
            if holds(ops::gt(e.arg(1), &s::zero())) {
                tensor_product(vec![base; times(e.arg(1))])
            } else {
                e.clone()
            }
        }
        C::MatPow | C::MatInverse => {
            let base = convert_matrix_to_array(e.arg(0));
            let exp = e.args().get(1).cloned().unwrap_or_else(s::negative_one);
            if !exp.is_Integer() {
                let b = symbol::dummy(Some("b"), &[]);
                let f = lambda::lambda(&b, &ops::pow(&b, &exp));
                elementwise(&f, &convert_matrix_to_array(&base))
            } else if holds(ops::gt(&exp, &s::zero())) {
                convert_matrix_to_array(&mat::matmul::mat_mul(vec![base; times(&exp)]))
            } else {
                e.clone()
            }
        }
        C::HadamardProduct => {
            let n = e.args().len() as i64;
            let axes = |k: i64| (0..n).map(|i| 2 * i + k).collect::<Vec<i64>>();
            diagonal(&tensor_product(all(e)), &[axes(0), axes(1)])
        }
        C::HadamardPower => {
            let (base, exp) = (e.arg(0), e.arg(1));
            if exp.is_Integer() && exp.as_int().is_some_and(|i| i.is_positive()) {
                let v = vec![base.clone(); times(exp)];
                convert_matrix_to_array(&mat::hadamard::hadamard_product_new(v))
            } else {
                let d = symbol::dummy(Some("d"), &[]);
                elementwise(&lambda::lambda(&d, &ops::pow(&d, exp)), base)
            }
        }
        C::KroneckerProduct => {
            let args = all(e);
            let n = args.len();
            let p: Vec<usize> = (0..n)
                .map(|i| 2 * i)
                .chain((0..n).map(|i| 2 * i + 1))
                .collect();
            reshape(&permute_dims(&tensor_product(args), &p), dims(e))
        }
        _ => e.clone(),
    }
}
