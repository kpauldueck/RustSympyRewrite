//! `sympy.tensor.array.expressions.arrayexpr_derivatives`, and the
//! derivatives of matrix expressions that go through them.

use super::*;

/// The axes `0..n` and `n..2n` of `n` pairs by turns.
fn interleaved(n: usize) -> Vec<usize> {
    (0..2 * n)
        .map(|i| if i < n { 2 * i } else { 2 * (i - n) + 1 })
        .collect()
}

fn zero_of(x: &Expr, e: &Expr) -> Expr {
    let mut shape = own(x);
    shape.extend(own(e));
    zero_array(shape)
}

fn own(e: &Expr) -> Vec<Expr> {
    own_shape(e);
    known_shape(e)
}

/// `array_derive(expr, x)`: the axes of `x` come first.
pub(crate) fn array_derive(e: &Expr, x: &Expr) -> Expr {
    match e.cls() {
        C::ArrayTensorProduct => {
            let args = e.args();
            let rank_x = known_shape(x).len();
            let rank = |v: &[Expr]| -> usize { v.iter().map(|a| known_shape(a).len()).sum() };
            let mut addends = Vec::new();
            for (i, a) in args.iter().enumerate() {
                let d = array_derive(a, x);
                if d == s::zero() {
                    continue;
                }
                let mut factors = args.to_vec();
                factors[i] = d;
                let before = rank(&args[..i]);
                let total = rank_x + rank(args);
                // the axes of x stand before those of the arg
                let mut p: Vec<usize> = (rank_x..rank_x + before).collect();
                p.extend(0..rank_x);
                p.extend(rank_x + before..total);
                addends.push(permute_dims(&tensor_product(factors), perm::invert(&p)));
            }
            match addends.len() {
                0 => s::zero(),
                1 => addends.pop().expect("one"),
                _ => array_add(addends),
            }
        }
        C::ArraySymbol if e == x => {
            let shape = own(e);
            let identities = shape.iter().map(mex::special::identity).collect();
            permute_dims(&tensor_product_node(identities), interleaved(shape.len()))
        }
        C::MatrixSymbol if e == x => {
            let (m, n) = mex::shape(e);
            let identities = vec![mex::special::identity(&m), mex::special::identity(&n)];
            permute_dims(&tensor_product(identities), vec![0, 2, 1, 3])
        }
        C::ArraySymbol | C::MatrixSymbol | C::OneMatrix => zero_of(x, e),
        C::Identity | C::GenericIdentity => zero_of(x, e),
        C::MatTranspose => permute_dims(&array_derive(e.arg(0), x), vec![0, 1, 3, 2]),
        C::MatInverse => {
            let d = array_derive(&mex::inverse(e), x);
            let product = tensor_product(vec![ops::neg(e), d, e.clone()]);
            let product = contraction(&product, vec![vec![1, 4], vec![5, 6]]);
            permute_dims(&product, vec![1, 2, 0, 3])
        }
        C::ElementwiseApplyFunction => {
            if get_rank(x) != 2 {
                raise(ErrorKind::AssertionError, "");
            }
            let f = function_fdiff(e);
            let d = array_derive(e.arg(1), x);
            let product = tensor_product(vec![mex::others::elementwise(&f, e.arg(1)), d]);
            diagonal(&product, vec![vec![0, 4], vec![1, 5]])
        }
        C::ArrayElementwiseApplyFunc => {
            let f = function_fdiff(e);
            let d = array_derive(e.arg(1), x);
            let product = tensor_product(vec![d, elementwise(&f, e.arg(1))]);
            let (b, c) = (get_rank(x), get_rank(e));
            diagonal(&product, (0..c).map(|i| vec![b + i, b + c + i]).collect())
        }
        C::HadamardProduct => raise(ErrorKind::NotImplementedError, ""),
        C::ArrayContraction => {
            let rank_x = known_shape(x).len();
            let groups = moved(&index_groups(e), |j| j + rank_x);
            contraction(&array_derive(e.arg(0), x), groups)
        }
        C::ArrayDiagonal => {
            let rank_x = known_shape(x).len();
            let groups = moved(&index_groups(e), |j| j + rank_x);
            diagonal(&array_derive(e.arg(0), x), groups)
        }
        C::ArrayAdd => array_add(e.args().iter().map(|a| array_derive(a, x)).collect()),
        C::PermuteDims => {
            let mut p = vec![0, 1];
            p.extend(permutation_of(e).iter().map(|i| i + 2));
            permute_dims(&array_derive(e.arg(0), x), p)
        }
        C::Reshape => {
            let mut shape = known_shape(x);
            shape.extend(known_shape(e));
            reshape(&array_derive(e.arg(0), x), shape)
        }
        _ if mex::is_matrix(e) => {
            let converted = convert_matrix_to_array(e);
            if converted == *e {
                raise(
                    ErrorKind::RecursionError,
                    "maximum recursion depth exceeded",
                );
            }
            array_derive(&converted, x)
        }
        _ if e.is_a(Tag::Expr) => zero_array(own(x)),
        _ => raise(
            ErrorKind::NotImplementedError,
            format!("not implemented for type {}", e.class_name()),
        ),
    }
}

/// `_matrix_derivative(expr, x)` for no explicit matrices.
pub(crate) fn matrix_derivative(e: &Expr, x: &Expr) -> Expr {
    if mex::is_explicit(e) || mex::is_explicit(x) {
        not_ported("_matrix_derivative_old_algorithm");
    }
    let array = convert_matrix_to_array(e);
    convert_array_to_matrix(&array_derive(&array, x))
}
