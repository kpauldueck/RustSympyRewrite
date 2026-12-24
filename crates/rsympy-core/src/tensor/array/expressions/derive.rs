//! `arrayexpr_derivatives`: the derivative of an array expression by an
//! array or a matrix.

use super::from_matrix::convert_matrix_to_array;
use super::*;

/// `array_derive(e, x)`. The axes of `x` come first.
pub fn array_derive(e: &Expr, x: &Expr) -> Expr {
    let zero = || zero_array([dims(x), dims(e)].concat());
    match e.cls() {
        C::ArrayTensorProduct => product(e, x),
        C::ArraySymbol => {
            if e != x {
                return zero();
            }
            let shape = dims(e);
            let n = shape.len();
            let p: Vec<usize> = (0..n)
                .map(|i| 2 * i)
                .chain((0..n).map(|i| 2 * i + 1))
                .collect();
            let args = shape.iter().map(mat::special::identity).collect();
            permute_dims(&tensor_product_node(args), &p)
        }
        C::MatrixSymbol => {
            if e != x {
                return zero();
            }
            let args = dims(e).iter().map(mat::special::identity).collect();
            permute_dims(&tensor_product(args), &[0, 2, 1, 3])
        }
        C::Identity | C::GenericIdentity | C::OneMatrix => zero(),
        C::MatTranspose => permute_dims(&array_derive(e.arg(0), x), &[0, 1, 3, 2]),
        C::MatInverse => {
            let d = array_derive(&mat::inverse(e), x);
            let tp = tensor_product(vec![ops::neg(e), d, e.clone()]);
            let mp = contraction(&tp, &[vec![1, 4], vec![5, 6]]);
            permute_dims(&mp, &[1, 2, 0, 3])
        }
        C::ElementwiseApplyFunction => {
            if get_rank(x) != 2 {
                raise(ErrorKind::AssertionError, "");
            }
            let fdiff = function_fdiff(e.arg(0));
            let d = array_derive(e.arg(1), x);
            let tp = tensor_product(vec![mat::others::elementwise(&fdiff, e.arg(1)), d]);
            diagonal(&tp, &[vec![0, 4], vec![1, 5]])
        }
        C::ArrayElementwiseApplyFunc => {
            let fdiff = function_fdiff(e.arg(0));
            let d = array_derive(e.arg(1), x);
            let tp = tensor_product(vec![d, elementwise(&fdiff, e.arg(1))]);
            let (b, c) = (get_rank(x), get_rank(e));
            let groups: Groups = (0..c).map(|i| vec![b + i, b + c + i]).collect();
            diagonal(&tp, &groups)
        }
        C::HadamardProduct => raise(ErrorKind::NotImplementedError, ""),
        C::ArrayContraction | C::ArrayDiagonal => {
            let d = array_derive(e.arg(0), x);
            let rank = dims(x).len() as i64;
            let groups: Groups = groups(e)
                .into_iter()
                .map(|g| g.into_iter().map(|j| j + rank).collect())
                .collect();
            if e.is_cls(C::ArrayContraction) {
                contraction(&d, &groups)
            } else {
                diagonal(&d, &groups)
            }
        }
        C::ArrayAdd => array_add(e.args().iter().map(|a| array_derive(a, x)).collect()),
        C::PermuteDims => {
            let d = array_derive(e.arg(0), x);
            let p: Vec<usize> = [0, 1]
                .into_iter()
                .chain(permutation(e).iter().map(|i| i + 2))
                .collect();
            permute_dims(&d, &p)
        }
        C::Reshape => reshape(&array_derive(e.arg(0), x), [dims(x), dims(e)].concat()),
        _ if mat::is_matrix(e) => {
            let new = convert_matrix_to_array(e);
            if new == *e {
                raise(
                    ErrorKind::RecursionError,
                    "maximum recursion depth exceeded",
                );
            }
            array_derive(&new, x)
        }
        _ if e.is_a(Tag::Expr) => zero_array(known(shape(x))),
        _ => raise(
            ErrorKind::NotImplementedError,
            format!("not implemented for type {}", e.class_name()),
        ),
    }
}

fn product(e: &Expr, x: &Expr) -> Expr {
    let args = e.args();
    let mut addends = Vec::new();
    for (i, a) in args.iter().enumerate() {
        let d = array_derive(a, x);
        if d.is_cls(C::Zero) {
            continue;
        }
        let axes = |v: &[Expr]| v.iter().map(|a| dims(a).len() as i64).sum::<i64>();
        let tot1 = dims(x).len() as i64;
        let tot2 = tot1 + axes(&args[..i]);
        let tot3 = tot2 + dims(a).len() as i64;
        let tot4 = tot3 + axes(&args[i + 1..]);
        let mut factors = args.to_vec();
        factors[i] = d;
        let p: Vec<i64> = (tot1..tot2)
            .chain(0..tot1)
            .chain(tot2..tot3)
            .chain(tot3..tot4)
            .collect();
        addends.push(permute_dims(&tensor_product(factors), &af_invert(&p)));
    }
    match addends.len() {
        0 => s::zero(),
        1 => addends.pop().expect("one"),
        _ => array_add(addends),
    }
}

/// `_matrix_derivative(expr, x)` for no explicit matrices.
pub fn matrix_derivative(e: &Expr, x: &Expr) -> Expr {
    let d = array_derive(&convert_matrix_to_array(e), x);
    to_matrix::convert_array_to_matrix(&d)
}

/// `matrix_derive(expr, x)`.
pub fn matrix_derive(e: &Expr, x: &Expr) -> Expr {
    matrix_derivative(e, x).doit(&Default::default())
}
