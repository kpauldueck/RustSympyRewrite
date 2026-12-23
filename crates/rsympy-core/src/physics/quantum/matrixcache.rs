//! `sympy.physics.quantum.matrixcache`: the matrices of the common gates.

use super::matrixutils::dense;
use super::not_implemented;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::Mat;
use crate::numbers::s;
use crate::ops;

/// `matrix_cache.get_matrix(name, format)`.
pub(crate) fn get_matrix(name: &str, format: &str) -> Mat {
    if format != "sympy" {
        // no NumPy: only this format was stored
        not_implemented(format!(
            "Matrix with name {name} and format {format} is not available."
        ));
    }
    let numbers = |n: usize, v: &[i64]| dense(n, n, v.iter().map(|i| Expr::integer(*i)).collect());
    let (one, zero, i) = (s::one(), s::zero(), s::imaginary_unit());
    match name {
        "eye2" => numbers(2, &[1, 0, 0, 1]),
        "op11" => numbers(2, &[0, 0, 0, 1]),
        "op00" => numbers(2, &[1, 0, 0, 0]),
        "op10" => numbers(2, &[0, 0, 1, 0]),
        "op01" => numbers(2, &[0, 1, 0, 0]),
        "X" => numbers(2, &[0, 1, 1, 0]),
        "Y" => dense(2, 2, vec![zero.clone(), ops::neg(&i), i, zero]),
        "Z" => numbers(2, &[1, 0, 0, -1]),
        "S" => dense(2, 2, vec![one, zero.clone(), zero, i]),
        "T" => {
            let angle = ops::div(&ops::mul(&i, &s::pi()), &Expr::integer(4));
            dense(
                2,
                2,
                vec![one, zero.clone(), zero, crate::functions::exp(&angle)],
            )
        }
        "H" | "ZX" => {
            // sqrt2_inv = Pow(2, Rational(-1, 2), evaluate=False)
            let half = vec![Expr::integer(2), Expr::rational(-1, 2)];
            let inv = crate::construct::raw(C::Pow, half);
            let minus = ops::mul(&inv, &s::negative_one());
            dense(2, 2, vec![inv.clone(), inv.clone(), inv, minus])
        }
        "Hsqrt2" => numbers(2, &[1, 1, 1, -1]),
        "SWAP" => numbers(4, &[1, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]),
        "ZY" => dense(2, 2, vec![i.clone(), zero.clone(), zero, ops::neg(&i)]),
        _ => not_implemented(format!(
            "Matrix with name {name} and format {format} is not available."
        )),
    }
}
