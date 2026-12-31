//! `sympy.series.acceleration`: extrapolation of sequences.

use rsympy_num::Int;

use crate::expr::Expr;
use crate::functions::{Hints, call};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// `A.subs(k, Integer(i)).doit()`.
fn term(a: &Expr, k: &Expr, i: i64) -> Expr {
    a.subs(k, &Expr::integer(i)).doit(&Hints::default())
}

/// `richardson(A, k, n, N)`: the limit of `A(k)` from the terms `A(n)` to
/// `A(n + N)`.
pub fn richardson(a: &Expr, k: &Expr, n: i64, big_n: i64) -> Expr {
    let factorial = |i: i64| call(C::Factorial, vec![Expr::integer(i)]);
    let mut sum = s::zero();
    for j in 0..=big_n {
        let power = Int::from(n + j).pow(big_n as u64);
        let t = ops::mul(&term(a, k, n + j), &Expr::integer(power));
        let t = ops::mul(&t, &ops::pow(&s::negative_one(), &Expr::integer(j + big_n)));
        let t = ops::div(&t, &ops::mul(&factorial(j), &factorial(big_n - j)));
        sum = ops::add(&sum, &t);
    }
    sum
}

/// `shanks(A, k, n, m)`: the limit of `A(k)` by the `m`-fold Shanks
/// transformation.
pub fn shanks(a: &Expr, k: &Expr, n: usize, m: usize) -> Expr {
    let mut table: Vec<Expr> = (0..n + m + 2).map(|j| term(a, k, j as i64)).collect();
    let mut table2 = table.clone();
    for i in 1..=m {
        for j in i..=n + m {
            let (x, y, z) = (&table[j - 1], &table[j], &table[j + 1]);
            let num = ops::sub(&ops::mul(z, x), &ops::pow(y, &Expr::integer(2)));
            let den = ops::sub(&ops::add(z, x), &(y * 2));
            table2[j] = ops::div(&num, &den);
        }
        table = table2.clone();
    }
    table[n].clone()
}
