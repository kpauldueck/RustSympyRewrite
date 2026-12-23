//! What `sympy.polys.specialpolys` offers without the polys domain.

use crate::add::add;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::logic::boolalg::combinations;
use crate::mul::mul;
use crate::numbers::s;

/// `symmetric_poly(n, *gens)`: the elementary symmetric polynomial of
/// order `n`, as an expression.
pub fn symmetric_poly(n: usize, gens: &[Expr]) -> Expr {
    if n > gens.len() || gens.is_empty() {
        raise(
            ErrorKind::ValueError,
            format!("Cannot generate symmetric polynomial of order {n} for {gens:?}"),
        );
    }
    if n == 0 {
        return s::one();
    }
    let product = |idx: Vec<usize>| mul(idx.into_iter().map(|i| gens[i].clone()).collect());
    add(combinations(gens.len(), n)
        .into_iter()
        .map(product)
        .collect())
}
