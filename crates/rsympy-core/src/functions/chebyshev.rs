//! `sympy.functions.special.polynomials`: `chebyshevt(n, x)` and
//! `chebyshevu(n, x)` for a given Integer `n`, which are ordinary
//! expressions (the expansion of `sin(n*x)` and `cos(n*x)` uses them).

use rsympy_num::Int;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;

/// The coefficients, lowest degree first, of the `n`th polynomial of the
/// recurrence `P_n = 2*x*P_(n-1) - P_(n-2)` with `P_0 = 1`, `P_1 = c*x`
/// (`dup_chebyshevt` for `c = 1`, `dup_chebyshevu` for `c = 2`).
fn coefficients(n: i64, c: i64) -> Vec<Int> {
    let mut m2 = vec![Int::ONE];
    if n < 1 {
        return m2;
    }
    let mut m1 = vec![Int::ZERO, Int::small(c)];
    for _ in 1..n {
        let mut next = vec![Int::ZERO];
        next.extend(m1.iter().map(|k| k * &Int::small(2)));
        for (k, old) in next.iter_mut().zip(&m2) {
            *k = &*k - old;
        }
        m2 = std::mem::replace(&mut m1, next);
    }
    m1
}

/// `OrthogonalPolynomial._eval_at_order(n, x)`: the polynomial in a Dummy,
/// with `x` substituted.
fn eval_at_order(n: i64, c: i64, x: &Expr) -> Expr {
    let gen_ = crate::symbol::dummy(Some("x"), &[]);
    let terms = coefficients(n, c)
        .into_iter()
        .enumerate()
        .rev()
        .filter(|(_, k)| !k.is_zero())
        .map(|(m, k)| ops::mul(&Expr::integer(k), &gen_.powi(m as i64)))
        .collect();
    crate::add::add(terms).subs(&gen_, x)
}

fn order(n: &Expr) -> i64 {
    match n.as_int().and_then(Int::as_i64) {
        Some(n) => n,
        None => not_ported("chebyshevt and chebyshevu of a symbolic or huge order"),
    }
}

/// `chebyshevt(n, x)` for an Integer `n`.
pub(crate) fn chebyshevt(n: &Expr, x: &Expr) -> Expr {
    // T_{-n}(x) == T_n(x)
    eval_at_order(order(n).abs(), 1, x)
}

/// `chebyshevu(n, x)` for an Integer `n`.
pub(crate) fn chebyshevu(n: &Expr, x: &Expr) -> Expr {
    match order(n) {
        -1 => s::zero(),
        // U_{-n}(x)  --->  -U_{n-2}(x)
        n if n < 0 => ops::neg(&eval_at_order(-n - 2, 2, x)),
        n => eval_at_order(n, 2, x),
    }
}
