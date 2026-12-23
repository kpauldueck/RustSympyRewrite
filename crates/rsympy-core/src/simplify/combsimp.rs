//! `sympy/simplify/combsimp.py`.

use rsympy_num::Int;

use crate::expr::Expr;
use crate::exprtools::Exponent;
use crate::functions::{Hints, call};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::ops;
use crate::polyhooks;
use crate::simptools::count_ops;
use crate::traversal::bottom_up;

/// `combsimp(expr)`: simplifies combinatorial expressions (factorials,
/// binomials, Pochhammer symbols, ...).
pub fn combsimp(expr: &Expr) -> Expr {
    let hints = Hints::flags(&[("piecewise", false)]);
    let expr = crate::rewrite::rewrite(expr, &[], "gamma", true, &hints);
    if expr
        .preorder()
        .iter()
        .any(|node| node.is_cls(C::Gamma) && node.arg(0).is_integer() != Some(true))
    {
        return polyhooks::gammasimp(&expr);
    }
    gamma_as_comb(&polyhooks::gammasimp_as_comb(&expr))
}

/// `_gamma_as_comb(expr)`: the expression in terms of factorials and
/// binomials.
pub(crate) fn gamma_as_comb(expr: &Expr) -> Expr {
    bottom_up(&expr.rewrite("factorial"), &collect_binomials, false)
}

/// `f(rv)` in `_gamma_as_comb`: `(a + b)!/(a!*b!)` as a binomial.
fn collect_binomials(rv: &Expr) -> Expr {
    if !rv.is_Mul() {
        return rv.clone();
    }
    let mut rvd = rv.as_powers_dict();
    let mut numer_denom: [Vec<Expr>; 2] = [vec![], vec![]];
    for (k, power) in rvd.iter_mut() {
        if !k.is_cls(C::Factorial) {
            continue;
        }
        let n = power.to_expr();
        if !n.is_Integer() {
            continue;
        }
        let side = usize::from(!n.p().is_positive());
        let count = n.p().abs().as_i64().unwrap_or(i64::MAX) as usize;
        numer_denom[side].extend(std::iter::repeat_n(k.arg(0).clone(), count));
        *power = Exponent::int(0);
    }
    if numer_denom.iter().any(Vec::is_empty) {
        return rv.clone();
    }

    let mut hit = false;
    for m in 0..2 {
        let mut i = 0;
        while i < numer_denom[m].len() {
            let ai = numer_denom[m][i].clone();
            let found = (i + 1..numer_denom[m].len()).find_map(|j| {
                let sum = ops::add(&ai, &numer_denom[m][j]);
                let at = numer_denom[1 - m].iter().position(|x| *x == sum)?;
                Some((j, sum, at))
            });
            let Some((j, sum, at)) = found else {
                i += 1;
                continue;
            };
            hit = true;
            numer_denom[1 - m].remove(at);
            let aj = numer_denom[m].remove(j);
            numer_denom[m].remove(i);
            let smaller = if count_ops(&ai) < count_ops(&aj) {
                ai
            } else {
                aj
            };
            let step = Exponent::int(if m == 0 { -1 } else { 1 });
            let binomial = call(C::Binomial, vec![sum, smaller]);
            let power = rvd.setdefault_with(binomial, || Exponent::Int(Int::ZERO));
            *power = power.add(&step);
        }
    }
    if !hit {
        return rv.clone();
    }
    let factorials = |v: &[Expr]| {
        let made = v.iter().map(|k| call(C::Factorial, vec![k.clone()]));
        made.collect::<Vec<_>>()
    };
    let mut numer: Vec<Expr> = rvd.iter().map(|(k, e)| ops::pow(k, &e.to_expr())).collect();
    numer.extend(factorials(&numer_denom[0]));
    ops::div(&mul(numer), &mul(factorials(&numer_denom[1])))
}
