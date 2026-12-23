//! `sympy.series.approximants`.

use crate::expr::Expr;
use crate::exprtools::denom;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks;

/// `lcm(a, b)`.
fn lcm(a: &Expr, b: &Expr) -> Expr {
    match (a.as_int(), b.as_int()) {
        (Some(a), Some(b)) => Expr::integer(a.lcm(b)),
        _ => polyhooks::lcm(a, b),
    }
}

/// `approximants(l, X, simplify)`: the Pade approximants of the series with
/// the coefficients `l`, one after the other.
pub fn approximants(l: &[Expr], x: &Expr, simplify: bool) -> Vec<Expr> {
    let (zero, one) = (s::zero(), s::one());
    let mut l = l.to_vec();
    let (mut p1, mut q1) = (vec![one.clone()], vec![zero.clone()]);
    let (mut p2, mut q2) = (vec![zero.clone()], vec![one.clone()]);
    let mut out = Vec::new();
    while !l.is_empty() {
        let Some(b) = l.iter().position(|c| *c != zero) else {
            return out;
        };
        let mut m = vec![ops::div(&one, &l[b])];
        for k in b + 1..l.len() {
            let mut sum = zero.clone();
            for j in b..k {
                // (an index from the end when it is negative)
                let i = b as i64 - j as i64 - 1;
                let i = if i < 0 { i + m.len() as i64 } else { i };
                sum = ops::sub(&sum, &ops::mul(&l[j + 1], &m[i as usize]));
            }
            m.push(ops::div(&sum, &l[b]));
        }
        l = m;
        let a = std::mem::replace(&mut l[0], zero.clone());
        // a*new + X**b*old
        let next = |old: &[Expr], new: &[Expr]| -> Vec<Expr> {
            let mut p = vec![zero.clone(); new.len().max(b + old.len())];
            for (k, c) in new.iter().enumerate() {
                p[k] = ops::mul(&a, c);
            }
            for (k, c) in old.iter().enumerate() {
                p[k + b] = ops::add(&p[k + b], c);
            }
            while p.last() == Some(&zero) {
                p.pop();
            }
            p
        };
        let (p, q) = (next(&p1, &p2), next(&q1, &q2));
        (p1, p2) = (p2, p);
        (q1, q2) = (q2, q);

        let c = p2
            .iter()
            .chain(&q2)
            .fold(one.clone(), |c, x| lcm(&c, &denom(x)));
        let polynomial = |p: &[Expr]| {
            p.iter().enumerate().fold(zero.clone(), |sum, (k, e)| {
                let power = ops::pow(x, &Expr::integer(k as i64));
                ops::add(&sum, &ops::mul(&ops::mul(&c, e), &power))
            })
        };
        let v = ops::div(&polynomial(&p2), &polynomial(&q2));
        out.push(if simplify { polyhooks::simplify(&v) } else { v });
    }
    out
}
