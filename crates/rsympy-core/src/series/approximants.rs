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
/// the coefficients `l`, one after the other. As in SymPy each is worked out
/// when it is asked for: with symbols in `l` the later ones are huge.
pub fn approximants(l: &[Expr], x: &Expr, simplify: bool) -> Approximants {
    let (zero, one) = (s::zero(), s::one());
    Approximants {
        l: l.to_vec(),
        x: x.clone(),
        simplify,
        previous: (vec![one.clone()], vec![zero.clone()]),
        last: (vec![zero], vec![one]),
    }
}

/// The generator that [`approximants`] gives.
pub struct Approximants {
    l: Vec<Expr>,
    x: Expr,
    simplify: bool,
    /// The coefficients `(p1, q1)` of the approximant before the last.
    previous: (Vec<Expr>, Vec<Expr>),
    /// `(p2, q2)`, those of the last.
    last: (Vec<Expr>, Vec<Expr>),
}

impl Iterator for Approximants {
    type Item = Expr;

    fn next(&mut self) -> Option<Expr> {
        let (zero, one) = (s::zero(), s::one());
        let l = &self.l;
        // (the generator ends with the coefficients, or when all are 0)
        let b = l.iter().position(|c| *c != zero)?;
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
        self.l = m;
        let a = std::mem::replace(&mut self.l[0], zero.clone());
        // a*new + X**b*old
        let combine = |old: &[Expr], new: &[Expr]| -> Vec<Expr> {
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
        let ((p1, q1), (p2, q2)) = (&self.previous, &self.last);
        let next = (combine(p1, p2), combine(q1, q2));
        self.previous = std::mem::replace(&mut self.last, next);

        let (p, q) = &self.last;
        let c = p.iter().chain(q).fold(one, |c, x| lcm(&c, &denom(x)));
        let polynomial = |p: &[Expr]| {
            p.iter().enumerate().fold(zero.clone(), |sum, (k, e)| {
                let power = ops::pow(&self.x, &Expr::integer(k as i64));
                ops::add(&sum, &ops::mul(&ops::mul(&c, e), &power))
            })
        };
        let v = ops::div(&polynomial(p), &polynomial(q));
        Some(if self.simplify {
            polyhooks::simplify(&v)
        } else {
            v
        })
    }
}
