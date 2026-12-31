//! Port of `sympy.polys.dispersion`.

use super::poly::Poly;
use crate::expr::Expr;
use crate::ops;

/// `dispersionset(p, q)` of two polynomials in the same generator that are
/// not constant: all integers `a >= 0` for which `p(x)` and `q(x + a)` have a
/// common factor, in the order in which they are found.
///
/// `negative` is `alpha < 0`, which Python cannot always tell for a symbolic
/// integer.
pub fn dispersionset(p: &Poly, q: &Poly, negative: &dyn Fn(&Expr) -> bool) -> Vec<Expr> {
    let mut found: Vec<Expr> = vec![];
    let fp = p.factor_list().1;
    let fq = if p.py_eq(&q.expr()) {
        fp.clone()
    } else {
        q.factor_list().1
    };
    let degree = |p: &Poly| p.degree(0).unwrap_or(-1);
    for (s, _) in &fp {
        for (t, _) in &fq {
            let n = degree(t);
            if n != degree(s) {
                continue;
            }
            let (an, bn) = (s.lc(), t.lc());
            if ops::sub(&an, &bn).is_zero() != Some(true) {
                continue;
            }
            // (the roles of `s` and `t` are switched, as in Koepf's book)
            let difference = ops::sub(&s.nth(&[n - 1]), &t.nth(&[n - 1]));
            let alpha = ops::div(&difference, &ops::mul(&Expr::integer(n), &bn));
            if alpha.is_integer() != Some(true) || negative(&alpha) || found.contains(&alpha) {
                continue;
            }
            if n > 1 && !s.sub(&t.shift(&alpha)).rep.is_zero() {
                continue;
            }
            found.push(alpha);
        }
    }
    found
}
