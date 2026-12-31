//! Exact values in square roots: `sympy.functions.elementary.
//! _trigonometric_special` and `cos._eval_rewrite_as_sqrt`.

use std::sync::LazyLock;

use rsympy_num::Int;

use super::expand::cos_expand_trig_at;
use super::*;
use crate::basic::{SubsArgs, subs};
use crate::functions::chebyshev::chebyshevt;
use crate::rewrite::rewrite;

/// `migcdex(*x)`: the extended gcd of several integers.
pub fn migcdex(x: &[Int]) -> (Vec<Int>, Int) {
    match x {
        [] => (Vec::new(), Int::ZERO),
        [a] => (vec![Int::ONE], a.clone()),
        [a, b] => {
            let (h, u, v) = rsympy_ntheory::gcdext(a, b);
            (vec![u, v], h)
        }
        [a, rest @ ..] => {
            let (y, g) = migcdex(rest);
            let (h, u, v) = rsympy_ntheory::gcdext(a, &g);
            let mut out = vec![u];
            out.extend(y.iter().map(|i| &v * i));
            (out, h)
        }
    }
}

/// `ipartfrac(*denoms)`: the numerators of the partial fractions of
/// `1/prod(denoms)`.
pub fn ipartfrac(denoms: &[Int]) -> Vec<Int> {
    let denom = denoms.iter().fold(Int::ONE, |a, b| &a * b);
    let a: Vec<Int> = denoms
        .iter()
        .map(|x| denom.floor_div(x).expect("a nonzero denominator"))
        .collect();
    migcdex(&a).0
}

/// `fermat_coords(n)`: the Fermat primes whose product is `n`.
pub(crate) fn fermat_coords(n: &Int) -> Option<Vec<Int>> {
    let mut n = n.clone();
    let mut primes = Vec::new();
    for p in [3, 5, 17, 257, 65537].map(Int::small) {
        let (quotient, remainder) = n.div_mod(&p).expect("p > 0");
        if remainder.is_zero() {
            n = quotient;
            primes.push(p);
            if n.is_one() {
                return Some(primes);
            }
        }
    }
    None
}

/// `cos_17()`: `cos(pi/17)` in square roots.
fn cos_17() -> Expr {
    let (r2, r17) = (sqrt(&int(2)), sqrt(&int(17)));
    let minus = sqrt(&(int(17) - &r17));
    let inner =
        &r2 * (int(-8) * sqrt(&(int(17) + &r17)) - (s::one() - &r17) * &minus) + int(6) * &r17 + 34;
    sqrt(&((int(15) + &r17) / 32 + &r2 * (&minus + sqrt(&inner)) / 32))
}

/// `cos_257()`: `cos(pi/257)` in square roots.
fn cos_257() -> Expr {
    fn f1(a: &Expr, b: &Expr) -> (Expr, Expr) {
        let r = sqrt(&(sq(a) + b));
        ((a + &r) / 2, (a - &r) / 2)
    }
    fn f2(a: &Expr, b: &Expr) -> Expr {
        (a - sqrt(&(sq(a) + b))) / 2
    }
    /// `4*(5 + t + 2*z)`
    fn k(t: &Expr, z: &Expr) -> Expr {
        int(4) * (int(5) + t + int(2) * z)
    }
    /// `-4*(a + b + c + 2*d)`
    fn m(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Expr {
        int(-4) * (a + b + c + int(2) * d)
    }
    /// `-4*(a + b + c + d)`
    fn v(a: &Expr, b: &Expr, c: &Expr, d: &Expr) -> Expr {
        int(-4) * (a + b + c + d)
    }

    let (t1, t2) = f1(&s::negative_one(), &int(256));
    let (z1, z3) = f1(&t1, &int(64));
    let (z2, z4) = f1(&t2, &int(64));
    let (y1, y5) = f1(&z1, &k(&t1, &z1));
    let (y6, y2) = f1(&z2, &k(&t2, &z2));
    let (y3, y7) = f1(&z3, &k(&t1, &z3));
    let (y8, y4) = f1(&z4, &k(&t2, &z4));
    let (x1, x9) = f1(&y1, &m(&t1, &y1, &y3, &y6));
    let (x2, x10) = f1(&y2, &m(&t2, &y2, &y4, &y7));
    let (x3, x11) = f1(&y3, &m(&t1, &y3, &y5, &y8));
    let (x4, x12) = f1(&y4, &m(&t2, &y4, &y6, &y1));
    let (x5, x13) = f1(&y5, &m(&t1, &y5, &y7, &y2));
    let (x6, x14) = f1(&y6, &m(&t2, &y6, &y8, &y3));
    let (x15, x7) = f1(&y7, &m(&t1, &y7, &y1, &y4));
    let (x8, x16) = f1(&y8, &m(&t2, &y8, &y2, &y5));
    let v1 = f2(&x1, &v(&x1, &x2, &x3, &x6));
    let v2 = f2(&x2, &v(&x2, &x3, &x4, &x7));
    let v3 = f2(&x8, &v(&x8, &x9, &x10, &x13));
    let v4 = f2(&x9, &v(&x9, &x10, &x11, &x14));
    let v5 = f2(&x10, &v(&x10, &x11, &x12, &x15));
    let v6 = f2(&x16, &v(&x16, &x1, &x2, &x5));
    let u1 = -f2(&-&v1, &(int(-4) * (v2 + v3)));
    let u2 = -f2(&-&v4, &(int(-4) * (v5 + v6)));
    let w1 = int(-2) * f2(&-&u1, &(int(-4) * u2));
    sqrt(&(sqrt(&int(2)) * sqrt(&(w1 + 4)) / 8 + s::half()))
}

/// `cos_table()[q]()`: `cos(pi/q)` in square roots.
pub(crate) fn cos_table(q: &Int) -> Option<Expr> {
    static COS_17: LazyLock<Expr> = LazyLock::new(|| crate::ctx::with_evaluate(true, cos_17));
    static COS_257: LazyLock<Expr> = LazyLock::new(|| crate::ctx::with_evaluate(true, cos_257));
    Some(match q.as_i64()? {
        3 => s::half(),
        5 => (sqrt(&int(5)) + 1) / 4,
        17 => COS_17.clone(),
        257 => COS_257.clone(),
        _ => return None,
    })
}

/// `cos._eval_rewrite_as_sqrt(arg)`.
pub(super) fn cos_rewrite_sqrt(arg: &Expr, hints: &Hints) -> Option<Expr> {
    let to_sqrt = |e: &Expr| rewrite(e, &[], "sqrt", true, hints);
    let pi_coeff = pi_coeff(arg)?;
    if pi_coeff.is_Integer() || !pi_coeff.is_Rational() {
        return None;
    }
    let (p, q) = (pi_coeff.p(), pi_coeff.q());

    if let Some(c) = cos_table(&q) {
        let mut rv = chebyshevt(&Expr::integer(p), &c);
        if q < Int::small(257) {
            rv = rv.expand(true, &Hints::default());
        }
        return Some(rv);
    }

    let two = Int::small(2);
    if q.py_mod(&two).expect("2 > 0").is_zero() {
        // recursively remove factors of 2
        let pico2 = &pi_coeff * 2;
        let nval = to_sqrt(&cos(&(&pico2 * s::pi())));
        let x = (&pico2 + 1) / 2;
        let odd = crate::numbers::number_int(&x).expect("a Rational").is_odd();
        let sign_cos = int(if odd { -1 } else { 1 });
        return Some(sign_cos * sqrt(&((s::one() + nval) / 2)));
    }

    let fc = fermat_coords(&q);
    let denoms = match &fc {
        Some(fc) => fc.clone(),
        None => crate::ctx::with_nt(|nt| {
            rsympy_ntheory::factorint(nt, &q, &rsympy_ntheory::FactorOpts::default())
        })
        .iter()
        .map(|(b, e)| b.pow(e))
        .collect(),
    };
    let apart = ipartfrac(&denoms);
    let pairs: Vec<(Expr, Expr)> = apart
        .into_iter()
        .zip(denoms)
        .enumerate()
        .map(|(i, (n, d))| {
            let z = crate::symbol::symbol(&format!("z{i}"));
            let decomp = Expr::integer(p.clone()) * Expr::rational(n, d);
            (z, decomp * s::pi())
        })
        .collect();
    let sum = pairs
        .iter()
        .fold(s::zero(), |acc, (z, _)| ops::add(&acc, z));
    let pcls = subs(
        &cos_expand_trig_at(&cos(&sum)),
        SubsArgs::Sequence(pairs),
        false,
    );
    if fc.is_none_or(|fc| fc.len() == 1) {
        return Some(pcls);
    }
    Some(to_sqrt(&pcls))
}
