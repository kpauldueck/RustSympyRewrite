//! The Fateman polynomials of `sympy.polys.specialpolys` as dense
//! polynomials.

use crate::densearith::*;
use crate::densebasic::*;
use crate::domain::Dom;
use crate::el::{Dmp, El};
use crate::error::not_ported;

/// `dmp_ground(c, u - 1)` as a coefficient of level `u`.
fn ground(k: &Dom, c: i64, u: usize) -> El {
    ground_el(k.from_i64(c), u)
}

fn positive(n: usize) {
    if n == 0 {
        not_ported("Fateman polynomials in one variable");
    }
}

/// `[K(1), K(0)]` with `one(i)` in front `times` times: the sum of the
/// variables.
fn sum(k: &Dom, times: usize) -> Dmp {
    let mut u = vec![k.one(), k.zero()];
    for i in 0..times {
        u = vec![ground(k, 1, i + 1), El::List(u)];
    }
    u
}

/// `dmp_fateman_poly_F_1(n, K)`: a trivial gcd.
pub fn dmp_fateman_poly_f_1(n: usize, k: &Dom) -> (Dmp, Dmp, Dmp) {
    positive(n);
    let u = sum(k, n);
    let mut v = vec![k.one(), k.zero(), k.zero()];
    for i in 0..n {
        v = vec![ground(k, 1, i + 1), El::List(dmp_zero(i)), El::List(v)];
    }
    let m = n - 1;
    let plus = |f: &Dmp, c: i64| dmp_add_term(f, &ground(k, c, n), 0, n, k);
    let (uu, vv) = (plus(&u, 1), plus(&u, 2));
    let three = k.neg(&k.from_i64(3));
    let f = [
        El::List(vec![three, k.zero()]),
        El::List(vec![]),
        El::List(vec![k.one(), k.zero(), k.neg(&k.one())]),
    ];
    let w = plus(&v, 1);
    let y = dmp_raise(&f, m, 1);
    (
        dmp_mul(&uu, &vv, n, k),
        dmp_mul(&w, &y, n, k),
        dmp_one(n, k),
    )
}

/// `dmp_fateman_poly_F_2(n, K)`: linearly dense quartic inputs.
pub fn dmp_fateman_poly_f_2(n: usize, k: &Dom) -> (Dmp, Dmp, Dmp) {
    positive(n);
    let m = n - 1;
    let u = sum(k, m);
    let one = ground(k, 1, n);
    let square = |v: Dmp| dmp_sqr(&[one.clone(), El::List(v)], n, k);
    let v = dmp_add_term(&u, &ground(k, 2, m), 0, m, k);
    let f = square(dmp_neg(&v, m, k));
    let g = square(v);
    let h = square(dmp_add_term(&u, &ground(k, 1, m), 0, m, k));
    (dmp_mul(&f, &h, n, k), dmp_mul(&g, &h, n, k), h)
}

/// `dmp_fateman_poly_F_3(n, K)`: sparse inputs.
pub fn dmp_fateman_poly_f_3(n: usize, k: &Dom) -> (Dmp, Dmp, Dmp) {
    positive(n);
    let m = n - 1;
    let mut u = vec![k.one()];
    u.resize(n + 2, k.zero());
    for i in 0..m {
        u = dmp_add_term(&[El::List(u)], &ground(k, 1, i + 1), n + 1, i + 1, k);
    }
    let square = |v: Dmp| {
        let f = dmp_add_term(&[El::List(v)], &ground(k, 1, n), n + 1, n, k);
        dmp_sqr(&f, n, k)
    };
    let v = dmp_add_term(&u, &ground(k, 2, m), 0, m, k);
    let f = square(dmp_neg(&v, m, k));
    let g = square(v);
    let h = square(dmp_add_term(&u, &ground(k, 1, m), 0, m, k));
    (dmp_mul(&f, &h, n, k), dmp_mul(&g, &h, n, k), h)
}
