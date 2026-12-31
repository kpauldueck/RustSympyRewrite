//! `sympy.polys.orthopolys` and `sympy.polys.appellseqs`: the classical
//! polynomials in dense form.

use crate::densearith::{
    dup_add, dup_lshift, dup_mul, dup_mul_ground, dup_quo_ground, dup_sqr, dup_sub, dup_sub_term,
};
use crate::densetools::{dmp_integrate, dup_eval};
use crate::domain::Dom;
use crate::el::{Dup, El};

/// `K(a)/K(b)`, which is `K(a, b)` over QQ.
fn ratio(a: i64, b: i64, k: &Dom) -> El {
    k.truediv(&k.from_i64(a), &k.from_i64(b))
}

/// `p[n]` from `p[n-1]` and `p[n-2]`, for `i` in `2..=n`.
fn recurrence(
    p0: Dup,
    p1: Dup,
    range: std::ops::RangeInclusive<i64>,
    next: impl Fn(i64, &Dup, &Dup) -> Dup,
) -> Dup {
    let (mut m2, mut m1) = (p0, p1);
    for i in range {
        let p = next(i, &m1, &m2);
        m2 = std::mem::replace(&mut m1, p);
    }
    m1
}

/// `dup_jacobi(n, a, b, K)`.
pub fn dup_jacobi(n: i64, a: &El, b: &El, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.one()];
    }
    let c = |n: i64| k.from_i64(n);
    let two = &c(2);
    let sum = &k.add(a, b);
    let first = vec![
        k.add(&k.truediv(sum, two), &k.one()),
        k.truediv(&k.sub(a, b), two),
    ];
    recurrence(vec![k.one()], first, 2..=n, |i, m1, m2| {
        let s = |n: i64| k.add(sum, &c(n)); // a + b + n
        let den = k.mul(&k.mul(&c(i), &s(i)), &s(2 * i - 2));
        let den2 = &k.mul(two, &den);
        let squares = k.sub(&k.mul(a, a), &k.mul(b, b));
        let f0 = k.truediv(&k.mul(&s(2 * i - 1), &squares), den2);
        let f1 = k.mul(&k.mul(&s(2 * i - 1), &s(2 * i - 2)), &s(2 * i));
        let f1 = k.truediv(&f1, den2);
        let at = |x: &El| k.add(x, &c(i - 1));
        let f2 = k.truediv(&k.mul(&k.mul(&at(a), &at(b)), &s(2 * i)), &den);
        let p0 = dup_mul_ground(m1, &f0, k);
        let p1 = dup_mul_ground(&dup_lshift(m1, 1, k), &f1, k);
        let p2 = dup_mul_ground(m2, &f2, k);
        dup_sub(&dup_add(&p0, &p1, k), &p2, k)
    })
}

/// `dup_gegenbauer(n, a, K)`.
pub fn dup_gegenbauer(n: i64, a: &El, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.one()];
    }
    let two = &k.from_i64(2);
    let first = vec![k.mul(two, a), k.zero()];
    let first = crate::densebasic::dup_strip(first);
    recurrence(vec![k.one()], first, 2..=n, |i, m1, m2| {
        let c = k.mul(two, &k.sub(a, &k.one()));
        let c = k.truediv(&c, &k.from_i64(i));
        let p1 = dup_mul_ground(&dup_lshift(m1, 1, k), &k.add(&c, two), k);
        let p2 = dup_mul_ground(m2, &k.add(&c, &k.one()), k);
        dup_sub(&p1, &p2, k)
    })
}

/// `x*p*c`.
fn shifted(p: &Dup, c: i64, k: &Dom) -> Dup {
    dup_mul_ground(&dup_lshift(p, 1, k), &k.from_i64(c), k)
}

/// `dup_chebyshevt(n, K)`.
pub fn dup_chebyshevt(n: i64, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.one()];
    }
    if n < 64 {
        let first = vec![k.one(), k.zero()];
        return recurrence(vec![k.one()], first, 2..=n, |_, m1, m2| {
            dup_sub(&shifted(m1, 2, k), m2, k)
        });
    }
    super::densebasic::room(usize::try_from(n).unwrap_or(usize::MAX));
    // _dup_chebyshevt_prod
    let two = &k.from_i64(2);
    let double = |p: &Dup| {
        let p = dup_mul_ground(&dup_sqr(p, k), two, k);
        dup_sub_term(&p, &k.one(), 0, k)
    };
    let (mut m2, mut m1) = (
        vec![k.one(), k.zero()],
        vec![k.from_i64(2), k.zero(), k.neg(&k.one())],
    );
    for i in (0..63 - n.leading_zeros()).rev() {
        let c = dup_mul_ground(&dup_mul(&m1, &m2, k), two, k);
        let c = dup_sub_term(&c, &k.one(), 1, k);
        if n >> i & 1 == 1 {
            m1 = double(&m1);
            m2 = c;
        } else {
            m2 = double(&m2);
            m1 = c;
        }
    }
    m2
}

/// `dup_chebyshevu(n, K)`.
pub fn dup_chebyshevu(n: i64, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.one()];
    }
    let first = vec![k.from_i64(2), k.zero()];
    recurrence(vec![k.one()], first, 2..=n, |_, m1, m2| {
        dup_sub(&shifted(m1, 2, k), m2, k)
    })
}

/// `dup_hermite(n, K)`.
pub fn dup_hermite(n: i64, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.one()];
    }
    let first = vec![k.from_i64(2), k.zero()];
    recurrence(vec![k.one()], first, 2..=n, |i, m1, m2| {
        let b = dup_mul_ground(m2, &k.from_i64(i - 1), k);
        dup_mul_ground(&dup_sub(&dup_lshift(m1, 1, k), &b, k), &k.from_i64(2), k)
    })
}

/// `dup_hermite_prob(n, K)`.
pub fn dup_hermite_prob(n: i64, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.one()];
    }
    let first = vec![k.one(), k.zero()];
    recurrence(vec![k.one()], first, 2..=n, |i, m1, m2| {
        let b = dup_mul_ground(m2, &k.from_i64(i - 1), k);
        dup_sub(&dup_lshift(m1, 1, k), &b, k)
    })
}

/// `dup_legendre(n, K)`.
pub fn dup_legendre(n: i64, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.one()];
    }
    let first = vec![k.one(), k.zero()];
    recurrence(vec![k.one()], first, 2..=n, |i, m1, m2| {
        let a = dup_mul_ground(&dup_lshift(m1, 1, k), &ratio(2 * i - 1, i, k), k);
        let b = dup_mul_ground(m2, &ratio(i - 1, i, k), k);
        dup_sub(&a, &b, k)
    })
}

/// `dup_laguerre(n, alpha, K)`.
pub fn dup_laguerre(n: i64, alpha: &El, k: &Dom) -> Dup {
    recurrence(vec![k.zero()], vec![k.one()], 1..=n, |i, m1, m2| {
        let i = &k.from_i64(i);
        let c = k.truediv(&k.sub(alpha, &k.one()), i);
        let line = vec![k.truediv(&k.neg(&k.one()), i), k.add(&c, &k.from_i64(2))];
        let a = dup_mul(m1, &line, k);
        let b = dup_mul_ground(m2, &k.add(&c, &k.one()), k);
        dup_sub(&a, &b, k)
    })
}

/// `dup_spherical_bessel_fn(n, K)`.
pub fn dup_spherical_bessel_fn(n: i64, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.one(), k.zero()];
    }
    let first = vec![k.one(), k.zero()];
    let p = recurrence(vec![k.one()], first, 2..=n, |i, m1, m2| {
        dup_sub(&shifted(m1, 2 * i - 1, k), m2, k)
    });
    dup_lshift(&p, 1, k)
}

/// `dup_spherical_bessel_fn_minus(n, K)`.
pub fn dup_spherical_bessel_fn_minus(n: i64, k: &Dom) -> Dup {
    recurrence(
        vec![k.one(), k.zero()],
        vec![k.zero()],
        2..=n,
        |i, m1, m2| dup_sub(&shifted(m1, 3 - 2 * i, k), m2, k),
    )
}

/// `p[i]` from `p[i-1]`: `i` times its integral, less `shift(p, i)` for an
/// even `i`.
fn appell(
    p: Dup,
    range: std::ops::RangeInclusive<i64>,
    k: &Dom,
    shift: impl Fn(&Dup, i64) -> El,
) -> Dup {
    range.fold(p, |p, i| {
        let p = dmp_integrate(&dup_mul_ground(&p, &k.from_i64(i), k), 1, 0, k);
        if i % 2 == 0 {
            let c = shift(&p, i);
            dup_sub_term(&p, &c, 0, k)
        } else {
            p
        }
    })
}

/// `2**i`.
fn power_of_two(i: i64, k: &Dom) -> El {
    k.pow(&k.from_i64(2), i)
}

/// `dup_bernoulli(n, K)`.
pub fn dup_bernoulli(n: i64, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.one()];
    }
    appell(vec![k.one(), ratio(-1, 2, k)], 2..=n, k, |p, i| {
        let c = k.truediv(
            &power_of_two(i - 1, k),
            &k.sub(&power_of_two(i, k), &k.one()),
        );
        k.mul(&dup_eval(p, &ratio(1, 2, k), k), &c)
    })
}

/// `dup_bernoulli_c(n, K)`.
pub fn dup_bernoulli_c(n: i64, k: &Dom) -> Dup {
    appell(vec![k.one()], 1..=n, k, |p, i| {
        let less = |e: &El| k.sub(e, &k.one());
        let c = k.truediv(&less(&power_of_two(i - 1, k)), &less(&power_of_two(i, k)));
        k.mul(&dup_eval(p, &k.one(), k), &c)
    })
}

/// `dup_genocchi(n, K)`.
pub fn dup_genocchi(n: i64, k: &Dom) -> Dup {
    if n < 1 {
        return vec![k.zero()];
    }
    appell(vec![k.neg(&k.one())], 2..=n, k, |p, _| {
        k.floordiv(&dup_eval(p, &k.one(), k), &k.from_i64(2))
    })
}

/// `dup_euler(n, K)`.
pub fn dup_euler(n: i64, k: &Dom) -> Dup {
    let g = dup_genocchi(n + 1, &Dom::ZZ);
    let g: Dup = g.iter().map(|c| k.convert_from(c, &Dom::ZZ)).collect();
    dup_quo_ground(&g, &k.from_i64(-n - 1), k)
}

/// `dup_andre(n, K)`.
pub fn dup_andre(n: i64, k: &Dom) -> Dup {
    appell(vec![k.one()], 1..=n, k, |p, _| dup_eval(p, &k.one(), k))
}
