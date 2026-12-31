//! `sympy.ntheory.partitions_`: the number of partitions of an integer.

use rsympy_mpf::{
    Mpf, Rnd, bitcount, from_int, from_rational, mpf_add, mpf_cos, mpf_cosh_sinh, mpf_div, mpf_mul,
    mpf_pi, mpf_sin, mpf_sqrt, mpf_sub, to_int,
};
use rsympy_ntheory::residue::{is_quad_residue, sqrt_mod_prime_power};
use rsympy_num::Int;

use crate::ctx::with_nt;
use crate::error::{ErrorKind, not_ported, raise};

/// `_partition(n)`.
pub fn partition(n: &Int) -> Int {
    if n.is_negative() {
        return Int::ZERO;
    }
    match n.as_i64() {
        Some(n) if n < 400 => recurrence(n),
        // SymPy uses the recurrence there when its table is empty: it is
        // 10 to 40 times slower, but draws no random numbers.
        Some(n) if n < 14400 => with_random_numbers_kept(|| rademacher(n)),
        Some(n) if n < 1 << 40 => rademacher(n),
        _ => raise(ErrorKind::ValueError, "Input too big"),
    }
}

fn with_random_numbers_kept<T>(f: impl FnOnce() -> T) -> T {
    let rng = with_nt(|nt| nt.rng.clone());
    let out = f();
    with_nt(|nt| nt.rng = rng);
    out
}

/// `_partition_rec(n)`: Euler's pentagonal number recurrence.
fn recurrence(n: i64) -> Int {
    recurrence_up_to(n).pop().expect("not empty")
}

/// The numbers of partitions of 0 to `n`.
fn recurrence_up_to(n: i64) -> Vec<Int> {
    let mut p = vec![Int::ONE];
    for m in 1..=n {
        let mut v = Int::ZERO;
        let mut penta = 0;
        for i in 0.. {
            penta += 3 * i + 1;
            let mut np = m - penta;
            if np < 0 {
                break;
            }
            // (`v` keeps its memory)
            let add = |v: Int, t: &Int| if i % 2 == 1 { v - t } else { v + t };
            v = add(v, &p[np as usize]);
            np -= i + 1;
            if np >= 0 {
                v = add(v, &p[np as usize]);
            }
        }
        p.push(v);
    }
    p
}

const R: Rnd = Rnd::Down;

fn exact(i: i64) -> Mpf {
    from_int(&Int::from(i), 0, R)
}

fn div(a: &Mpf, b: &Mpf, prec: i64) -> Mpf {
    mpf_div(a, b, prec, R).expect("a divisor that is not 0")
}

fn root(a: &Mpf, prec: i64) -> Mpf {
    mpf_sqrt(a, prec, R).expect("a number that is not negative")
}

fn pow_mod(b: i64, e: i64, m: i64) -> i64 {
    Int::from(b)
        .pow_mod(&Int::from(e), &Int::from(m))
        .expect("a positive modulus")
        .as_i64()
        .expect("below the modulus")
}

/// `a * b % m`.
fn mul_mod(a: i64, b: i64, m: i64) -> i64 {
    (i128::from(a) * i128::from(b)).rem_euclid(i128::from(m)) as i64
}

/// `_sqrt_mod_prime_power(v, p, e)[0]`.
fn first_root(v: i64, p: i64, e: u64) -> i64 {
    let roots = with_nt(|nt| sqrt_mod_prime_power(nt, &Int::from(v), &Int::from(p), e));
    match roots {
        Ok(Some(v)) => v[0].as_i64().expect("below the modulus"),
        _ => raise(
            ErrorKind::TypeError,
            "'NoneType' object is not subscriptable",
        ),
    }
}

/// The least prime factors and the totients up to a bound (`_pre`).
struct Tables {
    factor: Vec<i64>,
    totient: Vec<i64>,
}

fn tables(max: usize) -> Tables {
    let mut factor = vec![0i64; max];
    let mut totient = vec![1i64; max];
    for i in 2..max {
        if factor[i] == 0 {
            for j in (i..max).step_by(i) {
                if factor[j] == 0 {
                    factor[j] = i as i64;
                }
            }
            totient[i] = i as i64 - 1;
            continue;
        }
        let x = factor[i];
        let y = i / x as usize;
        totient[i] = totient[y] * if y as i64 % x == 0 { x } else { x - 1 };
    }
    Tables { factor, totient }
}

impl Tables {
    /// `_a(n, k, prec)`: the sum `A_k(n)`.
    fn a(&self, n: i64, k: i64, prec: i64) -> Mpf {
        if k == 1 {
            return exact(1);
        }
        let p = self.factor[k as usize];
        let (mut k1, mut e) = (k, 0u32);
        while k1 % p == 0 {
            k1 /= p;
            e += 1;
        }
        let k2 = k / k1;
        let v = 1 - 24 * n;
        let pi = mpf_pi(prec, R);
        let mul = |a: &Mpf, b: &Mpf| mpf_mul(a, b, prec, R);
        let arg = |m: i64, d: i64| div(&mul(&exact(4 * m), &pi), &exact(d), prec);
        let sign = |e: u32| if e.is_multiple_of(2) { 1 } else { -1 };
        if k1 == 1 {
            // k = p**e
            if p == 2 {
                let modulus = 8 * k;
                let v = mul_mod(v, pow_mod(9, k - 1, modulus), modulus);
                let m = first_root(v, 2, u64::from(e) + 3);
                let c = exact(sign(e) * (2 - m % 4));
                let c = mul(&c, &root(&exact(k), prec));
                return mul(&c, &mpf_sin(&arg(m, modulus), prec, R));
            }
            if p == 3 {
                let modulus = 3 * k;
                let mut v = modulus + v.rem_euclid(modulus);
                if e > 1 {
                    v = mul_mod(v, pow_mod(64, k / 3 - 1, modulus), modulus);
                }
                let m = first_root(v, 3, u64::from(e) + 1);
                let c = exact(2 * sign(e + 1) * (3 - 2 * (m % 3)));
                let c = mul(&c, &root(&exact(k / 3), prec));
                return mul(&c, &mpf_sin(&arg(m, modulus), prec, R));
            }
            let v = k + v.rem_euclid(k);
            let jacobi3 = if matches!(k % 12, 5 | 7) { -1 } else { 1 };
            if v % p == 0 {
                if e == 1 {
                    return mul(&exact(jacobi3), &root(&exact(k), prec));
                }
                return exact(0);
            }
            let residue = with_nt(|nt| is_quad_residue(nt, &Int::from(v), &Int::from(p)));
            if !residue.expect("a prime modulus") {
                return exact(0);
            }
            let phi = p.pow(e - 1) * (p - 1);
            let v = mul_mod(v, pow_mod(576, phi - 1, k), k);
            let m = first_root(v, p, u64::from(e));
            let c = mul(&exact(2 * jacobi3), &root(&exact(k), prec));
            return mul(&c, &mpf_cos(&arg(m, k), prec, R));
        }
        let inverse = |x: i64, m: i64| {
            let x = x.rem_euclid(m);
            pow_mod(x, self.totient[m as usize] - 1, m)
        };
        let product = |n1: i64, n2: i64| mul(&self.a(n1, k1, prec), &self.a(n2, k2, prec));
        if p != 2 || e >= 3 {
            let gcd = |a: i64| {
                let g = Int::from(a).gcd(&Int::from(24));
                g.as_i64().expect("at most 24")
            };
            let (d1, d2) = (gcd(k1), gcd(k2));
            let e = 24 / (d1 * d2);
            let part = |d1: i64, d2: i64, k1: i64, k2: i64| {
                let x = (i128::from(d2) * i128::from(e) * i128::from(n)
                    + i128::from((k2 * k2 - 1) / d1))
                .rem_euclid(i128::from(k1)) as i64;
                let y = mul_mod(mul_mod(e * d2, k2, k1), k2, k1);
                mul_mod(x, inverse(y, k1), k1)
            };
            return product(part(d1, d2, k1, k2), part(d2, d1, k2, k1));
        }
        if e == 2 {
            let n1 = mul_mod((8 * n + 5).rem_euclid(k1), inverse(128, k1), k1);
            let n2 = (4 + mul_mod(n - 2 - (k1 * k1 - 1) / 8, k1 * k1, 4)) % 4;
            return mpf_mul(&exact(-1), &product(n1, n2), prec, R);
        }
        let n1 = mul_mod((8 * n + 1).rem_euclid(k1), inverse(32, k1), k1);
        let n2 = (2 + (n - (k1 * k1 - 1) / 8).rem_euclid(2)) % 2;
        product(n1, n2)
    }
}

/// `_d(n, j, prec, sq23pi, sqrt8)`: the sinh term, for exact products (as
/// SymPy's `mpf_mul(a, c)` without a precision).
fn d(n: i64, j: i64, prec: i64, sq23pi: &Mpf, sqrt8: &Mpf) -> Mpf {
    let j = exact(j);
    let pi = mpf_pi(prec, R);
    let a = div(sq23pi, &j, prec);
    let part = from_rational(&Int::ONE, &Int::from(24), prec, R).expect("24 is not 0");
    let b = mpf_sub(&exact(n), &part, prec, R);
    let c = root(&b, prec);
    let (ch, sh) = mpf_cosh_sinh(&mpf_mul(&a, &c, 0, R), prec, R);
    let under = mpf_mul(&mpf_mul(sqrt8, &b, 0, R), &pi, 0, R);
    let first = div(&root(&j, prec), &under, prec);
    let e = mpf_sub(&mpf_mul(&a, &ch, 0, R), &div(&sh, &c, prec), prec, R);
    mpf_mul(&first, &e, 0, R)
}

/// The Hardy-Ramanujan-Rademacher sum, for `n >= 14400`.
fn rademacher(n: i64) -> Int {
    use std::f64::consts::PI;
    let x = n as f64;
    let digits = ((PI * (2.0 * x / 3.0).sqrt() - (4.0 * x).ln()) / 10f64.ln() + 1.0).trunc();
    let prec = (digits * 10f64.log2() * 1.1 + 100.0) as i64;
    let mut p = prec;
    let c1 = 44.0 * PI * PI / (225.0 * 3f64.sqrt());
    let c2 = PI * 2f64.sqrt() / 75.0;
    let c3 = PI * (2.0f64 / 3.0).sqrt();
    let bound = |big: i64| {
        let m = big as f64;
        c1 / m.sqrt() + c2 * (m / (x - 1.0)).sqrt() * (c3 * x.sqrt() / m).sinh()
    };
    let mut big = (x.sqrt().ceil() as i64).max(9);
    while big > 40 && bound(big) < 0.5 {
        big /= 2;
    }
    let mut small = big;
    big = small * 2;
    while big - small > 1 {
        let mid = (big + small) / 2;
        if bound(mid) < 0.5 {
            big = mid;
        } else {
            small = mid;
        }
    }
    if big > 100_000 {
        raise(ErrorKind::ValueError, "Input too big");
    }
    if n > 1 << 36 {
        not_ported("partition of a number of this size");
    }
    let tables = tables(big as usize + 1);
    let two_thirds = from_rational(&Int::from(2), &Int::from(3), p, R).expect("3 is not 0");
    let sq23pi = mpf_mul(&root(&two_thirds, p), &mpf_pi(p, R), p, R);
    let sqrt8 = root(&exact(8), p);
    let mut sum = exact(0);
    for q in 1..big {
        let a = tables.a(n, q, p);
        let d = d(n, q, p, &sq23pi, &sqrt8);
        sum = mpf_add(&sum, &mpf_mul(&a, &d, 0, R), prec, R);
        // the terms get smaller, and with them the precision they need
        p = bitcount(&to_int(&d, None).expect("a finite number").abs()) + 50;
    }
    let half = from_rational(&Int::ONE, &Int::from(2), 10, R).expect("2 is not 0");
    to_int(&mpf_add(&sum, &half, prec, R), None).expect("a finite number")
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::{partition, rademacher, recurrence_up_to};
    use rsympy_num::Int;

    pub(crate) fn both_ways_agree() {
        let all = recurrence_up_to(14_400);
        for n in (300..1000).chain((1000..14_400).step_by(97)) {
            assert_eq!(rademacher(n), all[n as usize], "partition({n})");
        }
        for n in [0, 1, 5, 399, 400, 401] {
            assert_eq!(partition(&Int::from(n)), all[n as usize]);
        }
    }
}
