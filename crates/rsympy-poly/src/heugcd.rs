//! The heuristic gcd over ZZ in one variable, for coefficients in machine
//! words: `dup_zz_heu_gcd` as long as the evaluation points fit a word.

use dashu_int::UBig;
use dashu_int::ops::Gcd;
use rsympy_num::Int;

use crate::divide::zz_exact;
use crate::el::{Dup, El};
use crate::euclidtools::{Cofactors, HEU_GCD_MAX, heu_next};

fn words(f: &[El]) -> Option<Vec<i64>> {
    let word = |c: &El| c.as_int().as_i64().filter(|c| c.unsigned_abs() < 1 << 62);
    f.iter().map(word).collect()
}

fn gcd(mut a: u64, mut b: u64) -> u64 {
    if a == 0 || b == 0 {
        return a | b;
    }
    let twos = (a | b).trailing_zeros();
    a >>= a.trailing_zeros();
    while b != 0 {
        b >>= b.trailing_zeros();
        if a > b {
            std::mem::swap(&mut a, &mut b);
        }
        b -= a;
    }
    a << twos
}

/// The gcd of `start` and the coefficients.
fn content(f: &[i64], start: u64) -> u64 {
    let mut d = start;
    for c in f {
        if d == 1 {
            break;
        }
        d = gcd(d, c.unsigned_abs());
    }
    d
}

fn norm(f: &[i64]) -> u64 {
    f.iter().map(|c| c.unsigned_abs()).max().unwrap_or(0)
}

/// `heu_start` of `euclidtools`.
fn start(f: &[i64], g: &[i64]) -> Option<u64> {
    let (a, b) = (norm(f), norm(g));
    let bound = u128::from(2 * a.min(b) + 29);
    let root = 99 * u128::from((bound as u64).isqrt());
    let q = (a / f[0].unsigned_abs()).min(b / g[0].unsigned_abs());
    let x = bound.min(root).max(u128::from(2 * q + 4));
    u64::try_from(x).ok()
}

/// The absolute value of `f(x)`, and whether it is negative.
fn eval(f: &[i64], x: u64) -> (UBig, bool) {
    let bits = f.len() * (u64::BITS - x.leading_zeros()) as usize + 64;
    // in two's complement; the words from `used` on are all 0 or all 1
    let mut v = vec![0u64; bits.div_ceil(64) + 1];
    let mut used = 1;
    for &c in f {
        let mut carry = 0u128;
        // (the sign's word is part of the product)
        used = (used + 1).min(v.len());
        for w in &mut v[..used] {
            let t = u128::from(*w) * u128::from(x) + carry;
            (*w, carry) = (t as u64, t >> 64);
        }
        let sign = (c >> 63) as u64;
        let mut over = false;
        for (i, w) in v[..used].iter_mut().enumerate() {
            let add = if i == 0 { c as u64 } else { sign };
            let (t, a) = w.overflowing_add(add);
            let (t, b) = t.overflowing_add(u64::from(over));
            (*w, over) = (t, a || b);
        }
        // the sign for what comes next, and no more words than needed
        let fill = (v[used - 1] as i64 >> 63) as u64;
        if let Some(next) = v.get_mut(used) {
            *next = fill;
        }
        while used > 1 && v[used - 1] == fill && (v[used - 2] as i64 >> 63) as u64 == fill {
            used -= 1;
        }
    }
    let negative = v[used - 1] >> 63 == 1;
    let v = &mut v[..used];
    if negative {
        let mut carry = true;
        for w in v.iter_mut() {
            (*w, carry) = (!*w).overflowing_add(u64::from(carry));
        }
    }
    (UBig::from_words(v), negative)
}

/// `gcd_interpolate`: the polynomial with coefficients of at most `x/2`
/// that has the value `h`, or `-h`, at `x`.
fn interpolate(h: &UBig, negative: bool, x: u64) -> Vec<i64> {
    // (x/2 itself stays positive)
    let half = if negative { x.div_ceil(2) - 1 } else { x / 2 };
    let mut h = h.as_words().to_vec();
    let mut f = Vec::new();
    while let Some(&top) = h.last() {
        if top == 0 {
            h.pop();
            continue;
        }
        let mut r = 0u64;
        for w in h.iter_mut().rev() {
            let t = u128::from(r) << 64 | u128::from(*w);
            if let Ok(t) = u64::try_from(t) {
                (*w, r) = (t / x, t % x);
            } else {
                (*w, r) = ((t / u128::from(x)) as u64, (t % u128::from(x)) as u64);
            }
        }
        if r > half {
            f.push(-((x - r) as i64));
            // (the quotient is below 2**64/2, so 1 more fits)
            for w in &mut h {
                let (v, more) = w.overflowing_add(1);
                *w = v;
                if !more {
                    break;
                }
            }
        } else {
            f.push(r as i64);
        }
    }
    f.reverse();
    if negative {
        f.iter_mut().for_each(|c| *c = -*c);
    }
    f
}

/// `dup_zz_heu_gcd(f, g, K)` of polynomials that are not 0, if all numbers
/// fit.
pub fn zz_gcd(f: &[El], g: &[El]) -> Option<Cofactors> {
    let (mut a, mut b) = (words(f)?, words(g)?);
    let d = content(&b, content(&a, 0));
    if d != 1 {
        for c in a.iter_mut().chain(&mut b) {
            *c /= d as i64;
        }
    }
    let els = |f: &[i64]| -> Dup { f.iter().map(|&c| El::Int(Int::from(c))).collect() };
    if a.len() == 1 || b.len() == 1 {
        return Some((vec![El::Int(Int::from(d))], els(&a), els(&b)));
    }
    let up = |h: &[El]| -> Dup {
        let d = Int::from(d);
        h.iter().map(|c| El::Int(c.as_int() * &d)).collect()
    };
    let small = |f: &Dup| words(f);
    let mut x = Int::from(start(&a, &b)?);
    for _ in 0..HEU_GCD_MAX {
        let at = x.as_u64().filter(|&x| x < 1 << 62)?;
        let ((u, su), (v, sv)) = (eval(&a, at), eval(&b, at));
        if !u.is_zero() && !v.is_zero() {
            let h = (&u).gcd(&v);
            let mut p = interpolate(&h, false, at);
            let c = content(&p, 0);
            if c != 1 {
                p.iter_mut().for_each(|n| *n /= c as i64);
            }
            if let Some(cff) = zz_exact(&a, &p)
                && let Some(cfg) = zz_exact(&b, &p)
            {
                return Some((up(&els(&p)), cff, cfg));
            }
            let cff = interpolate(&(&u / &h), su, at);
            if let Some(p) = zz_exact(&a, &cff)
                && let Some(cfg) = zz_exact(&b, &small(&p)?)
            {
                return Some((up(&p), els(&cff), cfg));
            }
            let cfg = interpolate(&(&v / &h), sv, at);
            if let Some(p) = zz_exact(&b, &cfg)
                && let Some(cff) = zz_exact(&a, &small(&p)?)
            {
                return Some((up(&p), cff, els(&cfg)));
            }
        }
        x = heu_next(&x);
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::densearith::dup_mul;
    use crate::domain::Dom;
    use crate::euclidtools::zz_heu_gcd;
    use crate::kernels::tests::Dice;

    #[test]
    fn as_with_integers() {
        let k = &Dom::ZZ;
        let mut dice = Dice(0x0dd_ba11_c0de_f00d);
        let mut made = 0;
        for round in 0..20_000 {
            let (len, size) = ([2, 4, 8, 20][round % 4], [1, 3, 8, 30][dice.below(4)]);
            let mut one = |n: usize| loop {
                let f = dice.dmp(k, 0, n, size, 1);
                if !f.is_empty() {
                    return f;
                }
            };
            let (mut f, g, mut h) = (one(len), one(len), one(len));
            if round % 3 == 0 {
                h = dup_mul(&dup_mul(&h, &h, k), &h, k);
                f = dup_mul(&h, &f, k);
            }
            let (f, g) = (dup_mul(&f, &h, k), dup_mul(&g, &h, k));
            if let Some(got) = zz_gcd(&f, &g) {
                made += 1;
                assert_eq!(got, zz_heu_gcd(&f, &g, 0), "{f:?} {g:?}");
            }
        }
        assert!(made > 12_000, "{made}");
    }
}
