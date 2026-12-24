//! mpmath's `identify` (identification.py) without constants, as
//! `nsimplify` calls it for a Float.

use rsympy_mpf as mp;
use rsympy_mpf::{Mpf, Rnd};
use rsympy_num::Int;

/// `mp.prec` at `mp.dps = 30`, as `nsimplify` sets it.
const PREC: i64 = 103;
/// `maxcoeff`.
const M: i64 = 1000;

fn shl(x: &Int, n: i64) -> Int {
    x.clone() << n as u64
}

fn shr(x: &Int, n: i64) -> Int {
    x.clone() >> n as u64
}

fn div(a: &Int, b: &Int) -> Int {
    a.floor_div(b).expect("not zero")
}

/// `round_fixed(x, prec)`.
fn round_fixed(x: &Int, prec: i64) -> Int {
    shl(&shr(&(x + &shl(&Int::ONE, prec - 1)), prec), prec)
}

type Matrix = Vec<Vec<Int>>;

fn pslq(v: &[Mpf], tol: &Mpf) -> Option<Vec<Int>> {
    pslq_at(v, tol, PREC, &Int::from(M), 100)
}

/// `pslq(x, tol, maxcoeff, maxsteps)` at `mp.prec = prec`: integers `c` with
/// `|sum(c_i*x_i)| < tol`. (Indices start at 1, as they do there.)
pub(crate) fn pslq_at(
    v: &[Mpf],
    tol: &Mpf,
    prec: i64,
    maxcoeff: &Int,
    maxsteps: usize,
) -> Option<Vec<Int>> {
    let n = v.len();
    let prec = prec + 60;
    let one = shl(&Int::ONE, prec);
    let tol = mp::to_fixed(tol, prec);
    let mut x = vec![Int::ZERO];
    x.extend(v.iter().map(|e| mp::to_fixed(e, prec)));
    let least = x[1..].iter().map(Int::abs).min().expect("two or more");
    if least < div(&tol, &Int::from(100)) {
        return None;
    }
    let g = mp::sqrt_fixed(&div(&shl(&Int::from(4), prec), &Int::from(3)), prec);
    let zeros = || vec![vec![Int::ZERO; n + 1]; n + 1];
    let mut h = zeros();
    let mut b = zeros();
    for (i, row) in b.iter_mut().enumerate() {
        row[i] = one.clone();
    }
    // step 2
    let mut s = vec![Int::ZERO; n + 1];
    for k in 1..=n {
        let mut t = Int::ZERO;
        for xj in &x[k..] {
            t = &t + &shr(&(xj * xj), prec);
        }
        s[k] = mp::sqrt_fixed(&t, prec);
    }
    let t = s[1].clone();
    let mut y = x.clone();
    for k in 1..=n {
        y[k] = div(&shl(&x[k], prec), &t);
        s[k] = div(&shl(&s[k], prec), &t);
    }
    // step 3
    for i in 1..=n {
        if i < n && !s[i].is_zero() {
            h[i][i] = div(&shl(&s[i + 1], prec), &s[i]);
        }
        for j in 1..i {
            let sjj1 = &s[j] * &s[j + 1];
            if !sjj1.is_zero() {
                h[i][j] = div(&shl(&(&(-y[i].clone()) * &y[j]), prec), &sjj1);
            }
        }
    }
    // One reduction of row i by row j (steps 4).
    let reduce = |h: &mut Matrix, b: &mut Matrix, y: &mut [Int], i: usize, j: usize| {
        let t = round_fixed(&div(&shl(&h[i][j], prec), &h[j][j]), prec);
        y[j] = &y[j] + &shr(&(&t * &y[i]), prec);
        let (above, below) = h.split_at_mut(i);
        for (a, b) in below[0][1..=j].iter_mut().zip(&above[j][1..=j]) {
            *a = &*a - &shr(&(&t * b), prec);
        }
        for row in &mut b[1..=n] {
            row[j] = &row[j] + &shr(&(&t * &row[i]), prec);
        }
    };
    for i in 2..=n {
        for j in (1..i).rev() {
            if !h[j][j].is_zero() {
                reduce(&mut h, &mut b, &mut y, i, j);
            }
        }
    }
    for _ in 0..maxsteps {
        // step 1
        let mut m = 0;
        let mut szmax = Int::from(-1);
        for (i, row) in h.iter().enumerate().take(n).skip(1) {
            let sz = shr(&(&g.pow(i as u64) * &row[i].abs()), prec * (i as i64 - 1));
            if sz > szmax {
                (m, szmax) = (i, sz);
            }
        }
        // step 2
        y.swap(m, m + 1);
        h.swap(m, m + 1);
        for row in &mut b {
            row.swap(m, m + 1);
        }
        // step 3
        if m + 2 <= n {
            let (p, q) = (h[m][m].clone(), h[m][m + 1].clone());
            let t0 = mp::sqrt_fixed(&shr(&(&(&p * &p) + &(&q * &q)), prec), prec);
            if t0.is_zero() {
                break;
            }
            let (t1, t2) = (div(&shl(&p, prec), &t0), div(&shl(&q, prec), &t0));
            for row in &mut h[m..=n] {
                let (t3, t4) = (row[m].clone(), row[m + 1].clone());
                row[m] = shr(&(&(&t1 * &t3) + &(&t2 * &t4)), prec);
                row[m + 1] = shr(&(&(&t1 * &t4) - &(&t2 * &t3)), prec);
            }
        }
        // step 4
        for i in m + 1..=n {
            for j in (1..=(i - 1).min(m + 1)).rev() {
                if h[j][j].is_zero() {
                    break;
                }
                reduce(&mut h, &mut b, &mut y, i, j);
            }
        }
        for i in 1..=n {
            if y[i].abs() < tol {
                let vec: Vec<Int> = (1..=n)
                    .map(|j| shr(&round_fixed(&b[j][i], prec), prec))
                    .collect();
                if vec.iter().all(|c| c.abs() < *maxcoeff) {
                    return Some(vec);
                }
            }
        }
        let largest = h.iter().flatten().map(Int::abs).max().expect("not empty");
        if largest.is_zero()
            || div(
                &shr(&div(&shl(&Int::ONE, 2 * prec), &largest), prec),
                &Int::from(100),
            ) >= *maxcoeff
        {
            break;
        }
    }
    None
}

/// `fracgcd(p, q)` as text.
fn fraction(p: &Int, q: &Int) -> String {
    let r = rsympy_num::Rational::new(p.clone(), q.clone()).expect("not zero");
    if r.denom().is_one() {
        format!("({})", r.numer())
    } else {
        format!("({}/{})", r.numer(), r.denom())
    }
}

/// `identify(x, tol=tol)` for a positive `x`: a formula, as text.
///
/// Quadratic numbers whose square root is not real are left out (they are
/// no fractions, which is all `nsimplify` asks for).
pub(crate) fn identify(x: &Mpf, tol: &Mpf) -> Option<String> {
    let rnd = Rnd::Nearest;
    let one = mp::from_i64(1);
    let square = |t: &Mpf| mp::mpf_pow_int(t, &Int::from(2), PREC, rnd).ok();
    let inv = |t: &Mpf| mp::mpf_div(&one, t, PREC, rnd).ok();
    let sqrt = |t: &Mpf| mp::mpf_sqrt(t, PREC, rnd).ok();
    let log = |t: &Mpf| mp::mpf_log(t, PREC, rnd).ok();
    let exp = |t: &Mpf| Some(mp::mpf_exp(t, PREC, rnd));
    let transforms: [(Option<Mpf>, &str); 12] = [
        (Some(x.clone()), "$y"),
        (inv(x), "1/$y"),
        (square(x), "sqrt($y)"),
        (inv(x).and_then(|t| square(&t)), "1/sqrt($y)"),
        (sqrt(x), "$y**2"),
        (inv(x).and_then(|t| sqrt(&t)), "1/$y**2"),
        (exp(x), "log($y)"),
        (inv(x).and_then(|t| exp(&t)), "1/log($y)"),
        (exp(x).and_then(|t| inv(&t)), "log(1/$y)"),
        (log(x), "exp($y)"),
        (inv(x).and_then(|t| log(&t)), "1/exp($y)"),
        (log(x).and_then(|t| inv(&t)), "exp(1/$y)"),
    ];
    let largest = mp::from_i64(M * M);
    for (t, form) in &transforms {
        let Some(t) = t else { continue };
        let size = mp::mpf_abs(t, 0, rnd);
        if mp::mpf_gt(&size, &largest) || mp::mpf_lt(&size, tol) {
            continue;
        }
        let linear = pslq(&[t.clone(), one.clone()], tol).filter(|r| !r[0].is_zero());
        let y = if let Some(r) = linear {
            fraction(&-r[1].clone(), &r[0])
        } else {
            let powers = [one.clone(), t.clone(), square(t).expect("finite")];
            match pslq(&powers, tol) {
                Some(q) if !q[2].is_zero() => quadratic(t, &q)?,
                _ => continue,
            }
        };
        return Some(form.replace("$y", &y));
    }
    // a direct multiplicative formula
    let primes = [2i64, 3, 5, 7];
    let mut logs = vec![log(x).expect("positive")];
    logs.extend(
        primes
            .iter()
            .map(|&p| log(&mp::from_i64(p)).expect("positive")),
    );
    let r = pslq(&logs, tol).filter(|r| !r[0].is_zero())?;
    let factors: Vec<String> = primes
        .iter()
        .zip(&r[1..])
        .filter(|(_, p)| !p.is_zero())
        .map(|(b, p)| format!("{b}**{}", fraction(&-p.clone(), &r[0])))
        .collect();
    Some(factors.join("*"))
}

/// `quadraticstring(t, a, b, c)`: the root of `a + b*t + c*t**2` near `t`.
fn quadratic(t: &Mpf, q: &[Int]) -> Option<String> {
    let rnd = Rnd::Nearest;
    let neg = |x: &Int| -x.clone();
    let (a, b, c) = if q[2].is_negative() {
        (neg(&q[0]), neg(&q[1]), neg(&q[2]))
    } else {
        (q[0].clone(), q[1].clone(), q[2].clone())
    };
    let disc = &(&b * &b) - &(&(&a * &c) * &Int::from(4));
    if disc.is_negative() {
        return None;
    }
    let root = mp::mpf_sqrt(&mp::from_int(&disc, PREC, rnd), PREC, rnd).ok()?;
    let minus_b = mp::from_int(&neg(&b), PREC, rnd);
    let two_c = &c * &Int::from(2);
    let den = mp::from_int(&two_c, PREC, rnd);
    let distance = |top: Mpf| {
        let u = mp::mpf_div(&top, &den, PREC, rnd).expect("not zero");
        mp::mpf_abs(&mp::mpf_sub(&u, t, PREC, rnd), PREC, rnd)
    };
    let u1 = distance(mp::mpf_add(&minus_b, &root, PREC, rnd));
    let u2 = distance(mp::mpf_sub(&minus_b, &root, PREC, rnd));
    let sign = if mp::mpf_lt(&u1, &u2) { "+" } else { "-" };
    Some(format!("(({}{sign}sqrt({disc}))/{two_c})", neg(&b)))
}
