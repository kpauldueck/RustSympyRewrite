//! The small modules of `sympy.ntheory`: `bbp_pi`, `digits`, `multinomial`,
//! the integer parts of `egyptian_fraction`, and the counting functions of
//! `generate` and `factor_`.

use rsympy_num::Int;

use crate::external::{NtError, NtResult, bit_scan1, fd, invert, isqrt, md, remove, value_err};
use crate::factor::{FactorOpts, NtCtx, factorint, ln_int, log2_int, perfect_power_raw};
use crate::generate::{nextprime, nextprime_ith, primerange};
use crate::primetest::isprime;

fn int(i: impl Into<Int>) -> Int {
    i.into()
}

// ---------------------------------------------------------------------------
// bbp_pi

fn dn(n: i64, prec: i64) -> i64 {
    (int(n + 1 + prec).bit_length() as i64 - 1) / 4 + prec + 3
}

/// `_series(j, n, prec)`.
fn series(j: i64, n: i64, prec: i64) -> Int {
    let d4 = 4 * dn(n, prec);
    let mut s = Int::ZERO;
    let sixteen = int(16);
    let mut d = j;
    for k in 0..=n {
        let m = int(d);
        let p = sixteen.pow_mod(&int(n - k), &m).expect("d > 0");
        s = &s + &fd(&(&p << d4 as u64), &m).expect("d > 0");
        d += 8;
    }
    let mut e = d4 - 4;
    let mut d = 8 * (n + 1) + j;
    while e >= 0 {
        let dt = fd(&(Int::ONE << e as u64), &int(d)).expect("d > 0");
        if dt.is_zero() {
            break;
        }
        s = &s + &dt;
        e -= 4;
        d += 8;
    }
    s
}

/// `pi_hex_digits(n, prec)`.
pub fn pi_hex_digits(n: i64, prec: i64) -> NtResult<String> {
    if n < 0 {
        return value_err("n cannot be negative");
    }
    if prec < 0 {
        return value_err("prec cannot be negative");
    }
    if prec == 0 {
        return Ok(String::new());
    }
    let n = n - 1;
    let d = dn(n, prec);
    let x = &(&(&series(1, n, prec) * 4) - &(&series(4, n, prec) * 2))
        - &(&series(5, n, prec) + &series(6, n, prec));
    let mut x = &md(&x, &(Int::ONE << (4 * d) as u64)) >> (4 * (d - prec)) as u64;
    let mut out = vec![b'0'; prec as usize];
    for c in out.iter_mut().rev() {
        let digit = md(&x, &int(16)).as_u32().expect("a digit");
        *c = char::from_digit(digit, 16).expect("a digit") as u8;
        x = &x >> 4;
    }
    Ok(String::from_utf8(out).expect("ascii"))
}

// ---------------------------------------------------------------------------
// digits

/// `digits(n, b, digits)`.
pub fn digits(n: &Int, b: &Int, ndigits: Option<i64>) -> NtResult<Vec<Int>> {
    if *b < 2 {
        return value_err("b must be greater than 1");
    }
    let mut x = n.abs();
    let mut y = Vec::new();
    while x >= *b {
        let (q, r) = x.div_mod(b).expect("b > 1");
        y.push(r);
        x = q;
    }
    y.push(x);
    if let Some(want) = ndigits {
        let have = y.len() as i64;
        if have > want {
            return value_err(format!("at least {have} digits are needed"));
        }
        y.resize(want as usize, Int::ZERO);
    }
    y.push(if n.is_negative() { -b } else { b.clone() });
    y.reverse();
    Ok(y)
}

/// `count_digits(n, b)`, in the order of its dict.
pub fn count_digits(n: &Int, b: &Int) -> NtResult<Vec<(Int, i64)>> {
    let mut out: Vec<(Int, i64)> = Vec::new();
    // (the base is no digit)
    for d in digits(n, b, None)?.into_iter().skip(1) {
        match out.iter_mut().find(|(k, _)| *k == d) {
            Some(slot) => slot.1 += 1,
            None => out.push((d, 1)),
        }
    }
    Ok(out)
}

/// `is_palindromic(n, b)`.
pub fn is_palindromic(n: &Int, b: &Int) -> NtResult<bool> {
    let d = digits(n, b, None)?;
    Ok(d[1..].iter().eq(d[1..].iter().rev()))
}

// ---------------------------------------------------------------------------
// egyptian_fraction

/// `egypt_greedy(x, y)`.
pub fn egypt_greedy(x: &Int, y: &Int) -> Vec<Int> {
    let (mut x, mut y) = (x.clone(), y.clone());
    let mut out = Vec::new();
    while !x.is_one() {
        let a = md(&-&y, &x);
        let q = &fd(&y, &x).expect("x > 0") + 1;
        let b = &y * &q;
        out.push(q);
        let c = a.gcd(&b);
        (x, y) = (a.div_exact(&c), b.div_exact(&c));
    }
    out.push(y);
    out
}

/// The first of two equal neighbours of `l`, sorted here.
fn repeated(l: &mut [Int]) -> Option<usize> {
    l.sort();
    l.windows(2).position(|w| w[0] == w[1])
}

/// `egypt_graham_jewett(x, y)`.
pub fn egypt_graham_jewett(x: usize, y: &Int) -> Vec<Int> {
    let mut l = vec![y.clone(); x];
    while let Some(i) = repeated(&mut l) {
        let k = l[i].clone();
        l[i + 1] = &k + 1;
        l.push(&k * &(&k + 1));
    }
    l
}

/// `egypt_takenouchi(x, y)`.
pub fn egypt_takenouchi(x: usize, y: &Int) -> Vec<Int> {
    if x == 3 {
        if y.is_even() {
            return vec![y >> 1, y.clone()];
        }
        let i = &(y - 1) >> 1;
        let j = &i + 1;
        let k = &j + &i;
        return vec![j.clone(), k.clone(), &j * &k];
    }
    let mut l = vec![y.clone(); x];
    while let Some(i) = repeated(&mut l) {
        let k = l[i].clone();
        if k.is_even() {
            l[i] = &k >> 1;
            l.remove(i + 1);
        } else {
            l[i] = &(&k + 1) >> 1;
            l[i + 1] = &(&k * &(&k + 1)) >> 1;
        }
    }
    l
}

/// `egypt_golomb(x, y)`.
pub fn egypt_golomb(x: &Int, y: &Int) -> NtResult<Vec<Int>> {
    let (mut x, mut y) = (x.clone(), y.clone());
    let mut out = Vec::new();
    while !x.is_one() {
        let xp = invert(&x, &y)?;
        out.push(&xp * &y);
        x = fd(&(&(&x * &xp) - 1), &y)?;
        y = xp;
    }
    out.push(y);
    out.sort();
    Ok(out)
}

// ---------------------------------------------------------------------------
// multinomial

/// `binomial_coefficients_list(n)` and the order in which
/// `binomial_coefficients(n)` makes its keys.
pub fn binomial_row(n: i64) -> Vec<Int> {
    let mut d = vec![Int::ONE; (n + 1).max(0) as usize];
    let mut a = Int::ONE;
    for k in 1..=n.div_euclid(2) {
        a = (&a * (n - k + 1)).div_exact(&int(k));
        d[k as usize] = a.clone();
        d[(n - k) as usize] = a.clone();
    }
    d
}

/// Exponents and their coefficient.
pub type Coefficients = Vec<(Vec<i64>, Int)>;

/// `binomial_coefficients(n)`, in the order of its dict.
pub fn binomial_coefficients(n: i64) -> Coefficients {
    let row = binomial_row(n);
    if n < 1 {
        // {(0, n): 1, (n, 0): 1}
        let mut out = vec![(vec![0, n], Int::ONE)];
        if n < 0 {
            out.push((vec![n, 0], Int::ONE));
        }
        return out;
    }
    let mut out = Vec::new();
    for k in 0..=n / 2 {
        let c = &row[k as usize];
        // (d[k, n - k] = d[n - k, k] = a assigns from the left)
        out.push((vec![k, n - k], c.clone()));
        if 2 * k != n {
            out.push((vec![n - k, k], c.clone()));
        }
    }
    out
}

/// Runs through the exponents of length `m` and sum `n` in SymPy's order:
/// `f(t, tj, j, start)` after each step.
fn exponents(m: usize, n: i64, mut f: impl FnMut(&mut [i64], i64, usize)) {
    let mut t = vec![0; m];
    t[0] = n;
    let mut j = if n != 0 { 0 } else { m };
    while j + 1 < m {
        rsympy_num::limit::tick();
        let tj = t[j];
        if j > 0 {
            t[j] = 0;
            t[0] = tj;
        }
        let start;
        if tj > 1 {
            t[j + 1] += 1;
            j = 0;
            start = 1;
        } else {
            j += 1;
            start = j + 1;
            t[j] += 1;
        }
        f(&mut t, tj, start);
    }
}

/// `multinomial_coefficients(m, n)`, in the order of its dict.
pub fn multinomial_coefficients(m: usize, n: i64) -> Coefficients {
    if m == 0 {
        return if n != 0 {
            vec![]
        } else {
            vec![(vec![], Int::ONE)]
        };
    }
    if m == 2 {
        return binomial_coefficients(n);
    }
    if m as i64 >= 2 * n && n > 1 {
        return multinomial_coefficients_iterator(m, n);
    }
    let mut first = vec![0; m];
    first[0] = n;
    let mut index = rsympy_num::HashMap::from_iter([(first.clone(), Int::ONE)]);
    let mut order = vec![first];
    exponents(m, n, |t, tj, start| {
        // `v` starts from the exponents before t[j] was raised
        let mut v = Int::ZERO;
        if start > 1 {
            t[start - 1] -= 1;
            v = index[t].clone();
            t[start - 1] += 1;
        }
        for k in start..t.len() {
            if t[k] != 0 {
                t[k] -= 1;
                v = &v + &index[t];
                t[k] += 1;
            }
        }
        t[0] -= 1;
        let c = (&v * tj).div_exact(&int(n - t[0]));
        if index.insert(t.to_vec(), c).is_none() {
            order.push(t.to_vec());
        }
    });
    order
        .into_iter()
        .map(|t| {
            let c = index[&t].clone();
            (t, c)
        })
        .collect()
}

/// The exponents of `multinomial_coefficients(m, n)`, in the order of its
/// dict, for `m > 1` and `n > 0`.
pub fn multinomial_exponents(m: usize, n: i64, mut f: impl FnMut(&[i64])) {
    if m == 2 {
        for k in 0..=n / 2 {
            f(&[k, n - k]);
            if 2 * k != n {
                f(&[n - k, k]);
            }
        }
        return;
    }
    let mut first = vec![0; m];
    first[0] = n;
    f(&first);
    exponents(m, n, |t, _, _| {
        t[0] -= 1;
        f(t);
    });
}

/// `list(multinomial_coefficients_iterator(m, n))`.
pub fn multinomial_coefficients_iterator(m: usize, n: i64) -> Coefficients {
    if (m as i64) < 2 * n || n == 1 {
        return multinomial_coefficients(m, n);
    }
    let short = |t: &[i64]| -> Vec<i64> { t.iter().copied().filter(|x| *x != 0).collect() };
    let mc: rsympy_num::HashMap<Vec<i64>, Int> = multinomial_coefficients(n.max(0) as usize, n)
        .into_iter()
        .map(|(k, v)| (short(&k), v))
        .collect();
    if m == 0 {
        return vec![(vec![], Int::ONE)];
    }
    let mut first = vec![0; m];
    first[0] = n;
    let mut out = vec![(first.clone(), mc[&short(&first)].clone())];
    exponents(m, n, |t, _, _| {
        t[0] -= 1;
        out.push((t.to_vec(), mc[&short(t)].clone()));
    });
    out
}

// ---------------------------------------------------------------------------
// generate

/// `_primepi(n)`, by the Lucy-Hedgehog sieve.
pub fn primepi(n: &Int) -> Int {
    if *n < 2 {
        return Int::ZERO;
    }
    let lim = n.isqrt().and_then(|r| r.as_usize());
    // (three tables)
    rsympy_num::limit::room_of::<[u64; 3]>(lim.unwrap_or(usize::MAX));
    let (n, lim) = (n.as_u64().expect("it fits"), lim.expect("n > 0"));
    let mut arr1: Vec<u64> = (0..=lim as u64).map(|i| i.div_ceil(2)).collect();
    arr1[0] = 0;
    let mut arr2: Vec<u64> = std::iter::once(0)
        .chain((1..=lim as u64).map(|i| (n / i).div_ceil(2)))
        .collect();
    let mut skip = vec![false; lim + 1];
    for i in (3..=lim).step_by(2) {
        if skip[i] {
            continue;
        }
        let p = arr1[i - 1];
        for j in (i..=lim).step_by(i) {
            skip[j] = true;
        }
        let square = i as u64 * i as u64;
        for j in (1..=((n / square).min(lim as u64) as usize)).step_by(2) {
            rsympy_num::limit::tick();
            if skip[j] {
                continue;
            }
            let st = i as u64 * j as u64;
            arr2[j] -= if st <= lim as u64 {
                arr2[st as usize] - p
            } else {
                arr1[(n / st) as usize] - p
            };
        }
        rsympy_num::limit::steps(lim);
        for j in (square.min(lim as u64 + 1) as usize..=lim).rev() {
            arr1[j] -= arr1[j / i] - p;
        }
    }
    int(arr2[1])
}

/// `li(x)` to a few digits, by Ramanujan's series: enough to start a search.
// (Euler's constant: not every version of std has it)
#[allow(clippy::approx_constant)]
fn li(x: f64) -> f64 {
    let ln = x.ln();
    let (mut sum, mut term, mut inner) = (0.0, 1.0, 0.0);
    for n in 1..400 {
        term *= -ln / (2.0 * n as f64) * if n == 1 { -2.0 } else { 1.0 };
        if n == 1 {
            term = ln;
        }
        if n % 2 == 1 {
            inner += 1.0 / n as f64;
        }
        // term = (-1)**(n-1) * ln**n / (n! * 2**(n-1))
        sum += term * inner;
        if (term * inner).abs() < 1e-17 * sum.abs() {
            break;
        }
    }
    0.577_215_664_901_532_9 + ln.ln() + x.sqrt() * sum
}

/// The least `x` with `count(x) >= n`, near enough.
fn inverse(n: f64, count: impl Fn(f64) -> f64) -> u64 {
    let (mut a, mut b) = (2.0, 100.0);
    while count(b) < n {
        b *= 2.0;
    }
    while b - a > 1.0 {
        let mid = (a + b) / 2.0;
        if count(mid) < n { a = mid } else { b = mid }
    }
    a as u64
}

/// `prime(nth)`.
pub fn prime(nth: &Int) -> NtResult<Int> {
    if *nth < 1 {
        return value_err("nth must be a positive integer; prime(1) == 2");
    }
    let n = nth.as_u64().expect("a prime that can be found");
    if n < 1000 {
        return nextprime_ith(&Int::ZERO, n);
    }
    // SymPy starts from li's inverse too; whatever the start, counting from
    // it gives the nth prime.
    let mut a = int(inverse(n as f64, li));
    loop {
        let before = primepi(&a);
        if before < *nth {
            return nextprime_ith(&a, (nth - &before).as_u64().expect("small"));
        }
        a = &a - &(&(&(&before - nth) + 1) * 40);
    }
}

/// `composite(nth)`.
pub fn composite(nth: &Int) -> NtResult<Int> {
    if *nth < 1 {
        return value_err("nth must be a positive integer; composite(1) == 4");
    }
    let n = nth.as_u64().expect("a number that can be found") as f64;
    let mut a = int(inverse(n, |x| x - 1.0 - if x > 4.0 { li(x) } else { 2.0 }));
    // composites <= a
    let mut have = compositepi(&a);
    while have < *nth {
        a = &a + 1;
        if !isprime(&a) {
            have = &have + 1;
        }
    }
    while have > *nth || isprime(&a) {
        if !isprime(&a) {
            have = &have - 1;
        }
        a = &a - 1;
    }
    Ok(a)
}

/// `compositepi(n)`.
pub fn compositepi(n: &Int) -> Int {
    if *n < 4 {
        return Int::ZERO;
    }
    &(n - &primepi(n)) - 1
}

/// `prevprime(n)`.
pub fn prevprime(n: &Int) -> NtResult<Int> {
    if *n < 3 {
        return value_err("no preceding primes");
    }
    let mut n = n - 1;
    if n > 2 && n.is_even() {
        n = &n - 1;
    }
    while !isprime(&n) {
        n = &n - 2;
    }
    Ok(n)
}

/// `randprime(a, b)` (`None` for an empty range).
pub fn randprime(nt: &mut NtCtx, a: &Int, b: &Int) -> NtResult<Option<Int>> {
    if a >= b {
        return Ok(None);
    }
    let n = nt.rng.randint(&(a - 1), b).expect("a < b");
    let mut p = nextprime(&n);
    if p >= *b {
        p = prevprime(b)?;
    }
    if p < *a {
        return value_err("no primes exist in the specified range");
    }
    Ok(Some(p))
}

/// `primorial(n, nth)`.
pub fn primorial(n: &Int, nth: bool) -> NtResult<Int> {
    if *n < 1 {
        return value_err("primorial argument must be >= 1");
    }
    let last = if nth { prime(n)? } else { n.clone() };
    let ps = primerange(&int(2), &(&last + 1));
    Ok(ps.iter().fold(Int::ONE, |a, p| &a * p))
}

/// `sieve.totientrange(a, b)`, for `a >= 1`.
pub fn totientrange(a: usize, b: usize) -> Vec<i64> {
    let mut t: Vec<i64> = (0..b as i64).collect();
    for i in 2..b {
        if t[i] == i as i64 {
            for j in (i..b).step_by(i) {
                t[j] -= t[j] / i as i64;
            }
        }
    }
    t.get(a..).unwrap_or_default().to_vec()
}

/// `sieve.mobiusrange(a, b)`, for `a >= 1`.
pub fn mobiusrange(a: usize, b: usize) -> Vec<i64> {
    let mut m = vec![0; b];
    if b > 1 {
        m[1] = 1;
    }
    for i in 1..b {
        let mi = m[i];
        for j in (2 * i..b).step_by(i) {
            m[j] -= mi;
        }
    }
    m.get(a..).unwrap_or_default().to_vec()
}

// ---------------------------------------------------------------------------
// factor_

fn factors(nt: &mut NtCtx, n: &Int) -> crate::Factors {
    factorint(nt, n, &FactorOpts::default())
}

/// `multiplicity_in_factorial(p, n)`.
pub fn multiplicity_in_factorial(nt: &mut NtCtx, p: &Int, n: &Int) -> NtResult<Int> {
    if !p.is_positive() {
        return value_err("expecting positive integer");
    }
    if n.is_negative() {
        return value_err("expecting non-negative integer");
    }
    let mut f: std::collections::BTreeMap<u64, Int> = Default::default();
    for (k, v) in factors(nt, p).iter() {
        let slot = f.entry(v).or_insert(Int::ZERO);
        *slot = slot.clone().max(k.clone());
    }
    let mut best: Option<Int> = None;
    for (v, k) in f {
        let total: Int = digits(n, &k, None)?.into_iter().sum();
        let e = fd(&(&(n + &k) - &total), &(&k - 1))?;
        let e = fd(&e, &int(v))?;
        best = Some(best.map_or(e.clone(), |b| b.min(e)));
    }
    best.map_or_else(|| value_err("min() iterable argument is empty"), Ok)
}

/// `smoothness(n)`.
pub fn smoothness(nt: &mut NtCtx, n: &Int) -> NtResult<(Int, Int)> {
    if n.is_one() {
        return Ok((Int::ONE, Int::ONE));
    }
    let f = factors(nt, n);
    match (
        f.keys().max().cloned(),
        f.iter().map(|(m, e)| m.pow(e)).max(),
    ) {
        (Some(a), Some(b)) => Ok((a, b)),
        _ => value_err("max() iterable argument is empty"),
    }
}

/// `_divisors(n, proper)`, in the order of the generator.
pub fn divisors_unsorted(nt: &mut NtCtx, n: &Int, proper: bool) -> Vec<Int> {
    if *n <= 1 {
        return if !proper && !n.is_zero() {
            vec![Int::ONE]
        } else {
            vec![]
        };
    }
    let mut out = vec![Int::ONE];
    for (p, e) in factors(nt, n).sorted().iter().rev() {
        let pows: Vec<Int> = (0..=*e).map(|k| p.pow(k)).collect();
        out = out
            .iter()
            .flat_map(|q| pows.iter().map(move |p| p * q))
            .collect();
    }
    if proper {
        out.retain(|p| p != n);
    }
    out
}

/// `divisor_count(n, modulus, proper)`.
pub fn divisor_count(nt: &mut NtCtx, n: &Int, modulus: &Int, proper: bool) -> NtResult<Int> {
    if modulus.is_zero() {
        return Ok(Int::ZERO);
    }
    let (n, r) = n.div_mod(modulus).expect("modulus != 0");
    if !r.is_zero() || n.is_zero() {
        return Ok(Int::ZERO);
    }
    let f = factors(nt, &n);
    let count = f
        .iter()
        .filter(|(k, _)| **k > 1)
        .fold(Int::ONE, |a, (_, v)| &a * (v as i64 + 1));
    Ok(if proper { &count - 1 } else { count })
}

/// `_udivisors(n)`, in the order of the generator.
pub fn udivisors_unsorted(nt: &mut NtCtx, n: &Int) -> Vec<Int> {
    if *n <= 1 {
        return if n.is_one() { vec![Int::ONE] } else { vec![] };
    }
    let pows: Vec<Int> = factors(nt, n).iter().map(|(p, e)| p.pow(e)).collect();
    // `for k in range(i.bit_length())` reads the bits of i in turn
    (0..1u64 << pows.len())
        .map(|i| {
            pows.iter()
                .enumerate()
                .filter(|(k, _)| i >> k & 1 == 1)
                .fold(Int::ONE, |d, (_, p)| &d * p)
        })
        .collect()
}

/// `udivisor_count(n)`.
pub fn udivisor_count(nt: &mut NtCtx, n: &Int) -> Int {
    if n.is_zero() {
        return Int::ZERO;
    }
    let primes = factors(nt, n).keys().filter(|p| **p > 1).count();
    Int::ONE << primes as u64
}

/// `_antidivisors(n)`, in the order of the generator.
pub fn antidivisors_unsorted(nt: &mut NtCtx, n: &Int) -> Vec<Int> {
    let mut out = Vec::new();
    if *n <= 2 {
        return out;
    }
    for d in divisors_unsorted(nt, n, false) {
        let y = &d * 2;
        if *n > y && !md(n, &y).is_zero() {
            out.push(y);
        }
    }
    for m in [&(n * 2) - 1, &(n * 2) + 1] {
        for d in divisors_unsorted(nt, &m, false) {
            if *n > d && d >= 2 && !md(n, &d).is_zero() {
                out.push(d);
            }
        }
    }
    out
}

/// `antidivisor_count(n)`.
pub fn antidivisor_count(nt: &mut NtCtx, n: &Int) -> NtResult<Int> {
    let n = n.abs();
    if n <= 2 {
        return Ok(Int::ZERO);
    }
    let one = Int::ONE;
    let twice = &n * 2;
    let sum = &divisor_count(nt, &(&twice - 1), &one, false)?
        + &divisor_count(nt, &(&twice + 1), &one, false)?;
    let sum = &sum + &divisor_count(nt, &n, &one, false)?;
    Ok(&(&sum - &divisor_count(nt, &n, &int(2), false)?) - 5)
}

/// `_divisor_sigma(n, k)`.
pub fn divisor_sigma(nt: &mut NtCtx, n: &Int, k: u64) -> NtResult<Int> {
    let mut out = Int::ONE;
    for (p, e) in factors(nt, n).iter() {
        out = if k == 0 {
            &out * (e as i64 + 1)
        } else {
            let pk = p.pow(k);
            &out * &fd(&(&pk.pow(e + 1) - 1), &(&pk - 1))?
        };
    }
    Ok(out)
}

/// `core(n, t)`.
pub fn core(nt: &mut NtCtx, n: &Int, t: &Int) -> NtResult<Int> {
    if !n.is_positive() {
        return value_err("n must be a positive integer");
    }
    if *t <= 1 {
        return value_err("t must be >= 2");
    }
    let mut y = Int::ONE;
    for (p, e) in factors(nt, n).iter() {
        let e = md(&int(e), t);
        y = &y * &p.pow(e.as_u64().expect("an exponent"));
    }
    Ok(y)
}

/// `MERSENNE_PRIME_EXPONENTS`.
const MERSENNE_PRIME_EXPONENTS: [u64; 52] = [
    2, 3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281, 3217, 4253, 4423,
    9689, 9941, 11213, 19937, 21701, 23209, 44497, 86243, 110503, 132049, 216091, 756839, 859433,
    1257787, 1398269, 2976221, 3021377, 6972593, 13466917, 20996011, 24036583, 25964951, 30402457,
    32582657, 37156667, 42643801, 43112609, 57885161, 74207281, 77232917, 82589933, 136279841,
];

/// `mersenne_prime_exponent(nth)`.
pub fn mersenne_prime_exponent(nth: &Int) -> NtResult<Int> {
    if *nth < 1 {
        return value_err("nth must be a positive integer; mersenne_prime_exponent(1) == 2");
    }
    match nth.as_usize() {
        Some(n) if n <= 51 => Ok(int(MERSENNE_PRIME_EXPONENTS[n - 1])),
        _ => value_err("There are only 51 perfect numbers; nth must be less than or equal to 51"),
    }
}

/// `_lucas_lehmer_primality_test(p)`: whether `2**p - 1` is prime, for an odd
/// prime `p`.
pub fn lucas_lehmer_primality_test(p: u64) -> bool {
    let m = &(&Int::ONE << p) - 1;
    let mut v = int(4);
    for _ in 2..p {
        v = &md(&(&v * &v), &m) - 2;
    }
    v.is_zero()
}

/// `is_mersenne_prime(n)`.
pub fn is_mersenne_prime(n: &Int) -> bool {
    // (every p below 65000000 is in the table or no Mersenne exponent, and
    // SymPy could not finish the test for a larger one)
    n.is_positive()
        && (n & &(n + 1)).is_zero()
        && MERSENNE_PRIME_EXPONENTS.contains(&n.bit_length())
}

/// `is_perfect(n)` (`None`: an odd number of over 2000 digits that SymPy
/// would have to factor).
pub fn is_perfect(n: &Int) -> Option<bool> {
    if *n < 1 {
        return Some(false);
    }
    if n.is_even() {
        let m = (n.bit_length() + 1) >> 1;
        let p = &(Int::ONE << m) - 1;
        if &p * &(Int::ONE << (m - 1)) != *n {
            return Some(false);
        }
        return Some(MERSENNE_PRIME_EXPONENTS.contains(&m));
    }
    if *n < int(10).pow(2000) || md(n, &int(105)).is_zero() {
        return Some(false);
    }
    if [(12, 1), (468, 117), (324, 81)]
        .iter()
        .all(|(m, r)| md(n, &int(*m)) != *r)
    {
        return Some(false);
    }
    None
}

/// `abundance(n)`.
pub fn abundance(nt: &mut NtCtx, n: &Int) -> NtResult<Int> {
    Ok(&divisor_sigma(nt, n, 1)? - &(n * 2))
}

/// `is_carmichael(n)`: `n % 2 and ...`, so an even number gives the int 0.
pub fn is_carmichael(nt: &mut NtCtx, n: &Int) -> Option<bool> {
    if *n < 561 {
        return Some(false);
    }
    if n.is_even() {
        return None;
    }
    let n1 = n - 1;
    Some(
        !isprime(n)
            && factors(nt, n)
                .iter()
                .all(|(p, e)| e == 1 && md(&n1, &(p - 1)).is_zero()),
    )
}

/// `find_carmichael_numbers_in_range(x, y)`.
pub fn find_carmichael_numbers_in_range(nt: &mut NtCtx, x: &Int, y: &Int) -> NtResult<Vec<Int>> {
    if x.is_negative() || x > y {
        return value_err("The provided range is not valid");
    }
    let mut i = if x.is_even() { x + 1 } else { x.clone() };
    let mut out = Vec::new();
    while i < *y {
        if is_carmichael(nt, &i) == Some(true) {
            out.push(i.clone());
        }
        i = &i + 2;
    }
    Ok(out)
}

/// `find_first_n_carmichaels(n)`.
pub fn find_first_n_carmichaels(nt: &mut NtCtx, n: &Int) -> Vec<Int> {
    let mut i = int(561);
    let mut out = Vec::new();
    while int(out.len()) < *n {
        if is_carmichael(nt, &i) == Some(true) {
            out.push(i.clone());
        }
        i = &i + 2;
    }
    out
}

/// `dra(n, b)`.
pub fn dra(n: &Int, b: &Int) -> NtResult<Int> {
    if *b <= 1 {
        return value_err("Base should be an integer greater than 1");
    }
    if n.is_zero() {
        return Ok(Int::ZERO);
    }
    Ok(&md(&(&n.abs() - 1), &(b - 1)) + 1)
}

/// `drm(n, b)`.
pub fn drm(n: &Int, b: &Int) -> NtResult<Int> {
    if *b <= 1 {
        return value_err("Base should be an integer greater than 1");
    }
    let mut n = n.abs();
    while n > *b {
        let mut mul = Int::ONE;
        while n > 1 {
            let (q, r) = n.div_mod(b).expect("b > 1");
            if r.is_zero() {
                return Ok(Int::ZERO);
            }
            mul = &mul * &r;
            n = q;
        }
        n = mul;
    }
    Ok(n)
}

/// `iroot(n, e)` for small `e`.
fn root(n: &Int, e: u64) -> (Int, bool) {
    crate::iroot(n, e).expect("n >= 0")
}

/// `perfect_power(n, candidates, big, factor)` for an integer: the base and
/// the exponent.
pub fn perfect_power_with(
    nt: &mut NtCtx,
    n: &Int,
    candidates: Option<&[Int]>,
    big: bool,
    factor: bool,
) -> NtResult<Option<(Int, Int)>> {
    let small = |i: u64| int(i);
    if n.is_negative() {
        let Some(candidates) = candidates else {
            let Some((b, e)) = perfect_power_with(nt, &-n, None, true, factor)? else {
                return Ok(None);
            };
            let e = e.as_u64().expect("an exponent");
            let e2 = 1 << e.trailing_zeros();
            let (b, e) = (b.pow(e2), e / e2);
            if e <= 1 {
                return Ok(None);
            }
            if big || isprime(&small(e)) {
                return Ok(Some((-b, small(e))));
            }
            for p in primerange(&int(3), &small(e + 1)) {
                let p = p.as_u64().expect("small");
                if e % p == 0 {
                    return Ok(Some((-b.pow(e / p), small(p))));
                }
            }
            return Ok(None);
        };
        let odd: Vec<Int> = candidates.iter().filter(|i| i.is_odd()).cloned().collect();
        if odd.is_empty() {
            return Ok(None);
        }
        return Ok(perfect_power_with(nt, &-n, Some(&odd), big, factor)?.map(|(b, e)| (-b, e)));
    }
    if candidates.is_none() && big {
        return Ok(perfect_power_raw(nt, n, 2).map(|(b, e)| (b, small(e))));
    }
    if *n <= 3 {
        return Ok(None);
    }
    let logn = log2_int(n);
    let max_possible = logn as i64 + 2;
    let last = md(n, &int(10)).as_i64().expect("a digit");
    let min_possible = 2 + i64::from([2, 3, 7, 8].contains(&last));
    if let Some(c) = candidates.filter(|c| !c.is_empty()) {
        let mut c: Vec<u64> = c
            .iter()
            .filter_map(Int::as_i64)
            .filter(|i| min_possible <= *i && *i < max_possible)
            .map(|i| i as u64)
            .collect();
        c.sort_unstable();
        c.dedup();
        if n.is_even() {
            let e = bit_scan1(n).expect("n > 3");
            c.retain(|i| e.is_multiple_of(*i));
        }
        if big {
            c.reverse();
        }
        for e in c {
            let (r, ok) = root(n, e);
            if ok {
                return Ok(Some((r, small(e))));
            }
        }
        return Ok(None);
    }
    let mut fac = &md(n, &int(2)) + 2;
    for e in primerange(&int(min_possible), &int(max_possible)) {
        let mut e = e.as_u64().expect("small");
        let this = fac.clone();
        fac = nextprime(&fac);
        if factor && md(n, &this).is_zero() {
            e = remove(n, &this)?.1;
            if e == 1 {
                return Ok(None);
            }
            let (mut r, exact) = root(n, e);
            if !exact {
                let m = n.div_exact(&this.pow(e));
                let ds = crate::divisors(nt, &small(e));
                let Some((r2, e2)) = perfect_power_with(nt, &m, Some(&ds), true, true)? else {
                    return Ok(None);
                };
                let e2 = e2.as_u64().expect("small");
                r = &this.pow(e / e2) * &r2;
                e = e2;
            }
            if !big {
                let e0 = crate::primefactors(nt, &small(e), None)[0]
                    .as_u64()
                    .expect("small");
                if e0 != e {
                    r = r.pow(e / e0);
                    e = e0;
                }
            }
            return Ok(Some((r, small(e))));
        }
        if logn / (e as f64) < 40.0 {
            let b = 2f64.powf(logn / e as f64);
            if ((b + 0.5).trunc() - b).abs() > 0.01 {
                continue;
            }
        }
        let (r, exact) = root(n, e);
        if exact {
            if big && let Some((b, m)) = perfect_power_with(nt, &r, None, big, factor)? {
                return Ok(Some((b, &m * e as i64)));
            }
            return Ok(Some((r, small(e))));
        }
    }
    Ok(None)
}

// ---------------------------------------------------------------------------
// ecm

/// `ecm(n, B1, B2, max_curve, seed)`: the prime factors, sorted (SymPy gives
/// a set).
pub fn ecm(
    nt: &mut NtCtx,
    n: &Int,
    b1: &Int,
    b2: &Int,
    max_curve: &Int,
    seed: &Int,
) -> NtResult<Vec<Int>> {
    if b1.is_odd() || b2.is_odd() {
        return value_err("both bounds must be even");
    }
    let limit = 100_000;
    let mut n = n.clone();
    let mut out = std::collections::BTreeSet::new();
    if !n.is_zero() {
        for p in primerange(&int(2), &int(limit)) {
            if md(&n, &p).is_zero() {
                n = remove(&n, &p)?.0;
                out.insert(p);
            }
        }
    }
    let mut queue = Vec::new();
    let mut check = |nt: &mut NtCtx, m: Int, queue: &mut Vec<Int>| {
        let mut m = m;
        loop {
            if isprime(&m) {
                out.insert(m);
                return;
            }
            match perfect_power_raw(nt, &m, limit as u64) {
                Some((b, _)) => m = b,
                None => break,
            }
        }
        queue.push(m);
    };
    check(nt, n, &mut queue);
    while let Some(n) = queue.pop() {
        if n <= 6 {
            // randint(6, n - 1)
            return value_err("empty range in randrange");
        }
        let Some(f) = crate::ecm::ecm_one_factor(nt, &n, b1, b2, max_curve, seed) else {
            return value_err("Increase the bounds");
        };
        let rest = n.div_exact(&f);
        check(nt, f, &mut queue);
        check(nt, rest, &mut queue);
    }
    Ok(out.into_iter().collect())
}

/// `_lucas_extrastrong_params(n)`: `(D, P, Q)`, zeros for a composite `n`.
pub fn lucas_extrastrong_params(n: &Int) -> NtResult<[Int; 3]> {
    let mut p = int(3);
    loop {
        let d = &(&p * &p) - 4;
        let j = crate::jacobi(&d, n)?;
        if j == -1 {
            return Ok([d, p, Int::ONE]);
        }
        if j == 0 && !md(&d, n).is_zero() {
            return Ok([Int::ZERO, Int::ZERO, Int::ZERO]);
        }
        p = &p + 1;
    }
}

/// `is_extra_strong_lucas_prp(n)`.
pub fn is_extra_strong_lucas_prp(n: &Int) -> NtResult<bool> {
    if *n == 2 {
        return Ok(true);
    }
    if *n < 2 || n.is_even() || crate::is_square(n) {
        return Ok(false);
    }
    let [_, p, _] = lucas_extrastrong_params(n)?;
    if p.is_zero() {
        return Ok(false);
    }
    let n1 = n + 1;
    let s = bit_scan1(&n1).expect("n > 0");
    let (u, mut v, _) = crate::lucas_sequence(n, &p, &Int::ONE, &(&n1 >> s));
    if u.is_zero() && (v == 2 || v == n - 2) {
        return Ok(true);
    }
    for _ in 1..s {
        if v.is_zero() {
            return Ok(true);
        }
        v = md(&(&(&v * &v) - 2), n);
    }
    Ok(false)
}

/// `proth_test(n)`.
pub fn proth_test(n: &Int) -> NtResult<Option<bool>> {
    let no = || value_err("n is not Proth number");
    if *n < 3 {
        return no();
    }
    let n1 = n - 1;
    let m = bit_scan1(&n1).expect("n > 1");
    let k = n >> m;
    if m < k.bit_length() {
        return no();
    }
    if md(n, &int(3)).is_zero() {
        return Ok(Some(*n == 3));
    }
    let half = n >> 1;
    let test = |a: &Int| a.pow_mod(&half, n).expect("n > 0") == n1;
    if !md(&k, &int(3)).is_zero() {
        return Ok(Some(test(&int(3))));
    }
    if crate::is_square(n) {
        return Ok(Some(false));
    }
    let mut a = int(5);
    while a < *n {
        match crate::jacobi(&a, n)? {
            -1 => return Ok(Some(test(&a))),
            0 => return Ok(Some(false)),
            _ => a = &a + 1,
        }
    }
    Ok(None)
}

/// `is_euler_pseudoprime(n, a)`.
pub fn is_euler_pseudoprime(n: &Int, a: &Int) -> NtResult<bool> {
    if *a < 1 {
        return value_err("a should be an integer greater than 0");
    }
    if *n < 1 {
        return value_err("n should be an integer greater than 0");
    }
    if n.is_one() {
        return Ok(false);
    }
    if a.is_one() || n.is_even() {
        return Ok(*n == 2 || a.is_one() && n.is_odd());
    }
    if !n.gcd(a).is_one() {
        return value_err("The two numbers should be relatively prime");
    }
    let n1 = n - 1;
    let r = a.pow_mod(&(&n1 >> 1), n).expect("n > 0");
    Ok(r.is_one() || r == n1)
}

/// `math.log(n)` and `math.isqrt(n)`, for the callers of this crate.
pub fn math_log(n: &Int) -> f64 {
    ln_int(n)
}

/// `isqrt(n)`.
pub fn integer_sqrt(n: &Int) -> NtResult<Int> {
    if n.is_negative() {
        return Err(NtError::Value(
            "isqrt() argument must be nonnegative".into(),
        ));
    }
    Ok(isqrt(n))
}
