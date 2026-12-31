//! `sympy.ntheory.qs`: the self-initializing quadratic sieve.

use rsympy_num::Int;

use crate::external::{NtResult, bit_scan1, fd, invert, isqrt, md, value_err};
use crate::factor::{Factors, NtCtx, ln_int, perfect_power_raw};
use crate::generate::primerange;
use crate::primetest::isprime;
use crate::residue::sqrt_mod_prime_power;

/// `SievePolynomial`.
#[derive(Clone, Debug)]
pub struct SievePolynomial {
    pub a: Int,
    pub b: Int,
    pub a2: Int,
    pub ab: Int,
    pub b2: Int,
}

impl SievePolynomial {
    pub fn new(a: &Int, b: &Int, n: &Int) -> SievePolynomial {
        SievePolynomial {
            a: a.clone(),
            b: b.clone(),
            a2: a * a,
            ab: &(a * b) * 2,
            b2: &(b * b) - n,
        }
    }

    pub fn eval_u(&self, x: &Int) -> Int {
        &(&self.a * x) + &self.b
    }

    pub fn eval_v(&self, x: &Int) -> Int {
        &(&(&(&self.a2 * x) + &self.ab) * x) + &self.b2
    }
}

/// `FactorBaseElem`.
#[derive(Clone, Debug)]
pub struct FactorBaseElem {
    pub prime: Int,
    pub tmem_p: Int,
    pub log_p: i64,
    pub soln1: Option<Int>,
    pub soln2: Option<Int>,
    pub b_ainv: Option<Vec<Int>>,
}

/// `round(x)` to the nearest even at ties.
fn py_round(x: f64) -> i64 {
    x.round_ties_even() as i64
}

/// `_generate_factor_base(prime_bound, n)`.
pub fn generate_factor_base(
    nt: &mut NtCtx,
    prime_bound: &Int,
    n: &Int,
) -> NtResult<(Option<i64>, Option<i64>, Vec<FactorBaseElem>)> {
    let mut base: Vec<FactorBaseElem> = Vec::new();
    let (mut i1000, mut i5000) = (None, None);
    for prime in primerange(&Int::ONE, prime_bound) {
        let e = &(&prime - 1) >> 1;
        if !n.pow_mod(&e, &prime).expect("a prime").is_one() {
            continue;
        }
        let here = base.len() as i64 - 1;
        if prime > 1000 && i1000.is_none() {
            i1000 = Some(here);
        }
        if prime > 5000 && i5000.is_none() {
            i5000 = Some(here);
        }
        let Some(residue) = sqrt_mod_prime_power(nt, n, &prime, 1)? else {
            return value_err("'NoneType' object is not subscriptable");
        };
        base.push(FactorBaseElem {
            log_p: py_round(ln_int(&prime) * 1024.0),
            prime,
            tmem_p: residue[0].clone(),
            soln1: None,
            soln2: None,
            b_ainv: None,
        });
    }
    Ok((i1000, i5000, base))
}

/// The state of `_generate_polynomial`.
pub struct Polynomials {
    approx_val: f64,
    start: i64,
    end: i64,
    /// The current polynomial, `B`, and the next `i` of the inner loop.
    current: Option<(SievePolynomial, Vec<Int>, u64)>,
}

impl Polynomials {
    /// `_generate_polynomial(N, M, factor_base, idx_1000, idx_5000, randint)`
    /// for a factor base of this length.
    pub fn new(n: &Int, m: &Int, length: usize, i1000: Option<i64>, i5000: Option<i64>) -> Self {
        Polynomials {
            approx_val: ln_int(&(n * 2)) / 2.0 - ln_int(m),
            start: i1000.unwrap_or(0),
            end: match i5000 {
                Some(i) if i != 0 => i,
                _ => length as i64 - 1,
            },
            current: None,
        }
    }

    pub fn next(
        &mut self,
        randint: &mut dyn FnMut(i64, i64) -> NtResult<Int>,
        n: &Int,
        base: &mut [FactorBaseElem],
    ) -> NtResult<SievePolynomial> {
        if let Some((_, big_b, _)) = &self.current
            && big_b.is_empty()
        {
            // (`range(1, 2**-1)`: SymPy raises TypeError, the second time
            // it is asked when `a` is 1)
            return value_err("'float' object cannot be interpreted as an integer");
        }
        if let Some((g, big_b, i)) = &mut self.current
            && *i < 1 << (big_b.len() - 1)
        {
            let v = i.trailing_zeros() as usize;
            let neg_pow = 2 * ((*i >> (v + 1)) % 2) as i64 - 1;
            let b = &g.b + &(&big_b[v] * (2 * neg_pow));
            *g = SievePolynomial::new(&g.a, &b, n);
            for fb in base {
                let Some(s1) = &fb.soln1 else { continue };
                let step = &fb.b_ainv.as_ref().expect("set with soln1")[v] * neg_pow;
                fb.soln1 = Some(md(&(s1 - &step), &fb.prime));
                let s2 = fb.soln2.as_ref().expect("set with soln1");
                fb.soln2 = Some(md(&(s2 - &step), &fb.prime));
            }
            *i += 1;
            return Ok(g.clone());
        }
        let mut best: Option<(Int, Vec<usize>, f64)> = None;
        for _ in 0..50 {
            let mut a = Int::ONE;
            let mut q: Vec<usize> = Vec::new();
            while ln_int(&a) < self.approx_val {
                let mut r = 0;
                while r == 0 || q.contains(&r) {
                    r = randint(self.start, self.end)?.as_usize().expect("an index");
                }
                a = &a * &base[r].prime;
                q.push(r);
            }
            let ratio = (ln_int(&a) - self.approx_val).exp();
            if best
                .as_ref()
                .is_none_or(|(_, _, b)| (ratio - 1.0).abs() < (b - 1.0).abs())
            {
                best = Some((a, q, ratio));
            }
        }
        let (a, q, _) = best.expect("50 tries");
        let mut big_b = Vec::new();
        for i in q {
            let q_l = &base[i].prime;
            let rest = a.div_exact(q_l);
            let mut gamma = md(&(&base[i].tmem_p * &invert(&rest, q_l)?), q_l);
            if &(&gamma * 2) > q_l {
                gamma = q_l - &gamma;
            }
            big_b.push(&rest * &gamma);
        }
        let b: Int = big_b.iter().cloned().sum();
        let g = SievePolynomial::new(&a, &b, n);
        for fb in base {
            if md(&a, &fb.prime).is_zero() {
                fb.soln1 = None;
                continue;
            }
            let a_inv = invert(&a, &fb.prime)?;
            fb.b_ainv = Some(
                big_b
                    .iter()
                    .map(|x| md(&(&(x * 2) * &a_inv), &fb.prime))
                    .collect(),
            );
            fb.soln1 = Some(md(&(&a_inv * &(&fb.tmem_p - &b)), &fb.prime));
            fb.soln2 = Some(md(&(&a_inv * &(&-&fb.tmem_p - &b)), &fb.prime));
        }
        self.current = Some((g.clone(), big_b, 1));
        Ok(g)
    }
}

/// `_gen_sieve_array(M, factor_base)`.
pub fn gen_sieve_array(m: usize, base: &[FactorBaseElem]) -> Vec<i64> {
    let mut out = vec![0; 2 * m + 1];
    let big_m = Int::from(m);
    for f in base {
        let (Some(s1), Some(p)) = (&f.soln1, f.prime.as_usize()) else {
            continue;
        };
        for s in [Some(s1), f.soln2.as_ref().filter(|_| p != 2)]
            .into_iter()
            .flatten()
        {
            let first = md(&(&big_m + s), &f.prime).as_usize().expect("below p");
            for i in (first..2 * m).step_by(p) {
                out[i] += f.log_p;
            }
        }
    }
    out
}

/// `_check_smoothness(num, factor_base)`.
pub fn check_smoothness(num: &Int, base: &[FactorBaseElem]) -> (Int, Int) {
    let mut vec = Int::from(i64::from(num.is_negative()));
    let mut num = num.abs();
    for (i, fb) in base.iter().enumerate() {
        let mut e = 0;
        while !num.is_zero() {
            let (q, r) = num.div_mod(&fb.prime).expect("a prime");
            if !r.is_zero() {
                break;
            }
            num = q;
            e += 1;
        }
        if e % 2 == 1 {
            vec = &vec + &(Int::ONE << (i as u64 + 1));
        }
    }
    (vec, num)
}

/// `(u, v, vec)` with `u**2 == v (mod N)`; `vec` has the bits of the odd
/// exponents.
pub type Relation = (Int, Int, Int);

/// `_trial_division_stage(...)`: the smooth relations and the factors met.
/// `partial` maps a large prime to its relation.
pub fn trial_division_stage(
    n: &Int,
    m: i64,
    base: &[FactorBaseElem],
    sieve_array: &[i64],
    poly: &SievePolynomial,
    partial: &mut Vec<(Int, Relation)>,
    error_term: f64,
) -> NtResult<(Vec<Relation>, Vec<Int>)> {
    let accumulated = (ln_int(&Int::from(m)) + ln_int(n) / 2.0 - error_term) * 1024.0;
    let mut smooth = Vec::new();
    let mut proper: Vec<Int> = Vec::new();
    let bound = &base.last().expect("a factor base").prime * 128;
    for (i, val) in sieve_array.iter().enumerate() {
        if (*val as f64) < accumulated {
            continue;
        }
        let x = Int::from(i as i64 - m);
        let v = poly.eval_v(&x);
        let (mut vec, num) = check_smoothness(&v, base);
        if num.is_one() {
            smooth.push((poly.eval_u(&x), v, vec));
        } else if num < bound && isprime(&num) {
            if md(n, &num).is_zero() {
                if !proper.contains(&num) {
                    proper.push(num);
                }
                continue;
            }
            let u = poly.eval_u(&x);
            match partial.iter().position(|(p, _)| *p == num) {
                Some(i) => {
                    let (_, (u0, v0, vec0)) = partial.remove(i);
                    let u = md(&(&(&u * &u0) * &invert(&num, n)?), n);
                    let v = fd(&(&v * &v0), &(&num * &num))?;
                    vec = xor(&vec, &vec0);
                    smooth.push((u, v, vec));
                }
                None => partial.push((num, (u, v, vec))),
            }
        }
    }
    Ok((smooth, proper))
}

fn xor(a: &Int, b: &Int) -> Int {
    // a ^ b == a + b - 2 * (a & b) for nonnegative numbers
    &(a + b) - &(&(a & b) * 2)
}

/// `list(_find_factor(N, smooth_relations, col))`, lazily.
pub fn find_factor<'a>(
    n: &'a Int,
    relations: &'a [Relation],
    col: u64,
) -> impl Iterator<Item = Int> + 'a {
    let mut matrix: Vec<Int> = relations.iter().map(|r| r.2.clone()).collect();
    let row = matrix.len();
    let mut mark = vec![false; row];
    for pos in 0..col {
        if let Some(i) = (0..row).find(|i| matrix[*i].bit(pos)) {
            let m = Int::ONE << pos;
            let add = &matrix[i] - &m;
            matrix[i] = m;
            mark[i] = true;
            for x in &mut matrix[i + 1..] {
                if x.bit(pos) {
                    *x = xor(x, &add);
                }
            }
        }
    }
    (0..row).filter_map(move |k| {
        if mark[k] {
            return None;
        }
        let (mut u, mut v) = (relations[k].0.clone(), relations[k].1.clone());
        for i in 0..row {
            if mark[i] && !(&matrix[k] & &matrix[i]).is_zero() {
                u = &u * &relations[i].0;
                v = &v * &relations[i].1;
            }
        }
        let g = (&u - &isqrt(&v)).gcd(n);
        (g > 1 && g < *n).then_some(g)
    })
}

/// `qs_factor(N, prime_bound, M, ERROR_TERM, seed)`.
pub fn qs_factor(
    nt: &mut NtCtx,
    n: &Int,
    prime_bound: &Int,
    m: usize,
    error_term: f64,
    seed: &Int,
    set_order: &dyn Fn(Vec<Int>) -> Vec<Int>,
) -> NtResult<Factors> {
    if *n < 2 {
        return value_err("N should be greater than 1");
    }
    let mut factors = Factors::new();
    let e = bit_scan1(n).expect("n > 1");
    let n = n >> e;
    if e > 0 {
        factors.set(Int::from(2), e);
    }
    if isprime(&n) {
        factors.set(n, 1);
        return Ok(factors);
    }
    if let Some((b, e)) = perfect_power_raw(nt, &n, 3) {
        factors.set(b, e);
        return Ok(factors);
    }
    let mut left = n.clone();
    let mut take = |left: &mut Int, p: &Int| {
        if !md(left, p).is_zero() {
            return false;
        }
        let (rest, e) = crate::remove(left, p).expect("p > 1");
        *left = rest;
        factors.set(p.clone(), e);
        true
    };
    nt.rng.seed(seed);
    let (i1000, i5000, mut base) = generate_factor_base(nt, prime_bound, &n)?;
    let threshold = base.len() * 105 / 100;
    let mut polys = Polynomials::new(&n, &Int::from(m), base.len(), i1000, i5000);
    let mut randint = |a: i64, b: i64| {
        nt.rng
            .randint(&Int::from(a), &Int::from(b))
            .or_else(|_| value_err("empty range in randrange"))
    };
    let mut smooth: Vec<Relation> = Vec::new();
    let mut partial = Vec::new();
    loop {
        let g = polys.next(&mut randint, &n, &mut base)?;
        let sieve = gen_sieve_array(m, &base);
        let (rel, proper) =
            trial_division_stage(&n, m as i64, &base, &sieve, &g, &mut partial, error_term)?;
        smooth.extend(rel);
        // (a Python set: its order is the order of the dict)
        for p in set_order(proper) {
            take(&mut left, &p);
        }
        if threshold <= smooth.len() {
            break;
        }
    }
    for f in find_factor(&n, &smooth, base.len() as u64 + 1) {
        if take(&mut left, &f) && (left.is_one() || isprime(&left)) {
            break;
        }
    }
    if !left.is_one() {
        factors.set(left, 1);
    }
    Ok(factors)
}
