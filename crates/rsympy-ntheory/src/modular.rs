//! `sympy.ntheory.modular`, and the integer functions of
//! `sympy.polys.galoistools` it uses (`gf_crt`, `linear_congruence`,
//! `gf_csolve`).

use rsympy_num::Int;

use crate::external::{NtResult, fd, gcdext, invert, md, pow_mod, value_err};
use crate::factor::{FactorOpts, NtCtx, factorint};
use crate::primetest::isprime;
use crate::residue::sqrt_mod_iter;

/// `gf_crt(U, M, ZZ)`: Python's `zip`, so the shorter list decides.
pub fn gf_crt(u: &[Int], m: &[Int]) -> NtResult<Int> {
    let p: Int = m.iter().fold(Int::ONE, |a, b| &a * b);
    let mut v = Int::ZERO;
    for (u, m) in u.iter().zip(m) {
        let e = fd(&p, m)?;
        let (_, s, _) = gcdext(&e, m);
        v = &v + &(&e * &pymod(&(u * &s), m)?);
    }
    pymod(&v, &p)
}

fn pymod(a: &Int, m: &Int) -> NtResult<Int> {
    if m.is_zero() {
        return Err(crate::NtError::ZeroDivision(
            "integer modulo by zero".into(),
        ));
    }
    Ok(md(a, m))
}

/// `gf_crt1(M, ZZ)`: `(p, E, S)`.
pub fn gf_crt1(m: &[Int]) -> NtResult<(Int, Vec<Int>, Vec<Int>)> {
    let p: Int = m.iter().fold(Int::ONE, |a, b| &a * b);
    let (mut e, mut s) = (Vec::new(), Vec::new());
    for m in m {
        let q = fd(&p, m)?;
        s.push(pymod(&gcdext(&q, m).1, m)?);
        e.push(q);
    }
    Ok((p, e, s))
}

/// `gf_crt2(U, M, p, E, S, ZZ)`.
pub fn gf_crt2(u: &[Int], m: &[Int], p: &Int, e: &[Int], s: &[Int]) -> NtResult<Int> {
    let mut v = Int::ZERO;
    for (((u, m), e), s) in u.iter().zip(m).zip(e).zip(s) {
        v = &v + &(e * &pymod(&(u * s), m)?);
    }
    pymod(&v, p)
}

/// `symmetric_residue(a, m)`.
pub fn symmetric_residue(a: &Int, m: &Int) -> Int {
    if *a <= m >> 1 { a.clone() } else { a - m }
}

/// `crt(m, v, symmetric, check)`.
pub fn crt(m: &[Int], v: &[Int], symmetric: bool, check: bool) -> NtResult<Option<(Int, Int)>> {
    let mut result = gf_crt(v, m)?;
    let mut mm: Int = m.iter().fold(Int::ONE, |a, b| &a * b);
    if check {
        let mut good = true;
        for (v, m) in v.iter().zip(m) {
            good &= pymod(v, m)? == pymod(&result, m)?;
        }
        if !good {
            let pairs: Vec<(Int, Int)> = v.iter().cloned().zip(m.iter().cloned()).collect();
            match solve_congruence(&pairs, symmetric, false)? {
                None => return Ok(None),
                Some((r, m)) => (result, mm) = (r, m),
            }
        }
    }
    if symmetric {
        result = symmetric_residue(&result, &mm);
    }
    Ok(Some((result, mm)))
}

/// `solve_congruence(*remainder_modulus_pairs, symmetric, check)`.
pub fn solve_congruence(
    pairs: &[(Int, Int)],
    symmetric: bool,
    check: bool,
) -> NtResult<Option<(Int, Int)>> {
    let mut rm = pairs.to_vec();
    if check {
        let mut uniq: Vec<(Int, Int)> = Vec::new();
        for (r, m) in &rm {
            let r = pymod(r, m)?;
            match uniq.iter().find(|(_, k)| k == m) {
                Some((old, _)) if *old != r => return Ok(None),
                Some(_) => {}
                None => uniq.push((r, m.clone())),
            }
        }
        rm = uniq;
        if rm.iter().all(|(_, m)| isprime(m)) {
            if rm.is_empty() {
                return value_err("not enough values to unpack");
            }
            let (r, m): (Vec<Int>, Vec<Int>) = rm.into_iter().unzip();
            return crt(&m, &r, symmetric, false);
        }
    }
    let (mut a1, mut m1) = (Int::ZERO, Int::ONE);
    for (a2, m2) in &rm {
        let (a, b, c) = (m1.clone(), a2 - &a1, m2.clone());
        let g = a.gcd(&b).gcd(&c);
        let (a, mut b, c) = (fd(&a, &g)?, fd(&b, &g)?, fd(&c, &g)?);
        if !a.is_one() {
            let (g, inv, _) = gcdext(&a, &c);
            if !g.is_one() {
                return Ok(None);
            }
            b = &b * &inv;
        }
        let (n, m) = (&a1 + &(&m1 * &b), &m1 * &c);
        a1 = pymod(&n, &m)?;
        m1 = m;
    }
    if symmetric {
        a1 = symmetric_residue(&a1, &m1);
    }
    Ok(Some((a1, m1)))
}

/// An integer, and whether SymPy has it as an `Integer` instead of an `int`
/// (`polytools.gcdex` makes them).
pub type Typed = (Int, bool);

/// `linear_congruence(a, b, m)`.
pub fn linear_congruence(a: &Int, b: &Int, m: &Int) -> NtResult<Vec<Typed>> {
    if pymod(a, m)?.is_zero() {
        if !md(b, m).is_zero() {
            return Ok(vec![]);
        }
        return Ok(range(m).map(|i| (i, false)).collect());
    }
    let (g, r, _) = gcdext(a, m);
    if !md(b, &g).is_zero() {
        return Ok(vec![]);
    }
    let base = fd(&(&r * b), &g)?;
    range(&g)
        .map(|t| Ok((md(&(&base + &fd(&(&t * m), &g)?), m), true)))
        .collect()
}

/// `range(n)`.
pub(crate) fn range(n: &Int) -> impl Iterator<Item = Int> + use<> {
    let n = n.clone();
    let mut i = Int::ZERO;
    std::iter::from_fn(move || {
        (i < n).then(|| {
            let v = i.clone();
            i = &i + 1;
            v
        })
    })
}

/// `f(x)` for the coefficients of `f`, highest first.
fn value(f: &[Int], x: &Int) -> Int {
    f.iter().fold(Int::ZERO, |a, c| &(&a * x) + c)
}

// Dense polynomials over GF(p), highest coefficient first.

fn strip(mut f: Vec<Int>) -> Vec<Int> {
    let k = f.iter().take_while(|c| c.is_zero()).count();
    f.drain(..k);
    f
}

fn gf_mul(f: &[Int], g: &[Int], p: &Int) -> Vec<Int> {
    if f.is_empty() || g.is_empty() {
        return vec![];
    }
    let mut out = vec![Int::ZERO; f.len() + g.len() - 1];
    for (i, a) in f.iter().enumerate() {
        for (j, b) in g.iter().enumerate() {
            out[i + j] = &out[i + j] + &(a * b);
        }
    }
    strip(out.iter().map(|c| md(c, p)).collect())
}

/// `gf_div(f, g, p, ZZ)`: quotient and remainder.
fn gf_div(f: &[Int], g: &[Int], p: &Int) -> NtResult<(Vec<Int>, Vec<Int>)> {
    if f.len() < g.len() {
        return Ok((vec![], f.to_vec()));
    }
    let inv = invert(&g[0], p)?;
    let mut rem = f.to_vec();
    let n = f.len() - g.len() + 1;
    let mut quo = Vec::with_capacity(n);
    for i in 0..n {
        let c = md(&(&rem[i] * &inv), p);
        for (j, b) in g.iter().enumerate() {
            rem[i + j] = md(&(&rem[i + j] - &(&c * b)), p);
        }
        quo.push(c);
    }
    Ok((quo, strip(rem)))
}

/// `gf_gcd(f, g, p, ZZ)`, monic.
fn gf_gcd(f: &[Int], g: &[Int], p: &Int) -> NtResult<Vec<Int>> {
    let (mut f, mut g) = (f.to_vec(), g.to_vec());
    while !g.is_empty() {
        let r = gf_div(&f, &g, p)?.1;
        (f, g) = (g, r);
    }
    if f.is_empty() {
        return Ok(f);
    }
    let inv = invert(&f[0], p)?;
    Ok(f.iter().map(|c| md(&(c * &inv), p)).collect())
}

/// `gf_pow_mod(f, n, g, p, ZZ)`, less one.
fn gf_pow_mod_less_one(f: &[Int], n: &Int, g: &[Int], p: &Int) -> NtResult<Vec<Int>> {
    let mut out = gf_div(&[Int::ONE], g, p)?.1;
    for i in (0..n.bit_length()).rev() {
        out = gf_div(&gf_mul(&out, &out, p), g, p)?.1;
        if n.bit(i) {
            out = gf_div(&gf_mul(&out, f, p), g, p)?.1;
        }
    }
    // gf_sub_ground(g, 1, p, ZZ)
    match out.last_mut() {
        None => out.push(p - 1),
        Some(c) => *c = md(&(&*c - 1), p),
    }
    Ok(strip(out))
}

/// `_csolve_prime_las_vegas(f, p)`.
pub fn csolve_prime_las_vegas(nt: &mut NtCtx, f: &[Int], p: &Int) -> NtResult<Vec<Int>> {
    let mut root = std::collections::BTreeSet::new();
    let x = [Int::ONE, Int::ZERO];
    let g = gf_pow_mod_less_one(&x, &(p - 1), f, p)?;
    let mut factors = vec![gf_gcd(f, &g, p)?];
    while let Some(f) = factors.pop() {
        match f.len() {
            0 | 1 => continue,
            2 => {
                root.insert(md(&-(&invert(&f[0], p)? * &f[1]), p));
                continue;
            }
            3 => {
                let inv = invert(&f[0], p)?;
                let mut b = md(&(&f[1] * &inv), p);
                if b.is_odd() {
                    b = &b + p;
                }
                b = &b >> 1;
                let square = &(&b * &b) - &(&f[2] * &inv);
                for r in sqrt_mod_iter(nt, &square, p)? {
                    root.insert(md(&(&r? - &b), p));
                }
                continue;
            }
            _ => {}
        }
        loop {
            let a = nt.rng.randint(&Int::ZERO, &(p - 1)).expect("p > 0");
            let linear = strip(vec![Int::ONE, a]);
            let g = gf_pow_mod_less_one(&linear, &(&(p - 1) >> 1), &f, p)?;
            let g = gf_gcd(&f, &g, p)?;
            if 1 < g.len() && g.len() < f.len() {
                let q = gf_div(&f, &g, p)?.0;
                factors.push(g);
                factors.push(q);
                break;
            }
        }
    }
    Ok(root.into_iter().collect())
}

/// `_raise_mod_power(x, s, p, f)`: the `v` for which `x + v*p**s` is a root
/// of `f` modulo `p**(s + 1)`.
pub fn raise_mod_power(x: &Int, s: u64, p: &Int, f: &[Int]) -> NtResult<Vec<Typed>> {
    let n = f.len() as i64;
    let diff: Vec<Int> = (f.iter().zip(1..n))
        .map(|(c, i)| md(&(c * (n - i)), p))
        .collect();
    let beta = fd(&-value(f, x), &p.pow(s))?;
    linear_congruence(&value(&diff, x), &beta, p)
}

/// `csolve_prime(f, p, e)`.
pub fn csolve_prime(nt: &mut NtCtx, f: &[Int], p: &Int, e: u64) -> NtResult<Vec<Typed>> {
    let mut g = f.to_vec();
    if let Some(small) = p.as_usize() {
        for i in 0..g.len().saturating_sub(small) {
            g[i + small - 1] = &g[i + small - 1] + &g[i];
            g[i] = Int::ZERO;
        }
    }
    let mut g = strip(g.iter().map(|c| md(c, p)).collect());
    let mut x1 = Vec::new();
    while g.last().is_some_and(Int::is_zero) {
        g.pop();
        x1 = vec![Int::ZERO];
    }
    if g.is_empty() {
        x1 = range(p).collect();
    } else if Int::from(g.len() * g.len()) < *p {
        x1.extend(csolve_prime_las_vegas(nt, &g, p)?);
    } else {
        x1.extend(range(p).filter(|i| md(&value(&g, i), p).is_zero()));
    }
    if e == 1 {
        return Ok(x1.into_iter().map(|x| (x, false)).collect());
    }
    let mut out: Vec<Typed> = Vec::new();
    let mut stack: Vec<(Typed, u64)> = x1.into_iter().map(|x| ((x, false), 1)).collect();
    while let Some(((x, sympy), s)) = stack.pop() {
        if s == e {
            out.push((x, sympy));
            continue;
        }
        let ps = p.pow(s);
        for (v, t) in raise_mod_power(&x, s, p, f)? {
            stack.push(((&x + &(&v * &ps), sympy || t), s + 1));
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
}

/// `gf_csolve(f, n)`.
pub fn gf_csolve(nt: &mut NtCtx, f: &[Int], n: &Int) -> NtResult<Vec<Typed>> {
    let factors = factorint(nt, n, &FactorOpts::default());
    let mut perms: Vec<Vec<Typed>> = vec![vec![]];
    let mut dist = Vec::new();
    for (p, e) in factors.iter() {
        let pool = csolve_prime(nt, f, p, e)?;
        perms = perms
            .iter()
            .flat_map(|x| {
                pool.iter().map(|y| {
                    let mut x = x.clone();
                    x.push(y.clone());
                    x
                })
            })
            .collect();
        dist.push(p.pow(e));
    }
    let mut out = Vec::new();
    for per in perms {
        let sympy = per.iter().any(|t| t.1);
        let u: Vec<Int> = per.into_iter().map(|t| t.0).collect();
        out.push((gf_crt(&u, &dist)?, sympy));
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
}

/// `pow(b, e, m)` for `e >= 0`.
pub(crate) fn pw(b: &Int, e: &Int, m: &Int) -> Int {
    pow_mod(b, e, m).expect("a nonnegative exponent")
}
