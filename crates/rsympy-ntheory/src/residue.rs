//! `sympy.ntheory.residue_ntheory`.

use rsympy_num::HashMap;
use std::collections::{BTreeMap, BTreeSet};

use rsympy_num::Int;

use crate::external::{
    NtError, NtResult, bit_scan1, fd, invert, isqrt, jacobi, md, pow_mod, remove, value_err,
};
use crate::factor::{FactorOpts, Factors, NtCtx, factorint, ln_int, perfect_power_raw};
use crate::generate::primerange;
use crate::modular::{Typed, crt, gf_crt1, gf_crt2, gf_csolve, linear_congruence, pw, range};
use crate::primetest::isprime;

/// A lazy sequence of roots; a step may raise.
pub type Roots = Box<dyn Iterator<Item = NtResult<Int>>>;

fn factors(nt: &mut NtCtx, n: &Int) -> Factors {
    factorint(nt, n, &FactorOpts::default())
}

fn int(i: impl Into<Int>) -> Int {
    i.into()
}

/// `n_order(a, n)`.
pub fn n_order(nt: &mut NtCtx, a: &Int, n: &Int) -> NtResult<Int> {
    if *n <= 1 {
        return value_err("n should be an integer greater than 1");
    }
    let a = md(a, n);
    if a.is_one() {
        return Ok(Int::ONE);
    }
    if !a.gcd(n).is_one() {
        return value_err("The two numbers should be relatively prime");
    }
    let mut a_order = Int::ONE;
    for (p, e) in factors(nt, n).iter() {
        let pe = p.pow(e);
        let p1 = p - 1;
        let pe_order = &p1 * &p.pow(e - 1);
        let mut fs = factors(nt, &p1);
        if e > 1 {
            fs.set(p.clone(), e - 1);
        }
        let mut order = Int::ONE;
        for (px, ex) in fs.iter() {
            let mut x = pw(&a, &pe_order.div_exact(&px.pow(ex)), &pe);
            while !x.is_one() {
                x = pw(&x, px, &pe);
                order = &order * px;
            }
        }
        a_order = a_order.lcm(&order);
    }
    Ok(a_order)
}

/// `_primitive_root_prime_iter(p)`.
pub fn primitive_root_prime_iter(nt: &mut NtCtx, p: &Int) -> Box<dyn Iterator<Item = Int>> {
    if *p == 3 {
        return Box::new(std::iter::once(int(2)));
    }
    let r = md(p, &int(8));
    let g_min = if r == 1 || r == 7 { int(3) } else { int(2) };
    let g = if *p < 41 {
        if *p == 23 { int(5) } else { g_min }
    } else {
        let p1 = p - 1;
        let v: Vec<Int> = factors(nt, &p1).keys().map(|i| p1.div_exact(i)).collect();
        let mut g = g_min;
        while v.iter().any(|e| pw(&g, e, p).is_one()) && g < p1 {
            g = &g + 1;
        }
        g
    };
    let p = p.clone();
    let p1 = &p - 1;
    let first = std::iter::once(g.clone());
    let mut k = int(1);
    Box::new(first.chain(std::iter::from_fn(move || {
        loop {
            k = &k + 2;
            if k >= p {
                return None;
            }
            if p1.gcd(&k).is_one() {
                return Some(pw(&g, &k, &p));
            }
        }
    })))
}

/// `range(start, stop, step)` for a positive step.
fn steps(start: Int, stop: Int, step: Int) -> impl Iterator<Item = Int> {
    let mut i = start;
    std::iter::from_fn(move || {
        (i < stop).then(|| {
            let v = i.clone();
            i = &i + &step;
            v
        })
    })
}

/// `_primitive_root_prime_power_iter(p, e)`.
pub fn primitive_root_prime_power_iter(
    nt: &mut NtCtx,
    p: &Int,
    e: u64,
) -> Box<dyn Iterator<Item = Int>> {
    let gs = primitive_root_prime_iter(nt, p);
    if e == 1 {
        return gs;
    }
    let (p, p2, pe) = (p.clone(), p * p, p.pow(e));
    Box::new(gs.flat_map(move |g| {
        let power = pow_mod(&g, &(&int(2) - &p), &p2).expect("g is a unit");
        let t = md(&(&g - &power), &p2);
        let (p2, pe) = (p2.clone(), pe.clone());
        steps(Int::ZERO, p2.clone(), p.clone())
            .filter(move |k| *k != t)
            .flat_map(move |k| {
                let base = &g + &k;
                steps(Int::ZERO, pe.clone(), p2.clone()).map(move |m| &base + &m)
            })
    }))
}

/// `_primitive_root_prime_power2_iter(p, e)`.
pub fn primitive_root_prime_power2_iter(
    nt: &mut NtCtx,
    p: &Int,
    e: u64,
) -> Box<dyn Iterator<Item = Int>> {
    let pe = p.pow(e);
    let it = primitive_root_prime_power_iter(nt, p, e);
    Box::new(it.map(move |g| if g.is_odd() { g } else { &g + &pe }))
}

/// `p` as `q**e` or `2 * q**e` for a prime `q > 2`, given `p > 4`.
fn odd_prime_power(nt: &mut NtCtx, p: &Int) -> Option<(Int, u64)> {
    let q = if p.is_odd() {
        p.clone()
    } else if !md(p, &int(4)).is_zero() {
        p >> 1
    } else {
        return None;
    };
    if isprime(&q) {
        return Some((q, 1));
    }
    let (q, e) = perfect_power_raw(nt, &q, 3)?;
    isprime(&q).then_some((q, e))
}

/// `primitive_root(p, smallest)`.
pub fn primitive_root(nt: &mut NtCtx, p: &Int, smallest: bool) -> NtResult<Option<Int>> {
    if *p <= 1 {
        return value_err("p should be an integer greater than 1");
    }
    if *p <= 4 {
        return Ok(Some(p - 1));
    }
    let Some((q, e)) = odd_prime_power(nt, p) else {
        return Ok(None);
    };
    if !smallest {
        return Ok(if p.is_even() {
            primitive_root_prime_power2_iter(nt, &q, e).next()
        } else {
            primitive_root_prime_power_iter(nt, &q, e).next()
        });
    }
    let search = |nt: &mut NtCtx, start: Int, step: i64| {
        for i in steps(start, p.clone(), int(step)) {
            if !md(&i, &q).is_zero() && is_primitive_root(nt, &i, p)? {
                return Ok(Some(i));
            }
        }
        Ok(None)
    };
    if p.is_even()
        && let Some(i) = search(nt, int(3), 2)?
    {
        return Ok(Some(i));
    }
    let g = primitive_root_prime_iter(nt, &q).next().expect("one root");
    if e == 1 || !pw(&g, &(&q - 1), &(&q * &q)).is_one() {
        return Ok(Some(g));
    }
    search(nt, &g + 1, 1)
}

/// `is_primitive_root(a, p)`.
pub fn is_primitive_root(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<bool> {
    if *p <= 1 {
        return value_err("p should be an integer greater than 1");
    }
    let a = md(a, p);
    if !a.gcd(p).is_one() {
        return value_err("The two numbers should be relatively prime");
    }
    if *p <= 4 {
        return Ok(a == p - 1);
    }
    let Some((q, e)) = odd_prime_power(nt, p) else {
        return Ok(false);
    };
    let q1 = &q - 1;
    let group_order = &q.pow(e - 1) * &q1;
    let mut primes: Vec<Int> = factors(nt, &q1).keys().cloned().collect();
    if e > 1 {
        primes.push(q);
    }
    Ok(primes
        .iter()
        .all(|r| !pw(&a, &group_order.div_exact(r), p).is_one()))
}

/// `_sqrt_mod_tonelli_shanks(a, p)`.
pub fn sqrt_mod_tonelli_shanks(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<Int> {
    let p1 = p - 1;
    let s = bit_scan1(&p1).expect("p > 1");
    let t = p >> s;
    let r5 = md(p, &int(5));
    let d = if md(p, &int(12)) == 5 {
        int(3)
    } else if r5 == 2 || r5 == 3 {
        int(5)
    } else {
        loop {
            // (random.randint(6, p - 1) raises ValueError when p < 7)
            if p1 < 6 {
                return Err(NtError::Value(format!("empty range in randrange(6, {p})")));
            }
            let d = nt.rng.randint(&int(6), &p1).expect("p > 6");
            if jacobi(&d, p)? == -1 {
                break d;
            }
        }
    };
    let (big_a, big_d) = (pw(a, &t, p), pw(&d, &t, p));
    let mut m = Int::ZERO;
    for i in 0..s {
        let adm = md(&(&big_a * &pw(&big_d, &m, p)), p);
        if pw(&adm, &(Int::ONE << (s - 1 - i)), p) == p1 {
            m = &m + &(Int::ONE << i);
        }
    }
    let x = pw(a, &(&(&t + 1) >> 1), p);
    Ok(md(&(&x * &pw(&big_d, &(&m >> 1), p)), p))
}

/// `sqrt_mod(a, p, all_roots)`.
pub fn sqrt_mod_all(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<Vec<Int>> {
    let mut v = sqrt_mod_iter(nt, a, p)?.collect::<NtResult<Vec<Int>>>()?;
    v.sort();
    Ok(v)
}

/// `sqrt_mod(a, p)`.
pub fn sqrt_mod(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<Option<Int>> {
    let p = p.abs();
    let half = &p >> 1;
    let mut x = None;
    for r in sqrt_mod_iter(nt, a, &p)? {
        let r = r?;
        match r.cmp(&half) {
            std::cmp::Ordering::Less => return Ok(Some(r)),
            std::cmp::Ordering::Greater => return Ok(Some(&p - &r)),
            std::cmp::Ordering::Equal => x = Some(r),
        }
    }
    Ok(x)
}

/// `iproduct(first, *others)`, in its diagonal order, as items of a tuple.
fn iproduct(mut pools: Vec<Roots>) -> Box<dyn Iterator<Item = NtResult<Vec<Int>>>> {
    if pools.len() == 1 {
        let only = pools.pop().expect("one");
        return Box::new(only.map(|r| r.map(|x| vec![x])));
    }
    let mut first = pools.remove(0);
    let mut others = iproduct(pools);
    let (mut e1, mut e2): (Vec<Int>, Vec<Vec<Int>>) = (vec![], vec![]);
    let mut grow = move |e1: &mut Vec<Int>, e2: &mut Vec<Vec<Int>>| -> NtResult<()> {
        if let Some(e) = first.next() {
            e1.push(e?);
        }
        if let Some(e) = others.next() {
            e2.push(e?);
        }
        Ok(())
    };
    let mut n: usize = 0;
    let mut m: usize = 0;
    let mut started = false;
    Box::new(std::iter::from_fn(move || {
        if !started {
            started = true;
            if let Err(e) = grow(&mut e1, &mut e2) {
                return Some(Err(e));
            }
        }
        loop {
            if n > e1.len() + e2.len() {
                return None;
            }
            if m < e2.len() {
                let mut item = vec![e1[n - m].clone()];
                item.extend(e2[m].iter().cloned());
                m += 1;
                return Some(Ok(item));
            }
            n += 1;
            if let Err(e) = grow(&mut e1, &mut e2) {
                return Some(Err(e));
            }
            // range(n - len(elems1) + 1, len(elems2))
            m = (n + 1).saturating_sub(e1.len());
        }
    }))
}

/// `itertools.product(*pools)`.
pub(crate) fn product(pools: &[Vec<Int>]) -> Vec<Vec<Int>> {
    let mut out: Vec<Vec<Int>> = vec![vec![]];
    for pool in pools {
        out = out
            .iter()
            .flat_map(|x| {
                pool.iter().map(|y| {
                    let mut x = x.clone();
                    x.push(y.clone());
                    x
                })
            })
            .collect();
    }
    out
}

/// `sqrt_mod_iter(a, p)`.
pub fn sqrt_mod_iter(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<Roots> {
    let p = p.abs();
    let mut v: Vec<Roots> = Vec::new();
    let mut lists: Vec<Vec<Int>> = Vec::new();
    let mut pv = Vec::new();
    for (px, ex) in factors(nt, &p).iter() {
        if px.is_zero() {
            // a % 0
            return Err(NtError::ZeroDivision("integer modulo by zero".into()));
        }
        if !md(a, px).is_zero() {
            let Some(rx) = sqrt_mod_prime_power(nt, a, px, ex)? else {
                return Ok(Box::new(std::iter::empty()));
            };
            lists.push(rx.clone());
            v.push(Box::new(rx.into_iter().map(Ok)));
        } else {
            let Some(rx) = sqrt_mod1(nt, a, px, ex)? else {
                return Ok(Box::new(std::iter::empty()));
            };
            v.push(rx);
        }
        pv.push(px.pow(ex));
    }
    if v.len() == 1 {
        return Ok(v.pop().expect("one"));
    }
    if v.is_empty() {
        // product() gives one empty tuple; the sum over it is 0 % 1
        return Ok(Box::new(std::iter::once(Ok(Int::ZERO))));
    }
    let (mm, e, s) = gf_crt1(&pv)?;
    let combined = move |vx: Vec<Int>| gf_crt2(&vx, &pv, &mm, &e, &s);
    if lists.len() == v.len() {
        return Ok(Box::new(product(&lists).into_iter().map(combined)));
    }
    Ok(Box::new(iproduct(v).map(move |vx| combined(vx?))))
}

/// `_sqrt_mod_prime_power(a, p, k)`.
pub fn sqrt_mod_prime_power(
    nt: &mut NtCtx,
    a: &Int,
    p: &Int,
    k: u64,
) -> NtResult<Option<Vec<Int>>> {
    let pk = p.pow(k);
    let a = md(a, &pk);
    if *p == 2 {
        if md(&a, &int(8)) != 1 {
            return Ok(None);
        }
        if k <= 3 {
            return Ok(Some(steps(int(1), pk, int(2)).collect()));
        }
        let mut r = Int::ONE;
        for nx in 3..k {
            if (&(&(&r * &r) - &a) >> nx).is_odd() {
                r = &r + &(Int::ONE << (nx - 1));
            }
        }
        let h = Int::ONE << (k - 1);
        let rh = &r + &h;
        let mut out = vec![r.clone(), &pk - &r, md(&rh, &pk), md(&-&rh, &pk)];
        out.sort();
        return Ok(Some(out));
    }
    if jacobi(&a, p)? != 1 {
        return Ok(None);
    }
    let mut res = if md(p, &int(4)) == 3 {
        pw(&a, &(&(p + 1) >> 2), p)
    } else if md(p, &int(8)) == 5 {
        let res = pw(&a, &(&(p + 3) >> 3), p);
        if md(&(&res * &res), p) == md(&a, p) {
            res
        } else {
            md(&(&res * &pw(&int(2), &(&(p - 1) >> 2), p)), p)
        }
    } else {
        sqrt_mod_tonelli_shanks(nt, &a, p)?
    };
    if k > 1 {
        let lift = |res: &Int, m: &Int| -> NtResult<Int> {
            let frinv = invert(&(res * 2), m)?;
            Ok(md(&(res - &(&(&(res * res) - &a) * &frinv)), m))
        };
        let mut px = p.clone();
        for _ in 0..k.ilog2() {
            px = &px * &px;
            res = lift(&res, &px)?;
        }
        if !k.is_power_of_two() {
            res = lift(&res, &pk)?;
        }
    }
    let mut out = vec![res.clone(), &pk - &res];
    out.sort();
    Ok(Some(out))
}

/// `_sqrt_mod1(a, p, n)`: the roots for a multiple `a` of `p`.
fn sqrt_mod1(nt: &mut NtCtx, a: &Int, p: &Int, n: u64) -> NtResult<Option<Roots>> {
    let pn = p.pow(n);
    let a = md(a, &pn);
    if a.is_zero() {
        let step = p.pow(n.div_ceil(2));
        return Ok(Some(Box::new(steps(Int::ZERO, pn, step).map(Ok))));
    }
    let (a, r) = remove(&a, p)?;
    if r % 2 == 1 {
        return Ok(None);
    }
    let Some(res) = sqrt_mod_prime_power(nt, &a, p, n - r)? else {
        return Ok(None);
    };
    let (pm, step) = (p.pow(r / 2), p.pow(n - r / 2));
    Ok(Some(Box::new(res.into_iter().flat_map(move |rx| {
        steps(&rx * &pm, pn.clone(), step.clone()).map(Ok)
    }))))
}

/// `is_quad_residue(a, p)`.
pub fn is_quad_residue(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<bool> {
    if *p < 1 {
        return value_err("p must be > 0");
    }
    let mut p = p.clone();
    let mut a = md(a, &p);
    if a < 2 || p < 3 {
        return Ok(true);
    }
    let t = bit_scan1(&p).expect("p > 0");
    if t > 0 {
        let a_ = md(&a, &(Int::ONE << t));
        if let Some(r) = bit_scan1(&a_)
            && (r % 2 == 1 || !(&(&a_ >> r) & &int(6)).is_zero())
        {
            return Ok(false);
        }
        p = &p >> t;
        a = md(&a, &p);
        if a < 2 || p < 3 {
            return Ok(true);
        }
    }
    let j = jacobi(&a, &p)?;
    if j == -1 || isprime(&p) {
        return Ok(j == 1);
    }
    for (px, ex) in factors(nt, &p).iter() {
        if !md(&a, px).is_zero() {
            if jacobi(&a, px)? != 1 {
                return Ok(false);
            }
        } else {
            let a_ = md(&a, &px.pow(ex));
            if a_.is_zero() {
                continue;
            }
            let (a_, r) = remove(&a_, px)?;
            if r % 2 == 1 || jacobi(&a_, px)? != 1 {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// `is_nthpow_residue(a, n, m)`.
pub fn is_nthpow_residue(nt: &mut NtCtx, a: &Int, n: &Int, m: &Int) -> NtResult<bool> {
    if m.is_zero() {
        return Err(NtError::ZeroDivision("integer modulo by zero".into()));
    }
    let a = md(a, m);
    if !m.is_positive() {
        return value_err("m must be > 0");
    }
    if n.is_negative() {
        return value_err("n must be >= 0");
    }
    if n.is_zero() {
        return Ok(!m.is_one() && a.is_one());
    }
    if a.is_zero() || n.is_one() {
        return Ok(true);
    }
    if *n == 2 {
        return is_quad_residue(nt, &a, m);
    }
    for (p, e) in factors(nt, m).iter() {
        if !is_nthpow_residue_prime_power(&a, n, p, e)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// `_is_nthpow_residue_bign_prime_power(a, n, p, k)`.
fn is_nthpow_residue_prime_power(a: &Int, n: &Int, p: &Int, k: u64) -> NtResult<bool> {
    let (mut a, mut k) = (a.clone(), k);
    while md(&a, p).is_zero() {
        a = md(&a, &p.pow(k));
        if a.is_zero() {
            return Ok(true);
        }
        let (rest, mu) = remove(&a, p)?;
        a = rest;
        if !md(&int(mu), n).is_zero() {
            return Ok(false);
        }
        k -= mu;
    }
    if *p != 2 {
        let f = &p.pow(k - 1) * &(p - 1);
        return Ok(pw(&a, &f.div_exact(&f.gcd(n)), &p.pow(k)).is_one());
    }
    if n.is_odd() {
        return Ok(true);
    }
    let c = (bit_scan1(n).expect("n > 0") + 2).min(k);
    // pow(2, 0) is 1 and a % 1 is 0
    Ok(md(&a, &(Int::ONE << c)).is_one())
}

/// `_nthroot_mod1(s, q, p, all_roots=True)`.
pub fn nthroot_mod1(nt: &mut NtCtx, s: &Int, q: &Int, p: &Int) -> NtResult<Vec<Int>> {
    let g = primitive_root_prime_iter(nt, p).next().expect("one root");
    let p1 = p - 1;
    let mut r = s.clone();
    for (qx, ex) in factors(nt, q).iter() {
        let mut f = fd(&p1, &qx.pow(ex))?;
        while md(&f, qx).is_zero() {
            f = fd(&f, qx)?;
        }
        let z = &f * &invert(&-&f, qx)?;
        let x = fd(&(&z + 1), qx)?;
        let mut t = discrete_log(nt, p, &pw(&r, &f, p), &pw(&g, &(&f * qx), p), None, None)?;
        for _ in 0..ex {
            let turn = pw(&g, &md(&-(&z * &t), &p1), p);
            r = md(&(&pw(&r, &x, p) * &turn), p);
            t = fd(&t, qx)?;
        }
    }
    let mut res = vec![r.clone()];
    let h = pw(&g, &fd(&p1, q)?, p);
    let mut hx = r;
    for _ in range(&(q - 1)) {
        hx = md(&(&hx * &h), p);
        res.push(hx.clone());
    }
    res.sort();
    Ok(res)
}

/// `_nthroot_mod_prime_power(a, n, p, k)`.
pub fn nthroot_mod_prime_power(
    nt: &mut NtCtx,
    a: &Int,
    n: &Int,
    p: &Int,
    k: u64,
) -> NtResult<Vec<Int>> {
    if !is_nthpow_residue_prime_power(a, n, p, k)? {
        return Ok(vec![]);
    }
    let mut a_mod_p = md(a, p);
    let p1 = p - 1;
    let base_roots = if a_mod_p.is_zero() {
        vec![Int::ZERO]
    } else if md(&p1, n).is_zero() {
        nthroot_mod1(nt, &a_mod_p, n, p)?
    } else {
        // the roots of x**n - a and x**(p-1) - 1: those of x**gcd - c
        let (mut pa, mut pb) = (n.clone(), p1);
        let mut b = Int::ONE;
        if pa < pb {
            std::mem::swap(&mut a_mod_p, &mut b);
            std::mem::swap(&mut pa, &mut pb);
        }
        while !pb.is_zero() {
            let (q, pc) = pa.div_mod(&pb).expect("pb != 0");
            let c = md(&(&pow_mod(&b, &-&q, p)? * &a_mod_p), p);
            (pa, pb) = (pb, pc);
            (a_mod_p, b) = (b, c);
        }
        if pa.is_one() {
            vec![a_mod_p]
        } else if pa == 2 {
            sqrt_mod_all(nt, &a_mod_p, p)?
        } else {
            nthroot_mod1(nt, &a_mod_p, &pa, p)?
        }
    };
    if k == 1 {
        return Ok(base_roots);
    }
    let a = md(a, &p.pow(k));
    let mut tot = BTreeSet::new();
    for mut root in base_roots {
        let diff = md(&(&pw(&root, &(n - 1), p) * n), p);
        let mut new_base = p.clone();
        if !diff.is_zero() {
            let m_inv = invert(&diff, p)?;
            for _ in 1..k {
                new_base = &new_base * p;
                let tmp = &(&pw(&root, n, &new_base) - &a) * &m_inv;
                root = md(&(&root - &tmp), &new_base);
            }
            tot.insert(root);
        } else {
            let mut in_base = BTreeSet::from([root]);
            for _ in 1..k {
                let step = new_base.clone();
                new_base = &new_base * p;
                let target = md(&a, &new_base);
                let mut new_roots = BTreeSet::new();
                for r in in_base {
                    if pw(&r, n, &new_base) != target {
                        continue;
                    }
                    let mut r = r;
                    while new_roots.insert(r.clone()) {
                        r = md(&(&r + &step), &new_base);
                    }
                }
                in_base = new_roots;
            }
            tot.extend(in_base);
        }
    }
    Ok(tot.into_iter().collect())
}

/// `nthroot_mod(a, n, p, all_roots=True)`; without `all_roots` SymPy gives
/// the first of these (`sqrt_mod` for `n == 2`).
pub fn nthroot_mod_all(nt: &mut NtCtx, a: &Int, n: &Int, p: &Int) -> NtResult<Vec<Int>> {
    if p.is_zero() {
        return Err(NtError::ZeroDivision("integer modulo by zero".into()));
    }
    let a = md(a, p);
    if *n < 1 {
        return value_err("n should be positive");
    }
    if *p < 1 {
        return value_err("p should be positive");
    }
    if n.is_one() {
        return Ok(vec![a]);
    }
    if *n == 2 {
        return sqrt_mod_all(nt, &a, p);
    }
    let (mut base, mut pp) = (Vec::new(), Vec::new());
    for (q, e) in factors(nt, p).iter() {
        let roots = nthroot_mod_prime_power(nt, &a, n, q, e)?;
        if roots.is_empty() {
            return Ok(vec![]);
        }
        pp.push(q.pow(e));
        base.push(roots);
    }
    let (mm, e, s) = gf_crt1(&pp)?;
    let all: BTreeSet<Int> = product(&base)
        .iter()
        .map(|c| gf_crt2(c, &pp, &mm, &e, &s))
        .collect::<NtResult<_>>()?;
    Ok(all.into_iter().collect())
}

/// `quadratic_residues(p)`.
pub fn quadratic_residues(p: &Int) -> NtResult<Vec<Int>> {
    let mut r = BTreeSet::new();
    for i in range(&(&(p >> 1) + 1)) {
        if p.is_zero() {
            return value_err("pow() 3rd argument cannot be 0");
        }
        rsympy_num::limit::tick();
        r.insert(md(&(&i * &i), p));
    }
    Ok(r.into_iter().collect())
}

fn no_log<T>() -> NtResult<T> {
    value_err("Log does not exist")
}

/// `_discrete_log_trial_mul(n, a, b, order)`.
pub fn discrete_log_trial_mul(n: &Int, a: &Int, b: &Int, order: Option<&Int>) -> NtResult<Int> {
    let (a, b) = (md(a, n), md(b, n));
    let mut x = Int::ONE;
    for i in range(order.unwrap_or(n)) {
        if x == a {
            return Ok(i);
        }
        x = md(&(&x * &b), n);
    }
    no_log()
}

/// `_discrete_log_shanks_steps(n, a, b, order)`.
pub fn discrete_log_shanks_steps(
    nt: &mut NtCtx,
    n: &Int,
    a: &Int,
    b: &Int,
    order: Option<&Int>,
) -> NtResult<Int> {
    let (a, b) = (md(a, n), md(b, n));
    let order = match order {
        Some(o) => o.clone(),
        None => n_order(nt, &b, n)?,
    };
    let m = &isqrt(&order) + 1;
    let mut table: HashMap<Int, Int> = HashMap::default();
    let mut x = Int::ONE;
    for i in range(&m) {
        table.insert(x.clone(), i);
        x = md(&(&x * &b), n);
    }
    let z = pow_mod(&b, &-&m, n)?;
    let mut x = a;
    for i in range(&m) {
        if let Some(t) = table.get(&x) {
            return Ok(&(&i * &m) + t);
        }
        x = md(&(&x * &z), n);
    }
    no_log()
}

/// `_discrete_log_pollard_rho(n, a, b, order, retries, rseed)`.
pub fn discrete_log_pollard_rho(
    nt: &mut NtCtx,
    n: &Int,
    a: &Int,
    b: &Int,
    order: Option<&Int>,
    retries: u64,
    rseed: Option<&Int>,
) -> NtResult<Int> {
    let (a, b) = (md(a, n), md(b, n));
    let order = match order {
        Some(o) => o.clone(),
        None => n_order(nt, &b, n)?,
    };
    if let Some(seed) = rseed {
        nt.rng.seed(seed);
    }
    let three = int(3);
    let mo = |x: Int| md(&x, &order);
    // the walk x = b**aa * a**ba
    let step = |(x, aa, ba): &(Int, Int, Int)| {
        let c = md(x, &three);
        if c.is_zero() {
            (md(&(&a * x), n), aa.clone(), mo(ba + 1))
        } else if c.is_one() {
            (md(&(x * x), n), mo(aa + aa), mo(ba + ba))
        } else {
            (md(&(&b * x), n), mo(aa + 1), ba.clone())
        }
    };
    let last = &order - 1;
    let empty = |_| NtError::Value("empty range for randrange()".into());
    for _ in 0..retries {
        let aa = nt.rng.randint(&Int::ONE, &last).map_err(empty)?;
        let ba = nt.rng.randint(&Int::ONE, &last).map_err(empty)?;
        let xa = md(&(&pw(&b, &aa, n) * &pw(&a, &ba, n)), n);
        let mut slow = (xa, aa, ba);
        let mut fast = step(&slow);
        for _ in range(&order) {
            slow = step(&slow);
            fast = step(&step(&fast));
            if slow.0 == fast.0 {
                let r = mo(&slow.2 - &fast.2);
                if let Ok(inv) = invert(&r, &order) {
                    let e = mo(&inv * &(&fast.1 - &slow.1));
                    if pw(&b, &e, n) == a {
                        return Ok(e);
                    }
                }
                break;
            }
        }
    }
    value_err("Pollard's Rho failed to find logarithm")
}

/// `_discrete_log_is_smooth(n, factorbase)`.
fn is_smooth(n: &Int, factorbase: &[Int]) -> Option<Vec<Int>> {
    let mut n = n.clone();
    if n.is_zero() {
        return None; // (SymPy would not return)
    }
    let mut out = Vec::with_capacity(factorbase.len() + 1);
    for p in factorbase {
        let (rest, e) = remove(&n, p).expect("p > 1");
        n = rest;
        out.push(int(e));
    }
    n.is_one().then_some(out)
}

/// `_discrete_log_index_calculus(n, a, b, order, rseed)`.
pub fn discrete_log_index_calculus(
    nt: &mut NtCtx,
    n: &Int,
    a: &Int,
    b: &Int,
    order: &Int,
    rseed: Option<&Int>,
) -> NtResult<Int> {
    if let Some(seed) = rseed {
        nt.rng.seed(seed);
    }
    let (a, b) = (md(a, n), md(b, n));
    let failed = || value_err("Index Calculus failed");
    let ln = ln_int(n);
    let bound = (0.5 * (ln * ln.ln()).sqrt() * (1.0 + 1.0 / ln.ln())).exp() as i64;
    let max = 5 * bound * bound;
    let base = primerange(&int(2), &int(bound));
    let lf = base.len();
    let mo = |x: Int| md(&x, order);
    let mut abx = a.clone();
    let mut relationa = None;
    for x in range(order) {
        if abx.is_one() {
            return Ok(mo(order - &x));
        }
        if let Some(r) = is_smooth(&abx, &base)
            && lf > 0
        {
            let mut r: Vec<Int> = r.into_iter().map(mo).collect();
            r.push(x);
            relationa = Some(r);
            break;
        }
        abx = md(&(&abx * &b), n);
    }
    let Some(mut relationa) = relationa else {
        return failed();
    };
    let mut relations: Vec<Option<Vec<Int>>> = vec![None; lf];
    let (mut k, mut kk) = (1, 0);
    while k < 3 * lf && kk < max {
        let x = nt.rng.randint(&Int::ONE, &(order - 1)).expect("order > 1");
        let Some(mut relation) = is_smooth(&pw(&b, &x, n), &base) else {
            kk += 1;
            continue;
        };
        k += 1;
        kk = 0;
        relation.push(x);
        let mut index = lf;
        for i in 0..lf {
            let ri = mo(relation[i].clone());
            match &relations[i] {
                Some(row) if ri.is_positive() => {
                    for j in 0..=lf {
                        relation[j] = mo(&relation[j] - &(&ri * &row[j]));
                    }
                }
                _ => relation[i] = ri,
            }
            if relation[i].is_positive() && index == lf {
                index = i;
            }
        }
        if index == lf || relations[index].is_some() {
            continue;
        }
        let rinv = pow_mod(&relation[index], &Int::NEG_ONE, order)?;
        for r in &mut relation[index..] {
            *r = mo(&rinv * &*r);
        }
        relations[index] = Some(relation);
        let mut done = true;
        for i in 0..lf {
            if relationa[i].is_positive()
                && let Some(row) = &relations[i]
            {
                let rbi = relationa[i].clone();
                for j in 0..=lf {
                    relationa[j] = mo(&relationa[j] - &(&rbi * &row[j]));
                }
            }
            if relationa[i].is_positive() {
                done = false;
                break;
            }
        }
        if done {
            let x = mo(order - &relationa[lf]);
            if pw(&b, &x, n) == a {
                return Ok(x);
            }
            return failed();
        }
    }
    failed()
}

/// `_discrete_log_pohlig_hellman(n, a, b, order, order_factors)`.
pub fn discrete_log_pohlig_hellman(
    nt: &mut NtCtx,
    n: &Int,
    a: &Int,
    b: &Int,
    order: Option<&Int>,
    order_factors: Option<Factors>,
) -> NtResult<Int> {
    let (a, b) = (md(a, n), md(b, n));
    let order = match order {
        Some(o) => o.clone(),
        None => n_order(nt, &b, n)?,
    };
    let fs = match order_factors {
        Some(f) => f,
        None => factors(nt, &order),
    };
    let mut l = Vec::new();
    let mut m = Vec::new();
    for (pi, ri) in fs.iter() {
        let mut li = Int::ZERO;
        for j in 0..ri {
            let left = &a * &pow_mod(&b, &-&li, n)?;
            let aj = pw(&left, &fd(&order, &pi.pow(j + 1))?, n);
            let bj = pw(&b, &fd(&order, pi)?, n);
            let cj = discrete_log(nt, n, &aj, &bj, Some(pi), Some(true))?;
            li = &li + &(&cj * &pi.pow(j));
        }
        l.push(li);
        m.push(pi.pow(ri));
    }
    match crt(&m, &l, false, true)? {
        Some((d, _)) => Ok(d),
        None => value_err("no solution"),
    }
}

/// `discrete_log(n, a, b, order, prime_order)`.
pub fn discrete_log(
    nt: &mut NtCtx,
    n: &Int,
    a: &Int,
    b: &Int,
    order: Option<&Int>,
    prime_order: Option<bool>,
) -> NtResult<Int> {
    if *n < 1 {
        return value_err("n should be positive");
    }
    if n.is_one() {
        return Ok(Int::ZERO);
    }
    let mut order_factors = None;
    let order = match order {
        Some(o) => o.clone(),
        None => {
            let mut fs = Factors::new();
            for (px, kx) in factors(nt, n).iter() {
                if kx > 1 {
                    fs.set(px.clone(), fs.get(px).unwrap_or(0) + kx - 1);
                }
                for (py, ky) in factors(nt, &(px - 1)).iter() {
                    fs.set(py.clone(), fs.get(py).unwrap_or(0) + ky);
                }
            }
            let mut order = fs.iter().fold(Int::ONE, |o, (p, k)| &o * &p.pow(k));
            let mut left = Factors::new();
            for (p, e) in fs.iter() {
                let mut i = 0;
                while i < e && pw(b, &fd(&order, p)?, n).is_one() {
                    order = fd(&order, p)?;
                    i += 1;
                }
                if i < e {
                    left.set(p.clone(), e - i);
                }
            }
            order_factors = Some(left);
            order
        }
    };
    let prime = prime_order.unwrap_or_else(|| isprime(&order));
    if order < 1000 {
        return discrete_log_trial_mul(n, a, b, Some(&order));
    }
    if prime {
        let ln = ln_int(n);
        if 4.0 * (ln * ln.ln()).sqrt() < ln_int(&order) - 10.0 {
            return discrete_log_index_calculus(nt, n, a, b, &order, None);
        }
        if order < 1_000_000_000_000 {
            return discrete_log_shanks_steps(nt, n, a, b, Some(&order));
        }
        return discrete_log_pollard_rho(nt, n, a, b, Some(&order), 10, None);
    }
    discrete_log_pohlig_hellman(nt, n, a, b, Some(&order), order_factors)
}

/// `quadratic_congruence(a, b, c, n)`.
pub fn quadratic_congruence(
    nt: &mut NtCtx,
    a: &Int,
    b: &Int,
    c: &Int,
    n: &Int,
) -> NtResult<Vec<Typed>> {
    if *n <= 1 {
        return value_err("n should be an integer greater than 1");
    }
    let (a, mut b, mut c) = (md(a, n), md(b, n), md(c, n));
    if a.is_zero() {
        return linear_congruence(&b, &-c, n);
    }
    let plain = |v: Vec<Int>| v.into_iter().map(|x| (x, false)).collect();
    if *n == 2 {
        let mut roots = Vec::new();
        if c.is_zero() {
            roots.push(Int::ZERO);
        }
        if (&b + &c).is_odd() {
            roots.push(Int::ONE);
        }
        return Ok(plain(roots));
    }
    if (&a * 2).gcd(n).is_one() {
        let inv_a = invert(&a, n)?;
        b = &b * &inv_a;
        c = &c * &inv_a;
        if b.is_odd() {
            b = &b + n;
        }
        b = &b >> 1;
        let mut out = sqrt_mod_iter(nt, &(&(&b * &b) - &c), n)?
            .map(|i| Ok(md(&(&i? - &b), n)))
            .collect::<NtResult<Vec<Int>>>()?;
        out.sort();
        return Ok(plain(out));
    }
    let mut res = BTreeMap::new();
    let square = &(&b * &b) - &(&(&a * &c) * 4);
    let two_a = &a * 2;
    for i in sqrt_mod_iter(nt, &square, &(&(&a * n) * 4))? {
        let (q, rem) = (&i? - &b).div_mod(&two_a).expect("a > 0");
        if rem.is_zero() {
            res.insert(md(&q, n), ());
        }
    }
    Ok(plain(res.into_keys().collect()))
}

/// `polynomial_congruence(expr, m)` for the coefficients of `expr`, highest
/// first.
pub fn polynomial_congruence(nt: &mut NtCtx, coeffs: &[Int], m: &Int) -> NtResult<Vec<Typed>> {
    if m.is_zero() {
        return Err(NtError::ZeroDivision("integer modulo by zero".into()));
    }
    let c: Vec<Int> = coeffs.iter().map(|x| md(x, m)).collect();
    match c.as_slice() {
        [a, b, c] => return quadratic_congruence(nt, a, b, c, m),
        [b, c] => return quadratic_congruence(nt, &Int::ZERO, b, c, m),
        _ => {}
    }
    let last = c.last().expect("a coefficient");
    if c[0].is_one() && last + 1 == c.iter().cloned().sum::<Int>() {
        let roots = nthroot_mod_all(nt, &-last, &int(c.len() - 1), m)?;
        return Ok(roots.into_iter().map(|x| (x, false)).collect());
    }
    gf_csolve(nt, &c, m)
}
