//! Port of the square roots in `sympy.ntheory.residue_ntheory`
//! (`sqrt_mod`, `sqrt_mod_iter`), with the pieces of `ntheory.modular`,
//! `polys.galoistools` and `utilities.iterables` they use.
//!
//! The order in which `sqrt_mod_iter` gives the roots decides which root
//! `sqrt_mod` returns, so it is SymPy's.

use rsympy_num::Int;

use crate::external::{NtError, NtResult, bit_scan1, gcdext, invert, jacobi, md, remove};
use crate::factor::{FactorOpts, NtCtx, factorint};

type Roots = Box<dyn Iterator<Item = Int>>;

fn pow_mod(b: &Int, e: &Int, m: &Int) -> Int {
    b.pow_mod(e, m).expect("modulus is nonzero")
}

fn half(x: &Int) -> Int {
    x.floor_div(&Int::from(2)).expect("2 is nonzero")
}

/// `_sqrt_mod_tonelli_shanks(a, p)`: a root of `x**2 = a (mod p)` for a
/// prime `p % 8 == 1` and a quadratic residue `a`.
fn sqrt_mod_tonelli_shanks(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<Int> {
    let one = Int::ONE;
    let p1 = p - &one;
    let s = bit_scan1(&p1).expect("p > 1");
    let t = &p1 >> s;
    // find a non-quadratic residue
    let d = if md(p, &Int::from(12)) == 5 {
        Int::from(3)
    } else if [2, 3].contains(&md(p, &Int::from(5)).as_i64().expect("small")) {
        Int::from(5)
    } else {
        loop {
            let d = nt
                .rng
                .randint(&Int::from(6), &p1)
                .map_err(|_| NtError::Value("empty range".into()))?;
            if jacobi(&d, p)? == -1 {
                break d;
            }
        }
    };
    let big_a = pow_mod(a, &t, p);
    let big_d = pow_mod(&d, &t, p);
    let mut m = Int::ZERO;
    for i in 0..s {
        let adm = md(&(&big_a * &pow_mod(&big_d, &m, p)), p);
        let adm = pow_mod(&adm, &(&one << (s - 1 - i)), p);
        if md(&adm, p) == p1 {
            m = &m + &(&one << i);
        }
    }
    let x = &pow_mod(a, &half(&(&t + &one)), p) * &pow_mod(&big_d, &half(&m), p);
    Ok(md(&x, p))
}

/// `_sqrt_mod_prime_power(a, p, k)`: the roots of `x**2 = a (mod p**k)`
/// for `a` prime to `p`, sorted; None if there are none.
fn sqrt_mod_prime_power(nt: &mut NtCtx, a: &Int, p: &Int, k: u64) -> NtResult<Option<Vec<Int>>> {
    let pk = p.pow(k);
    let a = md(a, &pk);
    let one = Int::ONE;
    if *p == 2 {
        if md(&a, &Int::from(8)) != 1 {
            return Ok(None);
        }
        if k <= 3 {
            let pk = pk.as_i64().expect("at most 8");
            return Ok(Some((1..pk).step_by(2).map(Int::from).collect()));
        }
        let mut r = Int::ONE;
        for nx in 3..k {
            if (&(&(&r * &r) - &a) >> nx).is_odd() {
                r = &r + &(&one << (nx - 1));
            }
        }
        let h = &one << (k - 1);
        let rh = &r + &h;
        let mut v = vec![r.clone(), &pk - &r, md(&rh, &pk), md(&-&rh, &pk)];
        v.sort();
        return Ok(Some(v));
    }
    // If the Legendre symbol (a/p) is not 1, no solution exists.
    if jacobi(&a, p)? != 1 {
        return Ok(None);
    }
    let mut res = if md(p, &Int::from(4)) == 3 {
        pow_mod(&a, &(&(p + &one) >> 2), p)
    } else if md(p, &Int::from(8)) == 5 {
        let res = pow_mod(&a, &(&(p + &Int::from(3)) >> 3), p);
        if pow_mod(&res, &Int::from(2), p) != md(&a, p) {
            md(&(&res * &pow_mod(&Int::from(2), &(&(p - &one) >> 2), p)), p)
        } else {
            res
        }
    } else {
        sqrt_mod_tonelli_shanks(nt, &a, p)?
    };
    if k > 1 {
        let mut step = |px: &Int| -> NtResult<()> {
            let frinv = invert(&(&res * &Int::from(2)), px)?;
            res = md(&(&res - &(&(&(&res * &res) - &a) * &frinv)), px);
            Ok(())
        };
        let mut px = p.clone();
        for _ in 0..k.ilog2() {
            px = &px * &px;
            step(&px)?;
        }
        if !k.is_power_of_two() {
            step(&pk)?;
        }
    }
    let mut v = vec![res.clone(), &pk - &res];
    v.sort();
    Ok(Some(v))
}

/// `range(start, stop, step)` for a positive step.
fn range(start: Int, stop: Int, step: Int) -> impl Iterator<Item = Int> {
    let mut x = start;
    std::iter::from_fn(move || {
        (x < stop).then(|| {
            let next = &x + &step;
            std::mem::replace(&mut x, next)
        })
    })
}

/// `_sqrt_mod1(a, p, n)`: the roots of `x**2 = a (mod p**n)` for
/// `a % p == 0`.
fn sqrt_mod1(nt: &mut NtCtx, a: &Int, p: &Int, n: u64) -> NtResult<Option<Roots>> {
    let pn = p.pow(n);
    let a = md(a, &pn);
    if a.is_zero() {
        // case gcd(a, p**k) = p**n
        return Ok(Some(Box::new(range(Int::ZERO, pn, p.pow(n.div_ceil(2))))));
    }
    // case gcd(a, p**k) = p**r, r < n
    let (a, r) = remove(&a, p)?;
    if r % 2 == 1 {
        return Ok(None);
    }
    let Some(res) = sqrt_mod_prime_power(nt, &a, p, n - r)? else {
        return Ok(None);
    };
    let m = r / 2;
    let (pm, step) = (p.pow(m), p.pow(n - m));
    Ok(Some(Box::new(res.into_iter().flat_map(move |rx| {
        range(&rx * &pm, pn.clone(), step.clone())
    }))))
}

/// `itertools.product(*v)`.
fn product(v: Vec<Vec<Int>>) -> Box<dyn Iterator<Item = Vec<Int>>> {
    if v.iter().any(Vec::is_empty) {
        return Box::new(std::iter::empty());
    }
    let mut at = Some(vec![0; v.len()]);
    Box::new(std::iter::from_fn(move || {
        let now = at.take()?;
        let item = now.iter().zip(&v).map(|(i, x)| x[*i].clone()).collect();
        let mut next = now;
        for i in (0..v.len()).rev() {
            next[i] += 1;
            if next[i] < v[i].len() {
                at = Some(next);
                break;
            }
            next[i] = 0;
        }
        Some(item)
    }))
}

/// `_iproduct2(it1, it2)`: the pairs along the diagonals.
fn iproduct2<A: Clone + 'static, B: Clone + 'static>(
    mut it1: impl Iterator<Item = A> + 'static,
    mut it2: impl Iterator<Item = B> + 'static,
) -> impl Iterator<Item = (A, B)> {
    let mut elems1: Vec<A> = it1.next().into_iter().collect();
    let mut elems2: Vec<B> = it2.next().into_iter().collect();
    let (mut n, mut m) = (0i64, None);
    std::iter::from_fn(move || {
        loop {
            let (l1, l2) = (elems1.len() as i64, elems2.len() as i64);
            if n > l1 + l2 {
                return None;
            }
            // for m in range(n-len(elems1)+1, len(elems2))
            let at = m.unwrap_or(n - l1 + 1);
            if at < l2 {
                m = Some(at + 1);
                let pick = |i: i64, l: i64| (if i < 0 { i + l } else { i }) as usize;
                return Some((
                    elems1[pick(n - at, l1)].clone(),
                    elems2[pick(at, l2)].clone(),
                ));
            }
            n += 1;
            m = None;
            elems1.extend(it1.next());
            elems2.extend(it2.next());
        }
    })
}

/// `iproduct(*v)`.
fn iproduct(mut v: Vec<Roots>) -> Box<dyn Iterator<Item = Vec<Int>>> {
    match v.len() {
        0 => Box::new(std::iter::once(vec![])),
        1 => Box::new(v.remove(0).map(|x| vec![x])),
        _ => {
            let first = v.remove(0);
            Box::new(iproduct2(first, iproduct(v)).map(|(a, mut rest)| {
                rest.insert(0, a);
                rest
            }))
        }
    }
}

/// `sqrt_mod_iter(a, p)`: the roots of `x**2 = a (mod p)`, in SymPy's order.
pub fn sqrt_mod_iter(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<Roots> {
    let p = p.abs();
    let none = || -> NtResult<Roots> { Ok(Box::new(std::iter::empty())) };
    let mut v: Vec<Roots> = vec![];
    let mut pv = vec![];
    let mut infinite = false;
    let factors = factorint(nt, &p, &FactorOpts::default());
    for (px, ex) in factors.iter() {
        let rem = a
            .py_mod(px)
            .map_err(|_| NtError::ZeroDivision("integer modulo by zero".into()))?;
        let rx: Option<Roots> = if !rem.is_zero() {
            // (-1 and 1, for a modulus without prime factors, never reach here)
            sqrt_mod_prime_power(nt, a, px, ex)?.map(|r| Box::new(r.into_iter()) as Roots)
        } else {
            infinite = true;
            sqrt_mod1(nt, a, px, ex)?
        };
        let Some(rx) = rx else { return none() };
        v.push(rx);
        pv.push(px.pow(ex));
    }
    if v.len() == 1 {
        return Ok(v.remove(0));
    }
    // mm, e, s = gf_crt1(pv, ZZ)
    let mm = pv.iter().fold(Int::ONE, |a, b| &a * b);
    let e: Vec<Int> = pv.iter().map(|m| mm.div_exact(m)).collect();
    let s: Vec<Int> = e
        .iter()
        .zip(&pv)
        .map(|(e, m)| md(&gcdext(e, m).1, m))
        .collect();
    let items = if infinite {
        iproduct(v)
    } else {
        product(v.into_iter().map(Iterator::collect).collect())
    };
    Ok(Box::new(items.map(move |vx| {
        // gf_crt2(vx, pv, mm, e, s, ZZ)
        let mut sum = Int::ZERO;
        for (((u, m), e), s) in vx.iter().zip(&pv).zip(&e).zip(&s) {
            sum = &sum + &(e * &md(&(u * s), m));
        }
        md(&sum, &mm)
    })))
}

/// `sqrt_mod(a, p)`: a root of `x**2 = a (mod p)` that is at most `p // 2`,
/// or None.
pub fn sqrt_mod(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<Option<Int>> {
    let p = p.abs();
    let halfp = half(&p);
    let mut x = None;
    for r in sqrt_mod_iter(nt, a, &p)? {
        match r.cmp(&halfp) {
            std::cmp::Ordering::Less => return Ok(Some(r)),
            std::cmp::Ordering::Greater => return Ok(Some(&p - &r)),
            std::cmp::Ordering::Equal => x = Some(r),
        }
    }
    Ok(x)
}

/// `sqrt_mod(a, p, all_roots=True)`: every root, sorted.
pub fn sqrt_mod_all(nt: &mut NtCtx, a: &Int, p: &Int) -> NtResult<Vec<Int>> {
    let mut v: Vec<Int> = sqrt_mod_iter(nt, a, p)?.collect();
    v.sort();
    Ok(v)
}

/// `symmetric_residue(a, m)` (`sympy.ntheory.modular`).
pub fn symmetric_residue(a: &Int, m: &Int) -> Int {
    if *a <= half(m) { a.clone() } else { a - m }
}
