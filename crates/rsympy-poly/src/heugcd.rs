//! The heuristic gcd over ZZ without nested lists: `dup_zz_heu_gcd` for
//! coefficients in machine words, as long as the evaluation points fit a
//! word, and `dmp_zz_heu_gcd` for lists of terms.

use dashu_int::UBig;
use dashu_int::ops::Gcd;
use rsympy_num::Int;
use rsympy_num::limbs::{of_words, words_of};

use crate::densebasic::Terms as Dict;
use crate::divide::zz_exact;
use crate::el::{Dup, El};
use crate::error::{Kind, raise};
use crate::euclidtools::{Cofactors, HEU_GCD_MAX, heu_next, heu_start};
use crate::kernels::{extent, steps};
use crate::monomials::Monom;
use crate::resultant::surely_coprime;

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
        rsympy_num::limit::tick();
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
    (of_words(v), negative)
}

/// `gcd_interpolate`: the polynomial with coefficients of at most `x/2`
/// that has the value `h`, or `-h`, at `x`.
fn interpolate(h: &UBig, negative: bool, x: u64) -> Vec<i64> {
    // (x/2 itself stays positive)
    let half = if negative { x.div_ceil(2) - 1 } else { x / 2 };
    let mut h = words_of(h).into_owned();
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

// ----- several variables -----

/// The terms from the leading one down. A place is the sum of the exponents
/// times the steps of their generators.
type Terms = Vec<(u32, Int)>;

type Three = (Terms, Terms, Terms);

/// Why there is no gcd.
enum Not {
    /// SymPy gives up as well.
    Lucky,
    /// This is nothing for lists of terms.
    Mine,
}

fn content_of(f: &Terms, start: Int) -> Int {
    let mut d = start;
    for (_, c) in f {
        if d.is_one() {
            break;
        }
        d = d.gcd(c);
    }
    d
}

fn over(f: &mut Terms, d: &Int) {
    if !d.is_one() {
        f.iter_mut().for_each(|t| t.1 = t.1.div_exact(d));
    }
}

fn negate(mut f: Terms) -> Terms {
    f.iter_mut().for_each(|t| t.1 = -&t.1);
    f
}

/// `f` with `x` for its first generator.
fn at_first(f: &Terms, step: u32, x: &Int) -> Terms {
    let mut sums = vec![Int::ZERO; step as usize];
    let mut e = f[0].0 / step;
    let raise = |sums: &mut Vec<Int>, by: u32| {
        let x = if by == 1 {
            x.clone()
        } else {
            x.pow(u64::from(by))
        };
        sums.iter_mut()
            .filter(|c| !c.is_zero())
            .for_each(|c| *c = &*c * &x);
    };
    for (at, c) in f {
        if at / step != e {
            raise(&mut sums, e - at / step);
            e = at / step;
        }
        sums[(at % step) as usize].add_in_place(c);
    }
    if e > 0 {
        raise(&mut sums, e);
    }
    let sums = (0..step).zip(sums).rev();
    sums.filter(|(_, c)| !c.is_zero()).collect()
}

/// `gcd_interpolate` of `euclidtools`, where the new generator counts
/// `step`; `signed` makes the leading coefficient positive. With `rising`
/// the lowest power comes first, as in a dict of SymPy.
fn from_value(h: Terms, x: &Int, step: u32, signed: bool, rising: bool) -> Terms {
    let half = x.floor_div(&Int::from(2)).expect("not 0");
    let mut out = Terms::new();
    let mut h = h;
    let mut e = 0;
    let mut starts = vec![];
    while !h.is_empty() {
        starts.push(out.len());
        for (at, c) in &mut h {
            let (mut q, mut r) = c.div_mod(x).expect("not 0");
            if r > half {
                r = r - x;
                q = q + Int::ONE;
            }
            if !r.is_zero() {
                out.push((e * step + *at, r));
            }
            *c = q;
        }
        h.retain(|t| !t.1.is_zero());
        e += 1;
    }
    let lead = out.iter().max_by_key(|t| t.0);
    if signed && lead.is_some_and(|t| t.1.is_negative()) {
        out = negate(out);
    }
    if rising {
        return out;
    }
    // the highest power of the new generator first
    let mut all = Terms::with_capacity(out.len());
    for s in starts.into_iter().rev() {
        all.extend(out.drain(s..));
    }
    all
}

/// The nested lists for the generators with these steps.
fn list_of(f: &Terms, step: &[u32]) -> Vec<El> {
    let mut terms = f.iter().map(|(i, c)| (*i, El::Int(c.clone()))).peekable();
    crate::divide::lists(&mut terms, step, 0, &El::Int(Int::ZERO))
}

fn terms_of(f: &[El], step: &[u32]) -> Terms {
    let mut out = (Vec::new(), Vec::new());
    crate::kernels::collect(f, step, 0, &mut out);
    let c = out.1.into_iter().map(|c| c.as_int().clone());
    out.0.into_iter().zip(c).collect()
}

/// `dmp_zz_heu_gcd` of polynomials that are not 0, or with `ring` the
/// `heugcd` of `heuristicgcd`, with all terms in the order of its dicts.
fn gcd_of_terms(f: &Terms, g: &Terms, step: &[u32], ring: bool) -> Result<Three, Not> {
    let exact = |f: &Terms, g: &Terms| {
        let mut sorted;
        let g = if ring {
            sorted = g.clone();
            sorted.sort_unstable_by_key(|t| std::cmp::Reverse(t.0));
            &sorted
        } else {
            g
        };
        crate::divide::exact_terms(f, g, step).ok_or(Not::Mine)
    };
    let one = |f: &Terms| f.len() == 1 && f[0].0 == 0 && f[0].1.is_one();
    let last = step.len() == 1;
    let first = |f: &Terms| f[0].0 / step[0];
    if !last && !ring {
        if one(f) || one(g) {
            return Ok((vec![(0, Int::ONE)], f.clone(), g.clone()));
        }
        if first(f) == 0 || first(g) == 0 {
            // contents, that is gcds of all coefficients
            let (f, g) = (list_of(f, step), list_of(g, step));
            let (h, a, b) = crate::euclidtools::dmp_zz_heu_gcd(&f, &g, step.len() - 1);
            let back = |f: &Dup| terms_of(f, step);
            return Ok((back(&h), back(&a), back(&b)));
        }
    }
    let (mut f, mut g) = (f.clone(), g.clone());
    let d = content_of(&g, content_of(&f, Int::ZERO));
    over(&mut f, &d);
    over(&mut g, &d);
    if last && !ring && (first(&f) == 0 || first(&g) == 0) {
        return Ok((vec![(0, d)], f, g));
    }
    let up = |mut h: Terms| {
        if !d.is_one() {
            h.iter_mut().for_each(|t| t.1 = &t.1 * &d);
        }
        h
    };
    let norm = |f: &Terms| f.iter().map(|t| t.1.abs()).max().expect("not 0");
    let mut x = heu_start(&norm(&f), &norm(&g), &f[0].1, &g[0].1);
    for _ in 0..HEU_GCD_MAX {
        let (ff, gg) = (at_first(&f, step[0], &x), at_first(&g, step[0], &x));
        if !ff.is_empty() && !gg.is_empty() {
            let (h, cff, cfg) = if last {
                let (a, b) = (&ff[0].1, &gg[0].1);
                let h = a.gcd(b);
                let one = |c: Int| vec![(0, c)];
                (one(h.clone()), one(a.div_exact(&h)), one(b.div_exact(&h)))
            } else {
                gcd_of_terms(&ff, &gg, &step[1..], ring)?
            };
            let mut h = from_value(h, &x, step[0], ring || !last, ring);
            let c = content_of(&h, Int::ZERO);
            over(&mut h, &c);
            if let Some(cff) = exact(&f, &h)?
                && let Some(cfg) = exact(&g, &h)?
            {
                return Ok((up(h), cff, cfg));
            }
            let cff = from_value(cff, &x, step[0], ring || !last, ring);
            if let Some(h) = exact(&f, &cff)?
                && let Some(cfg) = exact(&g, &h)?
            {
                return Ok((up(h), cff, cfg));
            }
            let cfg = from_value(cfg, &x, step[0], ring || !last, ring);
            if let Some(h) = exact(&g, &cfg)?
                && let Some(cff) = exact(&f, &h)?
            {
                return Ok((up(h), cff, cfg));
            }
        }
        x = heu_next(&x);
    }
    Err(Not::Lucky)
}

/// `dmp_zz_heu_gcd(f, g, u, K)` for `u > 0` of polynomials that are not 0;
/// `None` if it needs the plain version.
pub fn gcd_in_all(f: &[El], g: &[El], u: usize) -> Option<Cofactors> {
    let of = (f, g);
    #[cfg(test)]
    if tests::PLAIN.get() {
        return None;
    }
    let mut len = vec![0; u + 1];
    let n = extent(f, u, &mut len) + extent(g, u, &mut len);
    let step = steps(&len)?;
    if len[0] * step[0] as usize > 64 * n + 1024 {
        return None;
    }
    let (f, g) = (terms_of(f, &step), terms_of(g, &step));
    // (only a negative leading coefficient shows which way led to the gcd)
    if f[0].1.is_positive() && g[0].1.is_positive() && surely_coprime(of.0, of.1, u) {
        let d = content_of(&g, content_of(&f, Int::ZERO));
        let part = |mut f: Terms| {
            over(&mut f, &d);
            list_of(&f, &step)
        };
        return Some((list_of(&vec![(0, d.clone())], &step), part(f), part(g)));
    }
    match gcd_of_terms(&f, &g, &step, false) {
        Ok((h, a, b)) => Some((list_of(&h, &step), list_of(&a, &step), list_of(&b, &step))),
        Err(Not::Lucky) => raise(Kind::HeuristicGCDFailed, "no luck"),
        Err(Not::Mine) => None,
    }
}

/// `heugcd(f, g)` in a ring with the order lex, of polynomials that are not
/// 0; `None` if it needs the plain version.
pub fn gcd_in_ring(f: &Dict, g: &Dict) -> Option<[Dict; 3]> {
    #[cfg(test)]
    if tests::PLAIN.get() {
        return None;
    }
    let mut len = vec![0usize; f.keys().next()?.len()];
    for m in f.keys().chain(g.keys()) {
        for (l, &e) in len.iter_mut().zip(m) {
            *l = (*l).max(usize::try_from(e).ok()?.checked_add(1)?);
        }
    }
    let step = steps(&len)?;
    if len[0] * step[0] as usize > 64 * (f.len() + g.len()) + 1024 {
        return None;
    }
    let terms = |f: &Dict| -> Terms {
        let at = |m: &Monom| m.iter().zip(&step).map(|(&e, &s)| e as u32 * s).sum();
        let mut all: Terms = f.iter().map(|(m, c)| (at(m), c.as_int().clone())).collect();
        all.sort_unstable_by_key(|t| std::cmp::Reverse(t.0));
        all
    };
    let dict = |f: Terms| -> Dict {
        let monom = |mut at: u32| -> Monom {
            let e = |s: &u32| {
                let e = at / s;
                at %= s;
                i64::from(e)
            };
            step.iter().map(e).collect()
        };
        f.into_iter()
            .map(|(at, c)| (monom(at), El::Int(c)))
            .collect()
    };
    match gcd_of_terms(&terms(f), &terms(g), &step, true) {
        Ok((h, a, b)) => Some([dict(h), dict(a), dict(b)]),
        Err(Not::Lucky) => raise(Kind::HeuristicGCDFailed, "no luck"),
        Err(Not::Mine) => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::Cell;

    use crate::densearith::{dmp_mul, dup_mul};
    use crate::densebasic::dmp_zero_p;
    use crate::domain::Dom;
    use crate::el::{Name, Obj};
    use crate::error::catch;
    use crate::euclidtools::{dmp_zz_heu_gcd, zz_heu_gcd};
    use crate::kernels::tests::Dice;
    use crate::orderings::Order;
    use crate::rings::{PolyElem, PolyRing, heugcd};

    thread_local! {
        /// Whether the plain version does all the work.
        pub(super) static PLAIN: Cell<bool> = const { Cell::new(false) };
    }

    #[test]
    fn as_with_lists() {
        let k = &Dom::ZZ;
        let mut dice = Dice(0x0dd_ba11_c0de_f00d);
        for round in 0..6000 {
            let u = 1 + round % 3;
            let (len, size) = ([6, 3, 2][u - 1], [1, 3, 8, 30, 70][dice.below(5)]);
            let holes = 2 + dice.below(3);
            let mut one = |n: usize| loop {
                let f = dice.dmp(k, u, n, size, holes);
                if !dmp_zero_p(&f, u) {
                    return f;
                }
            };
            let (f, g, h) = (one(len), one(len), one(len));
            let h = if round % 7 == 0 {
                dmp_mul(&h, &h, u, k)
            } else {
                h
            };
            let (f, g) = (dmp_mul(&f, &h, u, k), dmp_mul(&g, &h, u, k));
            let run = |plain| {
                PLAIN.set(plain);
                let failed = [Kind::HeuristicGCDFailed];
                let r = catch(&failed, || dmp_zz_heu_gcd(&f, &g, u)).ok();
                PLAIN.set(false);
                r
            };
            assert_eq!(run(false), run(true), "{f:?} {g:?}");
        }
    }

    #[test]
    fn in_rings() {
        let mut dice = Dice(0x0dd_ba11_c0de_f00d);
        for round in 0..6000 {
            let n = 1 + round % 3;
            let symbols = ["x", "y", "z"][..n].iter();
            let symbols = symbols.map(|s| Obj::new(Name((*s).to_string())));
            let r = PolyRing::new(symbols.collect(), Dom::ZZ, Order::Lex);
            let (len, size) = ([12, 5, 3][n - 1], [1, 3, 8, 30, 70][dice.below(5)]);
            let holes = 2 + dice.below(3);
            let mut one = || loop {
                let f = r.from_dense(&dice.dmp(&Dom::ZZ, n - 1, len, size, holes));
                if !f.is_zero() {
                    return f;
                }
            };
            let (f, g, h) = (one(), one(), one());
            let h = if round % 7 == 0 { h.square() } else { h };
            let (f, g) = (f.mul(&h), g.mul(&h));
            let run = |plain| {
                PLAIN.set(plain);
                let r = catch(&[Kind::HeuristicGCDFailed], || heugcd(&f, &g)).ok();
                PLAIN.set(false);
                let list = |f: PolyElem| f.d.into_iter().collect::<Vec<_>>();
                r.map(|(h, a, b)| [list(h), list(a), list(b)])
            };
            assert_eq!(run(false), run(true), "{f:?} {g:?}");
        }
    }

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
