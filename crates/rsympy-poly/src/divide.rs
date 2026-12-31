//! Division of polynomials over ZZ, QQ and GF(p) in machine numbers.
//!
//! The dividend is one array that is changed in place, from the leading
//! coefficient down. Over ZZ it starts in the narrowest numbers that hold
//! it, and moves to wider ones when a step might overflow. Over QQ it is
//! kept as integers over a common denominator, which grows only by what
//! the leading coefficient of the divisor lacks.

use rsympy_num::{Int, Rational};

use crate::domain::Dom;
use crate::el::{Dmp, Dup, El};
use crate::kernels::{Coeffs, Field, collect, extent, steps};
use crate::wide;

/// The divisor without its leading term: how far below it each term is.
struct Divisor<C> {
    lead: C,
    rest: Vec<(u32, C)>,
}

/// Why a run over the dividend stopped.
#[derive(PartialEq)]
enum Stop {
    /// Everything is divided.
    End,
    /// The next leading term is not divisible.
    Stuck,
    /// The next step needs wider numbers.
    Wide,
}

/// The quotient's terms so far, by place, and the next place to look at.
struct State {
    at: usize,
    /// The first place that belongs to the remainder.
    end: usize,
    quotient: Vec<(u32, Int)>,
}

macro_rules! run_words {
    ($name:ident, $t:ty) => {
        /// Divides in wrapping numbers as long as `bound` allows it: no
        /// coefficient of the dividend is larger.
        fn $name(
            r: &mut [$t],
            g: &Divisor<i64>,
            most: u128,
            bound: &mut u128,
            allowed: impl Fn(usize) -> bool,
            s: &mut State,
        ) -> Stop {
            let lead = <$t>::from(g.lead);
            while s.at < s.end {
                let i = s.at;
                if r[i] != 0 {
                    let c = r[i] / lead;
                    if c * lead != r[i] || !allowed(i) {
                        return Stop::Stuck;
                    }
                    let Some(more) = u128::from(c.unsigned_abs())
                        .checked_mul(most)
                        .and_then(|m| m.checked_add(*bound))
                        .filter(|&m| m <= <$t>::MAX as u128)
                    else {
                        return Stop::Wide;
                    };
                    *bound = more;
                    for &(d, b) in &g.rest {
                        let o = &mut r[i + d as usize];
                        *o -= c * <$t>::from(b);
                    }
                    r[i] = 0;
                    s.quotient.push((i as u32, Int::from(c)));
                }
                s.at += 1;
            }
            Stop::End
        }
    };
}
run_words!(run_i64, i64);
run_words!(run_i128, i128);

fn run_ints(
    r: &mut [Int],
    g: &Divisor<Int>,
    allowed: impl Fn(usize) -> bool,
    s: &mut State,
) -> Stop {
    let one = g.lead.is_one();
    while s.at < s.end {
        let i = s.at;
        if !r[i].is_zero() {
            let c = if one {
                r[i].clone()
            } else {
                let (c, rem) = r[i].div_rem_trunc(&g.lead).expect("not 0");
                if !rem.is_zero() {
                    return Stop::Stuck;
                }
                c
            };
            if !allowed(i) {
                return Stop::Stuck;
            }
            let minus = -&c;
            for (d, b) in &g.rest {
                r[i + *d as usize].add_in_place(&(&minus * b));
            }
            r[i] = Int::ZERO;
            s.quotient.push((i as u32, c));
        }
        s.at += 1;
    }
    Stop::End
}

/// The dividend after a division over ZZ.
enum Rest {
    Word(Vec<i64>),
    Double(Vec<i128>),
    Big(Vec<Int>),
}

impl Rest {
    fn is_zero(&self) -> bool {
        match self {
            Rest::Word(r) => r.iter().all(|&c| c == 0),
            Rest::Double(r) => r.iter().all(|&c| c == 0),
            Rest::Big(r) => r.iter().all(Int::is_zero),
        }
    }

    fn ints(self) -> Vec<Int> {
        match self {
            Rest::Word(r) => r.into_iter().map(Int::from).collect(),
            Rest::Double(r) => r.into_iter().map(Int::from).collect(),
            Rest::Big(r) => r,
        }
    }
}

/// Divides `f` (its terms at the places `at`, of `len`) by `g` until a
/// leading term is not divisible or not `allowed`.
fn over_zz(
    (at, f, len): (&[u32], &Coeffs, usize),
    (below, g): (&[u32], &Coeffs),
    allowed: impl Fn(usize) -> bool + Copy,
    end: usize,
) -> (Vec<(u32, Int)>, Rest, Stop) {
    let mut s = State {
        at: 0,
        end,
        quotient: Vec::new(),
    };
    let mut done = Stop::Wide;
    let mut rest = Rest::Big(vec![]);
    if f.is_small() && g.is_small() {
        let small = Divisor {
            lead: g.small[0],
            rest: below[1..]
                .iter()
                .copied()
                .zip(g.small[1..].iter().copied())
                .collect(),
        };
        let most = 1u128 << g.bits;
        let mut bound = 1u128 << f.bits;
        let mut wide: Vec<i128> = Vec::new();
        if f.bits < 62 {
            let mut r = vec![0i64; len];
            for (&i, &c) in at.iter().zip(&f.small) {
                r[i as usize] = c;
            }
            done = run_i64(&mut r, &small, most, &mut bound, allowed, &mut s);
            if done == Stop::Wide {
                wide = r.into_iter().map(i128::from).collect();
            } else {
                return (s.quotient, Rest::Word(r), done);
            }
        } else {
            wide.resize(len, 0);
            for (&i, &c) in at.iter().zip(&f.small) {
                wide[i as usize] = i128::from(c);
            }
        }
        done = run_i128(&mut wide, &small, most, &mut bound, allowed, &mut s);
        rest = Rest::Double(wide);
    }
    if done != Stop::Wide {
        return (s.quotient, rest, done);
    }
    let mut r = rest.ints();
    if r.is_empty() {
        r = vec![Int::ZERO; len];
        for (&i, c) in at.iter().zip(f.ints()) {
            r[i as usize] = c;
        }
    }
    let mut c = g.ints().into_iter();
    let big = Divisor {
        lead: c.next().expect("not 0"),
        rest: below[1..].iter().copied().zip(c).collect(),
    };
    let done = run_ints(&mut r, &big, allowed, &mut s);
    (s.quotient, Rest::Big(r), done)
}

fn strip(r: impl Iterator<Item = El>) -> Dup {
    let mut r = r.peekable();
    while r.next_if(|c| !c.truthy()).is_some() {}
    r.collect()
}

/// The dense quotient of terms at places counted from its leading one.
fn spread(q: impl Iterator<Item = (u32, El)>, len: usize, zero: &El) -> Dup {
    let mut out: Dup = Vec::new();
    let mut first = 0;
    for (i, c) in q {
        let i = i as usize;
        if out.is_empty() {
            first = i;
            out.reserve_exact(len - i);
        }
        out.resize(i - first, zero.clone());
        out.push(c);
    }
    if !out.is_empty() {
        out.resize(len - first, zero.clone());
    }
    out
}

/// The terms of `f` that are not 0, from the leading one down.
fn terms(f: &[El]) -> (Vec<u32>, Vec<&El>) {
    let term = f.iter().enumerate().filter(|(_, c)| c.truthy());
    term.map(|(i, c)| (i as u32, c)).unzip()
}

/// Over QQ, with integers over a denominator that grows when needed.
fn over_qq(
    at: &[u32],
    f: &Coeffs,
    len: usize,
    below: &[u32],
    g: &Coeffs,
    end: usize,
) -> (Dup, Dup) {
    let mut r = vec![Int::ZERO; len];
    for (&i, c) in at.iter().zip(f.ints()) {
        r[i as usize] = c;
    }
    let b = g.ints();
    let content = b
        .iter()
        .fold(Int::ZERO, |d, c| if d.is_one() { d } else { d.gcd(c) });
    let content = if b[0].is_negative() {
        -content
    } else {
        content
    };
    let b: Vec<Int> = b.iter().map(|c| c.div_exact(&content)).collect();
    // f = (q*g + r)*den/f.den, for the integers here
    let (lead, mut den, mut upto) = (&b[0], Int::ONE, 0);
    let mut q: Vec<(u32, El)> = Vec::new();
    let span = *below.last().expect("the leading term") as usize;
    for i in 0..end {
        if r[i].is_zero() {
            continue;
        }
        let d = r[i].gcd(lead);
        let (m, s) = (lead.div_exact(&d), -r[i].div_exact(&d));
        let to = (i + span).min(len - 1);
        if upto <= i {
            upto = i;
        }
        if !den.is_one() {
            for c in &mut r[upto + 1..=to.max(upto)] {
                *c = &*c * &den;
            }
        }
        upto = to.max(upto);
        if !m.is_one() {
            for c in &mut r[i + 1..=upto] {
                *c = &*c * &m;
            }
            den = den * &m;
        }
        for (d, b) in below[1..].iter().zip(&b[1..]) {
            r[i + *d as usize].add_in_place(&(&s * b));
        }
        let c = Rational::new(-s * &g.den, &(&den * &f.den) * &content).expect("not 0");
        q.push((i as u32, El::Rat(c)));
        r[i] = Int::ZERO;
    }
    den = den * &f.den;
    let rest = r.into_iter().enumerate().skip(end).map(|(i, c)| {
        let den = if i <= upto { &den } else { &f.den };
        El::Rat(Rational::new(c, den.clone()).expect("not 0"))
    });
    (
        spread(q.into_iter(), end, &El::Rat(Rational::ZERO)),
        strip(rest),
    )
}

macro_rules! run_field {
    ($name:ident, $half:ty, $t:ty) => {
        /// Over GF(p): sums stay below `p**2`, so that only the leading
        /// ones need a division. The result is not reduced.
        fn $name(r: &mut [$t], below: &[u32], g: &[u64], p: u64, inv: u64, end: usize) {
            let p = <$t>::from(p as $half);
            let square = p * p;
            let g: Vec<(usize, $t)> = below
                .iter()
                .zip(g)
                .skip(1)
                .map(|(&d, &c)| (d as usize, <$t>::from(c as $half)))
                .collect();
            for i in 0..end {
                let c = r[i] % p;
                if c == 0 {
                    r[i] = 0;
                    continue;
                }
                let c = c * <$t>::from(inv as $half) % p;
                let minus = p - c;
                for &(d, b) in &g {
                    let o = &mut r[i + d];
                    let v = *o + minus * b;
                    *o = if v >= square { v - square } else { v };
                }
                r[i] = c;
            }
        }
    };
}
run_field!(run_p32, u32, u64);
run_field!(run_p64, u64, u128);

/// The inverse of `a` modulo `p < 2**63`, if there is one.
pub fn invert(a: u64, p: u64) -> Option<u64> {
    let (mut r, mut s) = (a % p, p);
    // (never greater than p)
    let (mut x, mut y) = (1i64, 0i64);
    while r != 0 {
        let q = s / r;
        (r, s) = (s - q * r, r);
        (x, y) = (y.wrapping_sub((q as i64).wrapping_mul(x)), x);
    }
    (s == 1).then_some(if y < 0 { y + p as i64 } else { y } as u64)
}

/// The dividend with the quotient in place of its first `end` places, or
/// nothing if the leading coefficient has no inverse.
fn over_ff(f: &Factor, below: &[u32], g: &[u64], p: u64, end: usize) -> Option<Vec<u64>> {
    let inv = invert(g[0], p)?;
    Some(if p < 1 << 31 {
        let mut r = vec![0u64; f.len];
        for (&i, &c) in f.at.iter().zip(&f.c.small) {
            r[i as usize] = c as u64;
        }
        run_p32(&mut r, below, g, p, inv, end);
        for c in &mut r[end..] {
            *c %= p;
        }
        r
    } else {
        let mut r = vec![0u128; f.len];
        for (&i, &c) in f.at.iter().zip(&f.c.small) {
            r[i as usize] = c as u128;
        }
        run_p64(&mut r, below, g, p, inv, end);
        r.into_iter().map(|c| (c % u128::from(p)) as u64).collect()
    })
}

struct Factor {
    at: Vec<u32>,
    c: Coeffs,
    len: usize,
}

/// `f / g` over ZZ in one variable, if it is exact; `g` is not 0.
pub fn zz_exact(f: &[i64], g: &[i64]) -> Option<Dup> {
    if f.len() < g.len() {
        return None;
    }
    let terms = |f: &[i64]| -> (Vec<u32>, Coeffs) {
        let term = f.iter().enumerate().filter(|(_, c)| **c != 0);
        let (at, small): (Vec<u32>, Vec<i64>) = term.map(|(i, &c)| (i as u32, c)).unzip();
        (at, Coeffs::of_words(small))
    };
    let ((at, fc), (below, gc)) = (terms(f), terms(g));
    let end = f.len() - g.len() + 1;
    let (q, rest, done) = over_zz((&at, &fc, f.len()), (&below, &gc), |_| true, end);
    if done != Stop::End || !rest.is_zero() {
        return None;
    }
    let q = q.into_iter().map(|(i, c)| (i, El::Int(c)));
    Some(spread(q, end, &El::Int(Int::ZERO)))
}

/// `f` divided by `g`, in one variable: the quotient and the remainder of
/// `dup_ff_div` over fields and of `dup_rr_div` over ZZ. `g` is not 0.
pub fn dup_div(f: &[El], g: &[El], k: &Dom) -> Option<(Dup, Dup)> {
    let field = Field::of(k)?;
    let end = f.len() - g.len() + 1;
    let ((at, fc), (below, gc)) = (terms(f), terms(g));
    let f = Factor {
        at,
        c: Coeffs::new(fc.iter().copied())?,
        len: f.len(),
    };
    let g = Coeffs::new(gc.iter().copied())?;
    let zero = k.zero();
    Some(match field {
        Field::ZZ => {
            let (q, rest, done) = over_zz((&f.at, &f.c, f.len), (&below, &g), |_| true, end);
            let q = spread(q.into_iter().map(|(i, c)| (i, El::Int(c))), end, &zero);
            if done == Stop::End && rest.is_zero() {
                return Some((q, vec![]));
            }
            (q, strip(rest.ints().into_iter().map(El::Int)))
        }
        Field::QQ => over_qq(&f.at, &f.c, f.len, &below, &g, end),
        Field::FF(p) => {
            let p = p.as_i64().filter(|_| f.c.is_small() && g.is_small())? as u64;
            let g: Vec<u64> = g.small.iter().map(|&c| c as u64).collect();
            let q = over_ff(&f, &below, &g, p, end)?;
            let el = |&c: &u64| El::Ff(Int::from(c));
            (
                strip(q[..end].iter().map(el)),
                strip(q[end..].iter().map(el)),
            )
        }
    })
}

/// `f / g` where `g` divides `f`; both are not 0. `None` within the option
/// if it does not, and no option if this file cannot tell.
pub fn dmp_exact(f: &[El], g: &[El], u: usize, k: &Dom) -> Option<Option<Dmp>> {
    let field = Field::of(k)?;
    let (mut a, mut b) = (vec![0; u + 1], vec![0; u + 1]);
    let n = extent(f, u, &mut a);
    extent(g, u, &mut b);
    if a.iter().zip(&b).any(|(a, b)| a < b) {
        return Some(None);
    }
    let step = steps(&a).filter(|s| a[0] * s[0] as usize <= 64 * n + 256);
    let step = match step {
        Some(step) => step,
        None if u >= wide::MANY => return wide::exact(f, g, u, k),
        None => return None,
    };
    let total = a[0] * step[0] as usize;
    let ((mut at, mut fc), (mut below, mut gc)) = ((vec![], vec![]), (vec![], vec![]));
    for (f, at, c) in [(f, &mut at, &mut fc), (g, &mut below, &mut gc)] {
        let mut out = (Vec::new(), Vec::new());
        collect(f, &step, 0, &mut out);
        (*at, *c) = out;
    }
    let (top, lead) = (total as u32 - 1, below[0]);
    if at[0] < lead {
        return Some(None);
    }
    at.iter_mut().for_each(|i| *i = top - *i);
    below.iter_mut().for_each(|i| *i = lead - *i);
    // the place of a quotient's term is `total - 1 - lead - i`
    let end = total - lead as usize;
    let room: Vec<u32> = a.iter().zip(&b).map(|(a, b)| (a - b) as u32).collect();
    let allowed = |i: usize| {
        let mut n = (end - 1 - i) as u32;
        step.iter().zip(&room).all(|(&s, &most)| {
            let d = n / s;
            n %= s;
            d <= most
        })
    };
    let f = Factor {
        at,
        c: Coeffs::new(fc.iter().copied())?,
        len: total,
    };
    let g = Coeffs::new(gc.iter().copied())?;
    let q: Vec<(u32, El)> = match field {
        Field::FF(p) => {
            let p = p.as_i64().filter(|_| f.c.is_small() && g.is_small())? as u64;
            let g: Vec<u64> = g.small.iter().map(|&c| c as u64).collect();
            let q = over_ff(&f, &below, &g, p, end)?;
            if q[end..].iter().any(|&c| c != 0) {
                return Some(None);
            }
            let term = q[..end].iter().enumerate().filter(|(_, c)| **c != 0);
            let q: Vec<_> = term
                .map(|(i, &c)| (i as u32, El::Ff(Int::from(c))))
                .collect();
            if !q.iter().all(|&(i, _)| allowed(i as usize)) {
                return Some(None);
            }
            q
        }
        _ => {
            let (g, unit) = match field {
                Field::QQ => {
                    let (g, c) = g.primitive();
                    (g, Some(c))
                }
                _ => (g, None),
            };
            let (q, rest, done) = over_zz((&f.at, &f.c, f.len), (&below, &g), allowed, end);
            if done != Stop::End || !rest.is_zero() {
                return Some(None);
            }
            // (f/f.den) / (unit*g/g.den)
            q.into_iter()
                .map(|(i, c)| match &unit {
                    None => (i, El::Int(c)),
                    Some(u) => {
                        let c = Rational::new(c * &g.den, &f.c.den * u).expect("not 0");
                        (i, El::Rat(c))
                    }
                })
                .collect()
        }
    };
    let mut q = q
        .into_iter()
        .map(|(i, c)| ((end - 1) as u32 - i, c))
        .peekable();
    let zero = k.zero();
    Some(Some(lists(&mut q, &step, 0, &zero)))
}

/// The same for terms over ZZ from the leading one down, of which the
/// first is in `f` and the i-th generator counts `step[i]`.
pub(crate) fn exact_terms(
    f: &[(u32, Int)],
    g: &[(u32, Int)],
    step: &[u32],
) -> Option<Option<Vec<(u32, Int)>>> {
    let extent = |f: &[(u32, Int)]| {
        let mut most = vec![0u32; step.len()];
        for &(mut at, _) in f {
            for (m, s) in most.iter_mut().zip(step) {
                *m = (*m).max(at / s);
                at %= s;
            }
        }
        most
    };
    let (a, b) = (extent(f), extent(g));
    if a.iter().zip(&b).any(|(a, b)| a < b) || f[0].0 < g[0].0 {
        return Some(None);
    }
    let room: Vec<u32> = a.iter().zip(&b).map(|(a, b)| a - b).collect();
    let (top, lead) = (f[0].0, g[0].0);
    if top as usize > 64 * f.len() + 1024 {
        return None;
    }
    let end = (top - lead) as usize + 1;
    let allowed = |i: usize| {
        let mut n = (end - 1 - i) as u32;
        step.iter().zip(&room).all(|(&s, &most)| {
            let d = n / s;
            n %= s;
            d <= most
        })
    };
    let split = |f: &[(u32, Int)]| -> (Vec<u32>, Coeffs) {
        let at = f.iter().map(|t| f[0].0 - t.0).collect();
        (at, Coeffs::of_ints(f.iter().map(|t| t.1.clone()).collect()))
    };
    let ((at, fc), (below, gc)) = (split(f), split(g));
    let (q, rest, done) = over_zz((&at, &fc, top as usize + 1), (&below, &gc), allowed, end);
    if done != Stop::End || !rest.is_zero() {
        return Some(None);
    }
    let place = |(i, c)| ((end - 1) as u32 - i, c);
    Some(Some(q.into_iter().map(place).collect()))
}

/// Nested lists of terms that come from the leading one down, for places
/// from `base` on.
pub(crate) fn lists(
    q: &mut std::iter::Peekable<impl Iterator<Item = (u32, El)>>,
    step: &[u32],
    base: u32,
    zero: &El,
) -> Dmp {
    let mut out: Dmp = Vec::new();
    let mut next = 0;
    let below = step.len() - 1;
    let nothing = || {
        if below == 0 {
            zero.clone()
        } else {
            El::List(crate::densebasic::dmp_zero(below - 1))
        }
    };
    while let Some(&(at, _)) = q.peek() {
        if at < base {
            break;
        }
        let i = (at - base) / step[0];
        if out.is_empty() {
            out.reserve_exact(i as usize + 1);
        } else {
            out.extend((i + 1..next).map(|_| nothing()));
        }
        next = i;
        out.push(if below == 0 {
            q.next().expect("looked at").1
        } else {
            El::List(lists(q, &step[1..], base + i * step[0], zero))
        });
    }
    out.extend((0..next).map(|_| nothing()));
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::densearith::{dmp_add, dmp_mul};
    use crate::densebasic::dmp_zero_p;
    use crate::kernels::tests::{Dice, domains};

    /// The quotient and remainder add up to the dividend, and the division
    /// stops where SymPy's does.
    #[test]
    fn divisions_in_one_variable() {
        let mut dice = Dice(0x5171_1717_9abc_def1);
        let mut made = 0;
        for round in 0..8000 {
            let k = &domains()[round % 5];
            let len = [3, 12, 40][dice.below(3)];
            let size = |d: &mut Dice| [3, 30, 60, 64, 200][d.below(5)];
            let holes = [1, 2, 12][dice.below(3)];
            let (a, b) = (size(&mut dice), size(&mut dice));
            let mut f = dice.dmp(k, 0, len, a, holes);
            let mut g = dice.dmp(k, 0, len, b, 1);
            if g.is_empty() {
                continue;
            }
            match dice.below(4) {
                0 => g[0] = k.one(),
                1 => f = dmp_mul(&f, &g, 0, k),
                2 => {
                    let r = dice.dmp(k, 0, g.len() - 1, a, 1);
                    f = dmp_add(&dmp_mul(&f, &g, 0, k), &r, 0, k);
                }
                _ => {}
            }
            if f.len() < g.len() {
                continue;
            }
            let Some((q, r)) = dup_div(&f, &g, k) else {
                continue;
            };
            made += 1;
            assert_eq!(dmp_add(&dmp_mul(&q, &g, 0, k), &r, 0, k), f, "{q:?} {g:?}");
            assert!(q.first().is_none_or(El::truthy) && r.first().is_none_or(El::truthy));
            if r.len() >= g.len() {
                assert!(k.is_zz() && k.pymod(&r[0], &g[0]).truthy());
                let below = &q[q.len().saturating_sub(r.len() - g.len() + 1)..];
                assert!(below.iter().all(|c| !c.truthy()), "{f:?} {g:?}");
            }
        }
        assert!(made > 2500, "{made}");
    }

    #[test]
    fn exact_divisions() {
        let mut dice = Dice(0x5171_1717_9abc_def1);
        let (mut yes, mut no) = (0, 0);
        for round in 0..6000 {
            let k = &domains()[round % 5];
            let u = 1 + dice.below(2);
            let len = [3, 6, 12][dice.below(3)] / u;
            let size = [3, 30, 60, 64, 200][dice.below(5)];
            let holes = [1, 2, 6][dice.below(3)];
            let q = dice.dmp(k, u, len, size, holes);
            let g = dice.dmp(k, u, len, size, holes);
            if dmp_zero_p(&q, u) || dmp_zero_p(&g, u) {
                continue;
            }
            let mut f = dmp_mul(&q, &g, u, k);
            let exact = dice.below(2) == 0;
            if !exact {
                f = dmp_add(&f, &dice.dmp(k, u, len, size, 6), u, k);
            }
            if dmp_zero_p(&f, u) {
                continue;
            }
            match dmp_exact(&f, &g, u, k) {
                None => {}
                Some(Some(h)) => {
                    yes += 1;
                    if exact {
                        assert_eq!(h, q);
                    } else {
                        assert_eq!(dmp_mul(&h, &g, u, k), f);
                    }
                }
                Some(None) => {
                    no += 1;
                    assert!(!exact, "{f:?} / {g:?}");
                }
            }
        }
        assert!(yes > 1200 && no > 500, "{yes} {no}");
    }
}
