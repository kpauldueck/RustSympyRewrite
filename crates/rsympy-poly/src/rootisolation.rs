//! `sympy.polys.rootisolation`: isolation and refinement of real roots
//! (continued fractions, Vincent-Akritas-Strzebonski) and of complex roots
//! (Collins-Krandick).
//!
//! The algorithms work over ZZ, with points in QQ; polynomials over QQ are
//! cleared of denominators first.

use std::cell::Cell;
use std::cmp::Ordering;
use std::sync::Arc;

use rsympy_num::{Int, Rational};

use crate::densearith::{dmp_l2_norm_squared, dup_neg, dup_rem, dup_rshift};
use crate::densebasic::*;
use crate::densetools::*;
use crate::domain::Dom;
use crate::el::{Dmp, Dup, El};
use crate::error::{Kind, raise, zero_division};
use crate::euclidtools::dmp_discriminant;
use crate::factortools::dup_factor_list;
use crate::rootdiscs::with_discs;
use crate::sqfreetools::{dup_sqf_list, dup_sqf_part};
use crate::sturm::{At as Where, Sturm, primitive_of};

/// An interval, or a point `(re, im)`.
pub type Pair = (Rational, Rational);

/// A Mobius transform `(a, b, c, d)`: `(a*x + b)/(c*x + d)`.
pub type Mobius = [Int; 4];

const ZZ: &Dom = &Dom::ZZ;
const QQ: &Dom = &Dom::QQ;

fn zero() -> Rational {
    Rational::from(0)
}

fn rat(a: &Rational) -> El {
    El::Rat(a.clone())
}

fn as_rat(a: &El) -> &Rational {
    match a {
        El::Rat(q) => q,
        a => panic!("no element of QQ: {a:?}"),
    }
}

/// `field(a, b)`.
fn quotient(a: &Int, b: &Int) -> Rational {
    Rational::new(a.clone(), b.clone()).unwrap_or_else(|_| zero_division())
}

pub(crate) fn half(a: &Rational) -> Rational {
    a.div(&Rational::from(2)).expect("2 is not 0")
}

/// The sign of `f(a)`, for `f` over QQ.
fn sign_at(f: &[El], a: &Rational) -> i32 {
    as_rat(&dup_eval(f, &rat(a), QQ)).signum()
}

// ----- bounds -----

/// `dup_sturm(f, K)`: the Sturm sequence of the square-free part of `f`.
pub fn dup_sturm(f: &[El], k: &Dom) -> Vec<Dup> {
    if !k.is_field() {
        raise(
            Kind::DomainError,
            format!("Cannot compute Sturm sequence over {k:?}"),
        );
    }
    let f = dup_sqf_part(f, k);
    let mut sturm = vec![dup_diff(&f, 1, k)];
    sturm.insert(0, f);
    while let [.., a, b] = &sturm[..]
        && !b.is_empty()
    {
        let s = dup_neg(&dup_rem(a, b, k), k);
        sturm.push(s);
    }
    sturm.pop();
    sturm
}

/// `ZZ.log(a, 2)`: `int(math.log(a, 2))`, with the errors of that.
fn log2(a: &Int) -> i64 {
    let ln2 = 2f64.ln();
    let ln = match a.frexp_abs() {
        // (`loghelper` of CPython: only what is no float is split)
        (x, e) if e > 1024 => x.ln() + ln2 * e as f64,
        _ => a.to_f64().expect("not above 2**1024").ln(),
    };
    (ln / ln2) as i64
}

/// `dup_root_upper_bound(f, K)` for `f` over ZZ: the LMQ upper bound (Local
/// Max Quadratic) for the positive roots, as a power of 2.
pub fn dup_root_upper_bound(f: &[El]) -> Option<Rational> {
    let mut f: Vec<Int> = f.iter().map(|c| c.as_int().clone()).collect();
    if f.first().is_some_and(Int::is_negative) {
        f.iter_mut().for_each(|c| *c = -&*c);
    }
    f.reverse();
    let mut t = vec![1i64; f.len()];
    let mut p: Option<i64> = None;
    for i in 0..f.len() {
        if !f[i].is_negative() {
            continue;
        }
        let a = log2(&-&f[i]);
        let ql = (i + 1..f.len()).filter(|j| f[*j].is_positive()).map(|j| {
            let q = t[j] + a - log2(&f[j]);
            (q.div_euclid((j - i) as i64), j)
        });
        if let Some((q, j)) = ql.min() {
            t[j] += 1;
            p = Some(p.map_or(q, |p| p.max(q)));
        }
    }
    p.map(|p| Rational::from(2).pow(p + 1).expect("2 is not 0"))
}

/// `dup_root_lower_bound(f, K)`: a lower bound for the positive roots.
pub fn dup_root_lower_bound(f: &[El]) -> Option<Rational> {
    let bound = dup_root_upper_bound(&dup_reverse(f))?;
    Some(bound.recip().expect("a power of 2"))
}

/// `f` over QQ, for the bounds that divide.
fn over_qq(f: &[El], k: &Dom, what: &str) -> Dup {
    match k {
        Dom::ZZ => dup_convert(f, k, QQ),
        Dom::QQ => f.to_vec(),
        _ => raise(
            Kind::DomainError,
            format!("{what} bound not supported over {k:?}"),
        ),
    }
}

/// `dup_cauchy_upper_bound(f, K)`: an upper bound on the absolute value of
/// all roots of `f`, real or complex.
pub fn dup_cauchy_upper_bound(f: &[El], k: &Dom) -> Rational {
    if dup_degree(f) < 1 {
        raise(Kind::PolynomialError, "Polynomial has no roots.");
    }
    let mut f = over_qq(f, k, "Cauchy");
    while f.last().is_some_and(|c| !c.truthy()) {
        f.pop();
    }
    if f.len() == 1 {
        // Monomial. All roots are zero.
        return zero();
    }
    &Rational::from(1) + &greatest_ratio(&f[1..], &f[0])
}

/// `max(abs(c / lc) for c in f)`.
fn greatest_ratio(f: &[El], lc: &El) -> Rational {
    let ratio = |c| as_rat(c).div(as_rat(lc)).expect("a leading coefficient");
    f.iter().map(|c| ratio(c).abs()).max().expect("terms")
}

/// `dup_cauchy_lower_bound(f, K)`: a lower bound on the absolute value of
/// all roots but 0.
pub fn dup_cauchy_lower_bound(f: &[El], k: &Dom) -> Rational {
    let g = dup_reverse(f);
    if g.len() < 2 {
        raise(Kind::PolynomialError, "Polynomial has no non-zero roots.");
    }
    let g = if k.is_zz() { over_qq(&g, k, "") } else { g };
    let k = if k.is_zz() { QQ } else { k };
    let bound = dup_cauchy_upper_bound(&g, k);
    bound.recip().unwrap_or_else(|_| zero_division())
}

/// `dup_mignotte_sep_bound_squared(f, K)`: the square of the Mignotte lower
/// bound on the separation of distinct roots.
pub fn dup_mignotte_sep_bound_squared(f: &[El], k: &Dom) -> Rational {
    let n = dup_degree(f);
    if n < 2 {
        raise(
            Kind::PolynomialError,
            "Polynomials of degree < 2 have no distinct roots.",
        );
    }
    let f = over_qq(f, k, "Mignotte");
    let d = as_rat(&dmp_discriminant(&f, 0, QQ)).abs();
    let l2sq = as_rat(&dmp_l2_norm_squared(&f, 0, QQ)).clone();
    let power = |a: &Rational, n: i64| a.pow(n).expect("not negative");
    let below = &power(&Rational::from(n), n + 1) * &power(&l2sq, n - 1);
    let above = &Rational::from(3) * &d;
    above.div(&below).unwrap_or_else(|_| zero_division())
}

// ----- refinement of a real root -----

/// `_mobius_from_interval(I, field)`.
fn mobius_from_interval(s: &Rational, t: &Rational) -> Mobius {
    let (s, t) = (s.clone().into_parts(), t.clone().into_parts());
    [s.0, t.0, s.1, t.1]
}

/// `_mobius_to_interval(M, field)`.
pub fn mobius_to_interval([a, b, c, d]: &Mobius) -> Pair {
    let (s, t) = (quotient(a, c), quotient(b, d));
    if s <= t { (s, t) } else { (t, s) }
}

/// The two rows of a [`Mobius`], as polynomials.
fn rows([a, b, c, d]: &Mobius) -> (Dup, Dup) {
    let row = |x: &Int, y: &Int| dup_strip(vec![El::Int(x.clone()), El::Int(y.clone())]);
    (row(a, b), row(c, d))
}

/// `f(x + 1)`.
fn shift_one(f: &[El]) -> Dup {
    dup_shift(f, &ZZ.one(), ZZ)
}

fn has_root_zero(f: &[El]) -> bool {
    !dup_tc(f, ZZ).truthy()
}

/// `f` with its variable moved by the lower bound of its positive roots,
/// and `M` accordingly; `None` where the bound is below 1.
fn to_lower_bound(f: &mut Dup, m: &mut Mobius, fast: bool) -> bool {
    let mut a = match dup_root_lower_bound(f) {
        Some(q) => q.floor(),
        None => Int::from(0),
    };
    if fast && a > Int::from(16) {
        *f = dup_scale(f, &El::Int(a.clone()), ZZ);
        m[0] = &a * &m[0];
        m[2] = &a * &m[2];
        a = Int::ONE;
    }
    if a < Int::ONE {
        return false;
    }
    *f = dup_shift(f, &El::Int(a.clone()), ZZ);
    m[1] = &(&a * &m[0]) + &m[1];
    m[3] = &(&a * &m[2]) + &m[3];
    true
}

/// `f` for the roots in (0, 1): `(x + 1)**n * f(1/(x + 1))`, without a root
/// at 0.
fn to_unit_interval(f: &[El]) -> Dup {
    let f = shift_one(&dup_reverse(f));
    if has_root_zero(&f) {
        dup_rshift(&f, 1)
    } else {
        f
    }
}

/// `dup_step_refine_real_root(f, M, K, fast)`: one step of positive real
/// root refinement.
pub fn step_refine(mut f: Dup, mut m: Mobius, fast: bool) -> (Dup, Mobius) {
    if m[0] == m[1] && m[2] == m[3] {
        return (f, m);
    }
    if to_lower_bound(&mut f, &mut m, fast) && has_root_zero(&f) {
        let [_, b, _, d] = m;
        return (f, [b.clone(), b, d.clone(), d]);
    }
    let g = f;
    let f = shift_one(&g);
    let [a, b, c, d] = m;
    let (b1, d1) = (&a + &b, &c + &d);
    if has_root_zero(&f) {
        return (f, [b1.clone(), b1, d1.clone(), d1]);
    }
    if dup_sign_variations(&f, ZZ) == 1 {
        (f, [a, b1, c, d1])
    } else {
        (to_unit_interval(&g), [b, b1, d, d1])
    }
}

/// When a refinement stops: the options of the functions that refine.
#[derive(Clone, Debug, Default)]
pub struct Refine {
    pub eps: Option<Rational>,
    pub steps: Option<i64>,
    pub disjoint: Option<Rational>,
    pub fast: bool,
}

/// `dup_inner_refine_real_root(f, M, K, ...)`: a positive root of `f` given
/// a Mobius transform.
pub fn dup_inner_refine_real_root(f: Dup, m: Mobius, o: &Refine) -> (Dup, Mobius) {
    let (mut f, mut m) = (f, m);
    let step = |f: &mut Dup, m: &mut Mobius| {
        let zero = [Int::ONE, Int::ONE, Int::ONE, Int::ONE];
        let (g, n) = step_refine(std::mem::take(f), std::mem::replace(m, zero), o.fast);
        (*f, *m) = (g, n);
    };
    while m[2].is_zero() {
        step(&mut f, &mut m);
    }
    let wide = |m: &Mobius, eps: &Rational| {
        let (s, t) = mobius_to_interval(m);
        &t - &s >= *eps
    };
    match (&o.eps, o.steps) {
        (Some(eps), Some(steps)) => {
            for _ in 0..steps {
                if !wide(&m, eps) {
                    break;
                }
                step(&mut f, &mut m);
            }
        }
        (Some(eps), None) => {
            while wide(&m, eps) {
                step(&mut f, &mut m);
            }
        }
        (None, Some(steps)) => {
            for _ in 0..steps {
                step(&mut f, &mut m);
            }
        }
        (None, None) => {}
    }
    if let Some(x) = &o.disjoint {
        loop {
            let (u, v) = mobius_to_interval(&m);
            if v <= *x || *x <= u {
                break;
            }
            step(&mut f, &mut m);
        }
    }
    (f, m)
}

/// `f` over ZZ; `what` names the caller for a `DomainError`.
fn over_zz(f: &[El], k: &Dom, what: &str) -> Dup {
    match k {
        Dom::ZZ => f.to_vec(),
        Dom::QQ => dmp_clear_denoms(f, 0, k, None, true).1,
        _ => raise(
            Kind::DomainError,
            format!("{what} not supported over {k:?}"),
        ),
    }
}

/// `f` transformed so that its roots in `(s, t)` are the positive ones.
fn transformed(f: &[El], m: &Mobius) -> Dup {
    let (p, q) = rows(m);
    dup_transform(f, &p, &q, ZZ)
}

fn not_one_side(s: &Rational, t: &Rational) -> ! {
    raise(
        Kind::ValueError,
        format!("Cannot refine a real root in ({s}, {t})"),
    )
}

/// `dup_refine_real_root(f, s, t, K, ...)`: the isolating interval `(s, t)`
/// refined.
pub fn dup_refine_real_root(f: &[El], s: &Rational, t: &Rational, k: &Dom, o: &Refine) -> Pair {
    let mut f = over_zz(f, k, "real root refinement");
    if s == t {
        return (s.clone(), t.clone());
    }
    let (mut s, mut t) = if s > t { (t, s) } else { (s, t) };
    let mirrored;
    let negative = s.is_negative();
    let mut o = o.clone();
    if negative {
        if t.signum() > 0 {
            not_one_side(s, t);
        }
        f = dup_mirror(&f, ZZ);
        mirrored = (-t, -s);
        (s, t) = (&mirrored.0, &mirrored.1);
        o.disjoint = o.disjoint.filter(Rational::is_negative).map(|x| -&x);
    }
    // dup_outer_refine_real_root
    let m = mobius_from_interval(s, t);
    let f = transformed(&f, &m);
    if dup_sign_variations(&f, ZZ) != 1 {
        raise(
            Kind::RefinementFailed,
            format!("there should be exactly one root in ({s}, {t}) interval"),
        );
    }
    let (_, m) = dup_inner_refine_real_root(f, m, &o);
    let (s, t) = mobius_to_interval(&m);
    if negative { (-&t, -&s) } else { (s, t) }
}

// ----- isolation of real roots -----

/// Which roots to isolate, and how closely: the options of the functions
/// that isolate.
#[derive(Clone, Debug, Default)]
pub struct Isolate {
    pub eps: Option<Rational>,
    pub inf: Option<Rational>,
    pub sup: Option<Rational>,
    /// no two intervals share an end point
    pub strict: bool,
    /// also give the factor whose root it is
    pub basis: bool,
    pub fast: bool,
}

impl Isolate {
    fn has_zero(&self) -> bool {
        self.inf.as_ref().is_none_or(|x| x.signum() <= 0)
            && self.sup.as_ref().is_none_or(|x| x.signum() >= 0)
    }
}

pub type Root = (Dup, Mobius);

/// `dup_inner_isolate_real_roots(f, K, eps, fast)`: the positive roots.
pub fn inner_isolate_real_roots(f: Dup, o: &Isolate) -> Vec<Root> {
    let refine = Refine {
        eps: o.eps.clone(),
        fast: o.fast,
        ..Refine::default()
    };
    let one = [Int::ONE, Int::from(0), Int::from(0), Int::ONE];
    let k = dup_sign_variations(&f, ZZ);
    match k {
        0 => return vec![],
        1 => return vec![dup_inner_refine_real_root(f, one, &refine)],
        _ => {}
    }
    let mut roots: Vec<Root> = Vec::new();
    let mut stack = vec![(one, f, k)];
    while let Some((mut m, mut f, mut k)) = stack.pop() {
        if to_lower_bound(&mut f, &mut m, o.fast) {
            if has_root_zero(&f) {
                let [_, b, _, d] = &m;
                roots.push((f.clone(), [b.clone(), b.clone(), d.clone(), d.clone()]));
                f = dup_rshift(&f, 1);
            }
            k = dup_sign_variations(&f, ZZ);
            if k == 0 {
                continue;
            }
            if k == 1 {
                roots.push(dup_inner_refine_real_root(f, m, &refine));
                continue;
            }
        }
        let [a, b, c, d] = m;
        let (ab, cd) = (&a + &b, &c + &d);
        let mut f1 = shift_one(&f);
        let mut r = 0;
        if has_root_zero(&f1) {
            roots.push((f1.clone(), [ab.clone(), ab.clone(), cd.clone(), cd.clone()]));
            (f1, r) = (dup_rshift(&f1, 1), 1);
        }
        let k1 = dup_sign_variations(&f1, ZZ);
        let mut k2 = k - k1 - r;
        let mut f2 = None;
        if k2 > 1 {
            let g = to_unit_interval(&f);
            k2 = dup_sign_variations(&g, ZZ);
            f2 = Some(g);
        }
        let first = ([a, ab.clone(), c, cd.clone()], Some(f1), k1);
        let second = ([b, ab, d, cd], f2, k2);
        let halves = if k1 < k2 {
            [second, first]
        } else {
            [first, second]
        };
        for (m, g, k) in halves {
            if k == 0 {
                break;
            }
            let g = g.unwrap_or_else(|| to_unit_interval(&f));
            if k == 1 {
                roots.push(dup_inner_refine_real_root(g, m, &refine));
            } else {
                stack.push((m, g, k));
            }
        }
    }
    roots
}

/// The interval of a root of `f(x)`, or of `f(-x)` (`negative`).
pub fn interval(m: &Mobius, negative: bool) -> Pair {
    let (u, v) = mobius_to_interval(m);
    if negative { (-&v, -&u) } else { (u, v) }
}

/// The ends of [`interval`] over positive denominators, not in lowest terms:
/// enough to compare them, without a gcd of large numbers.
fn interval_ends([a, b, c, d]: &Mobius, negative: bool) -> [(Int, Int); 2] {
    let end = |a: &Int, c: &Int| {
        if c.is_zero() {
            zero_division()
        }
        let a = if negative { -a } else { a.clone() };
        if c.is_negative() {
            (-a, -c)
        } else {
            (a, c.clone())
        }
    };
    let (s, t) = (end(a, c), end(b, d));
    if &s.0 * &t.1 <= &t.0 * &s.1 {
        [s, t]
    } else {
        [t, s]
    }
}

/// `dup_inner_isolate_positive_roots(f, K, ...)`, and the negative ones as
/// the positive roots of `f(-x)`.
pub fn inner_isolate(f: &[El], o: &Isolate, negative: bool) -> Vec<Root> {
    if negative && o.inf.as_ref().is_some_and(|x| x.signum() >= 0)
        || !negative && o.sup.as_ref().is_some_and(Rational::is_negative)
    {
        return vec![];
    }
    let f = if negative {
        dup_mirror(f, ZZ)
    } else {
        f.to_vec()
    };
    let roots = inner_isolate_real_roots(f, o);
    if o.inf.is_none() && o.sup.is_none() {
        return roots;
    }
    // _discard_if_outside_interval
    let inside = |(mut f, mut m): Root| {
        loop {
            let [u, v] = interval_ends(&m, negative);
            let cmp = |(a, b): &(Int, Int), x: &Rational| (a * x.denom()).cmp(&(x.numer() * b));
            let (inf, sup) = (o.inf.as_ref(), o.sup.as_ref());
            if inf.is_none_or(|x| cmp(&u, x).is_ge()) && sup.is_none_or(|x| cmp(&v, x).is_le()) {
                return Some((f, m));
            }
            if sup.is_some_and(|x| cmp(&u, x).is_gt()) || inf.is_some_and(|x| cmp(&v, x).is_lt()) {
                return None;
            }
            (f, m) = step_refine(f, m, o.fast);
        }
    };
    roots.into_iter().filter_map(inside).collect()
}

/// An isolated real root: the interval, the multiplicity (or, for a list of
/// polynomials, the multiplicity in each that has the root), and with
/// `basis` the factor.
pub type Isolated<T> = (Pair, T, Option<Dup>);

/// The multiplicity in each polynomial of a list, by index.
pub type Indices = Vec<(usize, i64)>;

/// `sorted(roots)` of Python's tuples.
fn sort_isolated<T: PartialEq>(v: &mut [Isolated<T>], cmp: impl Fn(&T, &T) -> Ordering) {
    v.sort_by(|a, b| {
        let rest = || match a.1 == b.1 {
            true => match (&a.2, &b.2) {
                (Some(f), Some(g)) => crate::domain::cmp_nested(ZZ, f, g),
                (f, g) => f.is_some().cmp(&g.is_some()),
            },
            false => cmp(&a.1, &b.1),
        };
        a.0.cmp(&b.0).then_with(rest)
    });
}

/// `_isolate_zero(f, K, inf, sup)`: the multiplicity of the root 0 if it is
/// asked for, and the rest of `f`.
fn isolate_zero(f: &[El], o: &Isolate) -> (Option<i64>, Dup) {
    let (j, f) = dup_terms_gcd(f);
    ((j > 0 && o.has_zero()).then_some(j), f)
}

/// `dup_isolate_real_roots_sqf(f, K, ...)`; the polynomial over ZZ without
/// a root 0 is what a [`RealInterval`] is made from.
pub fn dup_isolate_real_roots_sqf(f: &[El], k: &Dom, o: &Isolate) -> (Vec<Pair>, Dup) {
    let f = over_zz(f, k, "isolation of real roots");
    if dup_degree(&f) <= 0 {
        return (vec![], f);
    }
    let (found, f) = isolate_zero(&f, o);
    let mut roots: Vec<Pair> = found.map(|_| (zero(), zero())).into_iter().collect();
    for negative in [true, false] {
        let own = inner_isolate(&f, o, negative);
        roots.extend(own.iter().map(|(_, m)| interval(m, negative)));
    }
    roots.sort();
    (roots, f)
}

/// `dup_isolate_real_roots_sqf(f, K, blackbox=True)`.
pub fn real_intervals(f: &[El], k: &Dom, o: &Isolate) -> Vec<RealInterval> {
    let (roots, f) = dup_isolate_real_roots_sqf(f, k, o);
    let roots = roots.iter();
    roots.map(|(a, b)| RealInterval::new(a, b, &f)).collect()
}

/// `dup_isolate_real_roots(f, K, ...)`.
pub fn dup_isolate_real_roots(f: &[El], k: &Dom, o: &Isolate) -> Vec<Isolated<i64>> {
    let f = over_zz(f, k, "isolation of real roots");
    if dup_degree(&f) <= 0 {
        return vec![];
    }
    let (found, f) = isolate_zero(&f, o);
    let x = || o.basis.then(|| vec![ZZ.one(), ZZ.zero()]);
    let mut roots: Vec<Isolated<i64>> = found
        .map(|j| ((zero(), zero()), j, x()))
        .into_iter()
        .collect();
    let (_, factors) = dup_sqf_list(&f, ZZ, false);
    if let [(f, k)] = &factors[..] {
        for negative in [true, false] {
            let own = inner_isolate(f, o, negative);
            roots.extend(own.iter().map(|(_, m)| (interval(m, negative), *k, None)));
        }
    } else {
        roots.extend(isolate_and_disjoin(&factors, o));
    }
    sort_isolated(&mut roots, i64::cmp);
    roots
}

/// `dup_isolate_real_roots_list(polys, K, ...)`.
pub fn dup_isolate_real_roots_list(polys: &[Dup], k: &Dom, o: &Isolate) -> Vec<Isolated<Indices>> {
    let mut factors: Vec<(Dup, Indices)> = Vec::new();
    let mut zeros: Indices = Vec::new();
    for (i, p) in polys.iter().enumerate() {
        let p = over_zz(p, k, "isolation of real roots");
        let (j, p) = dup_terms_gcd(&p);
        if o.has_zero() && j > 0 {
            zeros.push((i, j));
        }
        for (f, k) in dup_factor_list(&p, ZZ).1 {
            match factors.iter_mut().find(|(g, _)| *g == f) {
                Some((_, indices)) => indices.push((i, k)),
                None => factors.push((f, vec![(i, k)])),
            }
        }
    }
    let mut roots = isolate_and_disjoin(&factors, o);
    if !zeros.is_empty() {
        let x = o.basis.then(|| vec![ZZ.one(), ZZ.zero()]);
        roots.push(((zero(), zero()), zeros, x));
    }
    sort_isolated(&mut roots, |_, _| {
        raise(
            Kind::TypeError,
            "'<' not supported between instances of 'dict' and 'dict'",
        )
    });
    roots
}

/// `_disjoint_p(M, N, strict)`.
fn disjoint_p(m: &Mobius, n: &Mobius, strict: bool) -> bool {
    // (the difference of the ends, and the transform with the ends in order)
    let ordered = |[a, b, c, d]: &Mobius| {
        let (ad, bc) = (a * d, b * c);
        let (low, high) = ((a.clone(), c.clone()), (b.clone(), d.clone()));
        let v = if ad > bc { (high, low) } else { (low, high) };
        (ad == bc, v)
    };
    let (point1, ((a1, c1), (b1, d1))) = ordered(m);
    let (point2, ((a2, c2), (b2, d2))) = ordered(n);
    if point1 && point2 {
        return true;
    }
    let above = (&a2 * &d1).cmp(&(&c2 * &b1));
    let below = (&b2 * &c1).cmp(&(&d2 * &a1));
    if strict {
        above.is_gt() || below.is_lt()
    } else {
        above.is_ge() || below.is_le()
    }
}

/// `_real_isolate_and_disjoin(factors, K, ...)`: the roots of all factors,
/// the negative ones first, in disjoint intervals.
fn isolate_and_disjoin<T: Clone>(factors: &[(Dup, T)], o: &Isolate) -> Vec<Isolated<T>> {
    let one_step = Refine {
        steps: Some(1),
        fast: o.fast,
        ..Refine::default()
    };
    let step = |r: &mut Root| {
        let (f, m) = r.clone();
        *r = dup_inner_refine_real_root(f, m, &one_step);
    };
    let mut out = Vec::new();
    for negative in [true, false] {
        let mut v: Vec<(Root, &(Dup, T))> = Vec::new();
        for own in factors {
            let roots = inner_isolate(&own.0, o, negative);
            v.extend(roots.into_iter().map(|r| (r, own)));
        }
        for i in 0..v.len() {
            let (head, tail) = v.split_at_mut(i + 1);
            let first = &mut head[i].0;
            for (other, _) in tail {
                while !disjoint_p(&first.1, &other.1, o.strict) {
                    step(first);
                    step(other);
                }
            }
        }
        if o.strict
            && let Some((r, _)) = v.iter_mut().find(|(r, _)| r.1[0].is_zero())
        {
            while r.1[0].is_zero() {
                step(r);
            }
        }
        out.extend(v.iter().map(|((_, m), (f, k))| {
            let basis = o.basis.then(|| f.clone());
            (interval(m, negative), k.clone(), basis)
        }));
    }
    out
}

/// [`dup_count_real_roots`] over ZZ and QQ, by the signs of the sequence.
fn count_rational(f: &[El], inf: Option<&El>, sup: Option<&El>) -> Option<i64> {
    let number = |c: &El| match c {
        El::Int(a) => Some(Rational::from_int(a.clone())),
        El::Rat(q) => Some(q.clone()),
        _ => None,
    };
    let point = |a: Option<&El>| match a {
        Some(a) => number(a).map(Some),
        None => Some(None),
    };
    let (inf, sup) = (point(inf)?, point(sup)?);
    let f: Vec<Rational> = f.iter().map(number).collect::<Option<_>>()?;
    let sturm = Sturm::new(&f);
    let low = sturm.changes(inf.as_ref().map_or(Where::MinusInfinity, Where::Point));
    let high = sturm.changes(sup.as_ref().map_or(Where::Infinity, Where::Point));
    let count = (low as i64 - high as i64).abs();
    Some(count + i64::from(inf.is_some_and(|a| sturm.is_root(&a))))
}

/// `dup_count_real_roots(f, K, inf, sup)`: the number of distinct real roots
/// in `[inf, sup]`, for rational ends.
pub fn dup_count_real_roots(f: &[El], k: &Dom, inf: Option<&El>, sup: Option<&El>) -> i64 {
    if dup_degree(f) <= 0 {
        return 0;
    }
    if (k.is_zz() || k.is_qq())
        && let Some(n) = count_rational(f, inf, sup)
    {
        return n;
    }
    let field = k.get_field();
    let f = if k.is_field() {
        f.to_vec()
    } else {
        dup_convert(f, k, &field)
    };
    let k = &field;
    let own = |at: Option<&El>| at.map(|a| k.convert_from(a, QQ));
    let (inf, sup) = (own(inf), own(sup));
    let (inf, sup) = (inf.as_ref(), sup.as_ref());
    let sturm = dup_sturm(&f, k);
    let signs = |at: Option<&El>, below: bool| {
        let v: Vec<El> = sturm
            .iter()
            .map(|s| match at {
                Some(a) => dup_eval(s, a, k),
                None if below && dup_degree(s) % 2 != 0 => k.neg(&dup_lc(s, k)),
                None => dup_lc(s, k),
            })
            .collect();
        dup_sign_variations(&v, k)
    };
    let count = (signs(inf, true) - signs(sup, false)).abs();
    match inf {
        Some(a) if !dup_eval(&f, a, k).truthy() => count + 1,
        _ => count,
    }
}

// ----- complex roots -----

/// Where a point is: the origin, or a half-axis or quadrant, counted from
/// the positive real axis in steps of 45 degrees (`A1`, `Q1`, `A2`, ...).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Quadrant {
    Origin,
    At(u8),
}

use Quadrant::{At, Origin};

const A1: Quadrant = At(0);
const A2: Quadrant = At(2);
const A3: Quadrant = At(4);
const A4: Quadrant = At(6);

const QUADRANTS: [&str; 8] = ["A1", "Q1", "A2", "Q2", "A3", "Q3", "A4", "Q4"];

impl Quadrant {
    /// SymPy's name for it.
    pub fn name(self) -> &'static str {
        match self {
            Origin => "OO",
            At(i) => QUADRANTS[i as usize],
        }
    }

    pub fn from_name(name: &str) -> Option<Quadrant> {
        if name == "OO" {
            return Some(Origin);
        }
        let i = QUADRANTS.iter().position(|q| *q == name)?;
        Some(At(i as u8))
    }

    /// The quadrant with these signs of re and im.
    fn of_signs(re: i32, im: i32) -> Quadrant {
        At(match (re > 0, im > 0) {
            (true, true) => 1,
            (false, true) => 3,
            (false, false) => 5,
            (true, false) => 7,
        })
    }
}

/// `_classify_point(re, im)`: `None` inside a quadrant.
fn classify_point(re: i32, im: i32) -> Option<Quadrant> {
    match (re, im) {
        (0, 0) => Some(Origin),
        (0, im) => Some(if im > 0 { A2 } else { A4 }),
        (re, 0) => Some(if re > 0 { A1 } else { A3 }),
        _ => None,
    }
}

/// The turn from `a` to `b`, in quarters of SymPy's `_values`: the one of
/// `_rules_simple`, or the two of `_rules_ambiguous`, by the value of the
/// edge or corner. `None` where there is no rule.
fn turn(a: Quadrant, through_origin: bool, b: Quadrant) -> Option<[i64; 2]> {
    let (At(i), At(j)) = (a, b) else {
        return None;
    };
    let on_axis = i % 2 == 0;
    let d = i64::from((j + 8 - i) % 8);
    let both_quadrants = !on_axis && j % 2 == 1;
    Some(match (d, through_origin) {
        (0, true) => [8, 0],
        (1, true) => [9, 1],
        (0, false) if on_axis => return None,
        (0 | 1, false) => [d, d],
        (7, false) => [-1, -1],
        (2, false) if both_quadrants => [2, 2],
        (6, false) if both_quadrants => [-2, -2],
        (d, _) => [d, d - 8],
    })
}

/// A critical interval of an edge: where the real or the imaginary part of
/// the polynomial has a root.
pub type Critical = Isolated<Indices>;

/// `_intervals_to_quadrants(intervals, f1, f2, s, t, F)`: the sequence of
/// extended quadrants along an edge.
fn intervals_to_quadrants(
    intervals: &[Critical],
    f1: &[El],
    f2: &[El],
    s: &Rational,
    t: &Rational,
) -> Vec<Quadrant> {
    let Some(((a, b), ..)) = intervals.first() else {
        return vec![];
    };
    let mut intervals = intervals;
    let mut q = Vec::new();
    let middle = |v: &[Critical]| half(&(s + &v[1].0.0));
    let odd = |indices: &Indices, i: usize| {
        let k = indices.iter().find(|(j, _)| *j == i);
        k.is_some_and(|(_, k)| k % 2 == 1)
    };
    if f1.is_empty() || f2.is_empty() {
        // on an axis: which half, by the other part
        let (f, i, plus, minus) = if f1.is_empty() {
            (f2, 1, A2, A4)
        } else {
            (f1, 0, A1, A3)
        };
        let axis = |positive: bool| if positive { plus } else { minus };
        let mut positive;
        if a == b && b == s {
            q.push(Origin);
            if intervals.len() == 1 {
                q.push(axis(sign_at(f, t) > 0));
                return q;
            }
            positive = sign_at(f, &middle(intervals)) > 0;
            intervals = &intervals[1..];
        } else {
            positive = sign_at(f, s) > 0;
        }
        q.push(axis(positive));
        for ((a, _), indices, _) in intervals {
            q.push(Origin);
            if odd(indices, i) {
                positive = !positive;
            }
            if a != t {
                q.push(axis(positive));
            }
        }
        return q;
    }
    let (mut re, mut im) = (sign_at(f1, s), sign_at(f2, s));
    if let Some(at) = classify_point(re, im) {
        q.push(at);
        let next = if intervals.len() == 1 {
            t.clone()
        } else {
            middle(intervals)
        };
        (re, im) = (sign_at(f1, &next), sign_at(f2, &next));
        intervals = &intervals[1..];
    }
    let sign = |x: i32| if x > 0 { 1 } else { -1 };
    let (mut re, mut im) = (sign(re), sign(im));
    q.push(Quadrant::of_signs(re, im));
    for ((a, b), indices, _) in intervals {
        if a == b {
            q.extend(classify_point(sign_at(f1, a), sign_at(f2, a)));
        }
        if odd(indices, 0) {
            re = -re;
        }
        if odd(indices, 1) {
            im = -im;
        }
        if !(a == b && b == t) {
            q.push(Quadrant::of_signs(re, im));
        }
    }
    q
}

/// The option `exclude` of the count of complex roots: which edges and
/// corners of the rectangle do not belong to it.
#[derive(Clone, Debug, Default)]
pub enum Exclude {
    #[default]
    Nothing,
    /// `True`: the edges S and E with their corners.
    LowerRight,
    /// names such as `'S'` and `'SW'`
    These(Vec<String>),
}

/// `_traverse_quadrants(Q_L1, Q_L2, Q_L3, Q_L4, exclude)` with
/// `_winding_number`: the number of roots.
fn winding_number(edges_of: &[Vec<Quadrant>; 4], exclude: &Exclude) -> i64 {
    // (corner i is between the edges i - 1 and i)
    let (edges, corners) = match exclude {
        Exclude::Nothing => ([0; 4], [0; 4]),
        Exclude::LowerRight => ([1, 1, 0, 0], [1, 1, 1, 0]),
        Exclude::These(v) => {
            let has = |names: [&str; 4]| names.map(|n| usize::from(v.iter().any(|x| x == n)));
            (has(["S", "E", "N", "W"]), has(["SW", "SE", "NE", "NW"]))
        }
    };
    let no_rule = |a: Quadrant, b: Quadrant| -> ! {
        raise(
            Kind::NotImplementedError,
            format!("no rule for: {} to {}", a.name(), b.name()),
        )
    };
    let out_of_range = || -> ! { raise(Kind::IndexError, "list index out of range") };
    let mut sum = 0;
    for (i, own) in edges_of.iter().enumerate() {
        let mut q = &own[..];
        if q.is_empty() {
            continue;
        }
        if let [rest @ .., Origin] = q {
            q = rest;
        }
        if q.first() == Some(&Origin) {
            q = &q[1..];
            let before = &edges_of[(i + 3) % 4];
            let (Some(b), Some(j)) = (q.first(), before.len().checked_sub(2)) else {
                out_of_range()
            };
            let a = before[j];
            sum += turn(a, true, *b).unwrap_or_else(|| no_rule(a, *b))[corners[i]];
        }
        let mut q = q.iter().copied();
        let Some(mut a) = q.next() else {
            out_of_range()
        };
        while let Some(next) = q.next() {
            let through = next == Origin;
            let b = if through {
                q.next().unwrap_or_else(|| out_of_range())
            } else {
                next
            };
            sum += turn(a, through, b).unwrap_or_else(|| no_rule(a, b))[edges[i]];
            a = b;
        }
    }
    sum / 8
}

/// `_reverse_intervals(intervals)`: for the traversal from right to left and
/// from top to bottom.
fn reverse_intervals(v: &[Critical]) -> Vec<Critical> {
    let turned = |((a, b), k, f): &Critical| ((b.clone(), a.clone()), k.clone(), f.clone());
    v.iter().rev().map(turned).collect()
}

/// A rectangle and what is known of the polynomial on its edges, from the
/// lower one counterclockwise.
#[derive(Clone, Debug)]
pub struct Rectangle {
    /// The number of roots in it.
    pub n: i64,
    /// The corners south-west and north-east.
    pub a: Pair,
    pub b: Pair,
    /// Whether the edges are known, which are the fields after this one;
    /// counting the roots with [`crate::rootdiscs`] leaves them empty.
    pub edges: bool,
    /// Without edges: the rectangle whose bisections led to this one, or
    /// none for the first. What SymPy knows of the edges depends on it.
    pub origin: Option<Arc<Rectangle>>,
    pub i: [Vec<Critical>; 4],
    pub q: [Vec<Quadrant>; 4],
    /// The real and the imaginary part on each edge.
    pub f1: [Dup; 4],
    pub f2: [Dup; 4],
}

/// `dup_isolate_real_roots_list([f1, f2], ..., fast=True, basis=True,
/// strict=True)`: the critical intervals of an edge.
fn critical(f1: &Dup, f2: &Dup, inf: &Rational, sup: &Rational) -> Vec<Critical> {
    let o = Isolate {
        eps: None,
        inf: Some(inf.clone()),
        sup: Some(sup.clone()),
        strict: true,
        basis: true,
        fast: true,
    };
    dup_isolate_real_roots_list(&[f1.clone(), f2.clone()], QQ, &o)
}

/// `f` in two variables where the one `j` is `a`.
fn on_line(f: &[El], a: &Rational, j: usize) -> Dup {
    dmp_eval_in(f, &rat(a), j, 1, QQ).into_list()
}

impl Rectangle {
    /// The rectangle with the corners `a` and `b`.
    pub fn new(f1: &[El], f2: &[El], a: Pair, b: Pair, exclude: &Exclude) -> Rectangle {
        let ((u, v), (s, t)) = (&a, &b);
        let edges = |f: &[El]| {
            [
                on_line(f, v, 1),
                on_line(f, s, 0),
                on_line(f, t, 1),
                on_line(f, u, 0),
            ]
        };
        let (g1, g2) = (edges(f1), edges(f2));
        let i = [
            critical(&g1[0], &g2[0], u, s),
            critical(&g1[1], &g2[1], v, t),
            reverse_intervals(&critical(&g1[2], &g2[2], u, s)),
            reverse_intervals(&critical(&g1[3], &g2[3], v, t)),
        ];
        let ends = [(u, s), (v, t), (s, u), (t, v)];
        let q = std::array::from_fn(|e| {
            intervals_to_quadrants(&i[e], &g1[e], &g2[e], ends[e].0, ends[e].1)
        });
        Rectangle {
            n: winding_number(&q, exclude),
            edges: true,
            origin: None,
            i,
            q,
            f1: g1,
            f2: g2,
            a,
            b,
        }
    }

    /// With the number of its roots, and nothing about its edges.
    fn counted(n: i64, a: Pair, b: Pair, origin: Option<Arc<Rectangle>>) -> Rectangle {
        Rectangle {
            n,
            a,
            b,
            edges: false,
            origin,
            i: Default::default(),
            q: Default::default(),
            f1: Default::default(),
            f2: Default::default(),
        }
    }

    /// The same with its edges, from the bisections that SymPy does.
    pub fn with_edges(&self, f1: &[El], f2: &[El]) -> Rectangle {
        if self.edges {
            return self.clone();
        }
        let mut r = match &self.origin {
            Some(first) => first.with_edges(f1, f2),
            None => Rectangle::new(f1, f2, self.a.clone(), self.b.clone(), &Exclude::LowerRight),
        };
        while (&r.a, &r.b) != (&self.a, &self.b) {
            let (lower, upper) = r.bisect_edges(f1, f2);
            let in_lower = self.b.0 <= lower.b.0 && self.b.1 <= lower.b.1;
            r = if in_lower { lower } else { upper };
        }
        r
    }

    fn width(&self) -> Rational {
        &self.b.0 - &self.a.0
    }

    fn height(&self) -> Rational {
        &self.b.1 - &self.a.1
    }

    /// `_vertical_bisection` for a rectangle that is wider than high, else
    /// `_horizontal_bisection`: the left or lower part, and the other one.
    fn bisect(&self, f1: &[El], f2: &[El]) -> (Rectangle, Rectangle) {
        if let Some(parts) = self.bisect_counted(f1) {
            return parts;
        }
        if !self.edges {
            return self.with_edges(f1, f2).bisect_edges(f1, f2);
        }
        self.bisect_edges(f1, f2)
    }

    fn bisect_counted(&self, f1: &[El]) -> Option<(Rectangle, Rectangle)> {
        if KEEP_EDGES.get() {
            return None;
        }
        let ((u, v), (s, t)) = (&self.a, &self.b);
        let (upper, lower) = if self.width() > self.height() {
            let m = half(&(u + s));
            ((m.clone(), t.clone()), (m, v.clone()))
        } else {
            let m = half(&(v + t));
            ((s.clone(), m.clone()), (u.clone(), m))
        };
        with_discs(&polynomial_of(f1), |d| {
            let n = d.count(&self.a, &upper, false, true)?;
            let k = d.count(&lower, &self.b, false, true)?;
            let origin = Some(match &self.origin {
                Some(first) => first.clone(),
                None => Arc::new(self.clone()),
            });
            Some((
                Rectangle::counted(n, self.a.clone(), upper, origin.clone()),
                Rectangle::counted(k, lower, self.b.clone(), origin),
            ))
        })
    }

    /// What [`ComplexInterval::refine`] leads to after as many steps as
    /// `dx` and `dy` ask for, or fewer: only the side of its one root counts.
    fn narrow(&self, f1: &[El], dx: &Rational, dy: &Rational) -> Option<Rectangle> {
        if KEEP_EDGES.get() || self.edges || self.n != 1 {
            return None;
        }
        let (a, b) = with_discs(&polynomial_of(f1), |d| d.narrow(&self.a, &self.b, dx, dy))?;
        Some(Rectangle::counted(1, a, b, self.origin.clone()))
    }

    fn bisect_edges(&self, f1: &[El], f2: &[El]) -> (Rectangle, Rectangle) {
        let ((u, v), (s, t)) = (&self.a, &self.b);
        let vertical = self.width() > self.height();
        // the line x (or y) = m, from `low` to `high`
        let (m, j, low, high) = if vertical {
            (half(&(u + s)), 0, v, t)
        } else {
            (half(&(v + t)), 1, u, s)
        };
        let g1 = on_line(f1, &m, j);
        let g2 = on_line(f2, &m, j);
        let line = critical(&g1, &g2, low, high);
        let back = reverse_intervals(&line);
        // the edges that the line cuts, and the one it replaces in each part
        let (cut, replaced) = if vertical {
            ([0, 2], [1, 3])
        } else {
            ([1, 3], [2, 0])
        };
        // (up or to the right on the vertical and the lower edge)
        let forward = |e: usize| e < 2;
        let part = |lower: bool| {
            let (mut a, mut b) = (self.a.clone(), self.b.clone());
            let corner = if lower { &mut b } else { &mut a };
            *(if vertical {
                &mut corner.0
            } else {
                &mut corner.1
            }) = m.clone();
            let own = replaced[usize::from(!lower)];
            let mut r = Rectangle {
                a,
                b,
                ..self.clone()
            };
            r.f1[own] = g1.clone();
            r.f2[own] = g2.clone();
            r.i[own] = if forward(own) {
                line.clone()
            } else {
                back.clone()
            };
            for e in cut {
                r.i[e] = split(&self.i[e], &m, lower, !forward(e));
            }
            for e in [cut[0], cut[1], own] {
                let ends = if e % 2 == 0 {
                    (&r.a.0, &r.b.0)
                } else {
                    (&r.a.1, &r.b.1)
                };
                let (from, to) = if forward(e) { ends } else { (ends.1, ends.0) };
                r.q[e] = intervals_to_quadrants(&r.i[e], &r.f1[e], &r.f2[e], from, to);
            }
            r.n = winding_number(&r.q, &Exclude::LowerRight);
            r
        };
        (part(true), part(false))
    }
}

thread_local! {
    static KEEP_EDGES: Cell<bool> = const { Cell::new(false) };
}

/// Runs `f` so that every [`Rectangle`] is made with its edges, for who
/// looks at them.
pub fn keeping_edges<T>(f: impl FnOnce() -> T) -> T {
    struct Reset(bool);
    impl Drop for Reset {
        fn drop(&mut self) {
            KEEP_EDGES.set(self.0);
        }
    }
    let _reset = Reset(KEEP_EDGES.replace(true));
    f()
}

/// The polynomial whose real part is `f1`, without its content.
fn polynomial_of(f1: &[El]) -> Vec<Int> {
    let f = on_line(f1, &zero(), 1);
    primitive_of(&f.iter().map(|c| as_rat(c).clone()).collect::<Vec<_>>())
}

/// The critical intervals of an edge on one side of `m`; those that hold
/// `m` are refined first. `turned`: their ends are in reverse order.
fn split(v: &[Critical], m: &Rational, lower: bool, turned: bool) -> Vec<Critical> {
    let mut out = Vec::new();
    for own in v {
        let ((a, b), indices, h) = own;
        let (a, b) = if turned { (b, a) } else { (a, b) };
        let on_side = |a: &Rational, b: &Rational| if lower { b <= m } else { a >= m };
        if a == b || b <= m || a >= m {
            let belongs = if a == b {
                on_side(a, b)
            } else {
                // (b <= x comes first)
                lower == (b <= m)
            };
            if belongs {
                out.push(own.clone());
            }
            continue;
        }
        let o = Refine {
            disjoint: Some(m.clone()),
            fast: true,
            ..Refine::default()
        };
        let f = h.as_ref().expect("isolated with basis=True");
        let (a, b) = dup_refine_real_root(f, a, b, ZZ, &o);
        if on_side(&a, &b) {
            let ends = if turned { (b, a) } else { (a, b) };
            out.push((ends, indices.clone(), h.clone()));
        }
    }
    out
}

/// `2*max(abs(c)/abs(LC))`: the bound for the parts of all roots.
fn default_bound(f: &[El]) -> Rational {
    &Rational::from(2) * &greatest_ratio(f, &dup_lc(f, QQ))
}

fn complex_domain(f: &[El], k: &Dom, what: &str) -> Dup {
    if !k.is_zz() && !k.is_qq() {
        raise(
            Kind::DomainError,
            format!("{what} not supported over {k:?}"),
        );
    }
    dup_convert(f, k, QQ)
}

/// `dup_count_complex_roots(f, K, inf, sup, exclude)`: the number of roots
/// in the rectangle from `inf` to `sup`.
pub fn dup_count_complex_roots(
    f: &[El],
    k: &Dom,
    inf: Option<&Pair>,
    sup: Option<&Pair>,
    exclude: &Exclude,
) -> i64 {
    let f = complex_domain(f, k, "complex root counting is");
    let corner = |p: Option<&Pair>, upper: bool| {
        p.cloned().unwrap_or_else(|| {
            let b = default_bound(&f);
            if upper { (b.clone(), b) } else { (-&b, -&b) }
        })
    };
    let (a, b) = (corner(inf, false), corner(sup, true));
    let (f1, f2) = dup_real_imag(&f, QQ);
    let counted = || with_discs(&polynomial_of(&f1), |d| d.count(&a, &b, true, false));
    if matches!(exclude, Exclude::Nothing)
        && !KEEP_EDGES.get()
        && let Some(n) = counted()
    {
        return n;
    }
    Rectangle::new(&f1, &f2, a, b, exclude).n
}

/// `dup_isolate_complex_roots_sqf(f, K, eps, inf, sup, blackbox=True)`:
/// pairs of conjugate roots.
pub fn dup_isolate_complex_roots_sqf(
    f: &[El],
    k: &Dom,
    eps: Option<&Rational>,
    inf: Option<&Rational>,
    sup: Option<&Rational>,
) -> Vec<ComplexInterval> {
    let f = complex_domain(f, k, "isolation of complex roots is");
    if dup_degree(&f) <= 0 {
        return vec![];
    }
    let bound = default_bound(&f);
    let a = (inf.cloned().unwrap_or_else(|| -&bound), zero());
    let b = (sup.cloned().unwrap_or_else(|| bound.clone()), bound);
    if b.1 <= a.1 || b.0 <= a.0 {
        raise(Kind::ValueError, "not a valid complex isolation rectangle");
    }
    let (f1, f2) = dup_real_imag(&f, QQ);
    let (f1, f2) = (Arc::new(f1), Arc::new(f2));
    let counted = || with_discs(&polynomial_of(&f1), |d| d.count(&a, &b, true, true));
    let first = match (!KEEP_EDGES.get()).then(counted).flatten() {
        Some(n) => Rectangle::counted(n, a, b, None),
        None => Rectangle::new(&f1, &f2, a, b, &Exclude::Nothing),
    };
    if first.n == 0 {
        return vec![];
    }
    let small = |r: &Rectangle| eps.is_none_or(|e| r.width() < *e && r.height() < *e);
    let mut rectangles = vec![first];
    let mut roots: Vec<Rectangle> = Vec::new();
    loop {
        // _depth_first_select: the first rectangle of minimum area
        let areas = rectangles.iter().map(|r| &r.width() * &r.height());
        let Some((at, _)) = areas.enumerate().min_by(|a, b| a.1.cmp(&b.1)) else {
            break;
        };
        let (r, s) = rectangles.remove(at).bisect(&f1, &f2);
        for r in [r, s] {
            if r.n == 1 && small(&r) {
                roots.push(r);
            } else if r.n >= 1 {
                rectangles.push(r);
            }
        }
    }
    roots.sort_by(|r, s| r.a.cmp(&s.a));
    let both = |r: Rectangle| {
        let r = Arc::new(r);
        [true, false].map(|conj| ComplexInterval {
            r: r.clone(),
            f1: f1.clone(),
            f2: f2.clone(),
            conj,
        })
    };
    roots.into_iter().flat_map(both).collect()
}

/// Real intervals with multiplicities, and complex ones.
pub type AllRoots = (Vec<(Pair, i64)>, Vec<((Pair, Pair), i64)>);

/// `dup_isolate_all_roots(f, K, eps, inf, sup, fast)`.
pub fn dup_isolate_all_roots(f: &[El], k: &Dom, o: &Isolate) -> AllRoots {
    if !k.is_zz() && !k.is_qq() {
        raise(
            Kind::DomainError,
            format!("isolation of real and complex roots is not supported over {k:?}"),
        );
    }
    let (_, factors) = dup_sqf_list(f, k, false);
    let [(f, n)] = &factors[..] else {
        raise(
            Kind::NotImplementedError,
            "only trivial square-free polynomials are supported",
        )
    };
    let (real, _) = dup_isolate_real_roots_sqf(f, k, o);
    let (eps, inf, sup) = (o.eps.as_ref(), o.inf.as_ref(), o.sup.as_ref());
    let complex = dup_isolate_complex_roots_sqf(f, k, eps, inf, sup);
    (
        real.into_iter().map(|r| (r, *n)).collect(),
        complex.iter().map(|r| (r.as_tuple(), *n)).collect(),
    )
}

// ----- the intervals as objects -----

/// `RealInterval`: an isolating interval with the polynomial transformed so
/// that its root is the only positive one.
#[derive(Clone, Debug, PartialEq)]
pub struct RealInterval {
    pub mobius: Mobius,
    pub neg: bool,
    pub f: Dup,
    /// Made from its two ends, not from a transform: SymPy sets the
    /// attributes in another order then.
    pub from_ends: bool,
}

impl RealInterval {
    /// `RealInterval((s, t), f, ZZ)`.
    pub fn new(s: &Rational, t: &Rational, f: &[El]) -> RealInterval {
        let neg = s.is_negative();
        let mobius;
        let f = if neg {
            if t.signum() > 0 {
                not_one_side(s, t);
            }
            mobius = mobius_from_interval(&-t, &-s);
            transformed(&dup_mirror(f, ZZ), &mobius)
        } else {
            mobius = mobius_from_interval(s, t);
            transformed(f, &mobius)
        };
        RealInterval {
            mobius,
            neg,
            f,
            from_ends: true,
        }
    }

    /// `as_tuple()`: the ends `a` and `b`.
    pub fn as_tuple(&self) -> Pair {
        interval(&self.mobius, self.neg)
    }

    pub fn a(&self) -> Rational {
        self.as_tuple().0
    }

    pub fn b(&self) -> Rational {
        self.as_tuple().1
    }

    pub fn dx(&self) -> Rational {
        let (a, b) = self.as_tuple();
        &b - &a
    }

    pub fn center(&self) -> Rational {
        let (a, b) = self.as_tuple();
        half(&(&a + &b))
    }

    /// `is_disjoint(other)`.
    pub fn is_disjoint(&self, other: &RealInterval) -> bool {
        let ((a, b), (c, d)) = (self.as_tuple(), other.as_tuple());
        b < c || d < a
    }

    /// `is_disjoint(other)` of a complex interval.
    pub fn is_disjoint_complex(&self, other: &ComplexInterval) -> bool {
        let (a, b) = self.as_tuple();
        let ((ax, ay), (bx, by)) = other.as_tuple();
        b < ax || bx < a || (&ay * &by).signum() > 0
    }

    /// `refine()`, one step.
    pub fn refine(&self) -> RealInterval {
        let o = Refine {
            steps: Some(1),
            ..Refine::default()
        };
        let (f, mobius) = dup_inner_refine_real_root(self.f.clone(), self.mobius.clone(), &o);
        RealInterval {
            mobius,
            neg: self.neg,
            f,
            from_ends: false,
        }
    }

    /// `refine_disjoint(other)`.
    pub fn refine_disjoint(&self, other: &RealInterval) -> (RealInterval, RealInterval) {
        let (mut a, mut b) = (self.clone(), other.clone());
        while !a.is_disjoint(&b) {
            (a, b) = (a.refine(), b.refine());
        }
        (a, b)
    }

    /// `refine_size(dx)`.
    pub fn refine_size(&self, dx: &Rational) -> RealInterval {
        let mut r = self.clone();
        while r.dx() >= *dx {
            r = r.refine();
        }
        r
    }
}

/// `ComplexInterval`: a rectangle with one root. For the conjugate (`conj`)
/// of a root the rectangle is still that of the root above the real axis.
#[derive(Clone, Debug)]
pub struct ComplexInterval {
    pub r: Arc<Rectangle>,
    /// The real and imaginary part of the polynomial.
    pub f1: Arc<Dmp>,
    pub f2: Arc<Dmp>,
    pub conj: bool,
}

impl ComplexInterval {
    /// `as_tuple()`: `((ax, ay), (bx, by))`, the corners south-west and
    /// north-east.
    pub fn as_tuple(&self) -> (Pair, Pair) {
        let (a, b) = (self.r.a.clone(), self.r.b.clone());
        if self.conj {
            ((a.0, -&b.1), (b.0, -&a.1))
        } else {
            (a, b)
        }
    }

    pub fn dx(&self) -> Rational {
        self.r.width()
    }

    pub fn dy(&self) -> Rational {
        self.r.height()
    }

    pub fn center(&self) -> Pair {
        let ((ax, ay), (bx, by)) = self.as_tuple();
        (half(&(&ax + &bx)), half(&(&ay + &by)))
    }

    /// `conjugate()`.
    pub fn conjugate(&self) -> ComplexInterval {
        ComplexInterval {
            conj: true,
            ..self.clone()
        }
    }

    /// `is_disjoint(other)`.
    pub fn is_disjoint(&self, other: &ComplexInterval) -> bool {
        if self.conj != other.conj {
            return true; // above and below real axis
        }
        let ((a, b), (c, d)) = (self.as_tuple(), other.as_tuple());
        b.0 < c.0 || d.0 < a.0 || b.1 < c.1 || d.1 < a.1
    }

    /// `refine()`, one step.
    pub fn refine(&self) -> ComplexInterval {
        let (r, s) = self.r.bisect(&self.f1, &self.f2);
        ComplexInterval {
            r: Arc::new(if r.n == 1 { r } else { s }),
            ..self.clone()
        }
    }

    /// `refine_disjoint(other)`.
    pub fn refine_disjoint(&self, other: &ComplexInterval) -> (ComplexInterval, ComplexInterval) {
        let (mut a, mut b) = (self.clone(), other.clone());
        while !a.is_disjoint(&b) {
            (a, b) = (a.refine(), b.refine());
        }
        (a, b)
    }

    /// `refine_size(dx, dy)`.
    pub fn refine_size(&self, dx: &Rational, dy: &Rational) -> ComplexInterval {
        let mut r = self.clone();
        while r.dx() >= *dx || r.dy() >= *dy {
            // (one step first: it says that there is one root)
            r = r.refine();
            if let Some(small) = r.r.narrow(&r.f1, dx, dy) {
                r.r = Arc::new(small);
            }
        }
        r
    }

    /// The sign of a coordinate at which the interval does not touch the
    /// imaginary axis: whether `ax*bx <= 0` fails.
    pub fn off_imaginary_axis(&self) -> bool {
        (&self.r.a.0 * &self.r.b.0).signum() > 0
    }
}
