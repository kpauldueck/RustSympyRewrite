//! `sympy/simplify/sqrtdenest.py`: denests square roots.
//!
//! `SqrtdenestStopIteration` is the `Err` of `sqrtdenest_rec`.

use crate::add::add;
use crate::compare::{SortKey, default_sort_key, key_lt, sorted_default};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::exprtools::{py_le, py_lt};
use crate::functions::misc::root;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::radsimp::{
    equals_zero, inverse, mexpand, rad_rationalize, radsimp, split_surds, sqrt, square,
};
use crate::simptools::count_ops;

struct Stop;

/// `is_sqrt(expr)`: True if expr is a sqrt, otherwise False.
pub fn is_sqrt(e: &Expr) -> bool {
    e.is_Pow() && e.arg(1).is_Rational() && ops::abs(e.arg(1)).is_cls(C::Half)
}

/// `sqrt_depth(p)`: the maximum depth of any square root argument of p.
pub fn sqrt_depth(p: &Expr) -> i64 {
    if p.is_cls(C::ImaginaryUnit) {
        1
    } else if p.is_Atom() {
        0
    } else if p.is_Add() || p.is_Mul() {
        p.args().iter().map(sqrt_depth).max().unwrap_or(0)
    } else if is_sqrt(p) {
        sqrt_depth(p.arg(0)) + 1
    } else {
        0
    }
}

/// `is_algebraic(p)`: True if p is comprised of only Rationals or square
/// roots of Rationals and algebraic operations.
pub fn is_algebraic(p: &Expr) -> bool {
    if p.is_Rational() {
        true
    } else if p.is_Atom() {
        false
    } else if is_sqrt(p) || (p.is_Pow() && p.arg(1).is_Integer()) {
        is_algebraic(p.arg(0))
    } else {
        (p.is_Add() || p.is_Mul()) && p.args().iter().all(is_algebraic)
    }
}

/// `_subsets(n)`: all possible subsets of the set (0, 1, ..., n-1) except
/// the empty set, listed in reversed lexicographical order according to
/// binary representation, so that the case of the fourth root is treated
/// last.
pub fn subsets(n: usize) -> Vec<Vec<i64>> {
    if n <= 1 {
        return vec![vec![1]];
    }
    let b = subsets(n - 1);
    let with = |last: i64| {
        b.iter().map(move |x| {
            let mut x = x.clone();
            x.push(last);
            x
        })
    };
    let mut a: Vec<Vec<i64>> = with(0).collect();
    let mut alone = vec![0; n - 1];
    alone.push(1);
    a.push(alone);
    a.extend(with(1));
    a
}

/// `sqrtdenest(expr, max_iter=max_iter)`: denests sqrts in an expression
/// that contain other square roots if possible, otherwise returns the expr
/// unchanged.
pub fn sqrtdenest(e: &Expr, max_iter: i64) -> Expr {
    let mut e = expand_mul(e, true);
    for _ in 0..max_iter {
        let z = denest0(&e);
        if e == z {
            return e;
        }
        e = z;
    }
    e
}

fn radsimp_(e: &Expr) -> Expr {
    radsimp(e, true, 4)
}

/// `_sqrt_match(p)`: `[a, b, r]` for p.match(a + b*sqrt(r)) where, in
/// addition to matching, sqrt(r) also has the maximal sqrt_depth among
/// addends of p (`None` for the empty list).
pub fn sqrt_match(p: &Expr) -> Option<[Expr; 3]> {
    let p = mexpand(p);
    if p.is_Number() {
        return Some([p, s::zero(), s::zero()]);
    } else if !p.is_Add() {
        let (b, r) = p.as_coeff_Mul(false);
        return is_sqrt(&r).then(|| [s::zero(), b, square(&r)]);
    }
    let mut pargs = p.args().to_vec();
    sorted_default(&mut pargs);
    let positive = |x: &Expr| {
        let sq = square(x);
        sq.is_Rational() && sq.is_positive() == Some(true)
    };
    if pargs.iter().all(positive) {
        let (r, b, a) = split_surds(&p);
        return Some([a, b, r]);
    }
    // to make the process canonical, the argument is included in the tuple
    // so when the max is selected, it will be the largest arg having a
    // given depth
    let mut v: Vec<(i64, Expr)> = pargs.iter().map(|x| (sqrt_depth(x), x.clone())).collect();
    // max(v, key=default_sort_key): the tuples (depth, x, i) have the keys
    // of their items, in that order
    let key = |i: usize| {
        let int = |i: i64| default_sort_key(&Expr::integer(i), None);
        SortKey::Tuple(vec![
            int(v[i].0),
            default_sort_key(&v[i].1, None),
            int(i as i64),
        ])
    };
    let (mut i, mut top) = (0, key(0));
    for j in 1..v.len() {
        let k = key(j);
        if key_lt(&top, &k) {
            (i, top) = (j, k);
        }
    }
    let (depth, mut r) = v.remove(i);
    if depth == 0 {
        return None;
    }
    // select r
    let mut b = s::one();
    if r.is_Mul() {
        let args = r.args().iter().cloned();
        let (bv, rv) = args.partition(|x| sqrt_depth(x) < depth);
        b = crate::mul::from_args(bv, None);
        r = crate::mul::from_args(rv, None);
    }
    // collect terms containing r
    let (mut a1, mut b1) = (Vec::new(), vec![b]);
    for (d, x) in v {
        if d < depth {
            a1.push(x);
        } else if x == r {
            b1.push(s::one());
        } else {
            let at = x.is_Mul().then(|| x.args().iter().position(|y| *y == r));
            match at.flatten() {
                Some(i) => {
                    let mut args = x.args().to_vec();
                    args.remove(i);
                    b1.push(mul(args));
                }
                None => a1.push(x),
            }
        }
    }
    Some([add(a1), add(b1), square(&r)])
}

/// `_sqrtdenest0(expr)`: returns expr after denesting its arguments.
fn denest0(e: &Expr) -> Expr {
    if is_sqrt(e) {
        let (n, d) = e.as_numer_denom();
        if !d.is_cls(C::One) {
            return ops::div(&denest0(&n), &denest0(&d));
        }
        // n is a square root
        let mut e = e.clone();
        if n.arg(0).is_Add() {
            let mut args = n.arg(0).args().to_vec();
            sorted_default(&mut args);
            if args.len() > 2
                && args.iter().all(|x| square(x).is_Integer())
                && let Ok(x) = denest_rec(&n)
            {
                return x;
            }
            e = sqrt(&mexpand(&add(args.iter().map(denest0).collect())));
        }
        return denest1(&e, true);
    }
    if e.is_Add() {
        let (cs, args): (Vec<Expr>, Vec<Expr>) =
            e.args().iter().map(|a| a.as_coeff_Mul(false)).unzip();
        if cs.iter().all(Expr::is_Rational) && args.iter().all(is_sqrt) {
            return ratcomb(cs, args);
        }
    }
    if e.is_a(Tag::Expr) && !e.args().is_empty() {
        return e.func(e.args().iter().map(denest0).collect());
    }
    e.clone()
}

/// `d/sqrt(2) + num/(den*sqrt(2))`.
fn half_sum(d: &Expr, num: &Expr, den: &Expr) -> Expr {
    let root2 = sqrt(&Expr::integer(2));
    ops::add(&ops::div(d, &root2), &ops::div(num, &ops::mul(den, &root2)))
}

/// `_sqrtdenest_rec(expr)`: denests the square root of three or more surds.
fn denest_rec(e: &Expr) -> Result<Expr, Stop> {
    if !e.is_Pow() {
        return Ok(sqrtdenest(e, 3));
    }
    let base = e.arg(0);
    if py_lt(base, &s::zero()) {
        let i = sqrt(&s::negative_one());
        return Ok(ops::mul(&i, &denest_rec(&sqrt(&ops::neg(base)))?));
    }
    let split = |e: &Expr| {
        let (g, a, b) = split_surds(e);
        let a = ops::mul(&a, &sqrt(&g));
        if py_lt(&a, &b) { (b, a) } else { (a, b) }
    };
    let gap = |a: &Expr, b: &Expr| mexpand(&ops::sub(&square(a), &square(b)));
    let (a, b) = split(base);
    let c2 = gap(&a, &b);
    let c = if c2.args().len() > 2 {
        let (a1, b1) = split(&c2);
        let c_1 = denest_rec(&sqrt(&gap(&a1, &b1)))?;
        let d_1 = denest_rec(&sqrt(&ops::add(&a1, &c_1)))?;
        let (num, den) = rad_rationalize(&b1, &d_1);
        mexpand(&half_sum(&d_1, &num, &den))
    } else {
        denest1(&sqrt(&c2), true)
    };
    if sqrt_depth(&c) > 1 {
        return Err(Stop);
    }
    let ac = ops::add(&a, &c);
    if ac.args().len() >= e.args().len() && count_ops(&ac) >= count_ops(base) {
        return Err(Stop);
    }
    let d = sqrtdenest(&sqrt(&ac), 3);
    if sqrt_depth(&d) > 1 {
        return Err(Stop);
    }
    let (num, den) = rad_rationalize(&b, &d);
    Ok(mexpand(&radsimp_(&half_sum(&d, &num, &den))))
}

/// `_sqrtdenest1(expr, denester)`: denested expr after denesting with
/// simpler methods or, that failing, using the denester.
fn denest1(e: &Expr, denester: bool) -> Expr {
    if !is_sqrt(e) || e.arg(0).is_Atom() {
        return e.clone();
    }
    let Some([a, b, r]) = sqrt_match(e.arg(0)) else {
        return e.clone();
    };
    // try a quick numeric denesting
    let d2 = mexpand(&ops::sub(&square(&a), &ops::mul(&square(&b), &r)));
    if d2.is_Rational() {
        if d2.is_positive() == Some(true) {
            if let Some(z) = numeric_denest(&a, &b, &r, &d2) {
                return z;
            }
        } else {
            // fourth root case
            // sqrtdenest(sqrt(3 + 2*sqrt(3))) =
            // sqrt(2)*3**(1/4)/2 + sqrt(2)*3**(3/4)/2
            let dr2 = mexpand(&ops::mul(&ops::neg(&d2), &r));
            if sqrt(&dr2).is_Rational() {
                let br = mexpand(&ops::mul(&b, &r));
                if let Some(z) = numeric_denest(&br, &a, &r, &dr2) {
                    return ops::div(&z, &fourth_root(&r));
                }
            }
        }
    } else if let Some(z) = symbolic_denest(&a, &b, &r) {
        return z;
    }
    if !denester || !is_algebraic(e) {
        return e.clone();
    }
    if let Some(res) = biquadratic_denest(e, &a, &b, &r, &d2) {
        return res;
    }
    // now call to the denester
    let mut av0 = Av0 {
        pair: Some((a, b.clone())),
        b: Some(b),
        r,
        d2,
    };
    let (z, _) = denester_(&[radsimp_(&square(e))], &mut av0, 0, sqrt_depth(e));
    match z {
        Some(z) if av0.b.is_some() => {
            if sqrt_depth(&z) == sqrt_depth(e) && count_ops(&z) > count_ops(e) {
                return e.clone();
            }
            z
        }
        _ => e.clone(),
    }
}

fn fourth_root(r: &Expr) -> Expr {
    root(r, &Expr::integer(4), &s::zero(), None)
}

/// `_sqrt_symbolic_denest(a, b, r)`: given an expression,
/// sqrt(a + b*sqrt(b)), returns the denested expression or None.
fn symbolic_denest(a: &Expr, b: &Expr, r: &Expr) -> Option<Expr> {
    let [ra, rb, rr] = sqrt_match(r)?;
    if !rb.truthy() {
        return None;
    }
    let y = crate::symbol::dummy(Some("y"), &[(crate::facts::Fact::Positive, true)]);
    let new = ops::div(&ops::sub(&square(&y), &ra), &rb);
    let newa = a.subs(&sqrt(&rr), &new);
    let [cc, mut cb, ca] = quadratic(&newa, &y)?;
    cb = ops::add(&cb, b);
    let two = Expr::integer(2);
    let disc = ops::sub(
        &square(&cb),
        &ops::mul(&ops::mul(&Expr::integer(4), &ca), &cc),
    );
    if !equals_zero(&mexpand(&disc)) {
        return None;
    }
    if ![&ca, &cb, &cc].iter().all(|c| plain_coefficient(c)) {
        not_ported("_sqrt_symbolic_denest: Poly coefficients in the domain EX");
    }
    let shift = ops::add(&sqrt(r), &ops::div(&cb, &ops::mul(&two, &ca)));
    let mut z = sqrt(&ops::mul(&ca, &square(&shift)));
    if z.is_number() {
        let (c, p) = z.as_content_primitive(false, true);
        z = mexpand(&crate::mul::from_args(vec![c, p], None));
    }
    Some(z)
}

/// `Poly(e, y).all_coeffs()` reversed, if the degree is 2; `None` for
/// another degree or a `PolynomialError`.
fn quadratic(e: &Expr, y: &Expr) -> Option<[Expr; 3]> {
    let mut coeffs: Vec<Vec<Expr>> = Vec::new();
    for term in mexpand(e).add_args() {
        let (mut n, mut rest) = (0, Vec::new());
        for f in term.mul_args() {
            if f == *y {
                n += 1;
            } else if f.is_Pow() && f.arg(0) == y {
                // (y > 0, so y**-1 would make 1/y a generator: an error)
                n += f
                    .arg(1)
                    .p()
                    .as_i64()
                    .filter(|n| *n > 0 && f.arg(1).is_Integer())? as usize;
            } else if crate::basic::has(&f, &[crate::basic::Pattern::Expr(y.clone())]) {
                return None;
            } else {
                rest.push(f);
            }
        }
        while coeffs.len() <= n {
            coeffs.push(Vec::new());
        }
        coeffs[n].push(mul(rest));
    }
    let mut coeffs: Vec<Expr> = coeffs.into_iter().map(add).collect();
    while coeffs.last().is_some_and(|c| c.is_zero() == Some(true)) {
        coeffs.pop();
    }
    if coeffs.len() > 3 && coeffs[2..].iter().any(|c| !c.is_Rational()) {
        not_ported("_sqrt_symbolic_denest: a Poly of higher degree with symbolic coefficients");
    }
    coeffs.try_into().ok()
}

/// A polynomial in symbols over the rationals, which `Poly` gives back
/// expanded.
fn plain_coefficient(c: &Expr) -> bool {
    let power = |f: &Expr| {
        f.is_Rational()
            || f.is_Symbol()
            || (f.is_Pow()
                && f.arg(0).is_Symbol()
                && f.arg(1).is_Integer()
                && f.arg(1).is_positive() == Some(true))
    };
    c.add_args().iter().all(|t| t.mul_args().iter().all(power))
}

/// `_sqrt_numeric_denest(a, b, r, d2)`: denest $\sqrt{a + b\sqrt{r}}$,
/// with $d^2 = a^2 - b^2 r > 0$; if it cannot be denested, return `None`.
pub fn numeric_denest(a: &Expr, b: &Expr, r: &Expr, d2: &Expr) -> Option<Expr> {
    let d = sqrt(d2);
    let sum = ops::add(a, &d);
    // sqrt_depth(res) <= sqrt_depth(s) + 1
    // sqrt_depth(expr) = sqrt_depth(r) + 2
    // there is denesting if sqrt_depth(s) + 1 < sqrt_depth(r) + 2
    // if s**2 is Number there is a fourth root
    if !(sqrt_depth(&sum) < sqrt_depth(r) + 1 || square(&sum).is_Rational()) {
        return None;
    }
    let sign = |x: &Expr| crate::functions::call(C::Sign, vec![x.clone()]);
    let (mut s1, mut s2) = (sign(&sum), sign(b));
    if s1 == s2 && s1 == s::negative_one() {
        (s1, s2) = (s::one(), s::one());
    }
    let res = ops::add(
        &ops::mul(&s1, &sqrt(&ops::add(a, &d))),
        &ops::mul(&s2, &sqrt(&ops::sub(a, &d))),
    );
    let two = Expr::integer(2);
    let res = ops::div(&ops::mul(&res, &sqrt(&two)), &two);
    Some(res.expand(true, &crate::functions::Hints::default()))
}

/// `sqrt_biquadratic_denest(expr, a, b, r, d2)`: denest
/// expr = sqrt(a + b*sqrt(r)) where a, b, r are linear combinations of
/// square roots of positive rationals on the rationals (SQRR) and r > 0,
/// b != 0, d2 = a**2 - b**2*r > 0.
fn biquadratic_denest(e: &Expr, a: &Expr, b: &Expr, r: &Expr, d2: &Expr) -> Option<Expr> {
    if py_le(r, &s::zero()) || py_lt(d2, &s::zero()) || !b.truthy() || sqrt_depth(e.arg(0)) < 2 {
        return None;
    }
    for x in [a, b, r] {
        for y in x.args() {
            let y2 = square(y);
            if !y2.is_Integer() || y2.is_positive() != Some(true) {
                return None;
            }
        }
    }
    let sqd = mexpand(&sqrtdenest(&sqrt(&radsimp_(d2)), 3));
    if sqrt_depth(&sqd) > 1 {
        return None;
    }
    let two = Expr::integer(2);
    let (half_a, half_d) = (ops::div(a, &two), ops::div(&sqd, &two));
    // look for a solution A with depth 1
    for x in [ops::add(&half_a, &half_d), ops::sub(&half_a, &half_d)] {
        let big = sqrtdenest(&sqrt(&x), 3);
        if sqrt_depth(&big) > 1 {
            continue;
        }
        let (bn, bd) = rad_rationalize(b, &mexpand(&ops::mul(&two, &big)));
        let mut z = ops::add(&big, &ops::mul(&ops::div(&bn, &bd), &sqrt(r)));
        if py_lt(&z, &s::zero()) {
            z = ops::neg(&z);
        }
        return Some(mexpand(&z));
    }
    None
}

/// The list `av0 = [a, b, r, d2]` that `_denester` changes in place.
struct Av0 {
    /// `av0[:2]`, until `av0[0]` is set to None
    pair: Option<(Expr, Expr)>,
    /// `av0[1]`
    b: Option<Expr>,
    r: Expr,
    d2: Expr,
}

/// `_denester(nested, av0, h, max_depth_level)`: denests a list of
/// expressions that contain nested square roots (Borodin, Fagin,
/// Hopcroft, Tompa).
fn denester_(
    nested: &[Expr],
    av0: &mut Av0,
    h: i64,
    max_depth_level: i64,
) -> (Option<Expr>, Option<Vec<i64>>) {
    if h > max_depth_level || av0.b.is_none() {
        return (None, None);
    }
    let n = nested.len();
    let product = |f: &[i64]| {
        mul((0..n.min(f.len()))
            .filter(|i| f[*i] != 0)
            .map(|i| nested[i].clone())
            .collect())
    };
    // the radicand from the previous invocation
    let previous = || (Some(sqrt(&nested[n - 1])), Some(vec![0; n]));
    if av0.pair.is_none() && nested.iter().all(Expr::is_Number) {
        // no arguments are nested
        for f in subsets(n) {
            // test subset 'f' of nested
            let mut p = mexpand(&product(&f));
            if f.iter().filter(|x| **x == 1).count() > 1 && f[f.len() - 1] != 0 {
                p = ops::neg(&p);
            }
            let sqp = sqrt(&p);
            if sqp.is_Rational() {
                return (Some(sqp), Some(f)); // got a perfect square so return its square root.
            }
        }
        // Otherwise, return the radicand from the previous invocation.
        return previous();
    }
    let fail = |av0: &mut Av0| {
        av0.b = None;
        (None, None)
    };
    let (values, nested2, big_r);
    if let Some(pair) = av0.pair.take() {
        big_r = av0.r.clone();
        nested2 = vec![av0.d2.clone(), big_r.clone()];
        values = vec![pair];
    } else {
        let matches: Vec<[Expr; 3]> = nested.iter().filter_map(sqrt_match).collect();
        let mut found: Option<Expr> = None;
        for v in &matches {
            // Since if b=0, r is not defined
            if v[2].truthy() {
                match &found {
                    Some(r) if *r != v[2] => return fail(av0),
                    Some(_) => {}
                    None => found = Some(v[2].clone()),
                }
            }
        }
        let Some(r) = found else {
            return previous();
        };
        let part = |v: &[Expr; 3]| {
            ops::sub(
                &mexpand(&square(&v[0])),
                &mexpand(&ops::mul(&r, &square(&v[1]))),
            )
        };
        let mut list: Vec<Expr> = matches.iter().map(part).collect();
        list.push(r.clone());
        nested2 = list;
        big_r = r;
        values = matches.into_iter().map(|[a, b, _]| (a, b)).collect();
    }
    let (d, f) = denester_(&nested2, av0, h + 1, max_depth_level);
    let (Some(d), Some(f)) = (d, f) else {
        return (None, None);
    };
    let index = || -> ! { raise(ErrorKind::IndexError, "list index out of range") };
    if f.len() < n {
        index();
    }
    if f[..n].iter().all(|x| *x == 0) {
        let v = &values[values.len() - 1];
        let x = ops::add(&v.0, &mexpand(&ops::mul(&v.1, &d)));
        return (Some(sqrt(&x)), Some(f));
    }
    let Some([mut v0, mut v1, _]) = sqrt_match(&product(&f)) else {
        index();
    };
    if f.iter().position(|x| *x == 1).is_some_and(|i| i + 1 < n) && f[n - 1] != 0 {
        v0 = ops::neg(&v0);
        v1 = ops::neg(&v1);
    }
    if f.len() <= n {
        index();
    }
    let root2 = sqrt(&Expr::integer(2));
    if f[n] == 0 {
        // Solution denests with square roots
        let vad = mexpand(&ops::add(&v0, &d));
        if py_le(&vad, &s::zero()) {
            // return the radicand from the previous invocation.
            return previous();
        }
        let limit = sqrt_depth(&big_r) + 1;
        if !(sqrt_depth(&vad) <= limit || square(&vad).is_Number()) {
            return fail(av0);
        }
        let sqvad = denest1(&sqrt(&vad), false);
        if sqrt_depth(&sqvad) > limit {
            return fail(av0);
        }
        let sqvad1 = radsimp_(&inverse(&sqvad));
        let second = ops::mul(&ops::mul(&v1, &sqrt(&big_r)), &sqvad1);
        let res = ops::add(&ops::div(&sqvad, &root2), &ops::div(&second, &root2));
        (Some(mexpand(&res)), Some(f))
    } else {
        // Solution requires a fourth root
        let s2 = ops::add(&mexpand(&ops::mul(&v1, &big_r)), &d);
        if py_le(&s2, &s::zero()) {
            return previous();
        }
        let (fr, x) = (fourth_root(&mexpand(&big_r)), sqrt(&s2));
        let res = ops::add(
            &ops::div(&x, &ops::mul(&root2, &fr)),
            &ops::div(&ops::mul(&v0, &fr), &ops::mul(&root2, &x)),
        );
        (Some(mexpand(&res)), Some(f))
    }
}

/// `_sqrt_ratcomb(cs, args)`: denest rational combinations of radicals,
/// based on section 5 of (Borodin, Fagin, Hopcroft, Tompa).
fn ratcomb(mut cs: Vec<Expr>, mut args: Vec<Expr>) -> Expr {
    loop {
        // check if there exists a pair of sqrt that can be denested
        let pairs = (0..args.len()).flat_map(|i| (i + 1..args.len()).map(move |j| (i, j)));
        let mut found = None;
        for (i, j) in pairs {
            let p = sqrt(&mexpand(&ops::mul(args[i].arg(0), args[j].arg(0))));
            let x = sqrtdenest(&p, 3);
            if x != p {
                found = Some((x, i, j));
                break;
            }
        }
        let Some((x, i, j)) = found else {
            let terms = cs.iter().zip(&args).map(|(c, a)| ops::mul(c, a));
            return add(terms.collect());
        };
        let c2 = cs.remove(j);
        args.remove(j);
        // replace a2 by s/a1
        let c = ops::div(&ops::mul(&c2, &x), args[i].arg(0));
        cs[i] = ops::add(&cs[i], &radsimp_(&c));
    }
}
