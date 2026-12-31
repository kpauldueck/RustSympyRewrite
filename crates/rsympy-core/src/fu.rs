//! `sympy.simplify.fu`: the trigonometric transformation rules of Fu,
//! Zhong and Zeng, and the `fu` simplifier that combines them.
//!
//! Ported from SymPy 1.14 (BSD licence, see `oracle/suite/LICENSE-SYMPY`).
//! `TR8` is [`tr8`], and so on. A rule with options has a second function
//! that takes them (`tr5_with`); the plain one uses SymPy's defaults, so it
//! can go into a [`Tree`].
//!
//! SymPy iterates sets in `_TR11` and `hyper_as_trig`; both use first-seen
//! order here.

mod hyper;
mod split;

pub use hyper::{HyperbolicInverse, hyper_as_trig, osborne, osbornei};
pub use split::{
    AddendKey, FactoredSum, TrigSplit, as_f_sign_1, process_common_addends, trig_split,
};

use crate::add::{self, add};
use crate::basic::Pattern;
use crate::compare::{ordered, ordered_rows, py_sort_by};
use crate::ctx;
use crate::error::{ErrorKind, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::exprtools::{factor_terms, gcd_terms};
use crate::functions::factorials::binomial;
use crate::functions::{Hints, call, call_with, cos, sin};
use crate::generated::{ClassId as C, Tag};
use crate::matching::{ReplaceQuery, replace_where};
use crate::memo::{Call, of_one};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::factor;
use crate::power::pow;
use crate::py::PyDict;
use crate::simplify::signsimp;
use crate::simptools::count_ops;
use crate::strategies::fixed::{Rule, Tree, greedy, identity, min_by_key};
use crate::traversal;

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn tan(x: &Expr) -> Expr {
    call(C::Tan, vec![x.clone()])
}

fn cot(x: &Expr) -> Expr {
    call(C::Cot, vec![x.clone()])
}

/// `1/x`.
fn inverse(x: &Expr) -> Expr {
    ops::div(&s::one(), x)
}

/// `cls(x, evaluate=False)`.
fn unevaluated(cls: C, x: &Expr) -> Expr {
    call_with(cls, vec![x.clone()], Some(false))
}

fn is_sin_or_cos(e: &Expr) -> bool {
    e.is_cls(C::Sin) || e.is_cls(C::Cos)
}

fn is_trig(e: &Expr) -> bool {
    e.is_a(Tag::TrigonometricFunction)
}

/// `(a op b) == True` for a comparison of expressions.
fn holds(relation: &Expr) -> bool {
    relation.is_cls(C::BooleanTrue)
}

fn negative(e: &Expr) -> bool {
    ops::lt(e, &s::zero()).truthy()
}

fn positive(e: &Expr) -> bool {
    ops::gt(e, &s::zero()).truthy()
}

/// `e.is_integer or b.is_positive`: when `b**e` splits like a product.
fn splits(b: &Expr, e: &Expr) -> bool {
    e.is_integer() == Some(true) || b.is_positive() == Some(true)
}

/// `bottom_up(rv, f)`.
fn bottom_up(rv: &Expr, f: impl Fn(&Expr) -> Expr) -> Expr {
    traversal::bottom_up(rv, &f, false)
}

/// `Mul(*[b**e for b, e in powers])`.
fn product<'a>(powers: impl IntoIterator<Item = &'a (Expr, Expr)>) -> Expr {
    mul(powers.into_iter().map(|(b, e)| pow(b, e)).collect())
}

/// `TR0(rv)`: collects like terms and factors of a rational expression.
pub fn tr0(rv: &Expr) -> Expr {
    factor(&rv.normal()).expand(true, &Hints::default())
}

/// `TR1(rv)`: `sec` and `csc` as `1/cos` and `1/sin`.
pub fn tr1(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| match rv.cls() {
        C::Sec => inverse(&cos(rv.arg(0))),
        C::Csc => inverse(&sin(rv.arg(0))),
        _ => rv.clone(),
    })
}

/// `TR2(rv)`: `tan` and `cot` as `sin/cos` and `cos/sin`.
pub fn tr2(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| match rv.cls() {
        C::Tan => sin(rv.arg(0)) / cos(rv.arg(0)),
        C::Cot => cos(rv.arg(0)) / sin(rv.arg(0)),
        _ => rv.clone(),
    })
}

/// `TR2i(rv)`: ratios of `sin` and `cos` as `tan`.
pub fn tr2i(rv: &Expr) -> Expr {
    tr2i_with(rv, false)
}

/// The factors of one side of a fraction in [`tr2i_with`]: an exponent is
/// `None` once its factor is used.
type Powers = PyDict<Expr, Option<Expr>>;

/// `TR2i(rv, half)`: with `half`, `sin(x)/(cos(x) + 1)` also becomes
/// `tan(x/2)`.
pub fn tr2i_with(rv: &Expr, half: bool) -> Expr {
    // which factors can take part
    let ok = |k: &Expr, e: &Expr| {
        // (SymPy also looks for `ai.base is cos` here, comparing an
        // expression with a class, which never holds)
        splits(k, e)
            && (is_sin_or_cos(k)
                || half
                    && k.is_Add()
                    && k.args()
                        .iter()
                        .any(|a| a.mul_args().iter().any(|ai| ai.is_cls(C::Cos))))
    };
    let split = |e: &Expr| -> (Powers, Vec<(Expr, Expr)>) {
        let (mut keep, mut done) = (PyDict::new(), Vec::new());
        for (k, x) in e.as_powers_dict() {
            let x = x.to_expr();
            if ok(&k, &x) {
                keep.insert(k, Some(x));
            } else {
                done.push((k, x));
            }
        }
        (keep, done)
    };
    let factorize = |d: &mut Powers, done: &mut Vec<(Expr, Expr)>| {
        let mut newk = Vec::new();
        for k in d.keys() {
            if k.is_Add() && k.args().len() > 1 {
                let knew = if half {
                    factor(k)
                } else {
                    factor_terms(k, false, false, false, true)
                };
                if knew != *k {
                    newk.push((k.clone(), knew));
                }
            }
        }
        if newk.is_empty() {
            return;
        }
        for (k, _) in &newk {
            d.remove(k);
        }
        let newk = mul(newk.into_iter().map(|(_, knew)| knew).collect());
        for (k, x) in newk.as_powers_dict() {
            // d is a defaultdict(int): the lookup leaves a 0 behind
            let old = d.setdefault_with(k.clone(), || Some(s::zero()));
            let v = old.clone().expect("not used yet") + x.to_expr();
            if ok(&k, &v) {
                *old = Some(v);
            } else {
                done.push((k, v));
            }
        }
    };

    bottom_up(rv, |rv| {
        if !rv.is_Mul() {
            return rv.clone();
        }
        let (n, d) = rv.as_numer_denom();
        if n.is_Atom() || d.is_Atom() {
            return rv.clone();
        }
        let (mut n, mut ndone) = split(&n);
        if n.is_empty() {
            return rv.clone();
        }
        let (mut d, mut ddone) = split(&d);
        if d.is_empty() {
            return rv.clone();
        }
        factorize(&mut n, &mut ndone);
        factorize(&mut d, &mut ddone);

        // joining
        let mut t = Vec::new();
        for (k, slot) in n.iter_mut() {
            let Some(e) = slot.clone() else { continue };
            // whether the denominator has `a` to the same power
            let pairs = |d: &Powers, a: &Expr| d.get(a).is_some_and(|x| x.as_ref() == Some(&e));
            let (partner, new) = if k.is_cls(C::Sin) {
                let x = k.arg(0);
                let a = unevaluated(C::Cos, x);
                if pairs(&d, &a) {
                    (a, pow(&tan(x), &e))
                } else if half {
                    let a1 = ops::add(&s::one(), &a);
                    if !pairs(&d, &a1) {
                        continue;
                    }
                    (a1, pow(&tan(&(x / 2)), &e))
                } else {
                    continue;
                }
            } else if k.is_cls(C::Cos) {
                let a = unevaluated(C::Sin, k.arg(0));
                if !pairs(&d, &a) {
                    continue;
                }
                (a, pow(&tan(k.arg(0)), &-&e))
            } else if half && k.is_Add() && k.arg(0).is_cls(C::One) && k.arg(1).is_cls(C::Cos) {
                let x = k.arg(1).arg(0);
                let a = unevaluated(C::Sin, x);
                if !(pairs(&d, &a) && splits(&a, &e)) {
                    continue;
                }
                (a, pow(&tan(&(x / 2)), &-&e))
            } else {
                continue;
            };
            t.push(new);
            *slot = None;
            d.insert(partner, None);
        }
        if t.is_empty() {
            return rv.clone();
        }
        let left = |d: &Powers| -> Vec<Expr> {
            d.iter()
                .filter_map(|(b, e)| Some((b, e.as_ref().filter(|e| e.truthy())?)))
                .map(|(b, e)| pow(b, e))
                .collect()
        };
        t.extend(left(&n));
        let rv = mul(t) / mul(left(&d));
        rv * (product(&ndone) / product(&ddone))
    })
}

/// `TR3(rv)`: brings the arguments of trigonometric functions into a
/// canonical form (`sin(-a)` to `-sin(a)`, angles between pi/4 and pi/2 to
/// the cofunction).
pub fn tr3(rv: &Expr) -> Expr {
    let f = |rv: &Expr| {
        if !is_trig(rv) {
            return rv.clone();
        }
        let rv = rv.func(vec![signsimp(rv.arg(0), None)]);
        if !is_trig(&rv) {
            return rv;
        }
        let complement = s::pi() / 2 - rv.arg(0);
        if (rv.arg(0) - s::pi() / 4).is_positive() == Some(true)
            && complement.is_positive() == Some(true)
        {
            let cofunction = match rv.cls() {
                C::Cos => C::Sin,
                C::Sin => C::Cos,
                C::Tan => C::Cot,
                C::Cot => C::Tan,
                C::Sec => C::Csc,
                C::Csc => C::Sec,
                _ => raise(ErrorKind::KeyError, rv.class_name()),
            };
            return call(cofunction, vec![complement]);
        }
        rv
    };
    // rebuild the numbers in the arguments, so that they evaluate
    let rv = replace_where(rv, &is_trig, &|x| {
        replace_where(x, &|n| n.is_number() && n.is_Mul(), &|n| {
            n.func(n.args().to_vec())
        })
    });
    bottom_up(&rv, f)
}

/// `TR4(rv)`: evaluates functions of the special angles (multiples of
/// pi/6 and pi/4) that were left unevaluated.
pub fn tr4(rv: &Expr) -> Expr {
    let special = |x: &Expr| {
        is_trig(x) && {
            let r = x.arg(0) / s::pi();
            r.is_Rational() && [1, 2, 3, 4, 6].iter().any(|q| r.q() == *q)
        }
    };
    replace_where(rv, &special, &|x| {
        let arg = x.arg(0);
        let arg = if arg.args().is_empty() {
            arg.clone()
        } else {
            arg.func(arg.args().to_vec())
        };
        x.func(vec![arg])
    })
}

/// `bool(perfect_power(n))`.
fn is_perfect_power(n: &Expr) -> bool {
    use rsympy_num::Int;
    let exponent =
        |n: &Int| ctx::with_nt(|nt| rsympy_ntheory::perfect_power(nt, n)).map(|(_, e)| e);
    let Some(r) = n.as_rational() else {
        negative(n); // n < 0 comes first, and can raise by itself
        raise(ErrorKind::ValueError, format!("{n} is not an integer"));
    };
    if n.is_Integer() {
        return exponent(&n.p()).is_some();
    }
    if r.is_negative() {
        let pp = is_perfect_power(&-n);
        if pp {
            crate::error::not_ported("perfect_power of a negative Rational");
        }
        return false;
    }
    if n.p() == 1 {
        return exponent(&n.q()).is_some();
    }
    match (exponent(&n.p()), exponent(&n.q())) {
        (Some(mut a), Some(mut b)) => {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a != 1
        }
        _ => false,
    }
}

/// The options of `_TR56`.
#[derive(Clone, Copy, Debug)]
pub struct PowerLimit {
    /// The largest exponent that is changed.
    pub max: i64,
    /// Whether an exponent must be a perfect power (`f**8` is changed,
    /// `f**6` is not).
    pub pow: bool,
}

impl Default for PowerLimit {
    fn default() -> PowerLimit {
        PowerLimit { max: 4, pow: false }
    }
}

/// `_TR56(rv, f, g, h, max, pow)`: replaces `f(x)**2` with `h(g(x)**2)`,
/// and the higher powers of `f` that `limit` allows.
pub fn tr56(rv: &Expr, f: C, g: C, h: &dyn Fn(&Expr) -> Expr, limit: PowerLimit) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Pow() && rv.arg(0).is_cls(f)) {
            return rv.clone();
        }
        let (base, exp) = (rv.arg(0), rv.arg(1));
        if exp.is_real() != Some(true)
            || holds(&ops::lt(exp, &s::zero()))
            || holds(&ops::gt(exp, &int(limit.max)))
            || *exp == s::one()
        {
            return rv.clone();
        }
        let square = || h(&call(g, vec![base.arg(0).clone()]).powi(2));
        if *exp == int(2) {
            return square();
        }
        let parity = ops::rem(exp, &int(2));
        if parity == s::one() {
            let e = ops::floordiv(exp, &int(2));
            return call(f, vec![base.arg(0).clone()]) * pow(&square(), &e);
        }
        if *exp == int(4) {
            return square().powi(2);
        }
        let blocked = if limit.pow {
            !is_perfect_power(exp)
        } else {
            parity.truthy()
        };
        if blocked {
            return rv.clone();
        }
        pow(&square(), &ops::floordiv(exp, &int(2)))
    })
}

fn one_minus(x: &Expr) -> Expr {
    ops::sub(&s::one(), x)
}

fn one_plus(x: &Expr) -> Expr {
    ops::add(&s::one(), x)
}

fn minus_one(x: &Expr) -> Expr {
    ops::sub(x, &s::one())
}

/// `TR5(rv)`: `sin(x)**2` as `1 - cos(x)**2`.
pub fn tr5(rv: &Expr) -> Expr {
    tr5_with(rv, PowerLimit::default())
}

/// `TR5(rv, max, pow)`.
pub fn tr5_with(rv: &Expr, limit: PowerLimit) -> Expr {
    tr56(rv, C::Sin, C::Cos, &one_minus, limit)
}

/// `TR6(rv)`: `cos(x)**2` as `1 - sin(x)**2`.
pub fn tr6(rv: &Expr) -> Expr {
    tr6_with(rv, PowerLimit::default())
}

/// `TR6(rv, max, pow)`.
pub fn tr6_with(rv: &Expr, limit: PowerLimit) -> Expr {
    tr56(rv, C::Cos, C::Sin, &one_minus, limit)
}

/// `TR7(rv)`: `cos(x)**2` as `(1 + cos(2*x))/2`.
pub fn tr7(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Pow() && rv.arg(0).is_cls(C::Cos) && *rv.arg(1) == int(2)) {
            return rv.clone();
        }
        one_plus(&cos(&(int(2) * rv.arg(0).arg(0)))) / 2
    })
}

/// `TR8(rv)`: products of `sin` and `cos` as sums.
pub fn tr8(rv: &Expr) -> Expr {
    tr8_with(rv, true)
}

/// `TR8(rv, first)`: `first` is false when the numerator and denominator
/// are already apart.
pub fn tr8_with(rv: &Expr, first: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Mul() || rv.is_Pow() && is_sin_or_cos(rv.arg(0)) && splits(rv.arg(0), rv.arg(1)))
        {
            return rv.clone();
        }

        if first {
            return of_one(Call::Tr8, rv, tr8_fraction);
        }

        let (mut c, mut s, mut args) = (Vec::new(), Vec::new(), Vec::new());
        for a in rv.mul_args() {
            if is_sin_or_cos(&a) {
                let list = if a.is_cls(C::Cos) { &mut c } else { &mut s };
                list.push(a.arg(0).clone());
            } else if a.is_Pow()
                && a.arg(1).is_Integer()
                && positive(a.arg(1))
                && is_sin_or_cos(a.arg(0))
            {
                let base = a.arg(0);
                let list = if base.is_cls(C::Cos) { &mut c } else { &mut s };
                let count = a.arg(1).p().as_i64().unwrap_or_else(|| {
                    raise(
                        ErrorKind::OverflowError,
                        "cannot fit 'int' into an index-sized integer",
                    )
                });
                let count = usize::try_from(count).expect("positive");
                list.extend(rsympy_num::limit::repeated(base.arg(0), count).cloned());
            } else {
                args.push(a);
            }
        }
        if !(!c.is_empty() && !s.is_empty() || c.len() > 1 || s.len() > 1) {
            return rv.clone();
        }

        for _ in 0..c.len().min(s.len()) {
            rsympy_num::limit::tick();
            let a1 = s.pop().expect("counted above");
            let a2 = c.pop().expect("counted above");
            args.push((sin(&(&a1 + &a2)) + sin(&(a1 - a2))) / 2);
        }
        while c.len() > 1 {
            let (a1, a2) = pop_pair(&mut c);
            args.push((cos(&(&a1 + &a2)) + cos(&(a1 - a2))) / 2);
        }
        args.extend(c.pop().map(|x| cos(&x)));
        while s.len() > 1 {
            let (a1, a2) = pop_pair(&mut s);
            args.push((-cos(&(&a1 + &a2)) + cos(&(a1 - a2))) / 2);
        }
        args.extend(s.pop().map(|x| sin(&x)));
        tr8(&expand_mul(&mul(args), true))
    })
}

/// What `TR8` makes of a product or power, its numerator and denominator
/// one after the other.
fn tr8_fraction(rv: &Expr) -> Expr {
    let (n, d) = rv.as_numer_denom();
    let (n, d) = (expand_mul(&n, true), expand_mul(&d, true));
    let newn = tr8_with(&n, false);
    let newd = tr8_with(&d, false);
    if newn == n && newd == d {
        return rv.clone();
    }
    let rv = gcd_terms(&(newn / newd), false, true, true);
    if rv.is_Mul() && rv.arg(0).is_Rational() && rv.args().len() == 2 && rv.arg(1).is_Add() {
        let (c, m) = rv.as_coeff_Mul(false);
        return mul(vec![c, m]);
    }
    rv
}

/// `(v.pop(), v.pop())`.
fn pop_pair(v: &mut Vec<Expr>) -> (Expr, Expr) {
    rsympy_num::limit::tick();
    let last = v.pop().expect("two items");
    (last, v.pop().expect("two items"))
}

/// Combines the terms of the sum `rv` in pairs: `two_terms` rewrites a
/// sum of two terms, or gives `None` when it does not apply. (The function
/// `do` in `TR9` and `TR10i`, which `what` is.)
fn combine_pairs(what: Call, rv: &Expr, two_terms: &dyn Fn(&Expr, &Expr) -> Option<Expr>) -> Expr {
    if !rv.is_Add() {
        return rv.clone();
    }
    of_one(what, rv, |rv| combine_terms(what, rv, two_terms))
}

fn combine_terms(what: Call, rv: &Expr, two_terms: &dyn Fn(&Expr, &Expr) -> Option<Expr>) -> Expr {
    let args = ordered(rv.args().to_vec());
    if let [a, b] = args.as_slice() {
        return two_terms(a, b).unwrap_or_else(|| rv.clone());
    }
    let mut args: Vec<Option<Expr>> = args.into_iter().map(Some).collect();
    let mut hit = false;
    for i in 0..args.len() {
        let Some(ai) = args[i].clone() else { continue };
        for j in i + 1..args.len() {
            let Some(aj) = &args[j] else { continue };
            let was = &ai + aj;
            let new = combine_pairs(what, &was, two_terms);
            if new != was {
                args[i] = Some(new);
                args[j] = None;
                hit = true;
                break; // go to next i
            }
        }
    }
    if !hit {
        return rv.clone();
    }
    let rv = add(args.into_iter().flatten().filter(Expr::truthy).collect());
    // (combine_pairs leaves anything but an Add alone)
    combine_pairs(what, &rv, two_terms)
}

/// `TR9(rv)`: sums of two `cos` or two `sin` as products.
pub fn tr9(rv: &Expr) -> Expr {
    let two_terms = |a: &Expr, b: &Expr| {
        let split = trig_split(a, b, false)?;
        let TrigSplit { gcd, n1, n2, .. } = &split;
        let (mut a, mut b) = (&split.a, &split.b);
        let half_sum = |a: &Expr, b: &Expr| (a + b) / 2;
        let half_difference = |a: &Expr, b: &Expr| (a - b) / 2;
        if n1 == n2 {
            let f = if split.same { cos } else { sin };
            return Some(gcd * *n1 * 2 * f(&half_sum(a, b)) * cos(&half_difference(a, b)));
        }
        if *n1 < 0 {
            (a, b) = (b, a);
        }
        Some(if split.same {
            int(-2) * gcd * sin(&half_sum(a, b)) * sin(&half_difference(a, b))
        } else {
            int(2) * gcd * cos(&half_sum(a, b)) * sin(&half_difference(a, b))
        })
    };
    bottom_up(rv, |rv| {
        if !rv.is_Add() {
            return rv.clone();
        }
        process_common_addends(
            rv,
            &|e| combine_pairs(Call::Tr9Do, e, &two_terms),
            None,
            true,
        )
    })
}

/// The terms of a sum in the order in which the angle-sum rules take them
/// off (`list(ordered(args))`, or as they are after the first step), as
/// `(last, sum of the others)`.
fn split_last(arg: &Expr, first: bool) -> (Expr, Expr) {
    let mut args = arg.args().to_vec();
    if first {
        args = ordered(args);
    }
    let a = args.pop().expect("an Add has args");
    (a, add::from_args(args, None))
}

/// `TR10(rv)`: `sin` and `cos` of sums as sums of products.
pub fn tr10(rv: &Expr) -> Expr {
    tr10_with(rv, true)
}

/// `TR10(rv, first)`: `first` is false when the terms are sorted already.
pub fn tr10_with(rv: &Expr, first: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !is_sin_or_cos(rv) || !rv.arg(0).is_Add() {
            return rv.clone();
        }
        let is_sin = rv.is_cls(C::Sin);
        let (a, b) = split_last(rv.arg(0), first);
        if b.is_Add() {
            if is_sin {
                sin(&a) * tr10_with(&cos(&b), false) + cos(&a) * tr10_with(&sin(&b), false)
            } else {
                cos(&a) * tr10_with(&cos(&b), false) - sin(&a) * tr10_with(&sin(&b), false)
            }
        } else if is_sin {
            sin(&a) * cos(&b) + cos(&a) * sin(&b)
        } else {
            cos(&a) * cos(&b) - sin(&a) * sin(&b)
        }
    })
}

/// `TR10i(rv)`: sums of products of `sin` and `cos` as a function of a sum.
pub fn tr10i(rv: &Expr) -> Expr {
    let two_terms = |a: &Expr, b: &Expr| {
        let TrigSplit {
            gcd,
            n1,
            n2,
            a,
            b,
            same,
        } = trig_split(a, b, true)?;
        let gcd = int(n1) * gcd;
        Some(match (same, n1 == n2) {
            (true, true) => gcd * cos(&(a - b)),
            (true, false) => gcd * cos(&(a + b)),
            (false, true) => gcd * sin(&(a + b)),
            (false, false) => gcd * sin(&(b - a)),
        })
    };
    let combine = |e: &Expr| combine_pairs(Call::Tr10iDo, e, &two_terms);
    let symbols = |x: &Expr| ordered(x.free_symbols());
    bottom_up(rv, |rv| {
        if !rv.is_Add() {
            return rv.clone();
        }
        let mut rv = process_common_addends(rv, &combine, Some(&symbols), true);
        // pairs whose coefficients have the ratio sqrt(3) were in
        // different groups so far
        while rv.is_Add() {
            match combine_by_radical(&rv, &combine) {
                Some(new) => rv = new,
                None => {
                    rv = combine(&rv); // resolves any new pairs
                    break;
                }
            }
        }
        rv
    })
}

/// One pass over the terms of `rv` grouped by the square root in them:
/// combines the terms of groups that differ by a factor of sqrt(3).
fn combine_by_radical(rv: &Expr, combine: &dyn Fn(&Expr) -> Expr) -> Option<Expr> {
    let mut byrad: PyDict<Expr, Vec<Option<Expr>>> = PyDict::new();
    for a in rv.args() {
        let is_root =
            |ai: &&Expr| ai.is_Pow() && ai.arg(1).is_cls(C::Half) && ai.arg(0).is_Integer();
        let root = if a.is_Mul() {
            a.args().iter().find(is_root).cloned()
        } else {
            None
        };
        byrad
            .setdefault_with(root.unwrap_or_else(s::one), Vec::new)
            .push(Some(a.clone()));
    }

    let root3 = pow(&int(3), &s::half());
    let inverse_root3 = inverse(&root3);
    let mut args = Vec::new();
    let radicals: Vec<Expr> = byrad.keys().cloned().collect();
    for a in &radicals {
        // (SymPy does not multiply the second one by a)
        for b in [&root3 * a, inverse_root3.clone()] {
            let Some(size_b) = byrad.get(&b).map(Vec::len) else {
                continue;
            };
            for i in 0..byrad.get(a).map_or(0, Vec::len) {
                for j in 0..size_b {
                    let Some(x) = byrad.get(a).and_then(|v| v[i].clone()) else {
                        break;
                    };
                    let Some(y) = byrad.get(&b).and_then(|v| v[j].clone()) else {
                        continue;
                    };
                    let was = x + y;
                    let new = combine(&was);
                    if new != was {
                        args.push(new);
                        byrad.get_mut(a).expect("a group")[i] = None;
                        byrad.get_mut(&b).expect("a group")[j] = None;
                        break;
                    }
                }
            }
        }
    }
    if args.is_empty() {
        return None;
    }
    args.extend(
        byrad
            .values()
            .map(|v| add(v.iter().flatten().filter(|e| e.truthy()).cloned().collect())),
    );
    Some(add(args))
}

/// `TR11(rv)`: `sin` and `cos` of double angles as products.
pub fn tr11(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| {
        if !is_sin_or_cos(rv) || rv.arg(0).is_Number() {
            return rv.clone();
        }
        // only when the numerator of the leading coefficient is even
        let (c, m) = rv.arg(0).as_coeff_Mul(true);
        if !c.p().is_even() {
            return rv.clone();
        }
        let half_p = ops::floordiv(&Expr::integer(c.p()), &int(2));
        let arg = half_p * m / Expr::integer(c.q());
        let c = tr11(&cos(&arg));
        let s = tr11(&sin(&arg));
        if rv.is_cls(C::Sin) {
            int(2) * s * c
        } else {
            c.powi(2) - s.powi(2)
        }
    })
}

/// `TR11(rv, base)`: only the functions of `2*base` are rewritten.
pub fn tr11_base(rv: &Expr, base: &Expr) -> Expr {
    if !base.truthy() {
        return tr11(rv);
    }
    bottom_up(rv, |rv| {
        if !is_sin_or_cos(rv) {
            return rv.clone();
        }
        // 2*base can evaluate to another angle, with a sign
        let mut t = rv.func(vec![base * 2]);
        let mut co = s::one();
        if t.is_Mul() {
            (co, t) = t.as_coeff_Mul(false);
        }
        if !is_sin_or_cos(&t) || rv.arg(0) != t.arg(0) {
            return rv.clone();
        }
        let (c, s) = (cos(base), sin(base));
        if rv.is_cls(C::Cos) {
            (c.powi(2) - s.powi(2)) / co
        } else {
            int(2) * c * s / co
        }
    })
}

/// The arguments of the `sin` and `cos` factors of a product, without
/// repetition.
#[derive(Default)]
struct SinCosArgs {
    sin: Vec<Expr>,
    cos: Vec<Expr>,
}

impl SinCosArgs {
    fn of(flat: &Expr) -> SinCosArgs {
        let mut args = SinCosArgs::default();
        for fi in flat.mul_args() {
            let (b, e) = fi.as_base_exp();
            if e.is_Integer() && positive(&e) && is_sin_or_cos(&b) {
                let list = if b.is_cls(C::Cos) {
                    &mut args.cos
                } else {
                    &mut args.sin
                };
                if !list.contains(b.arg(0)) {
                    list.push(b.arg(0).clone());
                }
            }
        }
        args
    }
}

/// `_TR11(rv)`: uses the double-angle formula where it cancels against a
/// half angle on the other side of the fraction.
pub fn tr11_half(rv: &Expr) -> Expr {
    fn halve(rv: Expr, sines: &[Expr], other: &mut SinCosArgs) -> Expr {
        let mut rv = rv;
        for arg in sines {
            let half = arg / 2;
            let list = if other.cos.contains(&half) {
                &mut other.cos
            } else if other.sin.contains(&half) {
                &mut other.sin
            } else {
                continue;
            };
            rv = tr11_base(&rv, &half);
            list.retain(|x| *x != half);
        }
        rv
    }
    bottom_up(rv, |rv| {
        if !rv.is_a(Tag::Expr) {
            return rv.clone();
        }
        let (n, d) = rv.as_numer_denom();
        let (mut num_args, mut den_args) = (SinCosArgs::of(&n), SinCosArgs::of(&d));
        let rv = halve(rv.clone(), &num_args.sin, &mut den_args);
        halve(rv, &den_args.sin, &mut num_args)
    })
}

/// `TR12(rv)`: `tan` of sums in terms of `tan` of the terms.
pub fn tr12(rv: &Expr) -> Expr {
    tr12_with(rv, true)
}

/// `TR12(rv, first)`: `first` is false when the terms are sorted already.
pub fn tr12_with(rv: &Expr, first: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !rv.is_cls(C::Tan) || !rv.arg(0).is_Add() {
            return rv.clone();
        }
        let (a, b) = split_last(rv.arg(0), first);
        let mut tb = tan(&b);
        if b.is_Add() {
            tb = tr12_with(&tb, false);
        }
        let ta = tan(&a);
        (&ta + &tb) / one_minus(&(ta * tb))
    })
}

/// `Add(*[t.args[0] for t in terms])`.
fn sum_of_arguments(terms: &[Expr]) -> Expr {
    add(terms.iter().map(|t| t.arg(0).clone()).collect())
}

/// `TR12i(rv)`: `(tan(x) + tan(y))/(tan(x)*tan(y) - 1)` as `-tan(x + y)`.
pub fn tr12i(rv: &Expr) -> Expr {
    // g*(tan(x)*tan(y) - 1) as (g, x + y)
    let denominator = |di: &Expr| {
        let FactoredSum { g, a, s, exact } = as_f_sign_1(di)?;
        // (SymPy compares by identity with S.NegativeOne, which a Python
        // int is not)
        let matches = exact
            && s == -1
            && a.is_Mul()
            && a.args().len() == 2
            && a.args().iter().all(|t| t.is_cls(C::Tan));
        matches.then(|| (g, sum_of_arguments(a.args())))
    };
    // tan(x) + tan(y) as x + y
    let numerator = |ni: &Expr| {
        let matches =
            ni.is_Add() && ni.args().len() == 2 && ni.args().iter().all(|t| t.is_cls(C::Tan));
        matches.then(|| sum_of_arguments(ni.args()))
    };
    // factor(args[i]), its factors appended to args
    let factor_in_place = |args: &mut Vec<Expr>, i: usize| {
        let new = factor(&args[i]);
        if new.is_Mul() {
            args.extend_from_slice(new.args());
            args[i] = s::one();
        }
    };

    bottom_up(rv, |rv| {
        if !(rv.is_Add() || rv.is_Mul() || rv.is_Pow()) {
            return rv.clone();
        }
        let (n, d) = rv.as_numer_denom();
        if d.args().is_empty() || n.args().is_empty() {
            return rv.clone();
        }

        let mut dok: PyDict<Expr, Expr> = PyDict::new();
        let mut d_args = d.mul_args();
        let mut i = 0;
        while i < d_args.len() {
            let di = d_args[i].clone();
            if let Some((g, s)) = denominator(&di) {
                dok.insert(s, s::one());
                d_args[i] = g;
            } else if di.is_Add() {
                factor_in_place(&mut d_args, i);
            } else if di.is_Pow() && splits(di.arg(0), di.arg(1)) {
                if let Some((g, s)) = denominator(di.arg(0)) {
                    dok.insert(s, di.arg(1).clone());
                    d_args[i] = pow(&g, di.arg(1));
                } else {
                    factor_in_place(&mut d_args, i);
                }
            }
            i += 1;
        }
        if dok.is_empty() {
            return rv.clone();
        }

        let mut n_args = factor_terms(&n, false, false, false, true).mul_args();
        let mut hit = false;
        let mut i = 0;
        while i < n_args.len() {
            let ni = n_args[i].clone();
            let mut left = s::one();
            let mut sum = numerator(&ni);
            if sum.is_none() {
                sum = numerator(&-&ni);
                if sum.is_some() {
                    left = s::negative_one();
                } else if ni.is_Add() {
                    factor_in_place(&mut n_args, i);
                } else if ni.is_Pow() && splits(ni.arg(0), ni.arg(1)) {
                    // (SymPy drops the exponent)
                    sum = numerator(ni.arg(0));
                    if sum.is_none() {
                        factor_in_place(&mut n_args, i);
                    }
                }
            }
            if let Some(s) = sum {
                hit = true;
                let ed = dok
                    .get(&s)
                    .cloned()
                    .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("{s}")));
                if let Some(newed) = ed.extract_additively(&s::one()) {
                    if newed.truthy() {
                        dok.insert(s.clone(), newed);
                    } else {
                        dok.remove(&s);
                    }
                }
                n_args[i] = left * -tan(&s);
            }
            i += 1;
        }
        if !hit {
            return rv.clone();
        }
        // (SymPy adds the tangents of the terms here, not multiplies them)
        let rest = dok
            .iter()
            .map(|(i, e)| pow(&minus_one(&add(i.args().iter().map(tan).collect())), e))
            .collect();
        mul(n_args) / mul(d_args) / mul(rest)
    })
}

/// `TR13(rv)`: products of two `tan` or two `cot` as sums.
pub fn tr13(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| {
        if !rv.is_Mul() {
            return rv.clone();
        }
        let (mut t, mut c, mut args) = (Vec::new(), Vec::new(), Vec::new());
        for a in rv.args() {
            match a.cls() {
                C::Tan => t.push(a.arg(0).clone()),
                C::Cot => c.push(a.arg(0).clone()),
                _ => args.push(a.clone()),
            }
        }
        if t.len() < 2 && c.len() < 2 {
            return rv.clone();
        }
        while t.len() > 1 {
            let (t1, t2) = pop_pair(&mut t);
            let both = tan(&(&t1 + &t2));
            args.push(one_minus(&(tan(&t1) / &both + tan(&t2) / &both)));
        }
        args.extend(t.pop().map(|x| tan(&x)));
        while c.len() > 1 {
            let (t1, t2) = pop_pair(&mut c);
            let both = cot(&(&t1 + &t2));
            args.push(one_plus(&(cot(&t1) * &both)) + cot(&t2) * &both);
        }
        args.extend(c.pop().map(|x| cot(&x)));
        mul(args)
    })
}

/// `TRmorrie(rv)`: `cos(x)*cos(2*x)*...*cos(2**(k-1)*x)` as
/// `sin(2**k*x)/(2**k*sin(x))` (Morrie's law).
pub fn tr_morrie(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| {
        if !rv.is_Mul() {
            return rv.clone();
        }
        let (n, d) = rv.as_numer_denom();
        morrie_product(&n) / morrie_product(&d)
    })
}

/// [`tr_morrie`] for one side of a fraction.
fn morrie_product(rv: &Expr) -> Expr {
    if !rv.is_Mul() {
        return rv.clone();
    }
    // {a: [k, ...]} for the factors cos(k*a), and their exponents
    let mut args: PyDict<Expr, Vec<Expr>> = PyDict::new();
    let mut coss: PyDict<Expr, Expr> = PyDict::new();
    let mut other = Vec::new();
    for c in rv.args() {
        let (b, e) = c.as_base_exp();
        if e.is_Integer() && b.is_cls(C::Cos) {
            let (co, a) = b.arg(0).as_coeff_Mul(false);
            args.setdefault_with(a, Vec::new).push(co);
            coss.insert(b, e);
        } else {
            other.push(c.clone());
        }
    }
    let exponent = |coss: &PyDict<Expr, Expr>, key: &Expr| {
        coss.get(key)
            .cloned()
            .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("{key}")))
    };

    let two = int(2);
    let mut new = Vec::new();
    for (a, c) in args.iter_mut() {
        py_sort_by(c, |x, y| ops::lt(x, y).truthy());
        while let Some(ci) = c.first().cloned() {
            let mut doubles = Vec::new();
            let mut cc = ci.clone();
            while c.contains(&cc) {
                let next = &cc * 2;
                doubles.push(cc);
                cc = next;
            }
            if doubles.len() > 1 {
                let k = two.powi(doubles.len() as i64);
                let newarg = sin(&(&k * &ci * a)) / &k / sin(&(&ci * a));
                // how many times the whole chain can be taken
                let keys: Vec<Expr> = doubles
                    .iter()
                    .map(|cc| unevaluated(C::Cos, &(a * cc)))
                    .collect();
                let mut take: Option<Expr> = None;
                for key in keys.iter().rev() {
                    let e = exponent(&coss, key);
                    // min(e, take or e)
                    take = Some(match take.filter(Expr::truthy) {
                        Some(t) if ops::lt(&t, &e).truthy() => t,
                        _ => e,
                    });
                }
                let take = take.expect("at least two factors");
                for (key, cc) in keys.iter().zip(&doubles) {
                    let left = exponent(&coss, key) - &take;
                    let used_up = !left.truthy();
                    coss.insert(key.clone(), left);
                    if used_up {
                        let at = c.iter().position(|x| x == cc).expect("found above");
                        c.remove(at);
                    }
                }
                new.push(pow(&newarg, &take));
            } else {
                let b = cos(&(c.remove(0) * a));
                let e = exponent(&coss, &b);
                other.push(pow(&b, &e));
            }
        }
    }
    if new.is_empty() {
        return rv.clone();
    }
    // (nothing is left in args)
    new.extend(other);
    mul(new)
}

/// A factor `(g*(f + si))**e` in [`tr14`]; `a` is the base as it was.
struct SignedPower {
    g: Expr,
    e: Expr,
    f: Expr,
    si: i64,
    a: Expr,
}

/// `TR14(rv)`: `(cos(x) - 1)*(cos(x) + 1)` as `-sin(x)**2`, and the same
/// for `sin`.
pub fn tr14(rv: &Expr) -> Expr {
    tr14_with(rv, true)
}

/// `TR14(rv, first)`: `first` is false when the numerator and denominator
/// are already apart.
pub fn tr14_with(rv: &Expr, first: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !rv.is_Mul() {
            return rv.clone();
        }
        if first {
            let (n, d) = rv.as_numer_denom();
            if !d.is_cls(C::One) {
                let newn = tr14_with(&n, false);
                let newd = tr14_with(&d, false);
                if newn != n || newd != d {
                    return newn / newd;
                }
                return rv.clone();
            }
        }

        let mut other = Vec::new();
        let mut process = Vec::new();
        for factor in rv.args() {
            let (a, e) = if factor.is_Pow() {
                let (b, e) = factor.as_base_exp();
                if !splits(&b, &e) {
                    other.push(factor.clone());
                    continue;
                }
                (b, e)
            } else {
                (factor.clone(), s::one())
            };
            match as_f_sign_1(&a) {
                Some(m) if is_sin_or_cos(&m.a) => process.push(SignedPower {
                    g: m.g,
                    e,
                    f: m.a,
                    si: m.s,
                    a,
                }),
                _ if e.is_cls(C::One) => other.push(a),
                _ => other.push(pow(&a, &e)),
            }
        }

        // like terms next to each other
        let mut process: std::collections::VecDeque<SignedPower> = ordered_rows(process, |t| {
            let is_number = if t.e.is_Number() {
                s::true_()
            } else {
                s::false_()
            };
            vec![
                t.g.clone(),
                is_number,
                t.e.clone(),
                t.f.clone(),
                int(t.si),
                t.a.clone(),
            ]
        })
        .into();

        let nother = other.len();
        while let Some(a) = process.pop_front() {
            let pairs = process.front().is_some_and(|b| {
                (a.e.is_Number() && b.e.is_Number() || a.e == b.e) && a.f == b.f && a.si != b.si
            });
            if !pairs {
                other.push(pow(&a.a, &a.e));
                continue;
            }
            let b = process.pop_front().expect("checked above");
            let t = if a.f.is_cls(C::Cos) { sin } else { cos };
            let identity = -&a.g * &b.g * t(a.f.arg(0)).powi(2);
            // min(a.e, b.e)
            let take = if a.e != b.e && ops::lt(&b.e, &a.e).truthy() {
                b.e.clone()
            } else {
                a.e.clone()
            };
            // put the remainder back
            for mut rest in [b, a] {
                if rest.e != take {
                    rest.e = &rest.e - &take;
                    process.push_front(rest);
                    break;
                }
            }
            other.push(pow(&identity, &take));
        }

        if other.len() == nother {
            return rv.clone();
        }
        mul(other)
    })
}

/// `TR15(rv)`: `sin(x)**-2` as `1 + cot(x)**2`.
pub fn tr15(rv: &Expr) -> Expr {
    tr15_with(rv, PowerLimit::default())
}

/// `TR15(rv, max, pow)`.
pub fn tr15_with(rv: &Expr, limit: PowerLimit) -> Expr {
    inverse_squares(rv, C::Sin, C::Cot, limit)
}

/// `TR16(rv)`: `cos(x)**-2` as `1 + tan(x)**2`.
pub fn tr16(rv: &Expr) -> Expr {
    tr16_with(rv, PowerLimit::default())
}

/// `TR16(rv, max, pow)`.
pub fn tr16_with(rv: &Expr, limit: PowerLimit) -> Expr {
    inverse_squares(rv, C::Cos, C::Tan, limit)
}

/// The body of `TR15` and `TR16`: `f(x)**-2` as `1 + g(x)**2`.
fn inverse_squares(rv: &Expr, f: C, g: C, limit: PowerLimit) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Pow() && rv.arg(0).is_cls(f)) {
            return rv.clone();
        }
        let (base, e) = (rv.arg(0), rv.arg(1));
        if ops::rem(e, &int(2)) == s::one() {
            // (TR16 calls TR15 here too, and neither passes its options)
            return tr15(&pow(base, &(e + 1))) / base;
        }
        let ia = inverse(rv);
        let a = tr56(&ia, f, g, &one_plus, limit);
        if a != ia { a } else { rv.clone() }
    })
}

/// `TR111(rv)`: negative powers of `tan`, `sin` and `cos` as powers of
/// `cot`, `csc` and `sec`.
pub fn tr111(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| {
        if !rv.is_Pow() {
            return rv.clone();
        }
        let (base, exp) = (rv.arg(0), rv.arg(1));
        if !(base.is_positive() == Some(true)
            || exp.is_integer() == Some(true) && exp.is_negative() == Some(true))
        {
            return rv.clone();
        }
        let reciprocal = match base.cls() {
            C::Tan => C::Cot,
            C::Sin => C::Csc,
            C::Cos => C::Sec,
            _ => return rv.clone(),
        };
        pow(&call(reciprocal, vec![base.arg(0).clone()]), &-exp)
    })
}

/// `TR22(rv)`: `tan(x)**2` as `sec(x)**2 - 1`, `cot(x)**2` as
/// `csc(x)**2 - 1`.
pub fn tr22(rv: &Expr) -> Expr {
    tr22_with(rv, PowerLimit::default())
}

/// `TR22(rv, max, pow)`.
pub fn tr22_with(rv: &Expr, limit: PowerLimit) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Pow() && (rv.arg(0).is_cls(C::Cot) || rv.arg(0).is_cls(C::Tan))) {
            return rv.clone();
        }
        let rv = tr56(rv, C::Tan, C::Sec, &minus_one, limit);
        tr56(&rv, C::Cot, C::Csc, &minus_one, limit)
    })
}

/// `TRpower(rv)`: positive integer powers of `sin` and `cos` as sums.
pub fn tr_power(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Pow() && is_sin_or_cos(rv.arg(0))) {
            return rv.clone();
        }
        let (b, n) = rv.as_base_exp();
        if !(n.is_Integer() && n.is_positive() == Some(true)) || !is_sin_or_cos(&b) {
            return rv.clone();
        }
        let x = b.arg(0);
        let is_cos = b.is_cls(C::Cos);
        let odd = n.is_odd() == Some(true);
        let half = ops::floordiv(&n, &int(2));
        let count = half.p().as_i64().unwrap_or_else(|| {
            raise(
                ErrorKind::OverflowError,
                "cannot fit 'int' into an index-sized integer",
            )
        }) + i64::from(odd);
        let f = if is_cos || !odd { cos } else { sin };
        let terms = (0..count)
            .map(|k| {
                let mut c = binomial(&n, &int(k));
                if !is_cos {
                    c = c * s::negative_one().powi(k);
                }
                c * f(&((&n - 2 * k) * x))
            })
            .collect();
        let mut c = pow(&int(2), &one_minus(&n));
        if !is_cos {
            c = c * pow(&s::negative_one(), &half);
        }
        let rv = c * add(terms);
        if odd {
            rv
        } else {
            rv + pow(&int(2), &-&n) * binomial(&n, &half)
        }
    })
}

/// `L(rv)`: the number of trigonometric functions in `rv`.
pub fn l(rv: &Expr) -> Expr {
    int(trig_count(rv))
}

fn trig_count(rv: &Expr) -> i64 {
    rv.count(&ReplaceQuery::Type(Pattern::Tag(
        Tag::TrigonometricFunction,
    ))) as i64
}

/// `FU`: the rules by their SymPy names.
pub const FU: [(&str, Rule); 24] = [
    ("TR0", tr0),
    ("TR1", tr1),
    ("TR2", tr2),
    ("TR3", tr3),
    ("TR4", tr4),
    ("TR5", tr5),
    ("TR6", tr6),
    ("TR7", tr7),
    ("TR8", tr8),
    ("TR9", tr9),
    ("TR10", tr10),
    ("TR10i", tr10i),
    ("TR11", tr11),
    ("TR12", tr12),
    ("TR13", tr13),
    ("L", l),
    ("TR2i", tr2i),
    ("TRmorrie", tr_morrie),
    ("TR12i", tr12i),
    ("TR14", tr14),
    ("TR15", tr15),
    ("TR16", tr16),
    ("TR111", tr111),
    ("TR22", tr22),
];

fn chain(rules: &[Rule]) -> Tree {
    Tree::Chain(rules.iter().map(|r| Tree::Rule(*r)).collect())
}

/// `RL1`: the rules for expressions with `tan` and `cot`.
pub fn rl1() -> Tree {
    chain(&[tr4, tr3, tr4, tr12, tr4, tr13, tr4, tr0])
}

/// `RL2`: the rules for expressions with `sin` and `cos`.
pub fn rl2() -> Tree {
    let rule = Tree::Rule;
    let ctr1 = Tree::Choice(vec![chain(&[tr5, tr0]), chain(&[tr6, tr0]), rule(identity)]);
    let ctr2 = Tree::Chain(vec![
        rule(tr11),
        Tree::Choice(vec![chain(&[tr5, tr0]), chain(&[tr6, tr0]), rule(tr0)]),
    ]);
    let ctr3 = Tree::Choice(vec![
        chain(&[tr_morrie, tr8, tr0]),
        chain(&[tr_morrie, tr8, tr10i, tr0]),
        rule(identity),
    ]);
    let ctr4 = Tree::Choice(vec![chain(&[tr4, tr10i]), rule(identity)]);
    Tree::Choice(vec![
        chain(&[tr4, tr3, tr10, tr4, tr3, tr11]),
        chain(&[tr5, tr7, tr11, tr4]),
        Tree::Chain(vec![
            ctr3,
            ctr1,
            rule(tr9),
            ctr2,
            rule(tr4),
            rule(tr9),
            rule(tr9),
            ctr4,
        ]),
        rule(identity),
    ])
}

/// `fu(rv)`: simplifies by the rules above, to the fewest trigonometric
/// functions and then the fewest operations.
pub fn fu(rv: &Expr) -> Expr {
    fu_with(rv, &|x| (trig_count(x), count_ops(x)))
}

/// `fu(rv, measure)`: simplifies to the smallest `measure`.
pub fn fu_with<K: PartialOrd>(rv: &Expr, measure: &dyn Fn(&Expr) -> K) -> Expr {
    let was = rv;
    if !rv.is_a(Tag::Expr) {
        return rv.func(rv.args().iter().map(|a| fu_with(a, measure)).collect());
    }
    let has = |e: &Expr, f: C, g: C| e.has_cls(f) || e.has_cls(g);
    let mut rv = tr1(rv);
    if has(&rv, C::Tan, C::Cot) {
        let rv1 = greedy(&rl1(), measure, &rv);
        if measure(&rv1) < measure(&rv) {
            rv = rv1;
        }
        if has(&rv, C::Tan, C::Cot) {
            rv = tr2(&rv);
        }
    }
    if has(&rv, C::Sin, C::Cos) {
        let rv1 = greedy(&rl2(), measure, &rv);
        let rv2 = tr8(&tr_morrie(&rv1));
        rv = min_by_key(vec![was.clone(), rv, rv1, rv2], measure);
    }
    min_by_key(vec![tr2i(&rv), rv], measure)
}

/// `sincos_to_sum(expr)`: products and powers of `sin` and `cos` as sums.
pub fn sincos_to_sum(expr: &Expr) -> Expr {
    if !(expr.has_cls(C::Cos) || expr.has_cls(C::Sin)) {
        return expr.clone();
    }
    tr8(&expand_mul(&tr_power(expr), true))
}
