//! `sympy/simplify/fu.py`: the trigonometric transformations of Fu, Zhong
//! and Zeng.
//!
//! What needs `factor` is not ported: `TR0` (and so `fu` of anything with a
//! sine, cosine, tangent or cotangent), and the sums that `TR12i` would
//! have to factor.

use crate::add::{self, add};
use crate::compare::ordered;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::exprtools::{Factors, factor_terms, gcd_terms, py_lt};
use crate::functions;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::traversal::bottom_up as walk;

fn bottom_up(rv: &Expr, f: impl Fn(&Expr) -> Expr) -> Expr {
    walk(rv, &f, false)
}

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn f(cls: C, arg: &Expr) -> Expr {
    functions::call(cls, vec![arg.clone()])
}

fn sin(x: &Expr) -> Expr {
    f(C::Sin, x)
}

fn cos(x: &Expr) -> Expr {
    f(C::Cos, x)
}

fn tan(x: &Expr) -> Expr {
    f(C::Tan, x)
}

/// `cls(x, evaluate=False)`.
fn held(cls: C, x: &Expr) -> Expr {
    functions::call_with(cls, vec![x.clone()], Some(false))
}

fn half(x: &Expr) -> Expr {
    ops::div(x, &int(2))
}

fn square(x: &Expr) -> Expr {
    ops::pow(x, &int(2))
}

fn is_sin_cos(e: &Expr) -> bool {
    matches!(e.cls(), C::Sin | C::Cos)
}

fn sqrt(i: i64) -> Expr {
    ops::pow(&int(i), &s::half())
}

fn product(v: &[&Expr]) -> Expr {
    let mut v = v.iter();
    let first = (*v.next().expect("a factor")).clone();
    v.fold(first, |a, b| ops::mul(&a, b))
}

/// `list(ordered(e.args))`.
fn ordered_args(e: &Expr) -> Vec<Expr> {
    ordered(e.args().to_vec())
}

/// `sec, csc -> 1/cos, 1/sin`.
pub fn tr1(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| match rv.cls() {
        C::Sec => ops::div(&s::one(), &cos(rv.arg(0))),
        C::Csc => ops::div(&s::one(), &sin(rv.arg(0))),
        _ => rv.clone(),
    })
}

/// `tan, cot -> sin/cos, cos/sin`.
pub fn tr2(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| match rv.cls() {
        C::Tan => ops::div(&sin(rv.arg(0)), &cos(rv.arg(0))),
        C::Cot => ops::div(&cos(rv.arg(0)), &sin(rv.arg(0))),
        _ => rv.clone(),
    })
}

/// Exponents of factors; `None` marks one that `TR2i` used up.
type Powers = PyDict<Expr, Option<Expr>>;

fn powers(e: &Expr) -> Powers {
    let mut out = PyDict::new();
    for (k, v) in e.as_powers_dict().iter() {
        out.insert(k.clone(), Some(v.to_expr()));
    }
    out
}

/// Moves what `ok` refuses out of `d`.
fn sift_powers(d: &mut Powers, ok: &dyn Fn(&Expr, &Expr) -> bool) -> Vec<(Expr, Expr)> {
    let mut done = Vec::new();
    let mut kept = PyDict::new();
    for (k, v) in d.iter() {
        let v = v.as_ref().expect("an exponent");
        if ok(k, v) {
            kept.insert(k.clone(), Some(v.clone()));
        } else {
            done.push((k.clone(), v.clone()));
        }
    }
    *d = kept;
    done
}

fn power_product(d: &Powers) -> Vec<Expr> {
    d.iter()
        .filter_map(|(b, e)| e.as_ref().filter(|e| e.truthy()).map(|e| ops::pow(b, e)))
        .collect()
}

/// `TR2i(rv, half=half)`: ratios of sine and cosine to tangents.
pub fn tr2i(rv: &Expr, by_half: bool) -> Expr {
    // `ai.base is cos` compares an expression with a class: never true
    let ok = |k: &Expr, e: &Expr| {
        (e.is_integer() == Some(true) || k.is_positive() == Some(true))
            && (is_sin_cos(k)
                || by_half
                    && k.is_Add()
                    && k.args().len() >= 2
                    && k.args()
                        .iter()
                        .any(|a| a.mul_args().iter().any(|ai| ai.is_cls(C::Cos))))
    };
    let factorize = |d: &mut Powers, done: &mut Vec<(Expr, Expr)>| {
        let mut newk = Vec::new();
        for (k, _) in d.iter() {
            if k.is_Add() && k.args().len() > 1 {
                if by_half {
                    not_ported("TR2i(half=True): factor");
                }
                let knew = factor_terms(k, false, false, false, true);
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
        let new = mul(newk.into_iter().map(|(_, k)| k).collect());
        for (k, v) in powers(&new).iter() {
            // d is a defaultdict(int), and as_powers_dict made one of newk
            let v = v.as_ref().expect("an exponent");
            let v = match d.get(k) {
                Some(Some(old)) => ops::add(old, v),
                _ => v.clone(),
            };
            if ok(k, &v) {
                d.insert(k.clone(), Some(v));
            } else {
                done.push((k.clone(), v));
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
        let (mut n, mut d) = (powers(&n), powers(&d));
        let mut ndone = sift_powers(&mut n, &ok);
        if n.iter().next().is_none() {
            return rv.clone();
        }
        let mut ddone = sift_powers(&mut d, &ok);
        if d.iter().next().is_none() {
            return rv.clone();
        }
        factorize(&mut n, &mut ndone);
        factorize(&mut d, &mut ddone);
        // joining
        let mut t = Vec::new();
        let keys: Vec<Expr> = n.iter().map(|(k, _)| k.clone()).collect();
        for k in &keys {
            let e = n.get(k).cloned().flatten();
            let same = |a: &Expr, d: &Powers| d.get(a).is_some_and(|x| *x == e);
            let power = |x: Expr, sign: i64| {
                let e = e.as_ref().expect("an exponent not used up");
                ops::pow(&x, &if sign < 0 { ops::neg(e) } else { e.clone() })
            };
            let mut used = None;
            if k.is_cls(C::Sin) {
                let x = k.arg(0);
                let a = held(C::Cos, x);
                if same(&a, &d) {
                    t.push(power(tan(x), 1));
                    used = Some(a);
                } else if by_half {
                    let a1 = ops::add(&s::one(), &a);
                    if same(&a1, &d) {
                        t.push(power(tan(&half(x)), 1));
                        used = Some(a1);
                    }
                }
            } else if k.is_cls(C::Cos) {
                let x = k.arg(0);
                let a = held(C::Sin, x);
                if same(&a, &d) {
                    t.push(power(tan(x), -1));
                    used = Some(a);
                }
            } else if by_half && k.is_Add() && k.arg(0).is_cls(C::One) && k.arg(1).is_cls(C::Cos) {
                let x = k.arg(1).arg(0);
                let a = held(C::Sin, x);
                let integer = |e: &Expr| e.is_integer() == Some(true);
                if same(&a, &d)
                    && (e.as_ref().is_some_and(integer) || a.is_positive() == Some(true))
                {
                    t.push(power(tan(&half(x)), -1));
                    used = Some(a);
                }
            }
            if let Some(a) = used {
                n.insert(k.clone(), None);
                d.insert(a, None);
            }
        }
        if t.is_empty() {
            return rv.clone();
        }
        let done = |v: &[(Expr, Expr)]| mul(v.iter().map(|(b, e)| ops::pow(b, e)).collect());
        t.extend(power_product(&n));
        let rv = ops::div(&mul(t), &mul(power_product(&d)));
        ops::mul(&rv, &ops::div(&done(&ndone), &done(&ddone)))
    })
}

/// `rv.replace(<a trigonometric function that `query` accepts>, value)`.
fn replace_trig(rv: &Expr, query: impl Fn(&Expr) -> bool, value: impl Fn(&Expr) -> Expr) -> Expr {
    bottom_up(rv, |x| {
        if x.is_a(Tag::TrigonometricFunction) && query(x) {
            value(x)
        } else {
            x.clone()
        }
    })
}

/// Induced formulas: `sin(-x)`, and arguments between pi/4 and pi/2.
pub fn tr3(rv: &Expr) -> Expr {
    let pi = s::pi();
    let one = |rv: &Expr| {
        if !rv.is_a(Tag::TrigonometricFunction) {
            return rv.clone();
        }
        let rv = rv.func(vec![crate::simplify::signsimp(rv.arg(0), None)]);
        if !rv.is_a(Tag::TrigonometricFunction) {
            return rv;
        }
        let over = ops::sub(rv.arg(0), &ops::div(&pi, &int(4)));
        let rest = ops::sub(&half(&pi), rv.arg(0));
        if over.is_positive() == Some(true) && rest.is_positive() == Some(true) {
            let co = match rv.cls() {
                C::Cos => C::Sin,
                C::Sin => C::Cos,
                C::Tan => C::Cot,
                C::Cot => C::Tan,
                C::Sec => C::Csc,
                C::Csc => C::Sec,
                // fmap[type(rv)]
                c => raise(ErrorKind::KeyError, format!("{c:?}")),
            };
            return f(co, &rest);
        }
        rv
    };
    // touch numbers inside of trig functions to let them automatically
    // update
    let rv = replace_trig(
        rv,
        |_| true,
        |x| {
            bottom_up(x, |n| {
                if n.is_Mul() && n.is_number() {
                    n.func(n.args().to_vec())
                } else {
                    n.clone()
                }
            })
        },
    );
    bottom_up(&rv, one)
}

/// Values of special angles.
pub fn tr4(rv: &Expr) -> Expr {
    let special = |x: &Expr| {
        let r = ops::div(x.arg(0), &s::pi());
        r.is_Rational()
            && [1, 2, 3, 4, 6]
                .iter()
                .any(|q| r.q() == rsympy_num::Int::from(*q))
    };
    replace_trig(rv, special, |x| {
        let a = x.arg(0);
        x.func(vec![a.func(a.args().to_vec())])
    })
}

/// `_TR56(rv, f, g, h, max, pow)`: `f**2` to `h(g**2)`.
fn tr56(rv: &Expr, from: C, to: C, h: &dyn Fn(&Expr) -> Expr, max: &Expr, pow: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !rv.is_Pow() || !rv.arg(0).is_cls(from) || rv.arg(1).is_real() != Some(true) {
            return rv.clone();
        }
        let (x, exp) = (rv.arg(0).arg(0), rv.arg(1));
        // (`(rv.exp < 0) == True`: a symbolic comparison is not True)
        let surely = |a: &Expr, b: &Expr| {
            crate::relational::richcmp(a, b, crate::relational::CmpOp::Lt).is_cls(C::BooleanTrue)
        };
        if surely(exp, &s::zero()) || surely(max, exp) || exp.is_cls(C::One) {
            return rv.clone();
        }
        let g2 = || h(&square(&f(to, x)));
        if *exp == int(2) {
            return g2();
        }
        let e = ops::floordiv(exp, &int(2));
        let odd = ops::rem(exp, &int(2));
        if odd.is_cls(C::One) {
            return ops::mul(&f(from, x), &ops::pow(&g2(), &e));
        } else if *exp == int(4) {
            return square(&g2());
        } else if !pow {
            if odd.truthy() {
                return rv.clone();
            }
        } else {
            if !exp.is_Integer() {
                raise(ErrorKind::ValueError, format!("{exp} is not an integer"));
            }
            let perfect = crate::ctx::with_nt(|nt| rsympy_ntheory::perfect_power(nt, &exp.p()));
            if perfect.is_none() {
                return rv.clone();
            }
        }
        ops::pow(&g2(), &e)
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

/// Replacement of `sin**2` with `1 - cos(x)**2`.
pub fn tr5(rv: &Expr, max: &Expr, pow: bool) -> Expr {
    tr56(rv, C::Sin, C::Cos, &one_minus, max, pow)
}

/// Replacement of `cos**2` with `1 - sin(x)**2`.
pub fn tr6(rv: &Expr, max: &Expr, pow: bool) -> Expr {
    tr56(rv, C::Cos, C::Sin, &one_minus, max, pow)
}

/// Lowering the degree of `cos(x)**2`.
pub fn tr7(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Pow() && rv.arg(0).is_cls(C::Cos) && *rv.arg(1) == int(2)) {
            return rv.clone();
        }
        half(&one_plus(&cos(&ops::mul(&int(2), rv.arg(0).arg(0)))))
    })
}

/// Products of `cos` and/or `sin` to sums.
pub fn tr8(rv: &Expr, first: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Mul()
            || rv.is_Pow()
                && is_sin_cos(rv.arg(0))
                && (rv.arg(1).is_integer() == Some(true) || rv.arg(0).is_positive() == Some(true)))
        {
            return rv.clone();
        }
        if first {
            let (n, d) = rv.as_numer_denom();
            let (n, d) = (expand_mul(&n, true), expand_mul(&d, true));
            let (newn, newd) = (tr8(&n, false), tr8(&d, false));
            if newn == n && newd == d {
                return rv.clone();
            }
            let rv = gcd_terms(&ops::div(&newn, &newd), false, true, true);
            if rv.is_Mul() && rv.arg(0).is_Rational() && rv.args().len() == 2 && rv.arg(1).is_Add()
            {
                let (c, m) = rv.as_coeff_Mul(false);
                return mul(vec![c, m]);
            }
            return rv;
        }
        let (mut c, mut sines, mut args) = (vec![], vec![], vec![]);
        for a in rv.mul_args() {
            let (b, n) = if is_sin_cos(&a) {
                (a.clone(), 1)
            } else if a.is_Pow()
                && a.arg(1).is_Integer()
                && a.arg(1).is_positive() == Some(true)
                && is_sin_cos(a.arg(0))
            {
                let n = a.arg(1).p().as_i64().filter(|n| *n < 1 << 16);
                let n = n.unwrap_or_else(|| not_ported("TR8 of a huge power"));
                (a.arg(0).clone(), n)
            } else {
                args.push(a.clone());
                continue;
            };
            let into = if b.is_cls(C::Cos) { &mut c } else { &mut sines };
            into.extend((0..n).map(|_| b.arg(0).clone()));
        }
        if !(!c.is_empty() && !sines.is_empty() || c.len() > 1 || sines.len() > 1) {
            return rv.clone();
        }
        let both = |v: &mut Vec<Expr>| v.pop().expect("an argument");
        for _ in 0..c.len().min(sines.len()) {
            let (a1, a2) = (both(&mut sines), both(&mut c));
            args.push(half(&ops::add(
                &sin(&ops::add(&a1, &a2)),
                &sin(&ops::sub(&a1, &a2)),
            )));
        }
        while c.len() > 1 {
            let (a1, a2) = (both(&mut c), both(&mut c));
            args.push(half(&ops::add(
                &cos(&ops::add(&a1, &a2)),
                &cos(&ops::sub(&a1, &a2)),
            )));
        }
        args.extend(c.pop().map(|x| cos(&x)));
        while sines.len() > 1 {
            let (a1, a2) = (both(&mut sines), both(&mut sines));
            args.push(half(&ops::add(
                &ops::neg(&cos(&ops::add(&a1, &a2))),
                &cos(&ops::sub(&a1, &a2)),
            )));
        }
        args.extend(sines.pop().map(|x| sin(&x)));
        tr8(&expand_mul(&mul(args), true), true)
    })
}

/// The `do` of `TR9` and `TR10i`: `pair` rewrites a sum of two terms, tried
/// on each pair of terms.
fn pairwise(rv: &Expr, pair: &dyn Fn(&Expr, &Expr) -> Option<Expr>) -> Expr {
    if !rv.is_Add() {
        return rv.clone();
    }
    let args = ordered_args(rv);
    if let [a, b] = args.as_slice() {
        return pair(a, b).unwrap_or_else(|| rv.clone());
    }
    let mut args: Vec<Option<Expr>> = args.into_iter().map(Some).collect();
    let mut hit = false;
    for i in 0..args.len() {
        let Some(ai) = args[i].clone() else {
            continue;
        };
        for j in i + 1..args.len() {
            let Some(aj) = &args[j] else {
                continue;
            };
            let was = ops::add(&ai, aj);
            let new = pairwise(&was, pair);
            if new != was {
                args[i] = Some(new);
                args[j] = None;
                hit = true;
                break;
            }
        }
    }
    if !hit {
        return rv.clone();
    }
    let rv = add(args.into_iter().flatten().filter(Expr::truthy).collect());
    pairwise(&rv, pair)
}

/// Sum of `cos` or `sin` terms as a product of `cos` or `sin`.
pub fn tr9(rv: &Expr) -> Expr {
    let pair = |x: &Expr, y: &Expr| {
        let t = trig_split(x, y, false)?;
        let (mut a, mut b) = (t.a, t.b);
        let two = int(2);
        let sign = int(t.n1);
        let mean = |a: &Expr, b: &Expr| half(&ops::add(a, b));
        let diff = |a: &Expr, b: &Expr| half(&ops::sub(a, b));
        Some(if t.flag {
            if t.n1 == t.n2 {
                product(&[
                    &t.gcd,
                    &sign,
                    &two,
                    &cos(&mean(&a, &b)),
                    &cos(&diff(&a, &b)),
                ])
            } else {
                if t.n1 < 0 {
                    std::mem::swap(&mut a, &mut b);
                }
                product(&[&int(-2), &t.gcd, &sin(&mean(&a, &b)), &sin(&diff(&a, &b))])
            }
        } else if t.n1 == t.n2 {
            product(&[
                &t.gcd,
                &sign,
                &two,
                &sin(&mean(&a, &b)),
                &cos(&diff(&a, &b)),
            ])
        } else {
            if t.n1 < 0 {
                std::mem::swap(&mut a, &mut b);
            }
            product(&[&two, &t.gcd, &cos(&mean(&a, &b)), &sin(&diff(&a, &b))])
        })
    };
    bottom_up(rv, |rv| {
        if !rv.is_Add() {
            return rv.clone();
        }
        process_common_addends(rv, &|x| pairwise(x, &pair), None)
    })
}

/// The last of the args of a sum, and the sum of the others.
fn split_last(arg: &Expr, first: bool) -> (Expr, Expr) {
    let mut args = if first {
        ordered_args(arg)
    } else {
        arg.args().to_vec()
    };
    let a = args.pop().expect("a term");
    (a, add::from_args(args, None))
}

/// Separate sums in `cos` and `sin`.
pub fn tr10(rv: &Expr, first: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !is_sin_cos(rv) || !rv.arg(0).is_Add() {
            return rv.clone();
        }
        let (a, b) = split_last(rv.arg(0), first);
        let (sb, cb) = if b.is_Add() {
            (tr10(&sin(&b), false), tr10(&cos(&b), false))
        } else {
            (sin(&b), cos(&b))
        };
        if rv.is_cls(C::Sin) {
            ops::add(&ops::mul(&sin(&a), &cb), &ops::mul(&cos(&a), &sb))
        } else {
            ops::sub(&ops::mul(&cos(&a), &cb), &ops::mul(&sin(&a), &sb))
        }
    })
}

/// Sum of products to function of sum.
pub fn tr10i(rv: &Expr) -> Expr {
    let pair = |x: &Expr, y: &Expr| {
        let t = trig_split(x, y, true)?;
        let gcd = ops::mul(&int(t.n1), &t.gcd);
        let f = match (t.flag, t.n1 == t.n2) {
            (true, true) => cos(&ops::sub(&t.a, &t.b)),
            (true, false) => cos(&ops::add(&t.a, &t.b)),
            (false, true) => sin(&ops::add(&t.a, &t.b)),
            (false, false) => sin(&ops::sub(&t.b, &t.a)),
        };
        Some(ops::mul(&gcd, &f))
    };
    let run = |x: &Expr| pairwise(x, &pair);
    let symbols = |x: &Expr| ordered(x.free_symbols());
    bottom_up(rv, |rv| {
        if !rv.is_Add() {
            return rv.clone();
        }
        let mut rv = process_common_addends(rv, &run, Some(&symbols));
        // need to check for inducible pairs in ratio of sqrt(3):1 that
        // appeared in different lists when sorting by coefficient
        while rv.is_Add() {
            let mut byrad: PyDict<Expr, Vec<Option<Expr>>> = PyDict::new();
            for a in rv.args() {
                let radical =
                    |ai: &&Expr| ai.is_Pow() && ai.arg(1).is_cls(C::Half) && ai.arg(0).is_Integer();
                let key = a.is_Mul().then(|| a.args().iter().find(radical)).flatten();
                let key = key.cloned().unwrap_or_else(s::one);
                let mut v = byrad.get(&key).cloned().unwrap_or_default();
                v.push(Some(a.clone()));
                byrad.insert(key, v);
            }
            let mut args = Vec::new();
            let keys: Vec<Expr> = byrad.iter().map(|(k, _)| k.clone()).collect();
            let root = sqrt(3);
            for a in &keys {
                for b in [ops::mul(&root, a), ops::div(&s::one(), &root)] {
                    if !byrad.contains_key(&b) {
                        continue;
                    }
                    let len = |k: &Expr| byrad.get(k).expect("a key").len();
                    let (na, nb) = (len(a), len(&b));
                    for i in 0..na {
                        for j in 0..nb {
                            let at = |k: &Expr, i: usize| byrad.get(k).expect("a key")[i].clone();
                            let Some(x) = at(a, i) else {
                                break;
                            };
                            let Some(y) = at(&b, j) else {
                                continue;
                            };
                            let was = ops::add(&x, &y);
                            let new = run(&was);
                            if new != was {
                                args.push(new);
                                for (k, i) in [(a, i), (&b, j)] {
                                    let mut v = byrad.get(k).expect("a key").clone();
                                    v[i] = None;
                                    byrad.insert(k.clone(), v);
                                }
                                break;
                            }
                        }
                    }
                }
            }
            if args.is_empty() {
                return run(&rv);
            }
            for (_, v) in byrad.iter() {
                args.push(add(v
                    .iter()
                    .flatten()
                    .filter(|x| x.truthy())
                    .cloned()
                    .collect()));
            }
            rv = add(args);
        }
        rv
    })
}

/// Function of double angle to product.
pub fn tr11(rv: &Expr, base: Option<&Expr>) -> Expr {
    let two = int(2);
    let base = base.filter(|b| b.truthy());
    bottom_up(rv, |rv| {
        if !is_sin_cos(rv) {
            return rv.clone();
        }
        if let Some(base) = base {
            let mut t = f(rv.cls(), &ops::mul(base, &two));
            let mut co = s::one();
            if t.is_Mul() {
                (co, t) = t.as_coeff_Mul(false);
            }
            if !is_sin_cos(&t) || rv.arg(0) != t.arg(0) {
                return rv.clone();
            }
            let (c, si) = (cos(base), sin(base));
            return if rv.is_cls(C::Cos) {
                ops::div(&ops::sub(&square(&c), &square(&si)), &co)
            } else {
                ops::div(&product(&[&two, &c, &si]), &co)
            };
        }
        if rv.arg(0).is_Number() {
            return rv.clone();
        }
        // make a change if the leading coefficient's numerator is
        // divisible by 2
        let (c, m) = rv.arg(0).as_coeff_Mul(true);
        let p = c.p();
        let (q, r) = p.div_mod(&rsympy_num::Int::from(2)).expect("2 != 0");
        if !r.is_zero() {
            return rv.clone();
        }
        let arg = ops::div(&ops::mul(&Expr::integer(q), &m), &Expr::integer(c.q()));
        let (c, si) = (tr11(&cos(&arg), None), tr11(&sin(&arg), None));
        if rv.is_cls(C::Sin) {
            product(&[&two, &si, &c])
        } else {
            ops::sub(&square(&c), &square(&si))
        }
    })
}

/// `_TR11(rv)`: half angles where they cancel in a ratio.
pub fn tr11_ratio(rv: &Expr) -> Expr {
    /// The args of the sines and of the cosines among the factors.
    fn sincos_args(e: &Expr) -> [Vec<Expr>; 2] {
        let mut out = [vec![], vec![]];
        for fi in e.mul_args() {
            let (b, e) = fi.as_base_exp();
            if e.is_Integer() && e.is_positive() == Some(true) && is_sin_cos(&b) {
                let into = &mut out[usize::from(b.is_cls(C::Cos))];
                if !into.contains(b.arg(0)) {
                    into.push(b.arg(0).clone());
                }
            }
        }
        out
    }
    fn handle(rv: Expr, num: &[Vec<Expr>; 2], den: &mut [Vec<Expr>; 2]) -> Expr {
        // for arg in sin args of num_args look for arg/2 in den_args
        let mut halves = Vec::new();
        for narg in &num[0] {
            let h = half(narg);
            // (cos first)
            let Some(i) = [1, 0].into_iter().find(|i| den[*i].contains(&h)) else {
                continue;
            };
            den[i].retain(|x| *x != h);
            halves.push(h);
        }
        let apply = |rv: &Expr, order: &mut dyn Iterator<Item = &Expr>| {
            order.fold(rv.clone(), |rv, h| tr11(&rv, Some(h)))
        };
        let new = apply(&rv, &mut halves.iter());
        // SymPy goes through a set: the order must not matter
        for i in 1..halves.len() {
            for j in 0..i {
                let mut other = halves.clone();
                other.swap(i, j);
                if apply(&rv, &mut other.iter()) != new {
                    not_ported("_TR11: the hash order of a set of arguments");
                }
            }
        }
        new
    }
    bottom_up(rv, |rv| {
        if !rv.is_a(Tag::Expr) {
            return rv.clone();
        }
        let (n, d) = rv.as_numer_denom();
        let (mut n, mut d) = (sincos_args(&n), sincos_args(&d));
        let rv = handle(rv.clone(), &n, &mut d);
        handle(rv, &d, &mut n)
    })
}

/// Separate sums in `tan`.
pub fn tr12(rv: &Expr, first: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !rv.is_cls(C::Tan) || !rv.arg(0).is_Add() {
            return rv.clone();
        }
        let (a, b) = split_last(rv.arg(0), first);
        let tb = if b.is_Add() {
            tr12(&tan(&b), false)
        } else {
            tan(&b)
        };
        let ta = tan(&a);
        ops::div(&ops::add(&ta, &tb), &one_minus(&ops::mul(&ta, &tb)))
    })
}

/// Combine tan arguments as `(tan(y) + tan(x))/(tan(x)*tan(y) - 1)` to
/// `-tan(x + y)`.
pub fn tr12i(rv: &Expr) -> Expr {
    let factor = || -> ! { not_ported("TR12i: factor") };
    // g*(1 - tan*tan): (g, the args of the tangents)
    let denominator = |di: &Expr| -> Option<(Expr, Vec<Expr>)> {
        let (g, f, si) = as_f_sign_1(di)?;
        let tans = f.args().iter().all(|x| x.is_cls(C::Tan));
        (si == Sign::Integer(-1) && f.is_Mul() && f.args().len() == 2 && tans)
            .then(|| (g, f.args().iter().map(|x| x.arg(0).clone()).collect()))
    };
    let numerator = |ni: &Expr| -> Option<Vec<Expr>> {
        let tans = ni.args().iter().all(|x| x.is_cls(C::Tan));
        (ni.is_Add() && ni.args().len() == 2 && tans)
            .then(|| ni.args().iter().map(|x| x.arg(0).clone()).collect())
    };
    let breakable =
        |e: &Expr| e.arg(1).is_integer() == Some(true) || e.arg(0).is_positive() == Some(true);
    bottom_up(rv, |rv| {
        if !(rv.is_Add() || rv.is_Mul() || rv.is_Pow()) {
            return rv.clone();
        }
        let (n, d) = rv.as_numer_denom();
        if n.args().is_empty() || d.args().is_empty() {
            return rv.clone();
        }
        let mut dok: PyDict<Expr, Expr> = PyDict::new();
        let mut d_args = d.mul_args().to_vec();
        for di in &mut d_args {
            if let Some((g, t)) = denominator(di) {
                dok.insert(add(t), s::one());
                *di = g;
            } else if di.is_Add() {
                factor();
            } else if di.is_Pow() && breakable(di) {
                let Some((g, t)) = denominator(di.arg(0)) else {
                    factor();
                };
                let e = di.arg(1).clone();
                *di = ops::pow(&g, &e);
                dok.insert(add(t), e);
            }
        }
        if dok.iter().next().is_none() {
            return rv.clone();
        }
        let n = factor_terms(&n, false, false, false, true);
        let mut n_args = n.mul_args().to_vec();
        let mut hit = false;
        for ni in &mut n_args {
            let (m, rest) = if let Some(m) = numerator(ni) {
                (m, s::one())
            } else if let Some(m) = numerator(&ops::neg(ni)) {
                (m, s::negative_one())
            } else if ni.is_Add() {
                factor();
            } else if ni.is_Pow() && breakable(ni) {
                match numerator(ni.arg(0)) {
                    Some(m) => (m, s::one()),
                    None => factor(),
                }
            } else {
                continue;
            };
            hit = true;
            let sum = add(m);
            let Some(ed) = dok.get(&sum) else {
                raise(ErrorKind::KeyError, sum.to_string());
            };
            if let Some(new) = ed.extract_additively(&s::one()) {
                if new.truthy() {
                    dok.insert(sum.clone(), new);
                } else {
                    dok.remove(&sum);
                }
            }
            *ni = ops::mul(&rest, &ops::neg(&tan(&sum)));
        }
        if !hit {
            return rv.clone();
        }
        let left = dok.iter().map(|(i, e)| {
            let tans = add(i.args().iter().map(tan).collect());
            ops::pow(&minus_one(&tans), e)
        });
        let left = mul(left.collect());
        ops::div(&ops::div(&mul(n_args), &mul(d_args)), &left)
    })
}

/// Change products of `tan` or `cot`.
pub fn tr13(rv: &Expr) -> Expr {
    let cot = |x: &Expr| f(C::Cot, x);
    bottom_up(rv, |rv| {
        if !rv.is_Mul() {
            return rv.clone();
        }
        let (mut t, mut c, mut args) = (vec![], vec![], vec![]);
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
            let (t1, t2) = (t.pop().expect("two"), t.pop().expect("two"));
            let sum = tan(&ops::add(&t1, &t2));
            args.push(one_minus(&ops::add(
                &ops::div(&tan(&t1), &sum),
                &ops::div(&tan(&t2), &sum),
            )));
        }
        args.extend(t.pop().map(|x| tan(&x)));
        while c.len() > 1 {
            let (t1, t2) = (c.pop().expect("two"), c.pop().expect("two"));
            let sum = cot(&ops::add(&t1, &t2));
            args.push(ops::add(
                &one_plus(&ops::mul(&cot(&t1), &sum)),
                &ops::mul(&cot(&t2), &sum),
            ));
        }
        args.extend(c.pop().map(|x| cot(&x)));
        mul(args)
    })
}

/// `cos(x)*cos(2*x)*...*cos(2**(k-1)*x)` to `sin(2**k*x)/(2**k*sin(x))`.
pub fn tr_morrie(rv: &Expr) -> Expr {
    fn one(rv: &Expr, first: bool) -> Expr {
        if !rv.is_Mul() {
            return rv.clone();
        }
        if first {
            let (n, d) = rv.as_numer_denom();
            return ops::div(&one(&n, false), &one(&d, false));
        }
        let two = int(2);
        let mut args: PyDict<Expr, Vec<Expr>> = PyDict::new();
        let mut coss: PyDict<Expr, Expr> = PyDict::new();
        let (mut other, mut new) = (Vec::new(), Vec::new());
        for c in rv.args() {
            let (b, e) = c.as_base_exp();
            if e.is_Integer() && b.is_cls(C::Cos) {
                let (co, a) = b.arg(0).as_coeff_Mul(false);
                let mut v = args.get(&a).cloned().unwrap_or_default();
                v.push(co);
                args.insert(a, v);
                coss.insert(b, e);
            } else {
                other.push(c.clone());
            }
        }
        let found = |coss: &PyDict<Expr, Expr>, key: &Expr| match coss.get(key) {
            Some(e) => e.clone(),
            None => raise(ErrorKind::KeyError, key.to_string()),
        };
        for (a, c) in args.iter() {
            let mut c = c.clone();
            crate::compare::py_sort_by(&mut c, py_lt);
            while !c.is_empty() {
                let ci = c[0].clone();
                let mut ccs = Vec::new();
                let mut cc = ci.clone();
                while c.contains(&cc) {
                    ccs.push(cc.clone());
                    cc = ops::mul(&cc, &two);
                }
                let k = ccs.len();
                if k > 1 {
                    let power = ops::pow(&two, &int(k as i64));
                    let newarg = ops::div(
                        &ops::div(&sin(&product(&[&power, &ci, a])), &power),
                        &sin(&ops::mul(&ci, a)),
                    );
                    // see how many times this can be taken
                    let mut take: Option<Expr> = None;
                    for cc in ccs.iter().rev() {
                        let e = found(&coss, &held(C::Cos, &ops::mul(a, cc)));
                        take = Some(match take {
                            Some(t) if !py_lt(&t, &e) => e,
                            Some(t) => t,
                            None => e,
                        });
                    }
                    let take = take.expect("k > 1");
                    // update exponent counts
                    for cc in &ccs {
                        let key = held(C::Cos, &ops::mul(a, cc));
                        let left = ops::sub(&found(&coss, &key), &take);
                        if !left.truthy() {
                            let i = c.iter().position(|x| x == cc).expect("in c");
                            c.remove(i);
                        }
                        coss.insert(key, left);
                    }
                    new.push(ops::pow(&newarg, &take));
                } else {
                    let b = cos(&ops::mul(&c.remove(0), a));
                    let e = found(&coss, &b);
                    other.push(ops::pow(&b, &e));
                }
            }
        }
        if new.is_empty() {
            return rv.clone();
        }
        // (the coefficients in args are all used up)
        new.extend(other);
        mul(new)
    }
    bottom_up(rv, |rv| one(rv, true))
}

/// Convert factored powers of `sin` and `cos` identities into simpler
/// expressions: `(cos(x) - 1)*(cos(x) + 1)` to `-sin(x)**2`.
pub fn tr14(rv: &Expr, first: bool) -> Expr {
    // the indices of a process item: (g, e.is_Number, e, f, si, a)
    const G: usize = 0;
    const E: usize = 2;
    const F: usize = 3;
    const SI: usize = 4;
    const A: usize = 5;
    bottom_up(rv, |rv| {
        if !rv.is_Mul() {
            return rv.clone();
        }
        if first {
            // sort them by location in numerator and denominator
            // so the code below can just deal with positive exponents
            let (n, d) = rv.as_numer_denom();
            if !d.is_cls(C::One) {
                let (newn, newd) = (tr14(&n, false), tr14(&d, false));
                return if newn != n || newd != d {
                    ops::div(&newn, &newd)
                } else {
                    rv.clone()
                };
            }
        }
        let (mut other, mut process) = (Vec::new(), Vec::new());
        for whole in rv.args() {
            let (a, e) = if whole.is_Pow() {
                let (b, e) = whole.as_base_exp();
                if !(e.is_integer() == Some(true) || b.is_positive() == Some(true)) {
                    other.push(whole.clone());
                    continue;
                }
                (b, e)
            } else {
                (whole.clone(), s::one())
            };
            match as_f_sign_1(&a) {
                Some((g, f, si)) if is_sin_cos(&f) => {
                    let number = if e.is_Number() {
                        s::true_()
                    } else {
                        s::false_()
                    };
                    process.push(crate::containers::tuple(vec![
                        g,
                        number,
                        e,
                        f,
                        int(si.value()),
                        a,
                    ]));
                }
                _ if e.is_cls(C::One) => other.push(a),
                _ => other.push(ops::pow(&a, &e)),
            }
        }
        // sort them to get like terms next to each other
        let mut process: std::collections::VecDeque<Expr> = ordered(process).into();
        // keep track of whether we've made a change
        let nother = other.len();
        while let Some(x) = process.pop_front() {
            if let Some(y) = process.front().cloned()
                && x.arg(F) == y.arg(F)
                && x.arg(SI) != y.arg(SI)
            {
                let numbers = x.arg(E).is_Number() && y.arg(E).is_Number();
                if numbers || x.arg(E) == y.arg(E) {
                    process.pop_front();
                    let mut take = x.arg(E).clone();
                    if numbers {
                        if py_lt(y.arg(E), &take) {
                            take = y.arg(E).clone();
                        }
                        let rest = [&y, &x].into_iter().find(|r| *r.arg(E) != take);
                        if let Some(r) = rest {
                            let mut args = r.args().to_vec();
                            args[E] = ops::sub(&args[E], &take);
                            process.push_front(crate::containers::tuple(args));
                        }
                    }
                    let co = if x.arg(F).is_cls(C::Cos) {
                        C::Sin
                    } else {
                        C::Cos
                    };
                    let g = ops::mul(&ops::neg(x.arg(G)), y.arg(G));
                    let t = ops::mul(&g, &square(&f(co, x.arg(F).arg(0))));
                    other.push(ops::pow(&t, &take));
                    continue;
                }
            }
            other.push(ops::pow(x.arg(A), x.arg(E)));
        }
        if other.len() == nother {
            return rv.clone();
        }
        mul(other)
    })
}

fn is_odd(e: &Expr) -> bool {
    ops::rem(e, &int(2)).is_cls(C::One)
}

/// `TR15` and `TR16`: `sin**-2`, `cos**-2` to `1 + cot**2`, `1 + tan**2`.
fn tr15_16(rv: &Expr, from: C, to: C, max: &Expr, pow: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !rv.is_Pow() || !rv.arg(0).is_cls(from) {
            return rv.clone();
        }
        let (b, e) = (rv.arg(0), rv.arg(1));
        if is_odd(e) {
            // (TR16 calls TR15 here too)
            let even = ops::pow(b, &one_plus(e));
            return ops::div(&tr15(&even, &int(4), false), b);
        }
        let ia = ops::div(&s::one(), rv);
        let a = tr56(&ia, from, to, &one_plus, max, pow);
        if a != ia { a } else { rv.clone() }
    })
}

/// Convert `sin(x)**-2` to `1 + cot(x)**2`.
pub fn tr15(rv: &Expr, max: &Expr, pow: bool) -> Expr {
    tr15_16(rv, C::Sin, C::Cot, max, pow)
}

/// Convert `cos(x)**-2` to `1 + tan(x)**2`.
pub fn tr16(rv: &Expr, max: &Expr, pow: bool) -> Expr {
    tr15_16(rv, C::Cos, C::Tan, max, pow)
}

/// Convert `f(x)**-i` to `g(x)**i`, for the reciprocal functions.
pub fn tr111(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Pow()
            && (rv.arg(0).is_positive() == Some(true)
                || rv.arg(1).is_integer() == Some(true) && rv.arg(1).is_negative() == Some(true)))
        {
            return rv.clone();
        }
        let to = match rv.arg(0).cls() {
            C::Tan => C::Cot,
            C::Sin => C::Csc,
            C::Cos => C::Sec,
            _ => return rv.clone(),
        };
        ops::pow(&f(to, rv.arg(0).arg(0)), &ops::neg(rv.arg(1)))
    })
}

/// Convert `tan(x)**2` to `sec(x)**2 - 1` and `cot(x)**2` to `csc(x)**2 - 1`.
pub fn tr22(rv: &Expr, max: &Expr, pow: bool) -> Expr {
    bottom_up(rv, |rv| {
        if !(rv.is_Pow() && matches!(rv.arg(0).cls(), C::Tan | C::Cot)) {
            return rv.clone();
        }
        let rv = tr56(rv, C::Tan, C::Sec, &minus_one, max, pow);
        tr56(&rv, C::Cot, C::Csc, &minus_one, max, pow)
    })
}

/// Convert `sin(x)**n` and `cos(x)**n` with positive `n` to sums.
pub fn tr_power(rv: &Expr) -> Expr {
    bottom_up(rv, |rv| {
        if !rv.is_Pow() || !is_sin_cos(rv.arg(0)) {
            return rv.clone();
        }
        let (b, n) = rv.as_base_exp();
        if !(n.is_Integer() && n.is_positive() == Some(true)) || !is_sin_cos(&b) {
            return rv.clone();
        }
        let x = b.arg(0);
        let Some(m) = n.p().as_i64().filter(|m| *m < 1 << 16) else {
            not_ported("TRpower of a huge power");
        };
        let (odd, cosine) = (m % 2 == 1, b.is_cls(C::Cos));
        let two = int(2);
        let binomial = |k: i64| functions::factorials::binomial(&n, &int(k));
        // sin of odd multiples for an odd power of sin, else cosines
        let g = |x: &Expr| if odd && !cosine { sin(x) } else { cos(x) };
        let term = |k: i64| {
            let c = if cosine || k % 2 == 0 {
                binomial(k)
            } else {
                ops::neg(&binomial(k))
            };
            ops::mul(&c, &g(&ops::mul(&int(m - 2 * k), x)))
        };
        let sum = add((0..(m + 1) / 2).map(term).collect());
        let mut c = ops::pow(&two, &int(1 - m));
        if !cosine && m / 2 % 2 == 1 {
            c = ops::neg(&c);
        }
        let out = ops::mul(&c, &sum);
        if odd {
            return out;
        }
        ops::add(&out, &ops::mul(&ops::pow(&two, &int(-m)), &binomial(m / 2)))
    })
}

/// `L(rv)`: the number of trigonometric functions in `rv`.
pub fn length(rv: &Expr) -> usize {
    let own = usize::from(rv.is_a(Tag::TrigonometricFunction));
    own + rv.args().iter().map(length).sum::<usize>()
}

/// `fu(rv)`, with the default measure.
pub fn fu(rv: &Expr) -> Expr {
    if !rv.is_a(Tag::Expr) {
        return rv.func(rv.args().iter().map(fu).collect());
    }
    let rv = tr1(rv);
    if any_of(&rv, &[C::Tan, C::Cot, C::Sin, C::Cos]) {
        not_ported("fu: TR0 (factor)");
    }
    let measure = |e: &Expr| (length(e), crate::simptools::count_ops(e));
    let new = tr2i(&rv, false);
    if measure(&rv) < measure(&new) {
        rv
    } else {
        new
    }
}

/// Whether `e` has a node of one of `classes`.
fn any_of(e: &Expr, classes: &[C]) -> bool {
    classes.contains(&e.cls()) || e.args().iter().any(|a| any_of(a, classes))
}

/// A `key2` of [`process_common_addends`].
type Key<'a> = &'a dyn Fn(&Expr) -> Vec<Expr>;

/// What the addends of a group share: the coefficient, and their `key2`.
type Common = (Expr, Vec<Expr>);

/// `process_common_addends(rv, do, key2)` (with `key1=True`): apply `do` to
/// addends of `rv` that (if `key1=True`) share at least a common absolute
/// value of their coefficient and the value of `key2` when applied to the
/// argument.
fn process_common_addends(rv: &Expr, run: &dyn Fn(&Expr) -> Expr, key2: Option<Key<'_>>) -> Expr {
    let mut absc: Vec<(Common, Vec<Expr>)> = Vec::new();
    for a in rv.args() {
        let (mut c, mut a) = a.as_coeff_Mul(false);
        if py_lt(&c, &s::zero()) {
            c = ops::neg(&c);
            a = ops::neg(&a);
        }
        let key = (c, key2.map_or(vec![], |k| k(&a)));
        match absc.iter_mut().find(|(k, _)| *k == key) {
            Some((_, v)) => v.push(a),
            None => absc.push((key, vec![a])),
        }
    }
    let mut args = Vec::new();
    let mut hit = false;
    for ((c, _), v) in absc {
        args.push(match v.as_slice() {
            [x] => ops::mul(&c, x),
            _ => {
                let e = add::assoc_new(C::Add, v, false, add::flatten);
                let new = run(&e);
                hit |= new != e;
                ops::mul(&c, &new)
            }
        });
    }
    if hit { add(args) } else { rv.clone() }
}

/// What [`trig_split`] returns.
pub struct Split {
    pub gcd: Expr,
    pub n1: i64,
    pub n2: i64,
    pub a: Expr,
    pub b: Expr,
    /// Whether the functions are cosines, or (with `two`) the same.
    pub flag: bool,
}

/// `Factors` of the two, without their common part and signs, and the gcd.
fn common(a: &Expr, b: &Expr) -> (Expr, [Expr; 2], [i64; 2]) {
    let (a, mut b) = (Factors::from_expr(a), Factors::from_expr(b));
    let (mut ua, mut ub) = a.normal(&mut b);
    let gcd = a.gcd(&b).as_expr();
    let minus = s::negative_one();
    let mut signs = [1, 1];
    if ua.factors.contains_key(&minus) {
        ua = ua.quo_expr(&minus);
        signs[0] = -1;
    } else if ub.factors.contains_key(&minus) {
        ub = ub.quo_expr(&minus);
        signs[1] = -1;
    }
    (gcd, [ua.as_expr(), ub.as_expr()], signs)
}

/// The coefficient (`None` for 1), the cosine and the sine of a term.
type CosSin = (Option<Expr>, Option<Expr>, Option<Expr>);

fn pow_cos_sin(a: &Expr, two: bool) -> Option<CosSin> {
    let (mut c, mut si) = (None, None);
    let mut co = s::one();
    if a.is_Mul() {
        let (coeff, a) = a.as_coeff_Mul(false);
        co = coeff;
        if a.args().len() > 2 || !two {
            return None;
        }
        let args = if a.is_Mul() {
            a.args().to_vec()
        } else {
            vec![a.clone()]
        };
        let root = |x: &Expr| x.is_Pow() && x.arg(1).is_cls(C::Half);
        let a = &args[0];
        match a.cls() {
            C::Cos => c = Some(a.clone()),
            C::Sin => si = Some(a.clone()),
            _ if root(a) => co = ops::mul(&co, a),
            _ => return None,
        }
        if let Some(b) = args.get(1) {
            match b.cls() {
                C::Cos if c.is_some() => si = Some(b.clone()),
                C::Cos => c = Some(b.clone()),
                C::Sin if si.is_some() => c = Some(b.clone()),
                C::Sin => si = Some(b.clone()),
                _ if root(b) => co = ops::mul(&co, b),
                _ => return None,
            }
        }
    } else if a.is_cls(C::Cos) {
        c = Some(a.clone());
    } else if a.is_cls(C::Sin) {
        si = Some(a.clone());
    } else {
        return None;
    }
    Some(((!co.is_cls(C::One)).then_some(co), c, si))
}

/// `trig_split(a, b, two=two)`: the gcd, signs and arguments of two terms
/// that a sum-to-product identity (or, with `two`, an addition theorem)
/// applies to.
pub fn trig_split(a: &Expr, b: &Expr, two: bool) -> Option<Split> {
    let (gcd, [a, b], [mut n1, mut n2]) = common(a, b);
    let (mut coa, mut ca, mut sa) = pow_cos_sin(&a, two)?;
    let (mut cob, mut cb, mut sb) = pow_cos_sin(&b, two)?;
    let is_sin = |x: &Option<Expr>| x.as_ref().is_some_and(|x| x.is_cls(C::Sin));
    if ca.is_none() && cb.is_some() || is_sin(&ca) {
        std::mem::swap(&mut coa, &mut cob);
        std::mem::swap(&mut ca, &mut cb);
        std::mem::swap(&mut sa, &mut sb);
        std::mem::swap(&mut n1, &mut n2);
    }
    let split = |gcd, a: &Expr, b: Expr, flag| {
        Some(Split {
            gcd,
            n1,
            n2,
            a: a.clone(),
            b,
            flag,
        })
    };
    if !two {
        let c = ca.or(sa).expect("a function");
        let si = cb.or(sb).expect("a function");
        if c.cls() != si.cls() {
            return None;
        }
        return split(gcd, c.arg(0), si.arg(0).clone(), c.is_cls(C::Cos));
    }
    if coa.is_none()
        && cob.is_none()
        && let (Some(ca), Some(sa), Some(cb), Some(sb)) = (&ca, &sa, &cb, &sb)
    {
        let same = ca.cls() == sa.cls();
        if same != (cb.cls() == sb.cls()) {
            return None;
        }
        if ![cb, sb]
            .iter()
            .all(|i| [ca, sa].iter().any(|j| i.args() == j.args()))
        {
            return None;
        }
        return split(gcd, ca.arg(0), sa.arg(0).clone(), same);
    }
    if ca.is_some() && sa.is_some()
        || cb.is_some() && sb.is_some()
        || ca.is_none() && sa.is_none()
        || cb.is_none() && sb.is_none()
    {
        return None;
    }
    let c = ca.or(sa).expect("a function");
    let si = cb.or(sb).expect("a function");
    if c.args() != si.args() {
        return None;
    }
    let over = |i: i64| ops::div(&s::pi(), &int(i));
    let (coa, cob) = (coa.unwrap_or_else(s::one), cob.unwrap_or_else(s::one));
    // (`coa is cob`: singletons, or a cached object)
    if coa == cob {
        if !coa.is_cls(C::One) {
            not_ported("trig_split: the identity of two equal coefficients");
        }
        return split(ops::mul(&gcd, &sqrt(2)), c.arg(0), over(4), false);
    }
    let ratio = ops::div(&coa, &cob);
    if ratio == sqrt(3) {
        return split(
            product(&[&gcd, &ops::mul(&int(2), &cob)]),
            c.arg(0),
            over(3),
            false,
        );
    }
    if ratio == ops::div(&s::one(), &sqrt(3)) {
        return split(
            product(&[&gcd, &ops::mul(&int(2), &coa)]),
            c.arg(0),
            over(6),
            false,
        );
    }
    None
}

/// The sign [`as_f_sign_1`] finds: SymPy gives it as an `Integer` or as a
/// Python `int`, and `TR12i` only takes the first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sign {
    Integer(i64),
    Int(i64),
}

impl Sign {
    pub fn value(self) -> i64 {
        match self {
            Sign::Integer(i) | Sign::Int(i) => i,
        }
    }
}

/// `as_f_sign_1(e)`: if `e` is a sum that can be written as `g*(a + s)`
/// where `s` is `+/-1`, return `g`, `a` and `s`.
pub fn as_f_sign_1(e: &Expr) -> Option<(Expr, Expr, Sign)> {
    if !e.is_Add() || e.args().len() != 2 {
        return None;
    }
    // exact match
    let (a, b) = (e.arg(0), e.arg(1));
    if matches!(a.cls(), C::One | C::NegativeOne) {
        let sign = if a.is_cls(C::One) { 1 } else { -1 };
        if b.is_Mul() && b.arg(0).is_Number() && py_lt(b.arg(0), &s::zero()) {
            return Some((s::negative_one(), ops::neg(b), Sign::Integer(-sign)));
        }
        return Some((s::one(), b.clone(), Sign::Integer(sign)));
    }
    // gcd match
    let (mut gcd, [mut a, mut b], [mut n1, mut n2]) = common(a, b);
    if a.is_cls(C::One) {
        std::mem::swap(&mut a, &mut b);
        std::mem::swap(&mut n1, &mut n2);
    }
    if n1 == -1 {
        gcd = ops::neg(&gcd);
        n2 = -n2;
    }
    b.is_cls(C::One).then_some((gcd, a, Sign::Int(n2)))
}

/// `_osborne(e, d)`: hyperbolic functions to trigonometric ones of the
/// argument times `d`.
pub fn osborne(e: &Expr, d: &Expr) -> Expr {
    let i = s::imaginary_unit();
    bottom_up(e, |rv| {
        if !rv.is_a(Tag::HyperbolicFunction) {
            return rv.clone();
        }
        let a = rv.arg(0);
        let a = if a.is_Add() {
            add::from_args(a.args().iter().map(|x| ops::mul(x, d)).collect(), None)
        } else {
            ops::mul(a, d)
        };
        match rv.cls() {
            C::Sinh => ops::mul(&i, &sin(&a)),
            C::Cosh => cos(&a),
            C::Tanh => ops::mul(&i, &tan(&a)),
            C::Coth => ops::div(&f(C::Cot, &a), &i),
            C::Sech => f(C::Sec, &a),
            C::Csch => ops::div(&f(C::Csc, &a), &i),
            c => raise(ErrorKind::NotImplementedError, format!("unhandled {c:?}")),
        }
    })
}

/// `_osbornei(e, d)`: trigonometric functions to hyperbolic ones, taking
/// `d` out of the arguments.
pub fn osbornei(e: &Expr, d: &Expr) -> Expr {
    let i = s::imaginary_unit();
    let mut rule = PyDict::new();
    rule.insert(d.clone(), s::one());
    bottom_up(e, |rv| {
        if !rv.is_a(Tag::TrigonometricFunction) {
            return rv.clone();
        }
        let deps = [crate::basic::Pattern::Expr(d.clone())];
        let (c, x) = rv.arg(0).as_independent(&deps, Some(true));
        let a = ops::add(&x.xreplace(&rule), &ops::mul(&c, &i));
        match rv.cls() {
            C::Sin => ops::div(&f(C::Sinh, &a), &i),
            C::Cos => f(C::Cosh, &a),
            C::Tan => ops::div(&f(C::Tanh, &a), &i),
            C::Cot => ops::mul(&f(C::Coth, &a), &i),
            C::Sec => f(C::Sech, &a),
            C::Csc => ops::mul(&f(C::Csch, &a), &i),
            c => raise(ErrorKind::NotImplementedError, format!("unhandled {c:?}")),
        }
    })
}

/// `sincos_to_sum(expr)`: products and powers of sin and cos to sums.
pub fn sincos_to_sum(e: &Expr) -> Expr {
    if !any_of(e, &[C::Cos, C::Sin]) {
        return e.clone();
    }
    tr8(&expand_mul(&tr_power(e), true), true)
}
