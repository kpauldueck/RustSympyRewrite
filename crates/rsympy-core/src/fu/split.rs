//! How `fu` takes sums apart: `trig_split`, `as_f_sign_1` and
//! `process_common_addends`.

use super::{inverse, is_sin_or_cos, negative};
use crate::add::{add, add_with};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::exprtools::Factors;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::power::pow;
use crate::py::PyDict;

/// The key by which [`process_common_addends`] groups terms.
pub type AddendKey<'a> = &'a dyn Fn(&Expr) -> Vec<Expr>;

/// `process_common_addends(rv, f, key2, key1)`: applies `f` to the sum of
/// those terms of `rv` that have the same coefficient up to sign (if
/// `key1`) and the same `key2`.
pub fn process_common_addends(
    rv: &Expr,
    f: &dyn Fn(&Expr) -> Expr,
    key2: Option<AddendKey<'_>>,
    key1: bool,
) -> Expr {
    let mut absc: PyDict<(Expr, Vec<Expr>), Vec<Expr>> = PyDict::new();
    if !key1 && key2.is_none() {
        raise(ErrorKind::ValueError, "must have at least one key");
    }
    for a in rv.args() {
        let (mut c, mut a) = (s::one(), a.clone());
        if key1 {
            (c, a) = a.as_coeff_Mul(false);
            if negative(&c) {
                c = -c;
                a = -a; // put the sign on a
            }
        }
        let group = key2.map(|key| key(&a)).unwrap_or_default();
        absc.setdefault_with((c, group), Vec::new).push(a);
    }

    let mut args = Vec::new();
    let mut hit = false;
    for ((c, _), v) in absc {
        let e = if v.len() > 1 {
            let e = add_with(v, false);
            let new = f(&e);
            hit |= new != e;
            new
        } else {
            v.into_iter().next().expect("a group has a term")
        };
        args.push(c * e);
    }
    if hit { add(args) } else { rv.clone() }
}

/// What [`trig_split`] finds in a sum of two terms. With `f` the cosine if
/// `same`, else the sine, the sum is `gcd*(n1*f(a) + n2*f(b))`, or, when
/// split as products of two functions,
///
/// | `same` | `n1 == n2` | sum |
/// |---|---|---|
/// | true | true | `n1*gcd*cos(a - b)` |
/// | true | false | `n1*gcd*cos(a + b)` |
/// | false | true | `n1*gcd*sin(a + b)` |
/// | false | false | `n1*gcd*sin(b - a)` |
#[derive(Clone, Debug, PartialEq)]
pub struct TrigSplit {
    pub gcd: Expr,
    pub n1: i64,
    pub n2: i64,
    pub a: Expr,
    pub b: Expr,
    pub same: bool,
}

/// A term as `co*c*s`: a radical and up to two functions, `c` being the
/// cosine if there is one.
struct TrigTerm {
    co: Option<Expr>,
    c: Option<Expr>,
    s: Option<Expr>,
}

impl TrigTerm {
    /// `pow_cos_sin(a, two)`: `None` when `a` has other factors, or more
    /// than one function without `two`.
    fn of(a: &Expr, two: bool) -> Option<TrigTerm> {
        let mut term = TrigTerm {
            co: None,
            c: None,
            s: None,
        };
        if !a.is_Mul() {
            match a.cls() {
                C::Cos => term.c = Some(a.clone()),
                C::Sin => term.s = Some(a.clone()),
                _ => return None,
            }
            return Some(term);
        }

        let (mut co, a) = a.as_coeff_Mul(false);
        if a.args().len() > 2 || !two {
            return None;
        }
        for x in a.mul_args() {
            if is_sin_or_cos(&x) {
                let (own, free) = if x.is_cls(C::Cos) {
                    (&mut term.c, &mut term.s)
                } else {
                    (&mut term.s, &mut term.c)
                };
                *(if own.is_none() { own } else { free }) = Some(x);
            } else if x.is_Pow() && x.arg(1).is_cls(C::Half) {
                co = co * x;
            } else {
                return None;
            }
        }
        term.co = Some(co).filter(|co| !co.is_cls(C::One));
        Some(term)
    }
}

/// The numerator of `ua` and `ub` with a factor -1 taken out of one of
/// them, and their signs.
fn take_signs(ua: Factors, ub: Factors) -> (Expr, Expr, i64, i64) {
    let minus = s::negative_one();
    if ua.factors.contains_key(&minus) {
        (ua.quo_expr(&minus).as_expr(), ub.as_expr(), -1, 1)
    } else if ub.factors.contains_key(&minus) {
        (ua.as_expr(), ub.quo_expr(&minus).as_expr(), 1, -1)
    } else {
        (ua.as_expr(), ub.as_expr(), 1, 1)
    }
}

/// `(gcd, a/gcd, b/gcd, sign of a, sign of b)` for two terms.
fn split_gcd(a: &Expr, b: &Expr) -> (Expr, Expr, Expr, i64, i64) {
    let (a, mut b) = (Factors::from_expr(a), Factors::from_expr(b));
    let (ua, ub) = a.normal(&mut b);
    let gcd = a.gcd(&b).as_expr();
    let (a, b, n1, n2) = take_signs(ua, ub);
    (gcd, a, b, n1, n2)
}

/// `trig_split(a, b, two)`: takes `a + b` apart as [`TrigSplit`] says; with
/// `two`, each term is a product of two functions, or of one function and a
/// square root.
pub fn trig_split(a: &Expr, b: &Expr, two: bool) -> Option<TrigSplit> {
    let (gcd, a, b, mut n1, mut n2) = split_gcd(a, b);
    let mut a = TrigTerm::of(&a, two)?;
    let mut b = TrigTerm::of(&b, two)?;

    let swap = match &a.c {
        None => b.c.is_some(),
        Some(ca) => ca.is_cls(C::Sin),
    };
    if swap {
        std::mem::swap(&mut a, &mut b);
        std::mem::swap(&mut n1, &mut n2);
    }
    let result = |gcd: Expr, a: &Expr, b: &Expr, same: bool| {
        Some(TrigSplit {
            gcd,
            n1,
            n2,
            a: a.clone(),
            b: b.clone(),
            same,
        })
    };

    if !two {
        // cos(x) and cos(y), or sin(x) and sin(y)
        let (c, s) = (a.c.or(a.s)?, b.c.or(b.s)?);
        if c.cls() != s.cls() {
            return None;
        }
        return result(gcd, c.arg(0), s.arg(0), c.is_cls(C::Cos));
    }

    if a.co.is_none()
        && b.co.is_none()
        && let (Some(ca), Some(sa), Some(cb), Some(sb)) = (&a.c, &a.s, &b.c, &b.s)
    {
        let same = ca.cls() == sa.cls();
        let known = |f: &Expr| f.args() == ca.args() || f.args() == sa.args();
        if same != (cb.cls() == sb.cls()) || !known(cb) || !known(sb) {
            return None;
        }
        return result(gcd, ca.arg(0), sa.arg(0), same);
    }
    // one function each
    let one = |t: TrigTerm| match (t.c, t.s) {
        (Some(f), None) | (None, Some(f)) => Some((t.co.unwrap_or_else(s::one), f)),
        _ => None,
    };
    let ((coa, c), (cob, s)) = (one(a)?, one(b)?);
    if c.args() != s.args() {
        return None;
    }
    let root3 = pow(&Expr::integer(3), &s::half());
    let ratio = || &coa / &cob;
    let (gcd, twelfths) = if coa == cob {
        (gcd * pow(&Expr::integer(2), &s::half()), 3)
    } else if ratio() == root3 {
        (gcd * (Expr::integer(2) * &cob), 4)
    } else if ratio() == inverse(&root3) {
        (gcd * (Expr::integer(2) * &coa), 2)
    } else {
        return None;
    };
    result(gcd, c.arg(0), &(s::pi() * twelfths / 12), false)
}

/// What [`as_f_sign_1`] finds: a sum equal to `g*(a + s)`.
#[derive(Clone, Debug, PartialEq)]
pub struct FactoredSum {
    pub g: Expr,
    pub a: Expr,
    /// 1 or -1.
    pub s: i64,
    /// Whether the sum had 1 or -1 as a term. `s` is a SymPy Integer then,
    /// and a Python int otherwise.
    pub exact: bool,
}

/// `as_f_sign_1(e)`: a sum of two terms as `g*(a + s)` with `s` 1 or -1 and
/// `a` without a negative coefficient.
pub fn as_f_sign_1(e: &Expr) -> Option<FactoredSum> {
    if !e.is_Add() || e.args().len() != 2 {
        return None;
    }
    // exact match
    let (a, b) = (e.arg(0), e.arg(1));
    if a.is_cls(C::One) || a.is_cls(C::NegativeOne) {
        let sign = if a.is_cls(C::One) { 1 } else { -1 };
        let flip = b.is_Mul() && b.arg(0).is_Number() && negative(b.arg(0));
        return Some(FactoredSum {
            g: if flip { s::negative_one() } else { s::one() },
            a: if flip { ops::neg(b) } else { b.clone() },
            s: if flip { -sign } else { sign },
            exact: true,
        });
    }
    // gcd match
    let (mut gcd, mut a, mut b, mut n1, mut n2) = split_gcd(a, b);
    if a.is_cls(C::One) {
        std::mem::swap(&mut a, &mut b);
        std::mem::swap(&mut n1, &mut n2);
    }
    if n1 == -1 {
        gcd = -gcd;
        n2 = -n2;
    }
    b.is_cls(C::One).then_some(FactoredSum {
        g: gcd,
        a,
        s: n2,
        exact: false,
    })
}
