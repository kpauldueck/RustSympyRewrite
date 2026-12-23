//! `sympy.calculus.accumulationbounds.AccumulationBounds` (`AccumBounds`):
//! the interval a function accumulates in, with its arithmetic.
//!
//! `AccumBounds` has `_op_priority = 11`, so for `x + AccumBounds(a, b)`
//! `Expr.__add__` hands over to `AccumBounds.__radd__`; `ops` asks
//! [`binary`] before its own rules.

use crate::construct::raw;
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::and;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::relational::{Fuzzy, is_ge, is_gt, is_le, is_lt};
use crate::sets::{min_max, py_max, py_min};

fn yes(v: Option<bool>) -> bool {
    v == Some(true)
}

/// `isinstance(e, AccumBounds)`.
pub fn is_bounds(e: &Expr) -> bool {
    e.is_cls(C::AccumulationBounds)
}

/// `AccumBounds(min, max)`.
pub fn new(min: &Expr, max: &Expr) -> Expr {
    // Only allow real intervals (use symbols with 'is_extended_real=True').
    if !yes(min.is_extended_real()) || !yes(max.is_extended_real()) {
        raise(
            ErrorKind::ValueError,
            "Only real AccumulationBounds are supported",
        );
    }
    if py_eq(max, min) {
        return max.clone();
    }
    // Make sure that the created AccumBounds object will be valid.
    let bad = if max.is_number() && min.is_number() {
        max.is_comparable() && min.is_comparable() && ops::lt(max, min).truthy()
    } else {
        yes(ops::sub(max, min).is_extended_negative())
    };
    if bad {
        raise(
            ErrorKind::ValueError,
            "Lower limit should be smaller than upper limit",
        );
    }
    raw(C::AccumulationBounds, vec![min.clone(), max.clone()])
}

fn oo() -> Expr {
    s::infinity()
}

fn noo() -> Expr {
    s::negative_infinity()
}

/// `AccumBounds(-oo, oo)`.
pub fn whole() -> Expr {
    new(&noo(), &oo())
}

/// `AccumBounds(-1, 1)`.
pub fn unit() -> Expr {
    new(&s::negative_one(), &s::one())
}

/// `AccumBounds(-pi/2, pi/2)`.
pub fn half_turn() -> Expr {
    let h = ops::mul(&s::half(), &s::pi());
    new(&ops::neg(&h), &h)
}

/// `self.delta`.
pub fn delta(e: &Expr) -> Expr {
    ops::sub(e.arg(1), e.arg(0))
}

/// `self.mid`.
pub fn mid(e: &Expr) -> Expr {
    ops::div(&ops::add(e.arg(0), e.arg(1)), &Expr::integer(2))
}

fn is_oo(e: &Expr) -> bool {
    e.is_cls(C::Infinity)
}

fn is_noo(e: &Expr) -> bool {
    e.is_cls(C::NegativeInfinity)
}

/// `self._eval_is_real()`.
pub(crate) fn eval_is_real(e: &Expr) -> Option<bool> {
    (yes(e.arg(0).is_real()) && yes(e.arg(1).is_real())).then_some(true)
}

/// Python's `a <op> b` where one of the two is an `AccumBounds`, or `None`
/// where the ordinary rules apply. Both are `Expr`s, and `a` is not NaN
/// for the operators NaN defines.
pub(crate) fn binary(op: &str, a: &Expr, b: &Expr) -> Option<Expr> {
    if is_bounds(a) {
        return Some(match op {
            "add" => add(a, b),
            "sub" => sub(a, b),
            "mul" => mul(a, b),
            "truediv" => truediv(a, b),
            "pow" => pow(a, b),
            _ => return None,
        });
    }
    if is_bounds(b) {
        return Some(match op {
            "add" => add(b, a),            // __radd__ = __add__
            "sub" => ops::add(&neg(b), a), // __rsub__
            "mul" => mul(b, a),            // __rmul__ = __mul__
            "truediv" => rtruediv(b, a),
            "pow" => rpow(b, a),
            _ => return None,
        });
    }
    None
}

fn unevaluated_add(a: &Expr, b: &Expr) -> Expr {
    crate::add::add_with(vec![a.clone(), b.clone()], false)
}

fn unevaluated_mul(a: &Expr, b: &Expr) -> Expr {
    crate::mul::mul_with(vec![a.clone(), b.clone()], false)
}

/// `self + other`.
pub fn add(e: &Expr, other: &Expr) -> Expr {
    let (min, max) = (e.arg(0), e.arg(1));
    if is_bounds(other) {
        return new(
            &crate::add::add(vec![min.clone(), other.arg(0).clone()]),
            &crate::add::add(vec![max.clone(), other.arg(1).clone()]),
        );
    }
    if is_oo(other) && is_noo(min) || is_noo(other) && is_oo(max) {
        return whole();
    }
    if yes(other.is_extended_real()) {
        return shift(min, max, other, &|a, b| ops::add(a, b));
    }
    unevaluated_add(e, other)
}

/// Both ends moved by a real `other`, infinite ends kept.
fn shift(min: &Expr, max: &Expr, other: &Expr, f: &dyn Fn(&Expr, &Expr) -> Expr) -> Expr {
    match (is_noo(min), is_oo(max)) {
        (true, true) => whole(),
        (true, false) => new(&noo(), &f(max, other)),
        (false, true) => new(&f(min, other), &oo()),
        (false, false) => new(&f(min, other), &f(max, other)),
    }
}

/// `-self`.
pub fn neg(e: &Expr) -> Expr {
    new(&ops::neg(e.arg(1)), &ops::neg(e.arg(0)))
}

/// `self - other`.
pub fn sub(e: &Expr, other: &Expr) -> Expr {
    let (min, max) = (e.arg(0), e.arg(1));
    if is_bounds(other) {
        return new(
            &crate::add::add(vec![min.clone(), ops::neg(other.arg(1))]),
            &crate::add::add(vec![max.clone(), ops::neg(other.arg(0))]),
        );
    }
    if is_noo(other) && is_noo(min) || is_oo(other) && is_oo(max) {
        return whole();
    }
    if yes(other.is_extended_real()) {
        return shift(min, max, other, &|a, b| ops::sub(a, b));
    }
    unevaluated_add(e, &ops::neg(other))
}

/// `self * other`.
pub fn mul(e: &Expr, other: &Expr) -> Expr {
    let (min, max) = (e.arg(0), e.arg(1));
    let zero = s::zero();
    if is_noo(min) && is_oo(max) {
        return e.clone();
    }
    if is_bounds(other) {
        if is_noo(other.arg(0)) && is_oo(other.arg(1)) {
            return other.clone();
        }
        let v = e.args().iter().flat_map(|a| {
            let vi = ops::mul(other, a);
            if vi.args().is_empty() {
                vec![vi]
            } else {
                vi.args().to_vec()
            }
        });
        let v = crate::sets::unique(v);
        return new(&min_max(v.clone(), false), &min_max(v, true));
    }
    if is_oo(other) || is_noo(other) {
        let up = is_oo(other);
        for (end, positive) in [(min, true), (max, false)] {
            if yes(end.is_zero()) {
                return if positive == up {
                    new(&zero, &oo())
                } else {
                    new(&noo(), &zero)
                };
            }
        }
    }
    if yes(other.is_extended_real()) {
        if yes(other.is_zero()) {
            if is_oo(max) {
                return new(&zero, &oo());
            }
            if is_noo(min) {
                return new(&noo(), &zero);
            }
            return zero;
        }
        if yes(other.is_extended_positive()) {
            return new(&ops::mul(min, other), &ops::mul(max, other));
        } else if yes(other.is_extended_negative()) {
            return new(&ops::mul(max, other), &ops::mul(min, other));
        }
    }
    if other.is_cls(C::Order) {
        return other.clone();
    }
    unevaluated_mul(e, other)
}

/// `self / other`.
pub fn truediv(e: &Expr, other: &Expr) -> Expr {
    let (min, max) = (e.arg(0), e.arg(1));
    let zero = s::zero();
    let one = s::one();
    if is_bounds(other) {
        let (omin, omax) = (other.arg(0), other.arg(1));
        if yes(omin.is_positive()) || yes(omax.is_negative()) {
            return ops::mul(e, &new(&ops::div(&one, omax), &ops::div(&one, omin)));
        }
        if yes(min.is_extended_nonpositive())
            && yes(max.is_extended_nonnegative())
            && yes(omin.is_extended_nonpositive())
            && yes(omax.is_extended_nonnegative())
        {
            if yes(min.is_zero()) && yes(omin.is_zero()) {
                return new(&zero, &oo());
            }
            if yes(max.is_zero()) && yes(omin.is_zero()) {
                return new(&noo(), &zero);
            }
            return whole();
        }
        if yes(max.is_extended_negative()) {
            if yes(omin.is_extended_negative()) {
                if yes(omax.is_zero()) {
                    return new(&ops::div(max, omin), &oo());
                }
                if yes(omax.is_extended_positive()) {
                    // if we were dealing with intervals we would return
                    // Union(Interval(-oo, self.max/other.max),
                    //       Interval(self.max/other.min, oo))
                    return whole();
                }
            }
            if yes(omin.is_zero()) && yes(omax.is_extended_positive()) {
                return new(&noo(), &ops::div(max, omax));
            }
        }
        if yes(min.is_extended_positive()) {
            if yes(omin.is_extended_negative()) {
                if yes(omax.is_zero()) {
                    return new(&noo(), &ops::div(min, omin));
                }
                if yes(omax.is_extended_positive()) {
                    // if we were dealing with intervals we would return
                    // Union(Interval(-oo, self.min/other.min),
                    //       Interval(self.min/other.max, oo))
                    return whole();
                }
            }
            if yes(omin.is_zero()) && yes(omax.is_extended_positive()) {
                return new(&ops::div(min, omax), &oo());
            }
        }
    } else if yes(other.is_extended_real()) {
        if is_oo(other) || is_noo(other) {
            if is_noo(min) && is_oo(max) {
                return whole();
            }
            let hull = |v: Expr| {
                let both = vec![zero.clone(), v];
                new(&min_max(both.clone(), false), &min_max(both, true))
            };
            if is_oo(max) {
                return hull(other.clone());
            }
            if is_noo(min) {
                return hull(ops::neg(other));
            }
        }
        if yes(other.is_extended_positive()) {
            return new(&ops::div(min, other), &ops::div(max, other));
        } else if yes(other.is_extended_negative()) {
            return new(&ops::div(max, other), &ops::div(min, other));
        }
    }
    let inverse = ops::div(&one, other);
    if inverse.is_cls(C::ComplexInfinity) {
        unevaluated_mul(e, &inverse)
    } else {
        crate::mul::mul(vec![e.clone(), inverse])
    }
}

/// `other / self`.
pub fn rtruediv(e: &Expr, other: &Expr) -> Expr {
    let (min, max) = (e.arg(0), e.arg(1));
    if yes(other.is_extended_real()) {
        if yes(other.is_zero()) {
            return s::zero();
        }
        let scaled = |end: &Expr| ops::mul(other, &ops::div(&s::one(), end));
        if yes(min.is_extended_nonpositive()) && yes(max.is_extended_nonnegative()) {
            let (pos, neg) = (other.is_extended_positive(), other.is_extended_negative());
            if yes(min.is_zero()) {
                if yes(pos) {
                    return new(&scaled(max), &oo());
                }
                if yes(neg) {
                    return new(&noo(), &scaled(max));
                }
            }
            if yes(max.is_zero()) {
                if yes(pos) {
                    return new(&noo(), &scaled(min));
                }
                if yes(neg) {
                    return new(&scaled(min), &oo());
                }
            }
            return whole();
        }
        let ends = vec![ops::div(other, min), ops::div(other, max)];
        return new(&min_max(ends.clone(), false), &min_max(ends, true));
    }
    unevaluated_mul(other, &ops::div(&s::one(), e))
}

/// `self ** other`.
pub fn pow(e: &Expr, other: &Expr) -> Expr {
    let (min, max) = (e.arg(0), e.arg(1));
    let (zero, one, m1) = (s::zero(), s::one(), s::negative_one());
    let hull = |a: Expr, b: Expr| {
        let both = vec![a, b];
        new(&min_max(both.clone(), false), &min_max(both, true))
    };
    if is_oo(other) {
        if yes(min.is_extended_nonnegative()) {
            if ops::lt(max, &one).truthy() {
                return zero;
            }
            if ops::gt(min, &one).truthy() {
                return oo();
            }
            return new(&zero, &oo());
        } else if yes(max.is_extended_negative()) {
            if ops::gt(min, &m1).truthy() {
                return zero;
            }
            if ops::lt(max, &m1).truthy() {
                return s::complex_infinity();
            }
            return s::nan();
        } else if ops::gt(min, &m1).truthy() {
            if ops::lt(max, &one).truthy() {
                return zero;
            }
            return new(&zero, &oo());
        }
        return whole();
    }
    if is_noo(other) {
        return ops::pow(&ops::div(&one, e), &oo());
    }
    // generically true
    if yes(ops::sub(max, min).is_nonnegative())
        // well defined
        && yes(min.is_nonnegative())
        // no 0 to worry about
        && yes(other.is_nonnegative())
    {
        // no infinity to worry about
        return new(&ops::pow(min, other), &ops::pow(max, other));
    }
    if yes(other.is_zero()) {
        return one; // x**0 = 1
    }
    if other.is_Integer() || yes(other.is_integer()) {
        if yes(min.is_extended_positive()) {
            return hull(ops::pow(min, other), ops::pow(max, other));
        } else if yes(max.is_extended_negative()) {
            return hull(ops::pow(max, other), ops::pow(min, other));
        }
        let parity = ops::rem(other, &Expr::integer(2));
        let (even, odd) = (py_eq(&parity, &zero), py_eq(&parity, &one));
        if even || odd {
            if yes(other.is_extended_negative()) {
                if yes(min.is_zero()) {
                    return new(&ops::pow(max, other), &oo());
                }
                if yes(max.is_zero()) {
                    let end = ops::pow(min, other);
                    return if even {
                        new(&end, &oo())
                    } else {
                        new(&noo(), &end)
                    };
                }
                return ops::pow(&ops::div(&one, e), &ops::neg(other));
            }
            let (a, b) = (ops::pow(min, other), ops::pow(max, other));
            return if even {
                new(&zero, &min_max(vec![a, b], true))
            } else {
                new(&a, &b)
            };
        }
    }
    // non-integer exponent
    // 0**neg or neg**frac yields complex
    if (other.is_number() || yes(other.is_rational())) && yes(min.is_extended_nonnegative()) {
        let (num, den) = other.as_numer_denom();
        if num.is_cls(C::One) {
            let r = ops::div(&one, &den);
            return new(&ops::pow(min, &r), &ops::pow(max, &r));
        } else if !den.is_cls(C::One) {
            // e.g. if other is not Float
            // ok for non-negative base
            return ops::pow(&ops::pow(e, &num), &ops::div(&one, &den));
        }
    }
    if is_bounds(other)
        && (yes(min.is_extended_positive())
            || yes(min.is_extended_nonnegative()) && yes(other.arg(0).is_extended_nonnegative()))
    {
        let p: Vec<Expr> = other.args().iter().map(|i| ops::pow(e, i)).collect();
        if !p.iter().any(Expr::is_Pow) {
            let a: Vec<Expr> = p
                .iter()
                .flat_map(|i| {
                    if i.args().is_empty() {
                        vec![i.clone()]
                    } else {
                        i.args().to_vec()
                    }
                })
                .collect();
            let r = catch_kind(ErrorKind::TypeError, || {
                let (mut lo, mut hi) = (a[0].clone(), a[0].clone());
                for x in &a[1..] {
                    lo = py_min(&lo, x);
                }
                for x in &a[1..] {
                    hi = py_max(&hi, x);
                }
                new(&lo, &hi)
            });
            if let Some(r) = r {
                return r;
            } // can't sort
        }
    }
    crate::power::from_args(e, other)
}

/// `other ** self`.
pub fn rpow(e: &Expr, other: &Expr) -> Expr {
    let (min, max) = (e.arg(0), e.arg(1));
    if yes(other.is_real())
        && yes(other.is_extended_nonnegative())
        && yes(ops::sub(max, min).is_extended_positive())
    {
        if other.is_cls(C::One) {
            return s::one();
        }
        if yes(other.is_extended_positive()) {
            let (a, b) = (ops::pow(other, min), ops::pow(other, max));
            if !py_eq(&py_min(&a, &b), &a) {
                return new(&b, &a);
            }
            return new(&a, &b);
        }
        if yes(other.is_zero()) {
            if yes(min.is_zero()) {
                return new(&s::zero(), &s::one());
            }
            if yes(min.is_extended_positive()) {
                return s::zero();
            }
        }
    }
    crate::power::from_args(other, e)
}

/// `abs(self)`.
pub fn abs(e: &Expr) -> Expr {
    let (min, max) = (e.arg(0), e.arg(1));
    if yes(max.is_extended_negative()) {
        neg(e)
    } else if yes(min.is_extended_negative()) {
        new(&s::zero(), &min_max(vec![ops::abs(min), max.clone()], true))
    } else {
        e.clone()
    }
}

/// `other in self`.
pub fn contains(e: &Expr, other: &Expr) -> bool {
    let (min, max) = (e.arg(0), e.arg(1));
    if is_oo(other) || is_noo(other) {
        return is_noo(min) || is_oo(max);
    }
    let rv = and(vec![ops::le(min, other), ops::ge(max, other)]);
    match rv.cls() {
        C::BooleanTrue => true,
        C::BooleanFalse => false,
        _ => raise(ErrorKind::TypeError, "input failed to evaluate"),
    }
}

/// `self.intersection(other)`; `None` where SymPy falls off the end.
pub fn intersection(e: &Expr, other: &Expr) -> Option<Expr> {
    let (min, max) = (e.arg(0), e.arg(1));
    if other.is_cls(C::FiniteSet) {
        return Some(other.args().iter().fold(s::empty_set(), |acc, i| {
            if contains(e, i) {
                crate::sets::union(vec![acc, crate::sets::finite_set(vec![i.clone()])])
            } else {
                acc
            }
        }));
    }
    if !is_bounds(other) {
        raise(
            ErrorKind::TypeError,
            "Input must be AccumulationBounds or FiniteSet object",
        );
    }
    let (omin, omax) = (other.arg(0), other.arg(1));
    if ops::lt(max, omin).truthy() || ops::gt(min, omax).truthy() {
        return Some(s::empty_set());
    }
    if ops::le(min, omin).truthy() {
        if ops::le(max, omax).truthy() {
            return Some(new(omin, max));
        }
        if ops::gt(max, omax).truthy() {
            return Some(other.clone());
        }
    }
    if ops::le(omin, min).truthy() {
        if ops::lt(omax, max).truthy() {
            return Some(new(min, omax));
        }
        if ops::gt(omax, max).truthy() {
            return Some(e.clone());
        }
    }
    None
}

/// `self.union(other)`; `None` for bounds that do not meet.
pub fn union(e: &Expr, other: &Expr) -> Option<Expr> {
    // TODO : Devise a better method for Union of AccumBounds
    // this method is not actually correct and
    // can be made better
    if !is_bounds(other) {
        raise(
            ErrorKind::TypeError,
            "Input must be AccumulationBounds or FiniteSet object",
        );
    }
    let (min, max, omin, omax) = (e.arg(0), e.arg(1), other.arg(0), other.arg(1));
    let top = || min_max(vec![max.clone(), omax.clone()], true);
    if ops::le(min, omin).truthy() && ops::ge(max, omin).truthy() {
        return Some(new(min, &top()));
    }
    if ops::le(omin, min).truthy() && ops::ge(omax, min).truthy() {
        return Some(new(omin, &top()));
    }
    None
}

/// The `_eval_is_ge` rules of `accumulationbounds.py`.
pub(crate) fn eval_is_ge(lhs: &Expr, rhs: &Expr) -> Fuzzy {
    let decide = |t: Option<bool>, f: &dyn Fn() -> Option<bool>| {
        Fuzzy::Py(if yes(t) {
            Some(true)
        } else if yes(f()) {
            Some(false)
        } else {
            None
        })
    };
    if is_bounds(lhs) && is_bounds(rhs) {
        return decide(is_ge(lhs.arg(0), rhs.arg(1)), &|| {
            is_lt(lhs.arg(1), rhs.arg(0))
        });
    }
    let other = if is_bounds(lhs) { rhs } else { lhs };
    if !yes(other.is_extended_real()) {
        raise(
            ErrorKind::TypeError,
            format!("Invalid comparison of {} {other}", other.class_name()),
        );
    }
    debug_assert!(other.is_a(Tag::Expr));
    if !other.is_comparable() {
        return Fuzzy::Py(None);
    }
    if is_bounds(lhs) {
        decide(is_ge(lhs.arg(0), rhs), &|| is_lt(lhs.arg(1), rhs))
    } else {
        decide(is_le(rhs.arg(1), lhs), &|| is_gt(rhs.arg(0), lhs))
    }
}
