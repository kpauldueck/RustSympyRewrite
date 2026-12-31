//! `sympy.sets.fancysets.Range`.
//!
//! `size` and what builds on it raise `ValueError` for a symbolic Range
//! whose size is not known.

use rsympy_num::Int;

use super::{as_relational as set_as_relational, py_max};
use crate::assume::{fuzzy_and, fuzzy_or};
use crate::construct::raw;
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::functions::{ceiling, floor, mod_};
use crate::generated::{ClassId as C, Tag};
use crate::logic::boolalg::{and, or};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::relational::{equality, is_eq, lt};
use crate::symbol::dummy;

fn value_error(message: &str) -> ! {
    raise(ErrorKind::ValueError, message)
}

const SYMBOLIC: &str = "Invalid method for symbolic Range";

fn yes(v: Option<bool>) -> bool {
    v == Some(true)
}

fn has_symbol(e: &Expr) -> bool {
    e.has_a(Tag::Symbol)
}

fn parts(r: &Expr) -> (&Expr, &Expr, &Expr) {
    (r.arg(0), r.arg(1), r.arg(2))
}

/// `(self.stop - self.start)/self.step`.
fn steps(r: &Expr) -> Expr {
    let (start, stop, step) = parts(r);
    ops::div(&ops::sub(stop, start), step)
}

/// `all(i.is_integer or i.is_infinite for i in self.args)`.
fn integral(r: &Expr) -> bool {
    r.args()
        .iter()
        .all(|i| yes(i.is_integer()) || yes(i.is_infinite()))
}

/// `a > b` as Python's `if` sees it.
fn gt(a: &Expr, b: &Expr) -> bool {
    ops::gt(a, b).truthy()
}

fn positive(e: &Expr) -> bool {
    gt(e, &s::zero())
}

/// `Range(*args)`: `Range(stop)`, `Range(start, stop)` or
/// `Range(start, stop, step)`.
pub fn new(args: &[Expr]) -> Expr {
    // slice(*args); start or 0; step or 1
    let (start, stop, step) = match args {
        [stop] => (s::zero(), stop.clone(), s::one()),
        [start, stop] => (start.clone(), stop.clone(), s::one()),
        [start, stop, step] => (start.clone(), stop.clone(), step.clone()),
        _ => raise(
            ErrorKind::TypeError,
            format!("slice expected at most 3 arguments, got {}", args.len()),
        ),
    };
    if step.is_cls(C::Zero) {
        value_error("step cannot be 0");
    }
    let start = if start.truthy() { start } else { s::zero() };
    let step = if step.truthy() { step } else { s::one() };
    for w in [&start, &stop, &step] {
        let ok = matches!(w.cls(), C::Infinity | C::NegativeInfinity)
            || (has_symbol(w) && w.is_integer() != Some(false))
            || w.is_Integer();
        if !ok {
            value_error("Finite arguments to Range must be integers");
        }
    }
    from_parts(start, stop, step)
}

fn from_parts(start: Expr, stop: Expr, mut step: Expr) -> Expr {
    let null = || raw(C::Range, vec![s::zero(), s::zero(), s::one()]);
    let end;
    if [&start, &stop, &step].into_iter().any(has_symbol) {
        let dif = ops::sub(&stop, &start);
        let n = ops::div(&dif, &step);
        if n.is_Rational() {
            if dif.is_cls(C::Zero) {
                return null();
            }
            // (x, x + 5, 2) or (x, 3*x, x)
            let n = floor(&n);
            let mut e = ops::add(&start, &ops::mul(&n, &step));
            let short = if dif.is_Rational() {
                ops::sub(&e, &stop) // (x, x + 5, 2)
            } else {
                ops::sub(&ops::div(&e, &stop), &s::one()) // (x, 3*x, x)
            };
            if yes(short.is_negative()) {
                e = ops::add(&e, &step);
            }
            end = e;
        } else if yes(n.is_extended_negative()) {
            return null();
        } else {
            end = stop; // other methods like sup and reversed must fail
        }
    } else if yes(start.is_infinite()) {
        let span = ops::mul(&step, &ops::sub(&stop, &start));
        if span.is_cls(C::NaN) || !positive(&span) {
            return null();
        } else if step.is_Integer() && yes(stop.is_infinite()) && !ops::abs(&step).is_cls(C::One) {
            value_error("Step size must be 1 or -1 in this case.");
        } else {
            end = stop;
        }
    } else {
        let oostep = yes(step.is_infinite());
        if oostep {
            step = if positive(&step) {
                s::one()
            } else {
                s::negative_one()
            };
        }
        let n = ceiling(&ops::div(&ops::sub(&stop, &start), &step));
        if !positive(&n) {
            return null();
        } else if oostep {
            step = s::one(); // make it canonical
            end = ops::add(&start, &step);
        } else {
            end = ops::add(&start, &ops::mul(&n, &step));
        }
    }
    raw(C::Range, vec![start, end, step])
}

/// `self.reversed`.
pub fn reversed(r: &Expr) -> Expr {
    if has_symbol(r) && !(yes(steps(r).is_extended_positive()) && integral(r)) {
        value_error("invalid method for symbolic range");
    }
    let (start, stop, step) = parts(r);
    if py_eq(start, stop) {
        return r.clone();
    }
    new(&[ops::sub(stop, step), ops::sub(start, step), ops::neg(step)])
}

/// `self.size`, or `None` where SymPy raises `ValueError` ("Invalid method
/// for symbolic Range").
pub(crate) fn known_size(r: &Expr) -> Option<Expr> {
    let (start, stop, _) = parts(r);
    if py_eq(start, stop) {
        return Some(s::zero());
    }
    let n = steps(r);
    if yes(n.is_infinite()) {
        return Some(s::infinity());
    }
    if yes(n.is_extended_nonnegative()) && r.args().iter().all(|i| yes(i.is_integer())) {
        return Some(ops::abs(&floor(&n)));
    }
    None
}

/// `self.size`.
pub fn size(r: &Expr) -> Expr {
    known_size(r).unwrap_or_else(|| value_error(SYMBOLIC))
}

/// `len(self)`.
pub fn len(r: &Expr) -> Int {
    let rv = size(r);
    if rv.is_cls(C::Infinity) {
        value_error("Use .size to get the length of an infinite Range");
    }
    match rv.as_int() {
        Some(n) => n.clone(),
        None => raise(ErrorKind::TypeError, "Cannot convert symbols to int"),
    }
}

/// `self.is_empty`.
pub(crate) fn is_empty(r: &Expr) -> Option<bool> {
    known_size(r)?.is_zero()
}

/// `self.is_finite_set`.
pub(crate) fn is_finite_set(r: &Expr) -> Option<bool> {
    let (start, stop, _) = parts(r);
    if yes(start.is_integer()) && yes(stop.is_integer()) {
        return Some(true);
    }
    size(r).is_finite()
}

/// `bool(self)`: only distinguishes between a definite null range and a
/// non-null or unknown one.
pub(crate) fn truthy(r: &Expr) -> bool {
    match is_eq(r.arg(0), r.arg(1)) {
        None => value_error("cannot tell if Range is null or not"),
        Some(b) => !b,
    }
}

/// `n.has(S.Infinity) or n.has(S.NegativeInfinity) or n.is_Integer`.
fn countable(n: &Expr) -> bool {
    n.has_cls(C::Infinity) || n.has_cls(C::NegativeInfinity) || n.is_Integer()
}

/// `self.is_iterable`.
pub(crate) fn is_iterable(r: &Expr) -> bool {
    // Check that size can be determined, used by __iter__
    let n = steps(r);
    countable(&n)
        && !matches!(r.arg(0).cls(), C::Infinity | C::NegativeInfinity)
        && yes(n.is_extended_nonnegative())
        && r.args().iter().all(|i| yes(i.is_integer()))
}

/// `list(self)` of a `Range` whose size is a number that fits in memory.
pub(crate) fn finite_items(r: &Expr) -> Option<Vec<Expr>> {
    let n = size(r).as_int().and_then(Int::as_i64)?;
    (n < 1_000_000).then(|| iter(r).collect())
}

/// `iter(self)`.
pub(crate) fn iter(r: &Expr) -> Box<dyn Iterator<Item = Expr>> {
    let n = size(r);
    if !countable(&n) {
        raise(ErrorKind::TypeError, "Cannot iterate over symbolic Range");
    }
    let (start, stop, step) = parts(r);
    if matches!(start.cls(), C::Infinity | C::NegativeInfinity) {
        raise(
            ErrorKind::TypeError,
            "Cannot iterate over Range with infinite start",
        );
    }
    if py_eq(start, stop) {
        return Box::new(std::iter::empty());
    }
    let step = step.clone();
    let all = std::iter::successors(Some(start.clone()), move |i| Some(ops::add(i, &step)));
    match n.as_int().and_then(Int::as_i64) {
        Some(n) => Box::new(all.take(usize::try_from(n).unwrap_or(0))),
        None => Box::new(all),
    }
}

/// The first `count` items of `iter(self)` (fewer when it is shorter).
pub(crate) fn first(r: &Expr, count: usize) -> Vec<Expr> {
    iter(r).take(count).collect()
}

/// `self[-1]`.
pub(crate) fn last(r: &Expr) -> Expr {
    item(r, &Int::from(-1))
}

const OOSLICE: &str = "cannot slice from the end with an infinite value";

/// `self[i]` for a Python int.
pub fn item(r: &Expr, i: &Int) -> Expr {
    item_at(r, &Expr::integer(i.clone()))
}

/// [`item`] for any number or expression: SymPy counts the steps without
/// asking for a whole number.
pub fn item_at(r: &Expr, i: &Expr) -> Expr {
    let (start, stop, step) = parts(r);
    if py_eq(start, stop) {
        raise(ErrorKind::IndexError, "Range index out of range");
    }
    if !(integral(r) && yes(steps(r).is_extended_positive())) {
        value_error(SYMBOLIC);
    }
    if py_eq(i, &s::zero()) {
        if yes(start.is_infinite()) {
            value_error(OOSLICE);
        }
        return start.clone();
    }
    if py_eq(i, &s::negative_one()) {
        if yes(stop.is_infinite()) {
            value_error(OOSLICE);
        }
        return ops::sub(stop, step);
    }
    let n = size(r); // must be known for any other index
    let from = if lt(i, &s::zero()).truthy() {
        stop
    } else {
        start
    };
    let rv = ops::add(from, &ops::mul(i, step));
    if yes(rv.is_infinite()) {
        value_error(OOSLICE);
    }
    let val = ops::div(&ops::sub(&rv, start), step);
    let rel = fuzzy_or([
        val.is_infinite(),
        fuzzy_and([val.is_nonnegative(), ops::sub(&n, &val).is_nonnegative()]),
    ]);
    match rel {
        Some(true) => rv,
        None => value_error(SYMBOLIC),
        Some(false) => raise(ErrorKind::IndexError, "Range index out of range"),
    }
}

/// `slice(start, stop, step).indices(length)`.
pub(crate) fn slice_indices(
    start: Option<i64>,
    stop: Option<i64>,
    step: Option<i64>,
    length: i64,
) -> (i64, i64, i64) {
    let step = step.unwrap_or(1);
    if step == 0 {
        value_error("slice step cannot be zero");
    }
    let (lower, upper) = if step < 0 {
        (-1, length - 1)
    } else {
        (0, length)
    };
    let clip = |v: Option<i64>, default: i64| match v {
        None => default,
        Some(v) if v < 0 => (v + length).max(lower),
        Some(v) => v.min(upper),
    };
    let start = clip(start, if step < 0 { upper } else { lower });
    let stop = clip(stop, if step < 0 { lower } else { upper });
    (start, stop, step)
}

/// `self[start:stop:step]`.
pub fn slice(r: &Expr, start: Option<i64>, stop: Option<i64>, step: Option<i64>) -> Expr {
    let int = |i: i64| Expr::integer(i);
    let at = |i: i64| item(r, &Int::from(i));
    let null = || new(&[s::zero()]);
    let size = size(r); // validates, too
    if yes(size.is_finite()) {
        if py_eq(r.arg(0), r.arg(1)) {
            return null();
        }
        let Some(length) = size.as_int().and_then(Int::as_i64) else {
            raise(
                ErrorKind::TypeError,
                "slice indices must be integers or None or have an __index__ method",
            )
        };
        let (start, stop, step) = slice_indices(start, stop, step, length);
        let n = Int::from(stop - start);
        let n = -(-n).floor_div(&Int::from(step)).expect("step != 0");
        if n <= 0 {
            return null();
        }
        let n = n.as_i64().expect("at most the length");
        let end = start + n * step - step;
        let ss = ops::mul(&int(step), r.arg(2));
        return new(&[at(start), ops::add(&at(end), &ss), ss]);
    }
    // infinite Range
    let ambiguous = || -> ! {
        value_error("cannot unambiguously re-stride from the end with an infinite value")
    };
    let ooslice = || -> ! { value_error(OOSLICE) };
    if step == Some(0) {
        value_error("slice step cannot be zero");
    }
    let step = step.unwrap_or(1);
    let ss = ops::mul(&int(step), r.arg(2));
    let (r_start, r_stop) = (r.arg(0), r.arg(1));
    // handle infinite Range: Range(-oo, oo) or Range(oo, -oo, -1)
    if yes(r_start.is_infinite()) && yes(r_stop.is_infinite()) {
        value_error("slicing not possible on range with infinite start");
    }
    // handle infinite on right: Range(0, oo) or Range(0, -oo, -1)
    if yes(r_stop.is_infinite()) {
        // start and stop are not interdependent --
        // they only depend on step --so we use the
        // equivalent reversed values
        return reversed(&slice(
            &reversed(r),
            stop.map(|x| -x + 1),
            start.map(|x| -x),
            Some(step),
        ));
    }
    // handle infinite on the left: Range(oo, 0, -1) or Range(-oo, 0)
    match (start, stop) {
        (None, None) => {
            if step < 0 {
                new(&[at(-1), r_start.clone(), ss])
            } else if step > 1 {
                ambiguous()
            } else {
                r.clone()
            }
        }
        (None, Some(stop)) if stop < 0 => {
            let from = if step < 0 { at(-1) } else { r_start.clone() };
            new(&[from, at(stop), ss])
        }
        (None, Some(0)) if step > 0 => null(),
        (None, Some(_)) => ooslice(),
        (Some(start), None) if start < 0 => {
            let to = if step < 0 { r_start } else { r_stop };
            new(&[at(start), to.clone(), ss])
        }
        (Some(start), Some(stop)) if start < 0 => {
            if stop < 0 {
                new(&[at(start), at(stop), ss])
            } else if stop == 0 && step > 0 {
                null()
            } else {
                ooslice()
            }
        }
        (Some(0), None) => {
            if step < 0 {
                ooslice() // infinite singleton
            } else if step > 1 {
                ambiguous()
            } else {
                r.clone()
            }
        }
        (Some(0), Some(stop)) if stop < 0 => {
            if step > 1 {
                ambiguous()
            } else if step == 1 {
                new(&[r_start.clone(), at(stop), ss])
            } else {
                null()
            }
        }
        _ => ooslice(),
    }
}

/// `self._inf` (`lower`) or `self._sup`.
fn bound(r: &Expr, lower: bool) -> Expr {
    if !truthy(r) {
        raise(ErrorKind::NotImplementedError, "(EmptySet)._inf");
    }
    let (start, stop, step) = parts(r);
    let increasing = if has_symbol(r) {
        let dif = ops::sub(stop, start);
        if !integral(r) {
            value_error("invalid method for symbolic range");
        } else if yes(step.is_positive()) && yes(dif.is_positive()) {
            true
        } else if yes(step.is_negative()) && yes(dif.is_negative()) {
            false
        } else {
            value_error("invalid method for symbolic range")
        }
    } else {
        positive(step)
    };
    if increasing == lower {
        start.clone()
    } else {
        ops::sub(stop, step)
    }
}

/// `self.inf`.
pub(crate) fn inf(r: &Expr) -> Expr {
    bound(r, true)
}

/// `self.sup`.
pub(crate) fn sup(r: &Expr) -> Expr {
    bound(r, false)
}

/// `self._contains(other)`.
pub(crate) fn contains_(r: &Expr, other: &Expr) -> Option<Expr> {
    let (start, stop, step) = parts(r);
    if py_eq(start, stop) || yes(other.is_infinite()) {
        return Some(s::false_());
    }
    match other.is_integer() {
        Some(true) => {}
        Some(false) => return Some(s::false_()),
        None => return None,
    }
    let n = if has_symbol(r) {
        let n = steps(r);
        if !(yes(n.is_extended_positive()) && integral(r)) {
            return None;
        }
        n
    } else {
        size(r)
    };
    let reference = if yes(start.is_finite()) {
        start
    } else if yes(stop.is_finite()) {
        stop
    } else {
        // both infinite; step is +/- 1 (enforced by __new__)
        return Some(s::true_());
    };
    if n.is_cls(C::One) {
        return Some(equality(other, &item(r, &Int::from(0))));
    }
    let res = ops::rem(&ops::sub(reference, other), step);
    if res.is_cls(C::Zero) {
        if has_symbol(r) {
            let d = dummy(Some("i"), &[]);
            return Some(as_relational(r, &d).subs(&d, other));
        }
        Some(and(vec![ops::ge(other, &inf(r)), ops::le(other, &sup(r))]))
    } else if res.is_Integer() {
        Some(s::false_()) // off sequence
    } else {
        None // symbolic/unsimplified residue modulo step
    }
}

/// `self.as_relational(x)`.
pub(crate) fn as_relational(r: &Expr, x: &Expr) -> Expr {
    let (start, stop, step) = parts(r);
    let a = if yes(start.is_infinite()) {
        if yes(stop.is_infinite()) {
            raise(ErrorKind::AssertionError, "");
        }
        reversed(r).arg(0).clone()
    } else {
        start.clone()
    };
    let one = s::one();
    let is_zero = |e: Expr| equality(&e, &s::zero());
    let in_seq = is_zero(mod_(&ops::sub(x, &a), step));
    let ints = and(vec![is_zero(mod_(&a, &one)), is_zero(mod_(step, &one))]);
    let n = steps(r);
    if n.is_cls(C::Zero) {
        return set_as_relational(&s::empty_set(), std::slice::from_ref(x));
    }
    if n.is_cls(C::One) {
        return and(vec![equality(x, &a), ints]);
    }
    let above = |a: &Expr| {
        if yes(a.is_infinite()) {
            ops::gt(x, a)
        } else {
            ops::ge(x, a)
        }
    };
    let below = |b: &Expr| {
        if yes(b.is_infinite()) {
            ops::lt(x, b)
        } else {
            ops::le(x, b)
        }
    };
    let range_cond = match catch_kind(ErrorKind::ValueError, || (inf(r), sup(r))) {
        Some((a, b)) => and(vec![above(&a), below(&b)]),
        None => {
            let (a, b) = (start.clone(), ops::sub(stop, step));
            or(vec![
                and(vec![ops::ge(step, &one), above(&a), below(&b)]),
                and(vec![
                    ops::le(step, &s::negative_one()),
                    below(&a),
                    above(&b),
                ]),
            ])
        }
    };
    and(vec![in_seq, ints, range_cond])
}

/// `intersection_sets(Range, Range)`.
pub(crate) fn intersect(a: &Expr, b: &Expr) -> Option<Expr> {
    // Check that there are no symbolic range arguments
    if !a.args().iter().chain(b.args()).all(Expr::is_number) {
        return None;
    }
    // non-overlap quick exits
    if !truthy(b) || !truthy(a) || gt(&inf(a), &sup(b)) || gt(&inf(b), &sup(a)) {
        return Some(s::empty_set());
    }
    // work with finite end at the start
    let finite_start = |r: &Expr| {
        if yes(r.arg(0).is_infinite()) {
            reversed(r)
        } else {
            r.clone()
        }
    };
    let (r1, r2) = (finite_start(a), finite_start(b));
    // If both ends are infinite then it means that one Range is just the set
    // of all integers (the step must be 1).
    if yes(r1.arg(0).is_infinite()) {
        return Some(b.clone());
    }
    if yes(r2.arg(0).is_infinite()) {
        return Some(a.clone());
    }
    let int = |e: &Expr| e.as_int().expect("a finite end or step").clone();
    let (a1, d1) = (int(r1.arg(0)), int(r1.arg(2)));
    let (a2, d2) = (int(r2.arg(0)), int(r2.arg(2)));
    // The coincident points are a1 mod d1 and a2 mod d2: one of them comes
    // from the linear diophantine equation a1 + i*d1 == a2 + j*d2. (SymPy
    // asks `diop_linear`; which one it finds makes no difference below.)
    let (g, u) = ext_gcd(&d1, &d2);
    let diff = &a2 - &a1;
    let (q, rem) = diff.div_mod(&g).expect("g > 0");
    if !rem.is_zero() {
        return Some(s::empty_set());
    }
    let step = (&d1 * &d2).abs().floor_div(&g).expect("g > 0");
    let c = &a1 + &(&(&u * &q) * &d1);
    // find the first point, if possible, in each range since c may not be
    // that point: from its start, the first one in its direction
    let first_finite_point = |r: &Expr, start: &Int, d: &Int| -> Option<Expr> {
        let off = (&c - start).py_mod(&step).expect("step > 0");
        let s1 = if d.is_negative() && !off.is_zero() {
            &(start + &off) - &step
        } else {
            start + &off
        };
        let s1 = Expr::integer(s1);
        super::is_in(&s1, r).then_some(s1)
    };
    let step_e = Expr::integer(step.clone());
    let (Some(s1), Some(s2)) = (
        first_finite_point(&r1, &a1, &d1),
        first_finite_point(&r2, &a2, &d2),
    ) else {
        return Some(s::empty_set());
    };
    // replace the corresponding start or stop in the original Ranges with
    // these points; the result must have at least one point since we know
    // that s1 and s2 are in the Ranges
    let updated_range = |r: &Expr, first: &Expr| {
        let st = if positive(r.arg(2)) {
            step_e.clone()
        } else {
            ops::neg(&step_e)
        };
        let rv = if yes(r.arg(0).is_finite()) {
            new(&[first.clone(), r.arg(1).clone(), st])
        } else {
            new(&[r.arg(0).clone(), ops::add(first, &st), st])
        };
        // work with them both in the increasing direction
        if positive(rv.arg(2)) {
            rv
        } else {
            reversed(&rv)
        }
    };
    let (r1, r2) = (updated_range(a, &s1), updated_range(b, &s2));
    // return clipped Range with positive step; it
    // can't be empty at this point
    let start = py_max(r1.arg(0), r2.arg(0));
    let stop = super::py_min(r1.arg(1), r2.arg(1));
    Some(new(&[start, stop, step_e]))
}

/// `(g, u)` with `g = gcd(a, b) > 0` and `u*a = g (mod b)`.
fn ext_gcd(a: &Int, b: &Int) -> (Int, Int) {
    let (mut r0, mut r1) = (a.clone(), b.clone());
    let (mut u0, mut u1) = (Int::from(1), Int::from(0));
    while !r1.is_zero() {
        let q = r0.floor_div(&r1).expect("nonzero");
        let r = &r0 - &(&q * &r1);
        let u = &u0 - &(&q * &u1);
        (r0, r1) = (r1, r);
        (u0, u1) = (u1, u);
    }
    if r0.is_negative() {
        (-r0, -u0)
    } else {
        (r0, u0)
    }
}
