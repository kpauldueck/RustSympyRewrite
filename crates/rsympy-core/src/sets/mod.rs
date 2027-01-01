//! `sympy.sets`: the set classes of `sets.py`, `fancysets.py`,
//! `conditionset.py`, `powerset.py` and `contains.py`.
//!
//! | module | SymPy source |
//! |---|---|
//! | here | `sets.sets`: constructors and the `Set` methods, dispatched on class |
//! | [`range`] | `fancysets.Range` |
//! | [`iter`] | the sets' `__iter__` |
//! | [`handlers`] | `sets.handlers`: `union`, `intersection`, `issubset` |
//! | [`arith`] | `sets.handlers`: `add`, `mul`, `power`, `functions`; `imageset`, `set_add`, ... |
//! | [`conditionset`] | `ConditionSet` |
//! | [`as_set`] | `Boolean.as_set` |
//!
//! SymPy keeps Python sets of sets and of elements, whose order follows
//! the hash seed. They are vectors in first-seen order here: where SymPy's
//! answer does not depend on that order, neither does this one.
//!
//! A property SymPy computes as `True`, `False` or `None` is an
//! `Option<bool>`; a method that returns a SymPy Boolean or `None` (such as
//! `_contains`) is an `Option<Expr>`.

pub mod arith;
pub mod as_set;
pub mod conditionset;
pub mod handlers;
pub mod iter;
pub mod ordinals;
pub mod range;
pub(crate) mod regions;

use rsympy_num::HashSet;

use crate::assume::{fuzzy_and, fuzzy_not, fuzzy_or};
use crate::binding::as_dummy;
use crate::compare::{ordered, ordered_by, py_sort_by};
use crate::construct::raw;
use crate::containers::tuple;
use crate::ctx;
use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::expr::{Data, Expr};
use crate::functions::lambda;
use crate::generated::{ClassId as C, Method, Tag};
use crate::generated_sets::Dispatcher;
use crate::logic::boolalg::{and, not, or, xor};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::py::PyDict;
use crate::relational::{self, Fuzzy};
use crate::symbol::dummy;

// ===========================================================================
// Python helpers
// ===========================================================================

pub(crate) fn boolean(b: bool) -> Expr {
    if b { s::true_() } else { s::false_() }
}

/// `tfn[v]` for a fuzzy bool: `S.true`, `S.false` or `None`.
fn tfn(v: Option<bool>) -> Option<Expr> {
    v.map(boolean)
}

/// `fuzzy_bool(e)` of a SymPy object.
pub(crate) fn fuzzy_bool(e: &Expr) -> Option<bool> {
    Fuzzy::Sym(e.clone()).fuzzy_bool()
}

/// `fuzzy_bool(c)` of what `_contains` returned.
fn fuzzy_opt(c: Option<Expr>) -> Option<bool> {
    c.as_ref().and_then(fuzzy_bool)
}

fn is_true(e: &Expr) -> bool {
    e.is_cls(C::BooleanTrue)
}

fn is_false(e: &Expr) -> bool {
    e.is_cls(C::BooleanFalse)
}

/// `set(items)`, in first-seen order.
pub(crate) fn unique(items: impl IntoIterator<Item = Expr>) -> Vec<Expr> {
    let mut out: Vec<Expr> = Vec::new();
    // (few are compared one by one)
    let mut seen: HashSet<Expr> = HashSet::default();
    for i in items {
        let new = if out.len() < 16 {
            !out.contains(&i)
        } else {
            if seen.is_empty() {
                seen.extend(out.iter().cloned());
            }
            seen.insert(i.clone())
        };
        if new {
            out.push(i);
        }
    }
    out
}

/// `args - {s, ...}`.
fn without(args: &[Expr], drop: &[&Expr]) -> Vec<Expr> {
    args.iter().filter(|a| !drop.contains(a)).cloned().collect()
}

/// Python's `max(a, b)`: `b` only if `b > a`.
pub(crate) fn py_max(a: &Expr, b: &Expr) -> Expr {
    (if ops::gt(b, a).truthy() { b } else { a }).clone()
}

/// Python's `min(a, b)`: `b` only if `b < a`.
pub(crate) fn py_min(a: &Expr, b: &Expr) -> Expr {
    (if ops::lt(b, a).truthy() { b } else { a }).clone()
}

/// `Min(*args)` (`max` false) or `Max(*args)`.
pub(crate) fn min_max(args: Vec<Expr>, max: bool) -> Expr {
    crate::functions::call(if max { C::Max } else { C::Min }, args)
}

/// The implementation `dispatcher(a, b)` runs, by its signature.
pub(crate) fn dispatch(d: &'static Dispatcher, a: &Expr, b: &Expr) -> &'static str {
    // (the dispatchers' tables have the classes of the entities
    // and of the categories)
    let unknown =
        |e: &Expr| e.info().area && !e.is_a(Tag::GeometrySet) && !e.is_cls(C::CategoryClass);
    if unknown(a) || unknown(b) {
        not_ported(format!(
            "{} of a {} and a {}",
            d.name,
            a.class_name(),
            b.class_name()
        ));
    }
    let digit = |c: u8| (c as char).to_digit(36).map(|i| i as usize);
    digit(d.first.as_bytes()[a.cls() as usize])
        .and_then(|row| digit(d.second[row].as_bytes()[b.cls() as usize]))
        .map_or_else(
            || {
                raise(
                    ErrorKind::NotImplementedError,
                    format!(
                        "Could not find signature for {}: <{}, {}>",
                        d.name,
                        a.class_name(),
                        b.class_name()
                    ),
                )
            },
            |i| d.impls[i],
        )
}

fn no_attribute(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

fn not_implemented(e: &Expr, name: &str) -> ! {
    if e.info().area && !e.is_a(Tag::GeometrySet) {
        not_ported(format!("{}.{name}", e.class_name()));
    }
    raise(
        ErrorKind::NotImplementedError,
        format!("{}.{name}", e.class_name()),
    )
}

// ===========================================================================
// isinstance and the class flags
// ===========================================================================

pub(crate) fn is_set(e: &Expr) -> bool {
    e.is_a(Tag::Set)
}

/// `isinstance(e, Interval)`: `Reals` is one.
pub(crate) fn is_interval(e: &Expr) -> bool {
    matches!(e.cls(), C::Interval | C::Reals)
}

/// `e.is_FiniteSet`, which `EmptySet` sets too.
pub(crate) fn is_finite_flag(e: &Expr) -> bool {
    matches!(e.cls(), C::FiniteSet | C::EmptySet)
}

/// `isinstance(e, ComplexRegion)`.
pub(crate) fn is_complex_region(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::Complexes | C::CartesianComplexRegion | C::PolarComplexRegion
    )
}

/// Raises unless `e` is a Set (the `AttributeError` its missing method
/// would give).
fn expect_set(e: &Expr, name: &str) {
    if !is_set(e) {
        no_attribute(e, name);
    }
}

// ===========================================================================
// constructors
// ===========================================================================

macro_rules! singletons {
    ($($name:ident $cls:ident)*) => {$(
        #[doc = concat!("`S.", stringify!($cls), "`.")]
        pub fn $name() -> Expr {
            static IT: std::sync::LazyLock<Expr> =
                std::sync::LazyLock::new(|| Expr::make(C::$cls, Data::None, vec![]));
            IT.clone()
        }
    )*};
}

singletons! {
    universal_set UniversalSet
    naturals Naturals
    naturals0 Naturals0
    integers Integers
    rationals Rationals
    reals Reals
    complexes Complexes
}

/// The singleton of a class that is one.
pub(crate) fn singleton(cls: C) -> Option<Expr> {
    Some(match cls {
        C::EmptySet => s::empty_set(),
        C::UniversalSet => universal_set(),
        C::Naturals => naturals(),
        C::Naturals0 => naturals0(),
        C::Integers => integers(),
        C::Rationals => rationals(),
        C::Reals => reals(),
        C::Complexes => complexes(),
        _ => return None,
    })
}

/// `cls(*args)` for the set classes, `Contains` and their relatives
/// (`e.func(*args)`), or `None` for another class.
pub(crate) fn new(cls: C, args: &[Expr]) -> Option<Expr> {
    let count = |min: usize, max: usize| {
        if args.len() < min || args.len() > max {
            raise(
                ErrorKind::TypeError,
                format!(
                    "{cls:?}.__new__() takes {max} arguments, {} given",
                    args.len()
                ),
            );
        }
    };
    // `evaluate` given by position
    let flag = |i: usize| args.get(i).is_none_or(Expr::truthy);
    if let Some(e) = singleton(cls) {
        count(0, 0);
        return Some(e);
    }
    Some(match cls {
        C::Interval => {
            count(2, 4);
            let open = |i: usize| args.get(i).cloned().unwrap_or_else(s::false_);
            interval(&args[0], &args[1], &open(2), &open(3))
        }
        C::FiniteSet => finite_set(args.to_vec()),
        C::Union => union(args.to_vec()),
        C::Intersection => intersection(args.to_vec()),
        C::Complement => {
            count(2, 3);
            complement_with(&args[0], &args[1], flag(2))
        }
        C::SymmetricDifference => {
            count(2, 3);
            symmetric_difference_with(&args[0], &args[1], flag(2))
        }
        C::ProductSet => product_set(args.to_vec()),
        C::Range => range::new(args),
        C::ImageSet => {
            count(1, usize::MAX);
            image_set(&args[0], args[1..].to_vec())
        }
        C::ConditionSet => {
            count(2, 3);
            let base = args.get(2).cloned().unwrap_or_else(universal_set);
            conditionset::new(&args[0], &args[1], &base)
        }
        C::PowerSet => {
            count(1, 2);
            power_set(&args[0])
        }
        C::CartesianComplexRegion => {
            count(1, 1);
            cartesian_complex_region(&args[0])
        }
        C::PolarComplexRegion => {
            count(1, 1);
            regions::polar_complex_region(&args[0])
        }
        C::DisjointUnion => regions::disjoint_union(args.to_vec()),
        C::Contains => {
            count(2, 3);
            contains_new(&args[0], &args[1], args.get(2).map(Expr::truthy))
        }
        _ => return None,
    })
}

/// `Interval(start, end, left_open, right_open)`.
pub fn interval(start: &Expr, end: &Expr, left_open: &Expr, right_open: &Expr) -> Expr {
    if ![left_open, right_open]
        .iter()
        .all(|a| a.is_a(Tag::BooleanAtom))
    {
        raise(
            ErrorKind::NotImplementedError,
            "left_open and right_open can have only true/false values",
        );
    }
    let (mut left_open, mut right_open) = (left_open.truthy(), right_open.truthy());
    // Only allow real intervals
    let len = ops::sub(end, start);
    let real = fuzzy_and([start, end, &len].map(Expr::is_extended_real));
    if real == Some(false) {
        raise(
            ErrorKind::ValueError,
            "Non-real intervals are not supported",
        );
    }
    // evaluate if possible
    if relational::is_lt(end, start) == Some(true) || len.is_negative() == Some(true) {
        return s::empty_set();
    }
    if py_eq(end, start) {
        if left_open || right_open || is_infinity(start) {
            return s::empty_set();
        }
        return finite_set(vec![end.clone()]);
    }
    // Make sure infinite interval end points are open.
    if start.is_cls(C::NegativeInfinity) {
        left_open = true;
    }
    if end.is_cls(C::Infinity) {
        right_open = true;
    }
    if start.is_cls(C::Infinity) || end.is_cls(C::NegativeInfinity) {
        return s::empty_set();
    }
    raw(
        C::Interval,
        vec![
            start.clone(),
            end.clone(),
            boolean(left_open),
            boolean(right_open),
        ],
    )
}

fn is_infinity(e: &Expr) -> bool {
    matches!(e.cls(), C::Infinity | C::NegativeInfinity)
}

/// `Interval(start, end, left_open, right_open)` with Python bools.
pub fn interval_with(start: &Expr, end: &Expr, left_open: bool, right_open: bool) -> Expr {
    interval(start, end, &boolean(left_open), &boolean(right_open))
}

/// `Interval(-oo, oo)`, equal to `S.Reals` but not that object.
pub(crate) fn whole_interval() -> Expr {
    raw(
        C::Interval,
        vec![
            s::negative_infinity(),
            s::infinity(),
            s::true_(),
            s::true_(),
        ],
    )
}

/// `Set._infimum_key(expr)`: the infimum if it is a comparable number,
/// else `oo`.
pub(crate) fn infimum_key(expr: &Expr) -> Expr {
    if !is_set(expr) {
        return s::infinity(); // AttributeError: no `inf`
    }
    if expr.is_cls(C::FiniteSet) {
        // Min(*self) is comparable only if it is a number: the smallest of
        // the numbers there, unless another element may be smaller or is
        // not real (ValueError; but -oo ends the search for either).
        let mut nums = Vec::new();
        let mut rest = Vec::new();
        for a in expr.args() {
            if a.is_cls(C::NegativeInfinity) {
                return a.clone();
            } else if a.is_comparable() {
                nums.push(a.clone());
            } else if !a.is_a(Tag::Expr) || a.is_extended_real() == Some(false) || a.is_number() {
                return s::infinity();
            } else {
                rest.push(a);
            }
        }
        if !rest.is_empty() {
            if nums.is_empty() {
                return s::infinity();
            }
            let least = min_max(nums, false);
            if rest
                .iter()
                .any(|a| relational::is_ge(a, &least) != Some(true))
            {
                return s::infinity();
            }
            return crate::evalf::evalf(&least, 15);
        }
    }
    match catch(|| inf(expr)) {
        Ok(i) if i.is_comparable() => crate::evalf::evalf(&i, 15),
        Ok(_) => s::infinity(),
        Err(e)
            if e.kind == ErrorKind::NotImplementedError
                || e.kind == ErrorKind::AttributeError
                || e.kind.is_subclass_of(ErrorKind::ValueError) =>
        {
            s::infinity()
        }
        Err(e) => reraise(e),
    }
}

/// `list(ordered(args, Set._infimum_key))`.
fn ordered_by_infimum(args: Vec<Expr>) -> Vec<Expr> {
    ordered_by(args, infimum_key, py_eq, |a, b| ops::lt(a, b).truthy())
}

/// `FiniteSet(*args)`.
pub fn finite_set(args: Vec<Expr>) -> Expr {
    finite_set_with(args, ctx::evaluate())
}

/// `FiniteSet(*args, evaluate=evaluate)`.
pub fn finite_set_with(args: Vec<Expr>, evaluate: bool) -> Expr {
    if evaluate && args.is_empty() {
        return s::empty_set();
    }
    // keep the form of the first canonical arg
    let mut dargs: PyDict<Expr, Expr> = PyDict::new();
    for i in ordered(args).into_iter().rev() {
        let key = if i.is_Symbol() {
            i.clone()
        } else {
            as_dummy(&i)
        };
        dargs.insert(key, i);
    }
    let args = unique(dargs.values().cloned());
    raw(C::FiniteSet, ordered_by_infimum(args))
}

/// `cls._new_args_filter(args)` for `Union` and `Intersection`: nested
/// ones are opened. (`cls.zero` and `cls.identity` are property objects
/// there, equal to no argument.)
fn new_args_filter(cls: C, args: Vec<Expr>) -> Vec<Expr> {
    let mut out = Vec::new();
    for a in args {
        if a.is_cls(cls) {
            out.extend(a.args().iter().cloned());
        } else {
            out.push(a);
        }
    }
    out
}

/// `Union(*args)`.
pub fn union(args: Vec<Expr>) -> Expr {
    union_with(args, ctx::evaluate())
}

/// `Union(*args, evaluate=evaluate)`.
pub fn union_with(args: Vec<Expr>, evaluate: bool) -> Expr {
    if evaluate {
        return handlers::simplify_union(new_args_filter(C::Union, args));
    }
    raw(C::Union, ordered_by_infimum(args))
}

/// `Intersection(*args)`.
pub fn intersection(args: Vec<Expr>) -> Expr {
    intersection_with(args, ctx::evaluate())
}

/// `Intersection(*args, evaluate=evaluate)`.
pub fn intersection_with(args: Vec<Expr>, evaluate: bool) -> Expr {
    let args = ordered(unique(args));
    if evaluate {
        return handlers::simplify_intersection(new_args_filter(C::Intersection, args));
    }
    raw(C::Intersection, ordered_by_infimum(args))
}

/// `Complement(a, b)`: `a - b`.
pub fn complement(a: &Expr, b: &Expr) -> Expr {
    complement_with(a, b, true)
}

/// `Complement(a, b, evaluate=evaluate)`.
pub fn complement_with(a: &Expr, b: &Expr, evaluate: bool) -> Expr {
    if evaluate {
        return complement_reduce(a, b);
    }
    raw(C::Complement, vec![a.clone(), b.clone()])
}

/// `Complement.reduce(A, B)`.
fn complement_reduce(a: &Expr, b: &Expr) -> Expr {
    if b.is_cls(C::UniversalSet) || is_subset(a, b) == Some(true) {
        return s::empty_set();
    }
    if b.is_cls(C::Union) {
        return intersection(b.args().iter().map(|x| complement(a, x)).collect());
    }
    complement_of(b, a).unwrap_or_else(|| complement_with(a, b, false))
}

/// `self._complement(other)`: `other - self`.
fn complement_of(slf: &Expr, other: &Expr) -> Option<Expr> {
    match slf.cls() {
        C::EmptySet => Some(other.clone()),
        C::UniversalSet => Some(s::empty_set()),
        C::Interval | C::Reals => interval_complement(slf, other),
        C::FiniteSet => finite_set_complement(slf, other),
        _ => {
            expect_set(slf, "_complement");
            set_complement(slf, other)
        }
    }
}

/// `Set._complement(self, other)`.
fn set_complement(slf: &Expr, other: &Expr) -> Option<Expr> {
    if slf.is_cls(C::ProductSet) && other.is_cls(C::ProductSet) {
        // If self and other are disjoint then other - self == self
        if slf.args().len() != other.args().len() {
            return Some(other.clone());
        }
        // There can be other ways to represent this but this gives:
        // (A x B) - (C x D) = ((A - C) x B) U (A x (B - D))
        let n = slf.args().len();
        let overlaps = (0..n).map(|n| {
            product_set(
                slf.args()
                    .iter()
                    .zip(other.args())
                    .enumerate()
                    .map(|(i, (s_, o))| if i != n { o.clone() } else { complement(o, s_) })
                    .collect(),
            )
        });
        return Some(union(overlaps.collect()));
    }
    if is_interval(other) {
        if is_interval(slf) || slf.is_cls(C::FiniteSet) {
            return Some(intersection(vec![other.clone(), complement(&reals(), slf)]));
        }
        return None;
    }
    match other.cls() {
        C::Union => Some(union(
            other.args().iter().map(|o| complement(o, slf)).collect(),
        )),
        C::Complement => Some(complement_with(
            other.arg(0),
            &union(vec![other.arg(1).clone(), slf.clone()]),
            false,
        )),
        C::EmptySet => Some(s::empty_set()),
        C::FiniteSet => {
            let (mut no, mut unknown) = (Vec::new(), Vec::new());
            for x in other.args() {
                match fuzzy_bool(&contains(slf, x)) {
                    Some(true) => {} // ignore those that are contained in self
                    Some(false) => no.push(x.clone()),
                    None => unknown.push(x.clone()),
                }
            }
            let rest = if unknown.is_empty() {
                s::empty_set()
            } else {
                complement_with(&finite_set(unknown), slf, false)
            };
            Some(union(vec![finite_set(no), rest]))
        }
        _ => None,
    }
}

/// `Interval._complement(self, other)`.
fn interval_complement(slf: &Expr, other: &Expr) -> Option<Expr> {
    if *other == reals() {
        let (start, end) = (start(slf), end(slf));
        let a = interval_with(&s::negative_infinity(), &start, true, !left_open(slf));
        let b = interval_with(&end, &s::infinity(), !right_open(slf), true);
        return Some(union(vec![a, b]));
    }
    if other.is_cls(C::FiniteSet) && !other.args().iter().any(Expr::is_number) {
        return None;
    }
    set_complement(slf, other)
}

/// `FiniteSet._complement(self, other)`.
fn finite_set_complement(slf: &Expr, other: &Expr) -> Option<Expr> {
    if is_interval(other) {
        // Splitting in sub-intervals is only done for S.Reals;
        // other cases that need splitting will first pass through
        // Set._complement().
        let (mut nums, mut syms) = (Vec::new(), Vec::new());
        for m in slf.args() {
            if m.is_number() && m.is_real() == Some(true) {
                nums.push(m.clone());
            } else if m.is_real() == Some(false) {
                // drop non-reals
            } else {
                syms.push(m.clone()); // various symbolic expressions
            }
        }
        if *other == reals() && !nums.is_empty() {
            py_sort_by(&mut nums, |a, b| ops::lt(a, b).truthy());
            // Build up a list of intervals between the elements
            let mut intervals = Vec::new();
            let mut last = s::negative_infinity();
            for n in nums.into_iter().chain([s::infinity()]) {
                intervals.push(interval_with(&last, &n, true, true)); // both open
                last = n;
            }
            let u = union_with(intervals, false);
            return Some(if syms.is_empty() {
                u
            } else {
                complement_with(&u, &finite_set(syms), false)
            });
        } else if nums.is_empty() {
            // no splitting necessary or possible:
            return Some(if syms.is_empty() {
                other.clone()
            } else {
                complement_with(other, &finite_set(syms), false)
            });
        }
    } else if other.is_cls(C::FiniteSet) {
        let decided = |c: &Expr| is_true(c) || is_false(c);
        let unk = slf.args().iter().filter(|i| !decided(&contains(other, i)));
        let unk = finite_set(unk.cloned().collect());
        if unk == *slf {
            return None;
        }
        let not_true = other.args().iter().filter(|i| !is_true(&contains(slf, i)));
        return Some(complement(&finite_set(not_true.cloned().collect()), &unk));
    }
    set_complement(slf, other)
}

/// `SymmetricDifference(a, b)`.
pub fn symmetric_difference(a: &Expr, b: &Expr) -> Expr {
    symmetric_difference_with(a, b, true)
}

/// `SymmetricDifference(a, b, evaluate=evaluate)`.
pub fn symmetric_difference_with(a: &Expr, b: &Expr, evaluate: bool) -> Expr {
    if !evaluate {
        return raw(C::SymmetricDifference, vec![a.clone(), b.clone()]);
    }
    // SymmetricDifference.reduce: B._symmetric_difference(A)
    expect_set(b, "_symmetric_difference");
    match b.cls() {
        C::EmptySet | C::UniversalSet => a.clone(),
        _ => union(vec![complement(b, a), complement(a, b)]),
    }
}

/// `ProductSet(*sets)`.
pub fn product_set(sets: Vec<Expr>) -> Expr {
    if let [one] = sets.as_slice()
        && !is_set(one)
        && matches!(one.cls(), C::Tuple | C::Dict)
    {
        not_ported("ProductSet(iterable) (deprecated)");
    }
    if !sets.iter().all(is_set) {
        raise(
            ErrorKind::TypeError,
            "Arguments to ProductSet should be of type Set",
        );
    }
    // Nullary product of sets is *not* the empty set
    if sets.is_empty() {
        return finite_set(vec![tuple(vec![])]);
    }
    if sets.iter().any(|x| x.is_cls(C::EmptySet)) {
        return s::empty_set();
    }
    raw(C::ProductSet, sets)
}

/// `ProductSet.flatten()`: nested product sets opened.
pub fn product_flatten(p: &Expr) -> Expr {
    fn walk(sets: &[Expr], out: &mut Vec<Expr>) {
        for x in sets {
            if x.is_cls(C::ProductSet) {
                walk(x.args(), out);
            } else {
                out.push(x.clone());
            }
        }
    }
    let mut out = Vec::new();
    walk(p.args(), &mut out);
    product_set(out)
}

/// `ImageSet(flambda, *sets)`.
pub fn image_set(flambda: &Expr, sets: Vec<Expr>) -> Expr {
    if !matches!(flambda.cls(), C::Lambda | C::IdentityFunction) {
        raise(ErrorKind::ValueError, "First argument must be a Lambda");
    }
    let signature = lambda::signature(flambda);
    if signature.args().len() != sets.len() {
        raise(ErrorKind::ValueError, "Incompatible signature");
    }
    if !sets.iter().all(is_set) {
        raise(
            ErrorKind::TypeError,
            "Set arguments to ImageSet should of type Set",
        );
    }
    fn check_sig(sig_i: &Expr, set_i: &Expr) -> bool {
        if sig_i.is_symbol() || !set_i.is_cls(C::ProductSet) {
            return true; // (otherwise: give the benefit of the doubt)
        }
        let (sig, sets) = (sig_i.args(), set_i.args());
        // Recurse through the signature for nested tuples:
        sig.len() == sets.len() && sig.iter().zip(sets).all(|(a, b)| check_sig(a, b))
    }
    if !signature
        .args()
        .iter()
        .zip(&sets)
        .all(|(a, b)| check_sig(a, b))
    {
        raise(
            ErrorKind::ValueError,
            format!("Signature {signature} does not match sets"),
        );
    }
    if flambda.is_cls(C::IdentityFunction) && sets.len() == 1 {
        return sets[0].clone();
    }
    let free = lambda::expr(flambda).free_symbols();
    if !lambda::variables(flambda).iter().any(|v| free.contains(v)) {
        match fuzzy_or(sets.iter().map(is_empty)) {
            Some(true) => return s::empty_set(),
            Some(false) => return finite_set(vec![lambda::expr(flambda)]),
            None => {}
        }
    }
    let mut args = vec![flambda.clone()];
    args.extend(sets);
    raw(C::ImageSet, args)
}

/// `PowerSet(arg)`.
pub fn power_set(arg: &Expr) -> Expr {
    if !is_set(arg) {
        raise(ErrorKind::ValueError, format!("{arg} must be a set."));
    }
    raw(C::PowerSet, vec![arg.clone()])
}

/// `PowerSet._eval_rewrite_as_FiniteSet(arg)`.
pub(crate) fn power_set_rewrite_finite_set(
    e: &Expr,
    _args: &[Expr],
    _h: &crate::functions::Hints,
) -> Option<Expr> {
    let arg = e.arg(0);
    is_finite_flag(arg).then(|| powerset(arg))
}

/// `FiniteSet._eval_rewrite_as_PowerSet(*args)`.
pub(crate) fn finite_set_rewrite_power_set(
    e: &Expr,
    args: &[Expr],
    _h: &crate::functions::Hints,
) -> Option<Expr> {
    if !e.args().len().is_power_of_two() || !args.iter().all(|a| is_set(a) && is_finite_flag(a)) {
        return None;
    }
    // max(args, key=len): the first of the largest
    let mut biggest = &args[0];
    for arg in args {
        if arg.args().len() > biggest.args().len() {
            biggest = arg;
        }
    }
    if !powerset(biggest).args().iter().all(|s| args.contains(s)) {
        return None;
    }
    Some(power_set(biggest))
}

/// `ComplexRegion(sets)`, `CartesianComplexRegion(sets)`.
pub fn cartesian_complex_region(sets: &Expr) -> Expr {
    if *sets == raw(C::ProductSet, vec![reals(), reals()]) {
        return complexes();
    }
    // ** ProductSet of FiniteSets in the Complex Plane. **
    if let [a, b] = sets.args()
        && is_finite_flag(a)
        && is_finite_flag(b)
    {
        let i = s::imaginary_unit();
        let nums = a.args().iter().flat_map(|x| {
            let i = &i;
            b.args().iter().map(move |y| ops::add(x, &ops::mul(i, y)))
        });
        return finite_set(nums.collect());
    }
    raw(C::CartesianComplexRegion, vec![sets.clone()])
}

/// `ComplexRegion.from_real(sets)`.
pub fn complex_region_from_real(sets: &Expr) -> Expr {
    if is_subset(sets, &reals()) != Some(true) {
        raise(
            ErrorKind::ValueError,
            "sets must be a subset of the real line",
        );
    }
    cartesian_complex_region(&product_set(vec![
        sets.clone(),
        finite_set(vec![s::zero()]),
    ]))
}

/// `region.sets`.
pub(crate) fn region_sets(e: &Expr) -> Expr {
    match e.cls() {
        C::Complexes => product_set(vec![reals(), reals()]),
        _ => e.arg(0).clone(),
    }
}

/// `region.psets`: its product sets.
pub(crate) fn region_psets(e: &Expr) -> Vec<Expr> {
    let sets = region_sets(e);
    if sets.is_cls(C::ProductSet) {
        vec![sets]
    } else {
        sets.args().to_vec()
    }
}

// ===========================================================================
// Interval's attributes
// ===========================================================================

/// `self.start` of an Interval.
pub(crate) fn start(e: &Expr) -> Expr {
    match e.cls() {
        C::Reals => s::negative_infinity(),
        _ => e.arg(0).clone(),
    }
}

/// `self.end` of an Interval.
pub(crate) fn end(e: &Expr) -> Expr {
    match e.cls() {
        C::Reals => s::infinity(),
        _ => e.arg(1).clone(),
    }
}

/// `bool(self.left_open)`.
pub(crate) fn left_open(e: &Expr) -> bool {
    e.is_cls(C::Reals) || e.arg(2).truthy()
}

/// `bool(self.right_open)`.
pub(crate) fn right_open(e: &Expr) -> bool {
    e.is_cls(C::Reals) || e.arg(3).truthy()
}

// ===========================================================================
// inf, sup, is_empty, is_finite_set, is_iterable
// ===========================================================================

/// `self.inf`.
pub fn inf(e: &Expr) -> Expr {
    match e.cls() {
        C::Interval => start(e),
        C::Reals | C::Rationals | C::Integers => s::negative_infinity(),
        C::Naturals => s::one(),
        C::Naturals0 => s::zero(),
        C::Range => range::inf(e),
        // We use Min so that sup is meaningful in combination with symbolic
        // interval end points.
        C::Union => min_max(e.args().iter().map(inf).collect(), false),
        C::FiniteSet => min_max(e.args().to_vec(), false),
        _ => {
            expect_set(e, "inf");
            not_implemented(e, "_inf")
        }
    }
}

/// `self.sup`.
pub fn sup(e: &Expr) -> Expr {
    match e.cls() {
        C::Interval => end(e),
        C::Reals | C::Rationals | C::Integers | C::Naturals | C::Naturals0 => s::infinity(),
        C::Range => range::sup(e),
        C::Union => min_max(e.args().iter().map(sup).collect(), true),
        C::FiniteSet => min_max(e.args().to_vec(), true),
        _ => {
            expect_set(e, "sup");
            not_implemented(e, "_sup")
        }
    }
}

/// `self.is_empty`.
pub fn is_empty(e: &Expr) -> Option<bool> {
    match e.cls() {
        C::EmptySet => Some(true),
        C::UniversalSet
        | C::FiniteSet
        | C::Naturals
        | C::Naturals0
        | C::Integers
        | C::Rationals
        | C::Complexes => Some(false),
        C::Interval | C::Reals => {
            let cond = if left_open(e) || right_open(e) {
                ops::ge(&start(e), &end(e)) // One/both bounds open
            } else {
                ops::gt(&start(e), &end(e)) // Both bounds closed
            };
            fuzzy_bool(&cond)
        }
        C::ProductSet => fuzzy_or(e.args().iter().map(is_empty)),
        C::Union | C::DisjointUnion => fuzzy_and(e.args().iter().map(is_empty)),
        C::Range => range::is_empty(e),
        _ => {
            expect_set(e, "is_empty");
            None
        }
    }
}

/// `self.is_finite_set`.
pub fn is_finite_set(e: &Expr) -> Option<bool> {
    match e.cls() {
        C::EmptySet | C::FiniteSet => Some(true),
        C::UniversalSet
        | C::Naturals
        | C::Naturals0
        | C::Integers
        | C::Rationals
        | C::Complexes => Some(false),
        C::Interval | C::Reals => measure(e).is_zero(),
        C::ProductSet | C::DisjointUnion => {
            let all_finite = fuzzy_and(e.args().iter().map(is_finite_set));
            fuzzy_or([is_empty(e), all_finite])
        }
        C::Union => fuzzy_and(e.args().iter().map(is_finite_set)),
        C::Intersection => fuzzy_or(e.args().iter().map(is_finite_set)).filter(|b| *b),
        C::Complement => match is_finite_set(e.arg(0)) {
            Some(true) => Some(true),
            Some(false) if is_finite_set(e.arg(1)) == Some(true) => Some(false),
            _ => None,
        },
        C::Range => range::is_finite_set(e),
        _ => {
            expect_set(e, "is_finite_set");
            None
        }
    }
}

/// `self.is_iterable`.
pub fn is_iterable(e: &Expr) -> Option<bool> {
    let all = || e.args().iter().all(|a| is_iterable(a) == Some(true));
    match e.cls() {
        C::FiniteSet | C::Naturals | C::Naturals0 | C::Integers | C::Rationals => Some(true),
        C::Range => Some(range::is_iterable(e)),
        C::ProductSet | C::Union => Some(all()),
        C::DisjointUnion => Some(
            is_empty(e) != Some(true)
                && e.args()
                    .iter()
                    .all(|a| is_empty(a) == Some(true) || is_iterable(a) == Some(true)),
        ),
        C::Intersection => Some(e.args().iter().any(|a| is_iterable(a) == Some(true))),
        C::Complement => (is_iterable(e.arg(0)) == Some(true)).then_some(true),
        C::SymmetricDifference => all().then_some(true),
        C::ImageSet => Some(e.args()[1..].iter().all(|a| is_iterable(a) == Some(true))),
        _ => {
            expect_set(e, "is_iterable");
            Some(false)
        }
    }
}

// ===========================================================================
// contains
// ===========================================================================

/// `self.contains(other)`: a Boolean, or `Contains(other, self)`
/// unevaluated.
pub fn contains(slf: &Expr, other: &Expr) -> Expr {
    expect_set(slf, "contains");
    if slf.is_a(Tag::GeometrySet) {
        return boolean(crate::geometry::entity::class(slf).contains_method(slf, other));
    }
    contains_(slf, other).unwrap_or_else(|| raw_contains(other, slf))
}

fn raw_contains(x: &Expr, set: &Expr) -> Expr {
    raw(C::Contains, vec![x.clone(), set.clone()])
}

/// `other in self` (`Set.__contains__`), `TypeError` if it is not decided.
pub fn is_in(other: &Expr, slf: &Expr) -> bool {
    expect_set(slf, "_contains");
    if slf.is_a(Tag::GeometrySet) {
        return crate::geometry::entity::contains(slf, other);
    }
    match contains_(slf, other) {
        Some(c) if is_true(&c) => true,
        Some(c) if is_false(&c) => false,
        _ => raise(ErrorKind::TypeError, "did not evaluate to a bool"),
    }
}

/// `Contains(x, s, evaluate=evaluate)`.
pub fn contains_new(x: &Expr, set: &Expr, evaluate: Option<bool>) -> Expr {
    if !is_set(set) {
        raise(
            ErrorKind::TypeError,
            format!("expecting Set, not {}", set.class_name()),
        );
    }
    if evaluate.unwrap_or_else(ctx::evaluate) {
        // _contains can return symbolic booleans that would be returned by
        // s.contains(x) but here for Contains(x, s) we only evaluate to
        // true, false or return the unevaluated Contains.
        if let Some(r) = contains_(set, x) {
            if set.is_cls(C::PowerSet) {
                // it returns a Python bool
                raise(
                    ErrorKind::TypeError,
                    "_contains() should return Boolean or None",
                );
            }
            if is_true(&r) || is_false(&r) {
                return r;
            }
        }
    }
    raw_contains(x, set)
}

/// `self._contains(other)`.
pub(crate) fn contains_(slf: &Expr, other: &Expr) -> Option<Expr> {
    let is_expr = other.is_a(Tag::Expr);
    let yes = |v: Option<bool>| v == Some(true);
    let no = |v: Option<bool>| v == Some(false);
    match slf.cls() {
        _ if slf.is_a(Tag::GeometrySet) => {
            Some(boolean(crate::geometry::entity::set_contains(slf, other)))
        }
        C::EmptySet => Some(s::false_()),
        C::UniversalSet => Some(s::true_()),
        C::Rationals | C::Integers | C::Naturals | C::Naturals0 if !is_expr => Some(s::false_()),
        C::Rationals => tfn(other.is_rational()),
        C::Integers => tfn(other.is_integer()),
        C::Naturals => {
            if yes(other.is_positive()) && yes(other.is_integer()) {
                Some(s::true_())
            } else if no(other.is_integer()) || no(other.is_positive()) {
                Some(s::false_())
            } else {
                None
            }
        }
        C::Naturals0 => {
            if yes(other.is_integer()) && yes(other.is_nonnegative()) {
                Some(s::true_())
            } else if no(other.is_integer()) || no(other.is_nonnegative()) {
                Some(s::false_())
            } else {
                None
            }
        }
        C::Interval | C::Reals => {
            if !is_expr
                || other.is_cls(C::NaN)
                || no(other.is_real())
                || other.has_cls(C::ComplexInfinity)
            {
                // if an expression has zoo it will be zoo or nan
                // and neither of those is real
                return Some(s::false_());
            }
            if start(slf).is_cls(C::NegativeInfinity)
                && end(slf).is_cls(C::Infinity)
                && let Some(r) = other.is_real()
            {
                return Some(boolean(r));
            }
            let d = dummy(None, &[]);
            Some(as_relational(slf, std::slice::from_ref(&d)).subs(&d, other))
        }
        C::ProductSet => {
            if other.is_Symbol() {
                return None;
            }
            if !other.is_cls(C::Tuple) || other.args().len() != slf.args().len() {
                return Some(s::false_());
            }
            Some(and(slf
                .args()
                .iter()
                .zip(other.args())
                .map(|(s_, e)| contains(s_, e))
                .collect()))
        }
        C::Union => Some(or(slf.args().iter().map(|x| contains(x, other)).collect())),
        C::Intersection => Some(and(slf.args().iter().map(|x| contains(x, other)).collect())),
        C::Complement => Some(and(vec![
            contains(slf.arg(0), other),
            not(&contains(slf.arg(1), other)),
        ])),
        C::FiniteSet => {
            if slf.args().contains(other) {
                return Some(s::true_());
            }
            // evaluate=True is needed to override evaluate=False context;
            // we need Eq to do the evaluation
            Some(or(slf
                .args()
                .iter()
                .map(|e| relational::new_rel_with(C::Equality, e, other, true))
                .collect()))
        }
        C::Range => range::contains_(slf, other),
        C::PowerSet => {
            if !is_set(other) {
                return None;
            }
            tfn(is_subset(other, slf.arg(0)))
        }
        C::ConditionSet => conditionset::contains_(slf, other),
        C::ImageSet => image_set_contains(slf, other),
        C::DisjointUnion => regions::disjoint_union_contains(slf, other),
        C::PolarComplexRegion => regions::polar_contains(slf, other),
        C::Complexes | C::CartesianComplexRegion => {
            let is_tuple = other.is_cls(C::Tuple);
            if is_tuple && other.args().len() != 2 {
                raise(ErrorKind::ValueError, "expecting Tuple of length 2");
            }
            if !is_expr && !is_tuple {
                return Some(s::false_());
            }
            let (re, im) = if is_tuple {
                (other.arg(0).clone(), other.arg(1).clone())
            } else {
                other.as_real_imag()
            };
            tfn(fuzzy_or(region_psets(slf).iter().map(|p| {
                fuzzy_and([
                    fuzzy_opt(contains_(p.arg(0), &re)),
                    fuzzy_opt(contains_(p.arg(1), &im)),
                ])
            })))
        }
        // SymmetricDifference
        _ => not_implemented(slf, "_contains"),
    }
}

/// `ImageSet._contains(other)`. The simplest equations are answered without
/// `_solveset_multi`.
fn image_set_contains(slf: &Expr, other: &Expr) -> Option<Expr> {
    // get_equations(expr, other): Tuples are matched entry by entry
    let mut queue = vec![(lambda::expr(slf.arg(0)), other.clone())];
    let mut i = 0;
    let mut equations = Vec::new();
    while i < queue.len() {
        let (e, c) = queue[i].clone();
        i += 1;
        if !e.is_cls(C::Tuple) {
            equations.push((e, c));
        } else if !c.is_cls(C::Tuple) || e.args().len() != c.args().len() {
            return Some(s::false_()); // Unsatisfiable equation
        } else {
            queue.extend(e.args().iter().cloned().zip(c.args().iter().cloned()));
        }
    }
    // get_symsetmap(sig, base_sets)
    let sig = lambda::signature(slf.arg(0));
    let mut queue: Vec<(Expr, Expr)> = sig
        .args()
        .iter()
        .cloned()
        .zip(slf.args()[1..].iter().cloned())
        .collect();
    let mut i = 0;
    let mut symsetmap: Vec<(Expr, Expr)> = Vec::new();
    while i < queue.len() {
        let (sg, base) = queue[i].clone();
        i += 1;
        if sg.is_symbol() {
            symsetmap.push((sg, base));
        } else if base.is_cls(C::ProductSet) {
            if sg.args().len() != base.args().len() {
                raise(ErrorKind::ValueError, "Incompatible signature");
            }
            queue.extend(sg.args().iter().cloned().zip(base.args().iter().cloned()));
        } else {
            // Can't factor the base sets to a ProductSet
            return None;
        }
    }
    // One equation in one variable of a real number: a linear one, or a
    // quadratic one with rational coefficients. The question is whether the
    // base set holds a solution.
    if let ([(e, c)], [v]) = (
        equations.as_slice(),
        lambda::variables(slf.arg(0)).as_slice(),
    ) && c.is_comparable()
        && c.is_finite() == Some(true)
        && !c.has_cls(C::Float)
    {
        let base = slf.arg(1);
        let holds = |sol: &Expr| fuzzy_opt(contains_(base, sol));
        if let Some((a, b)) = arith::real_linear(e, v) {
            if let known @ Some(_) = holds(&ops::div(&ops::sub(c, &b), &a)) {
                return tfn(known);
            }
        } else if c.is_Rational()
            && let Some(roots) = arith::rational_coeffs(&ops::sub(e, c), v)
                .as_deref()
                .and_then(arith::quadratic_roots)
            && (!roots.is_empty() || is_subset(base, &reals()) == Some(true))
            && let known @ Some(_) = fuzzy_or(roots.iter().map(holds))
        {
            return tfn(known);
        }
    }
    // Use dummy symbols for ImageSet parameters so they don't match
    // anything in other
    let variables = lambda::variables(slf.arg(0));
    let rep: crate::py::PyDict<Expr, Expr> = variables
        .iter()
        .map(|v| (v.clone(), crate::symbol::dummy(v.name(), &[])))
        .collect();
    let dummy_of = |v: &Expr| rep.get(v).expect("every variable has one").clone();
    let equations: Vec<Expr> = equations
        .iter()
        .map(|(e, c)| relational::equality(&e.xreplace(&rep), c))
        .collect();
    // Which of the variables in the Lambda signature need to be solved for?
    // (SymPy takes them in the order of a set)
    let needed: Vec<&(Expr, Expr)> = symsetmap
        .iter()
        .filter(|(v, _)| {
            equations
                .iter()
                .any(|e| e.free_symbols().contains(&dummy_of(v)))
        })
        .collect();
    // Use internal multivariate solveset
    let syms: Vec<Expr> = needed.iter().map(|(v, _)| dummy_of(v)).collect();
    let domains: Vec<Expr> = needed.iter().map(|(_, b)| b.clone()).collect();
    let solnset = crate::polyhooks::solveset_multi(&equations, &syms, &domains)?;
    tfn(fuzzy_not(is_empty(&solnset)))
}

// ===========================================================================
// is_subset and its relatives
// ===========================================================================

fn expect_other(other: &Expr) {
    if !is_set(other) {
        raise(ErrorKind::ValueError, format!("Unknown argument '{other}'"));
    }
}

/// `self.is_subset(other)`.
pub fn is_subset(slf: &Expr, other: &Expr) -> Option<bool> {
    expect_set(slf, "is_subset");
    if slf.is_cls(C::Union) {
        return fuzzy_and(slf.args().iter().map(|x| is_subset(x, other)));
    }
    expect_other(other);
    // Handle the trivial cases
    if slf == other {
        return Some(true);
    }
    let empty = is_empty(slf);
    if empty == Some(true) {
        return Some(true);
    } else if fuzzy_not(empty) == Some(true) && is_empty(other) == Some(true) {
        return Some(false);
    }
    if is_finite_set(slf) == Some(false) && is_finite_set(other) == Some(true) {
        return Some(false);
    }
    // Dispatch on subclass rules
    if let r @ Some(_) = eval_is_subset(slf, other) {
        return r;
    }
    if let r @ Some(_) = eval_is_superset(other, slf) {
        return r;
    }
    // Use pairwise rules from multiple dispatch
    if let r @ Some(_) = handlers::is_subset_sets(slf, other) {
        return r;
    }
    // Fall back on computing the intersection
    (intersection(vec![slf.clone(), other.clone()]) == *slf).then_some(true)
}

/// The Range that Naturals, Naturals0 and Integers are compared as.
fn as_range(e: &Expr) -> Option<Expr> {
    let (start, stop) = match e.cls() {
        C::Naturals => (s::one(), s::infinity()),
        C::Naturals0 => (s::zero(), s::infinity()),
        C::Integers => (s::negative_infinity(), s::infinity()),
        _ => return None,
    };
    Some(range::new(&[start, stop]))
}

/// `self._eval_is_subset(other)`.
fn eval_is_subset(slf: &Expr, other: &Expr) -> Option<bool> {
    if let Some(r) = as_range(slf) {
        return is_subset(&r, other);
    }
    match slf.cls() {
        C::FiniteSet => fuzzy_and(slf.args().iter().map(|e| fuzzy_opt(contains_(other, e)))),
        C::PowerSet if other.is_cls(C::PowerSet) => is_subset(slf.arg(0), other.arg(0)),
        _ => None,
    }
}

/// `self._eval_is_superset(other)`.
fn eval_is_superset(slf: &Expr, other: &Expr) -> Option<bool> {
    as_range(slf).and_then(|r| is_subset(other, &r))
}

/// `self.is_superset(other)`.
pub fn is_superset(slf: &Expr, other: &Expr) -> Option<bool> {
    expect_other(other);
    is_subset(other, slf)
}

/// `self.is_proper_subset(other)`: `self != other and
/// self.is_subset(other)`.
pub fn is_proper_subset(slf: &Expr, other: &Expr) -> Option<bool> {
    expect_other(other);
    if slf == other {
        return Some(false);
    }
    is_subset(slf, other)
}

/// `self.is_proper_superset(other)`.
pub fn is_proper_superset(slf: &Expr, other: &Expr) -> Option<bool> {
    expect_other(other);
    if slf == other {
        return Some(false);
    }
    is_superset(slf, other)
}

/// `self.is_disjoint(other)`.
pub fn is_disjoint(slf: &Expr, other: &Expr) -> bool {
    intersection(vec![slf.clone(), other.clone()]).is_cls(C::EmptySet)
}

/// `FiniteSet.__lt__` and the other three, or `None` for an undecided one.
pub fn finite_set_compare(a: &Expr, b: &Expr, op: relational::CmpOp) -> Option<bool> {
    use relational::CmpOp;
    match op {
        CmpOp::Ge => is_subset(b, a),
        CmpOp::Gt => is_proper_superset(a, b),
        CmpOp::Le => is_subset(a, b),
        CmpOp::Lt => is_proper_subset(a, b),
    }
}

// ===========================================================================
// measure, boundary, topology
// ===========================================================================

/// `self.measure`.
pub fn measure(e: &Expr) -> Expr {
    match e.cls() {
        C::EmptySet | C::FiniteSet => s::zero(),
        C::UniversalSet => s::infinity(),
        C::Interval | C::Reals => ops::sub(&end(e), &start(e)),
        C::ProductSet => e
            .args()
            .iter()
            .fold(s::one(), |m, x| ops::mul(&m, &measure(x))),
        C::Union => union_measure(e),
        C::Complexes | C::CartesianComplexRegion | C::PolarComplexRegion => {
            measure(&region_sets(e))
        }
        _ => {
            expect_set(e, "measure");
            not_implemented(e, "_measure")
        }
    }
}

/// `Union._measure`: the sum of the measures of the sets minus the sum of
/// their pairwise intersections plus the sum of their triple-wise
/// intersections minus ... etc...
fn union_measure(e: &Expr) -> Expr {
    // (a set of elementary sets, their intersection)
    let mut sets: Vec<(Expr, Expr)> = e
        .args()
        .iter()
        .map(|x| (finite_set(vec![x.clone()]), x.clone()))
        .collect();
    let mut total = s::zero();
    let mut parity = 1;
    while !sets.is_empty() {
        // Add up the measure of these sets and add or subtract it to total
        let sum = sets
            .iter()
            .fold(s::zero(), |m, (_, inter)| ops::add(&m, &measure(inter)));
        total = ops::add(&total, &ops::mul(&Expr::integer(parity), &sum));
        // For each intersection in sets, compute the intersection with every
        // other set not already part of the intersection.
        let mut next: Vec<(Expr, Expr)> = Vec::new();
        for (sos, inter) in &sets {
            for newset in e.args() {
                if is_in(newset, sos) {
                    continue;
                }
                let sos = union(vec![sos.clone(), finite_set(vec![newset.clone()])]);
                let inter = intersection(vec![newset.clone(), inter.clone()]);
                // Clear out sets with no measure, and duplicates
                if !measure(&inter).is_cls(C::Zero) && !next.iter().any(|(x, _)| *x == sos) {
                    next.push((sos, inter));
                }
            }
        }
        sets = next;
        // Flip Parity - next time subtract/add if we added/subtracted here
        parity = -parity;
    }
    total
}

/// `self.boundary`.
pub fn boundary(e: &Expr) -> Expr {
    match e.cls() {
        C::EmptySet | C::FiniteSet | C::Naturals | C::Naturals0 | C::Integers | C::Range => {
            e.clone()
        }
        C::UniversalSet => s::empty_set(),
        C::Rationals => reals(),
        C::Interval | C::Reals => finite_set(
            [start(e), end(e)]
                .into_iter()
                .filter(|p| !ops::abs(p).is_cls(C::Infinity))
                .collect(),
        ),
        C::ProductSet => {
            let sets = e.args();
            union(
                (0..sets.len())
                    .map(|i| {
                        let one = |(j, b): (usize, &Expr)| {
                            if i != j {
                                union(vec![b.clone(), boundary(b)])
                            } else {
                                boundary(b)
                            }
                        };
                        product_set(sets.iter().enumerate().map(one).collect())
                    })
                    .collect(),
            )
        }
        C::Union => {
            let args = e.args();
            let boundary_of_set = |i: usize| {
                let mut b = boundary(&args[i]);
                for (j, a) in args.iter().enumerate() {
                    if j != i {
                        b = complement(&b, &interior(a));
                    }
                }
                b
            };
            union((0..args.len()).map(boundary_of_set).collect())
        }
        _ => {
            expect_set(e, "boundary");
            not_implemented(e, "_boundary")
        }
    }
}

/// `self.interior`: `self - self.boundary`.
pub fn interior(e: &Expr) -> Expr {
    complement(e, &boundary(e))
}

/// `self.closure`: `self + self.boundary`.
pub fn closure(e: &Expr) -> Expr {
    union(vec![e.clone(), boundary(e)])
}

/// `self.is_open`.
pub fn is_open(e: &Expr) -> Option<bool> {
    is_empty(&intersection(vec![e.clone(), boundary(e)]))
}

/// `self.is_closed`.
pub fn is_closed(e: &Expr) -> Option<bool> {
    is_subset(&boundary(e), e)
}

/// `self.powerset()`.
pub fn powerset(e: &Expr) -> Expr {
    match e.cls() {
        C::EmptySet => finite_set(vec![e.clone()]),
        // self.func(*[self.func(*s) for s in subsets(self.args)])
        C::FiniteSet => {
            let args = e.args();
            let sets = (0..=args.len()).flat_map(|k| {
                crate::logic::boolalg::combinations(args.len(), k)
                    .into_iter()
                    .map(|c| finite_set(c.into_iter().map(|i| args[i].clone()).collect()))
            });
            finite_set(sets.collect())
        }
        _ => {
            expect_set(e, "powerset");
            power_set(e)
        }
    }
}

// ===========================================================================
// as_relational, evalf
// ===========================================================================

/// `self.as_relational(*symbols)`. A set that is not a ProductSet takes
/// one symbol.
pub fn as_relational(e: &Expr, symbols: &[Expr]) -> Expr {
    if e.is_cls(C::ProductSet) {
        if symbols.len() != e.args().len() || !symbols.iter().all(Expr::is_Symbol) {
            raise(
                ErrorKind::ValueError,
                "number of symbols must match the number of sets",
            );
        }
        return and(e
            .args()
            .iter()
            .zip(symbols)
            .map(|(s_, i)| as_relational(s_, std::slice::from_ref(i)))
            .collect());
    }
    let [x] = symbols else {
        raise(
            ErrorKind::TypeError,
            "as_relational() takes 2 positional arguments",
        )
    };
    let each = || e.args().iter().map(|a| as_relational(a, symbols));
    let floor_eq = || relational::equality(&crate::functions::floor(x), x);
    match e.cls() {
        C::EmptySet => s::false_(),
        C::UniversalSet => s::true_(),
        C::Interval | C::Reals => {
            let (start, end) = (start(e), end(e));
            let right = if right_open(e) {
                ops::lt(x, &end)
            } else {
                ops::le(x, &end)
            };
            let left = if left_open(e) {
                ops::lt(&start, x)
            } else {
                ops::le(&start, x)
            };
            and(vec![left, right])
        }
        C::FiniteSet => or(e
            .args()
            .iter()
            .map(|a| relational::equality(x, a))
            .collect()),
        C::Naturals | C::Naturals0 => and(vec![
            floor_eq(),
            ops::ge(x, &inf(e)),
            ops::lt(x, &s::infinity()),
        ]),
        C::Integers => and(vec![
            floor_eq(),
            ops::lt(&s::negative_infinity(), x),
            ops::lt(x, &s::infinity()),
        ]),
        C::Range => range::as_relational(e, x),
        C::Union => {
            if let [a, b] = e.args()
                && is_interval(a)
                && is_interval(b)
                && py_eq(&sup(a), &inf(b))
                && right_open(a)
                && left_open(b)
            {
                // optimization to give 3 args as (x > 1) & (x < 5) & Ne(x, 3)
                // instead of as 4, ((1 <= x) & (x < 3)) | ((x <= 5) & (3 < x))
                let mincond = if left_open(a) {
                    ops::gt(x, &inf(a))
                } else {
                    ops::ge(x, &inf(a))
                };
                let maxcond = if right_open(b) {
                    ops::lt(x, &sup(b))
                } else {
                    ops::le(x, &sup(b))
                };
                return and(vec![relational::unequality(x, &sup(a)), mincond, maxcond]);
            }
            or(each().collect())
        }
        C::Intersection => and(each().collect()),
        C::Complement => and(vec![
            as_relational(e.arg(0), symbols),
            not(&as_relational(e.arg(1), symbols)),
        ]),
        C::SymmetricDifference => xor(each().collect()),
        C::ConditionSet => conditionset::as_relational(e, x),
        _ => no_attribute(e, "as_relational"),
    }
}

/// `self._eval_evalf(prec)` of a set.
pub(crate) fn eval_evalf(e: &Expr, prec: i64) -> Expr {
    use crate::evalf::{evalf, evalf_prec};
    if is_interval(e) {
        return interval_with(
            &evalf_prec(&start(e), prec),
            &evalf_prec(&end(e), prec),
            left_open(e),
            right_open(e),
        );
    }
    let dps = rsympy_mpf::prec_to_dps(prec);
    let one = |a: &Expr| {
        if !a.is_a(Tag::Expr) && a.method_owner(Method::EvalEvalf).is_empty() {
            no_attribute(a, "evalf");
        }
        evalf(a, dps)
    };
    e.func(e.args().iter().map(one).collect())
}
