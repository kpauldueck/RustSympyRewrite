//! `simplify_union`, `simplify_intersection` and the pairwise rules of
//! `sympy.sets.handlers`: `union_sets`, `intersection_sets` and
//! `is_subset_sets`. Which rule a pair of classes gets comes from the live
//! dispatchers (`generated_sets.rs`).

use super::regions::{axis_interval, complex_region, is_polar};
use super::{
    complement, contains, end, finite_set, fuzzy_bool, inf, intersection, intersection_with,
    interval_with, is_complex_region, is_finite_flag, is_in, is_interval, is_set, is_subset,
    is_true, left_open, measure, min_max, product_set, py_max, range, reals, region_psets,
    region_sets, right_open, start, sup, union, union_with, unique, without,
};
use crate::assume::{fuzzy_and, fuzzy_not, fuzzy_or};
use crate::basic::is_same;
use crate::compare::ordered;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{ceiling, floor, lambda};
use crate::generated::{ClassId as C, Tag};
use crate::generated_sets::{INTERSECTION_SETS, IS_SUBSET_SETS, UNION_SETS};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::relational::equality;

fn check_sets(args: &[Expr]) {
    if !args.iter().all(is_set) {
        raise(ErrorKind::TypeError, "Input args to Union must be Sets");
    }
}

/// `Union`/`Intersection`'s pairwise loop: replace a pair by what `rule`
/// makes of it until no pair changes.
fn pairwise(mut args: Vec<Expr>, rule: impl Fn(&Expr, &Expr) -> Option<Vec<Expr>>) -> Vec<Expr> {
    'again: loop {
        for a in &args {
            for t in without(&args, &[a]) {
                if let Some(new) = rule(a, &t) {
                    let mut next = without(&args, &[a, &t]);
                    next.extend(new);
                    args = unique(next);
                    continue 'again;
                }
            }
        }
        return args;
    }
}

/// `simplify_union(args)`.
pub(crate) fn simplify_union(mut args: Vec<Expr>) -> Expr {
    // ===== Global Rules =====
    if args.is_empty() {
        return s::empty_set();
    }
    check_sets(&args);
    // Merge all finite sets
    let (finite, others): (Vec<Expr>, Vec<Expr>) = args.iter().cloned().partition(is_finite_flag);
    if finite.len() > 1 {
        let a = finite.iter().flat_map(|f| f.args().to_vec()).collect();
        args = vec![finite_set(a)];
        args.extend(others);
    }
    // ===== Pair-wise Rules =====
    // Here we depend on rules built into the constituent sets
    let mut args = pairwise(unique(args), union_sets);
    if args.len() == 1 {
        return args.remove(0);
    }
    union_with(args, false)
}

/// `simplify_intersection(args)`.
pub(crate) fn simplify_intersection(args: Vec<Expr>) -> Expr {
    // ===== Global Rules =====
    if args.is_empty() {
        return super::universal_set();
    }
    check_sets(&args);
    // If any EmptySets return EmptySet
    if args.iter().any(|a| a.is_cls(C::EmptySet)) {
        return s::empty_set();
    }
    // Handle Finite sets
    if let Some(rv) = handle_finite_sets(&args) {
        return rv;
    }
    // If any of the sets are unions, return a Union of Intersections
    if let Some(u) = args.iter().find(|x| x.is_cls(C::Union)) {
        let other_sets = without(&args, &[u]);
        if other_sets.is_empty() {
            return union(u.args().to_vec());
        }
        let other = intersection(other_sets);
        return union(
            u.args()
                .iter()
                .map(|arg| intersection(vec![arg.clone(), other.clone()]))
                .collect(),
        );
    }
    if let Some(i) = args.iter().position(|x| x.is_cls(C::Complement)) {
        let mut others = args;
        let c = others.remove(i);
        others.push(c.arg(0).clone());
        return complement(&intersection(others), c.arg(1));
    }
    // At this stage we are guaranteed not to have any
    // EmptySets, FiniteSets, or Unions in the intersection
    // ===== Pair-wise Rules =====
    let mut args = pairwise(unique(args), |a, b| {
        intersection_sets(a, b).map(|x| vec![x])
    });
    if args.len() == 1 {
        return args.remove(0);
    }
    intersection_with(args, false)
}

/// `Intersection._handle_finite_sets(args)`.
fn handle_finite_sets(args: &[Expr]) -> Option<Expr> {
    // First separate the FiniteSets from the others
    let (fs_args, mut others): (Vec<Expr>, Vec<Expr>) =
        args.iter().cloned().partition(is_finite_flag);
    // Let the caller handle intersection of non-FiniteSets
    if fs_args.is_empty() {
        return None;
    }
    // Convert to Python sets and build the set of all elements
    let mut fs_sets: Vec<Vec<Expr>> = fs_args.iter().map(|f| f.args().to_vec()).collect();
    let all = |sets: &[Vec<Expr>]| unique(sets.iter().flatten().cloned());
    let in_all =
        |sets: &[Expr], e: &Expr| fuzzy_and(sets.iter().map(|x| fuzzy_bool(&contains(x, e))));
    // Extract elements that are definitely in or definitely not in the
    // intersection. Here we check contains for all of args.
    let mut definite: Vec<Expr> = Vec::new();
    for e in all(&fs_sets) {
        let inall = in_all(args, &e);
        if inall == Some(true) {
            definite.push(e.clone());
        }
        if inall.is_some() {
            for x in &mut fs_sets {
                x.retain(|y| *y != e);
            }
        }
    }
    // At this point all elements in all of fs_sets are possibly in the
    // intersection. In some cases this is because they are definitely in
    // the intersection of the finite sets but it's not clear if they are
    // members of others. We might have {m, n}, {m}, and Reals where we
    // don't know if m or n is real. We want to remove n here but it is
    // possibly in because it might be equal to m. So what we do now is
    // extract the elements that are definitely in the remaining finite
    // sets iteratively until we end up with {n}, {}. At that point if we
    // get any empty set all remaining elements are discarded.
    let mut fs_elements = all(&fs_sets);
    // Need fuzzy containment testing
    let mut fs_symsets: Vec<Expr> = fs_sets.iter().map(|x| finite_set(x.clone())).collect();
    'again: loop {
        for (i, e) in fs_elements.clone().iter().enumerate() {
            let infs = in_all(&fs_symsets, e);
            if infs == Some(true) && !definite.contains(e) {
                definite.push(e.clone());
            }
            if infs.is_some() {
                for (n, x) in fs_sets.iter_mut().enumerate() {
                    // Update Python set and FiniteSet
                    if x.contains(e) {
                        x.retain(|y| y != e);
                        fs_symsets[n] = finite_set(x.clone());
                    }
                }
                fs_elements.remove(i);
                continue 'again;
            }
        }
        // If we completed the for loop without removing anything we are
        // done so quit the outer while loop
        break;
    }
    // If any of the sets of remainder elements is empty then we discard
    // all of them for the intersection.
    if fs_sets.iter().any(Vec::is_empty) {
        fs_sets = vec![vec![]];
    }
    // Here we fold back the definitely included elements into each fs.
    // Since they are definitely included they must have been members of
    // each FiniteSet to begin with. We could instead fold these in with a
    // Union at the end to get e.g. {3}|({x}&{y}) rather than {3,x}&{3,y}.
    for x in &mut fs_sets {
        *x = unique(x.iter().chain(&definite).cloned());
    }
    if let [only] = fs_sets.as_slice()
        && only.is_empty()
    {
        return Some(s::empty_set());
    }
    let mut sets: Vec<Expr> = fs_sets.iter().map(|x| finite_set(x.clone())).collect();
    // Any set in others is redundant if it contains all the elements that
    // are in the finite sets so we don't need it in the Intersection
    let all_elements = all(&fs_sets);
    others.retain(|o| {
        !all_elements
            .iter()
            .all(|e| fuzzy_bool(&contains(o, e)) == Some(true))
    });
    if !others.is_empty() {
        let rest = intersection(others);
        if rest.is_cls(C::EmptySet) {
            return Some(rest);
        }
        // Flatten the Intersection
        if rest.is_cls(C::Intersection) {
            sets.extend(rest.args().iter().cloned());
        } else {
            sets.push(rest);
        }
    }
    if sets.len() == 1 {
        return sets.pop();
    }
    Some(intersection_with(sets, false))
}

/// `union_sets(a, b)`: the sets that replace the two, or `None`.
fn union_sets(a: &Expr, b: &Expr) -> Option<Vec<Expr>> {
    let one = |e: &Expr| Some(vec![e.clone()]);
    match super::dispatch(&UNION_SETS, a, b) {
        "Naturals0, Naturals"
        | "Rationals, Naturals"
        | "Rationals, Naturals0"
        | "Reals, Naturals"
        | "Reals, Naturals0"
        | "Reals, Rationals"
        | "UniversalSet, Set" => one(a),
        "EmptySet, Set" => one(b),
        "GeometrySet, Set" => crate::geometry::entity::union_sets(a, b).map(|x| vec![x]),
        "Interval, UniversalSet" => Some(vec![super::universal_set()]),
        "Integers, Set" => {
            let i = intersection(vec![a.clone(), b.clone()]);
            if i == *a {
                one(b)
            } else if i == *b {
                one(a)
            } else {
                None
            }
        }
        "ComplexRegion, Set" => {
            let mut b = b.clone();
            if is_subset(&b, &reals()) == Some(true) {
                // treat a subset of reals as a complex region
                b = super::complex_region_from_real(&b);
            }
            if is_complex_region(&b) && is_polar(a) == is_polar(&b) {
                let sets = union(vec![region_sets(a), region_sets(&b)]);
                return Some(vec![complex_region(&sets, is_polar(a))]);
            }
            None
        }
        "ProductSet, ProductSet" => {
            if is_subset(b, a) == Some(true) {
                return one(a);
            }
            if let ([a1, a2], [b1, b2]) = (a.args(), b.args()) {
                let join = |x: &Expr, y: &Expr| union(vec![x.clone(), y.clone()]);
                if a1 == b1 {
                    return Some(vec![product_set(vec![a1.clone(), join(a2, b2)])]);
                }
                if a2 == b2 {
                    return Some(vec![product_set(vec![join(a1, b1), a2.clone()])]);
                }
            }
            None
        }
        "ProductSet, Set" => {
            if is_subset(b, a) == Some(true) {
                return one(a);
            }
            None
        }
        "Interval, Interval" => union_intervals(a, b).map(|x| vec![x]),
        "Interval, Set" => {
            // If I have open end points and these endpoints are contained in b
            // But only in case, when endpoints are finite. Because
            // interval does not contain oo or -oo.
            let closes = |open: bool, p: &Expr| {
                open && is_true(&contains(b, p)) && p.is_finite() == Some(true)
            };
            let (a0, a1) = (start(a), end(a));
            if closes(left_open(a), &a0) || closes(right_open(a), &a1) {
                // Fill in my end points and return
                let open_left = left_open(a) && !is_in(&a0, b);
                let open_right = right_open(a) && !is_in(&a1, b);
                return Some(vec![
                    interval_with(&a0, &a1, open_left, open_right),
                    b.clone(),
                ]);
            }
            None
        }
        "FiniteSet, Set" => {
            // If `b` set contains one of my elements, remove it from `a`
            let keep: Vec<Expr> = a
                .args()
                .iter()
                .filter(|x| !is_true(&contains(b, x)))
                .cloned()
                .collect();
            if keep.len() < a.args().len() {
                return Some(vec![finite_set(keep), b.clone()]);
            }
            None
        }
        "Set, Set" => None,
        // (FiniteSets are merged before)
        o => not_ported(format!("union_sets({o})")),
    }
}

/// `Interval._is_comparable(other)`.
fn comparable(a: &Expr, b: &Expr) -> bool {
    [start(a), end(a), start(b), end(b)]
        .iter()
        .all(Expr::is_comparable)
}

/// `union_sets(Interval, Interval)`.
fn union_intervals(a: &Expr, b: &Expr) -> Option<Expr> {
    if !comparable(a, b) {
        return None;
    }
    let (a0, a1, b0, b1) = (start(a), end(a), start(b), end(b));
    // Non-overlapping intervals
    let e = min_max(vec![a1.clone(), b1.clone()], false);
    let st = min_max(vec![a0.clone(), b0.clone()], true);
    if ops::lt(&e, &st).truthy() || (py_eq(&e, &st) && !is_in(&e, a) && !is_in(&e, b)) {
        return None;
    }
    let st = min_max(vec![a0.clone(), b0.clone()], false);
    let e = min_max(vec![a1.clone(), b1.clone()], true);
    let left = (!py_eq(&a0, &st) || left_open(a)) && (!py_eq(&b0, &st) || left_open(b));
    let right = (!py_eq(&a1, &e) || right_open(a)) && (!py_eq(&b1, &e) || right_open(b));
    Some(interval_with(&st, &e, left, right))
}

/// `intersection_sets(a, b)`.
pub(crate) fn intersection_sets(a: &Expr, b: &Expr) -> Option<Expr> {
    match super::dispatch(&INTERSECTION_SETS, a, b) {
        "ConditionSet, ConditionSet" | "Set, Set" => None,
        "ConditionSet, Set" => Some(super::conditionset::new(
            a.arg(0),
            a.arg(1),
            &intersection(vec![a.arg(2).clone(), b.clone()]),
        )),
        "Naturals, Integers"
        | "Integers, Reals"
        | "Range, Integers"
        | "Range, Rationals"
        | "Integers, Rationals"
        | "Naturals, Rationals"
        | "Rationals, Reals" => Some(a.clone()),
        "Naturals, Naturals" => Some(if a.is_cls(C::Naturals) { a } else { b }.clone()),
        "UniversalSet, Set" => Some(b.clone()),
        "EmptySet, Set" => Some(s::empty_set()),
        "GeometrySet, Set" => crate::geometry::entity::intersection_sets(a, b),
        "Interval, Naturals" => intersection_sets(b, a),
        "ComplexRegion, Set" => {
            if is_complex_region(b) && !is_polar(a) && !is_polar(b) {
                let sets = intersection(vec![region_sets(a), region_sets(b)]);
                return Some(super::cartesian_complex_region(&sets));
            }
            if is_polar(a) && is_polar(b) {
                let (theta1, theta2) = (axis_interval(a, 1), axis_interval(b, 1));
                let r = intersection(vec![axis_interval(a, 0), axis_interval(b, 0)]);
                let mut theta = intersection(vec![theta1.clone(), theta2.clone()]);
                // 0 and 2*Pi means the same
                let two_pi = ops::mul(&Expr::integer(2), &s::pi());
                let zero = s::zero();
                if is_in(&two_pi, &theta1) && is_in(&zero, &theta2)
                    || is_in(&two_pi, &theta2) && is_in(&zero, &theta1)
                {
                    theta = union(vec![theta, finite_set(vec![zero])]);
                }
                return Some(complex_region(&product_set(vec![r, theta]), true));
            }
            if is_polar(a) && is_subset(b, &reals()) == Some(true) {
                let x = crate::symbol::dummy(Some("x"), &[(crate::facts::Fact::Real, true)]);
                let mut new = Vec::new();
                for p in region_psets(a) {
                    if is_in(&s::zero(), p.arg(1)) {
                        new.push(p.arg(0).clone());
                    }
                    if is_in(&s::pi(), p.arg(1)) {
                        let f = lambda::lambda(&x, &ops::neg(&x));
                        new.push(super::image_set(&f, vec![p.arg(0).clone()]));
                    }
                    if is_in(&s::zero(), p.arg(0)) {
                        new.push(finite_set(vec![s::zero()]));
                    }
                }
                return Some(intersection(vec![union(new), b.clone()]));
            }
            if is_subset(b, &reals()) == Some(true) {
                let new: Vec<Expr> = region_psets(a)
                    .iter()
                    .filter(|p| is_in(&s::zero(), p.arg(1)))
                    .map(|p| p.arg(0).clone())
                    .collect();
                return Some(intersection(vec![union(new), b.clone()]));
            }
            None
        }
        "Range, Interval" => {
            // Check that there are no symbolic arguments
            if !a.args().iter().all(Expr::is_number) || !start(b).is_number() || !end(b).is_number()
            {
                return None;
            }
            // In case of null Range, return an EmptySet.
            if range::size(a).is_cls(C::Zero) {
                return Some(s::empty_set());
            }
            // trim down to self's size, and represent
            // as a Range with step 1.
            let one = s::one();
            let mut st = ceiling(&py_max(&inf(b), &inf(a)));
            if !is_in(&st, b) {
                st = ops::add(&st, &one);
            }
            let mut e = floor(&super::py_min(&sup(b), &sup(a)));
            if !is_in(&e, b) {
                e = ops::sub(&e, &one);
            }
            intersection_sets(a, &range::new(&[st, ops::add(&e, &one)]))
        }
        "Range, Naturals" => {
            intersection_sets(a, &interval_with(&inf(b), &s::infinity(), false, false))
        }
        "Range, Range" => range::intersect(a, b),
        "ImageSet, Set" => intersect_image_set(a, b),
        "ProductSet, ProductSet" => {
            if a.args().len() != b.args().len() {
                return Some(s::empty_set());
            }
            let each = a.args().iter().zip(b.args());
            Some(product_set(
                each.map(|(i, j)| intersection(vec![i.clone(), j.clone()]))
                    .collect(),
            ))
        }
        "Interval, Interval" => intersect_intervals(a, b),
        "Integers, Interval" | "Naturals, Interval" => intlike_interval(a, b),
        "FiniteSet, Set" => {
            // [el for el in a if el in b], or None if one is undecided
            let keep = catch_kind(ErrorKind::TypeError, || {
                a.args()
                    .iter()
                    .filter(|el| is_in(el, b))
                    .cloned()
                    .collect::<Vec<Expr>>()
            });
            keep.map(finite_set)
        }
        o => not_ported(format!("intersection_sets({o})")),
    }
}

/// `_intlike_interval(a, b)`.
fn intlike_interval(a: &Expr, b: &Expr) -> Option<Expr> {
    if start(b).is_cls(C::NegativeInfinity) && end(b).is_cls(C::Infinity) {
        return Some(a.clone());
    }
    catch_kind(ErrorKind::ValueError, || {
        let r = range::new(&[
            py_max(&inf(a), &ceiling(&start(b))),
            ops::add(&floor(&end(b)), &s::one()),
        ]);
        intersection_sets(&r, b) // take out endpoints if open interval
    })
    .flatten()
}

/// `intersection_sets(Interval, Interval)`.
fn intersect_intervals(a: &Expr, b: &Expr) -> Option<Expr> {
    // handle (-oo, oo)
    if *a == reals() {
        return Some(b.clone());
    }
    // We can't intersect [0,3] with [x,6] -- we don't know if x>0 or x<0
    if !comparable(a, b) {
        return None;
    }
    let (a0, a1, b0, b1) = (start(a), end(a), start(b), end(b));
    if !(ops::le(&a0, &b1).truthy() && ops::le(&b0, &a1).truthy()) {
        return Some(s::empty_set());
    }
    // which of two equal ends to keep: the Float one (Floats should be
    // contagious in calculations), else that of the first in order
    let pick = |x: &Expr, y: &Expr, of: fn(&Expr) -> Expr| -> Expr {
        if is_same(x, y) {
            return x.clone();
        }
        let has_float = |e: &Expr| e.has_cls(C::Float);
        match (has_float(x), has_float(y)) {
            (false, true) => y.clone(),
            (true, false) => x.clone(),
            _ => of(&ordered(vec![a.clone(), b.clone()])[0]),
        }
    };
    // Get topology right.
    let (st, left) = if ops::lt(&a0, &b0).truthy() {
        (b0, left_open(b))
    } else if ops::gt(&a0, &b0).truthy() {
        (a0, left_open(a))
    } else {
        (pick(&a0, &b0, start), left_open(a) || left_open(b))
    };
    let (e, right) = if ops::lt(&a1, &b1).truthy() {
        (a1, right_open(a))
    } else if ops::gt(&a1, &b1).truthy() {
        (b1, right_open(b))
    } else {
        (pick(&a1, &b1, end), right_open(a) || right_open(b))
    };
    if ops::sub(&e, &st).is_cls(C::Zero) && (left || right) {
        return Some(s::empty_set());
    }
    Some(interval_with(&st, &e, left, right))
}

/// `intersection_sets(ImageSet, Set)`, as far as it needs no solver: a
/// polynomial over the Reals, a linear one over an Interval.
fn intersect_image_set(slf: &Expr, other: &Expr) -> Option<Expr> {
    let lamda = slf.arg(0);
    let vars = lambda::variables(lamda);
    // Only handle the straight-forward univariate case
    let [n] = vars.as_slice() else {
        return None;
    };
    if !lambda::signature(lamda).arg(0).is_symbol() {
        return None;
    }
    let base_set = slf.arg(1).clone();
    let f = lambda::expr(lamda);
    if base_set.is_cls(C::Integers)
        && (other.is_cls(C::Integers)
            || (other.is_cls(C::ImageSet)
                && other.args().len() == 2
                && other.arg(1).is_cls(C::Integers)))
    {
        not_ported("intersection of ImageSets over the Integers (needs diophantine)");
    }
    if *other == reals() {
        let n_ = crate::symbol::dummy(n.name(), &[(crate::Fact::Real, true)]);
        let (_, im) = f.subs(n, &n_).as_real_imag();
        if im.is_cls(C::Zero) && f.is_polynomial(std::slice::from_ref(n)) == Some(true) {
            // no denominator vanishes; imageset(Lambda(n, re), base_set)
            let (re, _) = f.subs(n, &n_).as_real_imag();
            let lam = lambda::lambda(n, &re.subs(&n_, n));
            return Some(super::arith::imageset(&lam, vec![base_set]));
        }
        not_ported("intersection of an ImageSet with Reals (needs solve_linear)");
    } else if is_interval(other) {
        let Some((a, b)) = super::arith::linear(&f, n) else {
            not_ported("intersection of an ImageSet with an Interval (needs invert_real)");
        };
        let (lo, hi) = (start(other), end(other));
        if ![&lo, &hi]
            .iter()
            .all(|p| p.is_Rational() || matches!(p.cls(), C::Infinity | C::NegativeInfinity))
        {
            not_ported("intersection of an ImageSet with an Interval (needs invert_real)");
        }
        let inverse = |y: &Expr| ops::div(&ops::sub(y, &b), &a);
        let (mut new_inf, mut new_sup) = (inverse(&lo), inverse(&hi));
        let range_set = if new_inf.is_real() == Some(true) && new_sup.is_real() == Some(true) {
            // this assumes continuity of underlying function
            // however fixes the case when it is decreasing
            if ops::gt(&new_inf, &new_sup).truthy() {
                std::mem::swap(&mut new_inf, &mut new_sup);
            }
            intersection(vec![
                base_set,
                interval_with(&new_inf, &new_sup, left_open(other), right_open(other)),
            ])
        } else {
            not_ported("intersection of an ImageSet with an unbounded Interval (needs solveset)")
        };
        if range_set.is_cls(C::EmptySet) {
            return Some(range_set);
        }
        let range_set =
            if range_set.is_cls(C::Range) && !range::size(&range_set).is_cls(C::Infinity) {
                finite_set(super::iter::list(&range_set))
            } else {
                range_set
            };
        return Some(super::arith::imageset(
            &lambda::lambda(n, &f),
            vec![range_set],
        ));
    }
    None
}

/// `is_subset_sets(a, b)`.
pub(crate) fn is_subset_sets(a: &Expr, b: &Expr) -> Option<bool> {
    let (yes, no) = (Some(true), Some(false));
    let t = |c: Expr| fuzzy_bool(&c) == Some(true);
    match super::dispatch(&IS_SUBSET_SETS, a, b) {
        "Set, Set" => None,
        "Interval, Interval" => {
            // This is correct but can be made more comprehensive...
            let (a0, a1, b0, b1) = (start(a), end(a), start(b), end(b));
            if t(ops::lt(&a0, &b0))
                || t(ops::gt(&a1, &b1))
                || (left_open(b) && !left_open(a) && t(equality(&a0, &b0)))
                || (right_open(b) && !right_open(a) && t(equality(&a1, &b1)))
            {
                return no;
            }
            None
        }
        "Interval, FiniteSet" => {
            // An Interval can only be a subset of a finite set if it is finite
            // which can only happen if it has zero measure.
            (fuzzy_not(measure(a).is_zero()) == yes).then_some(false)
        }
        "Interval, Union" => {
            if b.args()
                .iter()
                .all(|x| is_interval(x) || x.is_cls(C::FiniteSet))
            {
                let intervals: Vec<&Expr> = b.args().iter().filter(|x| is_interval(x)).collect();
                if intervals.iter().all(|x| t(ops::lt(&start(a), &start(x))))
                    || intervals.iter().all(|x| t(ops::gt(&end(a), &end(x))))
                {
                    return no;
                }
                if measure(a).is_nonzero() == yes {
                    let no_overlap = |s1: &Expr| {
                        fuzzy_or([
                            fuzzy_bool(&ops::le(&end(s1), &start(a))),
                            fuzzy_bool(&ops::ge(&start(s1), &end(a))),
                        ]) == yes
                    };
                    if intervals.iter().all(|x| no_overlap(x)) {
                        return no;
                    }
                }
            }
            None
        }
        "Range, Range" => {
            if a.arg(2).is_cls(C::One) && b.arg(2).is_cls(C::One) {
                return fuzzy_and([
                    fuzzy_bool(&ops::ge(a.arg(0), b.arg(0))),
                    fuzzy_bool(&ops::le(a.arg(1), b.arg(1))),
                ]);
            }
            None
        }
        "Range, Interval" => {
            if a.arg(2).is_positive() != yes {
                return None;
            }
            let (lo, hi) = (inf(a), sup(a));
            let left = if left_open(b) && lo.is_finite() == yes {
                ops::gt(&lo, &start(b))
            } else {
                ops::ge(&lo, &start(b))
            };
            let right = if right_open(b) && hi.is_finite() == yes {
                ops::lt(&hi, &end(b))
            } else {
                ops::le(&hi, &end(b))
            };
            fuzzy_and([fuzzy_bool(&left), fuzzy_bool(&right)])
        }
        "Range, FiniteSet" => {
            // (ValueError: symbolic Range of unknown size)
            let a_size = range::known_size(a)?;
            if ops::gt(&a_size, &Expr::integer(b.args().len() as i64)).truthy() {
                return no;
            }
            if a.has_a(Tag::Symbol) {
                return fuzzy_and(range::iter(a).map(|x| fuzzy_bool(&contains(b, &x))));
            }
            // Checking A \ B == EmptySet is more efficient than repeated naive
            // membership checks on an arbitrary FiniteSet.
            let mut a_set: Vec<Expr> = range::iter(a).collect();
            let mut b_remaining = b.args().len();
            // Symbolic expressions and numbers of unknown type (integer or not) are
            // all counted as "candidates", i.e. *potentially* matching some a in
            // a_range.
            let mut cnt_candidate = 0;
            for x in b.args() {
                if x.is_Integer() {
                    a_set.retain(|y| y != x);
                } else if fuzzy_not(x.is_integer()) != yes {
                    cnt_candidate += 1;
                }
                b_remaining -= 1;
                if a_set.len() > b_remaining + cnt_candidate {
                    return no;
                }
                if a_set.is_empty() {
                    return yes;
                }
            }
            None
        }
        "Interval, Range" | "Interval, Rationals" => {
            (measure(a).is_extended_nonzero() == yes).then_some(false)
        }
        "Range, Complexes" | "Rationals, Reals" => yes,
        "Complexes, Interval"
        | "Complexes, Range"
        | "Complexes, Rationals"
        | "Rationals, Range" => no,
        "ProductSet, FiniteSet" => {
            fuzzy_and(super::iter::iter(a).map(|x| fuzzy_bool(&contains(b, &x))))
        }
        o => not_ported(format!("is_subset_sets({o})")),
    }
}
