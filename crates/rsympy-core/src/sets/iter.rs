//! Iterating over sets: `__iter__` of each class, lazily (the number sets
//! are infinite), and `iproduct` and `roundrobin` of
//! `sympy.utilities.iterables`.

use rsympy_num::HashSet;
use rsympy_num::InOrder;
use std::cell::RefCell;
use std::rc::Rc;

use super::{contains_, is_iterable, range, tuple};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::lambda;
use crate::generated::ClassId as C;
use crate::numbers::s;
use rsympy_num::Int;

/// A Python iterator over a set's elements.
pub type Items = Box<dyn Iterator<Item = Expr>>;

/// `iter(self)`.
pub fn iter(e: &Expr) -> Items {
    let args = e.args().to_vec();
    match e.cls() {
        C::EmptySet | C::FiniteSet => Box::new(args.into_iter()),
        C::Range => range::iter(e),
        C::Naturals | C::Naturals0 => {
            let first = i64::from(e.is_cls(C::Naturals));
            Box::new((first..).map(Expr::integer))
        }
        C::Integers => Box::new(
            std::iter::once(s::zero())
                .chain((1i64..).flat_map(|i| [Expr::integer(i), Expr::integer(-i)])),
        ),
        C::Rationals => {
            let rest = (2i64..).flat_map(|d| {
                (0..d)
                    .filter(move |n| Int::from(*n).gcd(&Int::from(d)) == 1)
                    .flat_map(move |n| {
                        [(n, d), (d, n), (-n, d), (-d, n)].map(|(p, q)| Expr::rational(p, q))
                    })
            });
            Box::new(
                [s::zero(), s::one(), s::negative_one()]
                    .into_iter()
                    .chain(rest),
            )
        }
        C::ProductSet => Box::new(iproduct(args).map(tuple)),
        C::Union => roundrobin(args.iter().map(iter).collect()),
        C::Intersection => intersection_iter(args),
        C::Complement => {
            let b = args[1].clone();
            Box::new(iter(&args[0]).filter(move |a| !super::is_in(a, &b)))
        }
        C::SymmetricDifference => {
            let items = roundrobin(args.iter().map(iter).collect());
            Box::new(
                items.filter(move |item| {
                    args.iter().filter(|x| super::is_in(item, x)).count() % 2 == 1
                }),
            )
        }
        C::ImageSet => {
            let lamda = args[0].clone();
            let mut seen = HashSet::default();
            let vals = iproduct(args[1..].to_vec()).map(move |i| lambda::call(&lamda, &i));
            Box::new(vals.filter(move |v| seen.insert(v.clone())))
        }
        C::PowerSet => power_set_iter(&args[0]),
        C::DisjointUnion => {
            if is_iterable(e) != Some(true) {
                raise(ErrorKind::ValueError, format!("'{e}' is not iterable."));
            }
            let pairs = args.iter().enumerate().map(|(i, s)| {
                let i = Expr::integer(i as i64);
                Box::new(iter(s).map(move |x| tuple(vec![x, i.clone()]))) as Items
            });
            roundrobin(pairs.collect())
        }
        _ => raise(
            ErrorKind::TypeError,
            format!("'{}' object is not iterable", e.class_name()),
        ),
    }
}

/// `itertools`' view of a finite set: `list(self)`.
pub fn list(e: &Expr) -> Vec<Expr> {
    iter(e).collect()
}

/// `iproduct(*sets)`: a product that visits every tuple of infinite sets.
pub fn iproduct(sets: Vec<Expr>) -> Box<dyn Iterator<Item = Vec<Expr>>> {
    let Some((first, others)) = sets.split_first() else {
        return Box::new(std::iter::once(vec![]));
    };
    if others.is_empty() {
        return Box::new(iter(first).map(|e| vec![e]));
    }
    let first = iter(first).map(|e| vec![e]);
    Box::new(
        iproduct2(Box::new(first), iproduct(others.to_vec())).map(|(mut a, b)| {
            a.extend(b);
            a
        }),
    )
}

type Tuples = Box<dyn Iterator<Item = Vec<Expr>>>;

/// `_iproduct2(iterable1, iterable2)`: Cantor's diagonals.
fn iproduct2(mut it1: Tuples, mut it2: Tuples) -> impl Iterator<Item = (Vec<Expr>, Vec<Expr>)> {
    let mut elems1: Vec<Vec<Expr>> = it1.next().into_iter().collect();
    let mut elems2: Vec<Vec<Expr>> = it2.next().into_iter().collect();
    let mut n = 0i64;
    std::iter::from_fn(move || {
        if n > (elems1.len() + elems2.len()) as i64 {
            return None;
        }
        // for m in range(n-len(elems1)+1, len(elems2)):
        //     yield (elems1[n-m], elems2[m])
        // with Python's negative indices
        let at = |v: &[Vec<Expr>], i: i64| -> Vec<Expr> {
            let j = if i < 0 { i + v.len() as i64 } else { i };
            match usize::try_from(j).ok().and_then(|j| v.get(j)) {
                Some(x) => x.clone(),
                None => raise(ErrorKind::IndexError, "list index out of range"),
            }
        };
        let row: Vec<_> = (n - elems1.len() as i64 + 1..elems2.len() as i64)
            .map(|m| (at(&elems1, n - m), at(&elems2, m)))
            .collect();
        n += 1;
        elems1.extend(it1.next());
        elems2.extend(it2.next());
        Some(row)
    })
    .flatten()
}

/// `roundrobin(*iterables)`.
fn roundrobin(iters: Vec<Items>) -> Items {
    let mut queue: std::collections::VecDeque<Items> = iters.into();
    Box::new(std::iter::from_fn(move || {
        while let Some(mut it) = queue.pop_front() {
            if let Some(x) = it.next() {
                queue.push_back(it);
                return Some(x);
            }
        }
        None
    }))
}

/// `len(self)` for a set that has one: `None` for the `TypeError` (or
/// `__len__` missing) that `Intersection.__iter__` catches.
fn known_len(e: &Expr) -> Option<Int> {
    match e.cls() {
        C::FiniteSet | C::EmptySet => Some(Int::from(e.args().len() as i64)),
        C::Range => Some(range::len(e)),
        C::ProductSet => e
            .args()
            .iter()
            .map(known_len)
            .try_fold(Int::from(1), |n, k| Some(&n * &k?)),
        C::DisjointUnion => {
            if super::is_finite_set(e) != Some(true) {
                raise(ErrorKind::ValueError, format!("'{e}' is not a finite set."));
            }
            let mut lens = e.args().iter().map(known_len);
            lens.try_fold(Int::from(0), |n, k| Some(&n + &k?))
        }
        C::PowerSet => {
            let n = known_len(e.arg(0))?;
            Some(&Int::from(1) << n.as_u64()?)
        }
        _ => None,
    }
}

/// `len(self)`; a Python `TypeError` where there is none.
pub fn len(e: &Expr) -> Int {
    known_len(e).unwrap_or_else(|| {
        raise(
            ErrorKind::TypeError,
            format!("object of type '{}' has no len()", e.class_name()),
        )
    })
}

/// `Intersection.__iter__`.
fn intersection_iter(args: Vec<Expr>) -> Items {
    // (is_iterable is True, then None; False is dropped)
    let of = |v: Option<bool>| args.iter().filter(move |a| is_iterable(a) == v).cloned();
    let candidates: Vec<Expr> = of(Some(true)).chain(of(None)).collect();
    let mut finite: Vec<(Int, Expr)> = Vec::new();
    let mut others: Vec<Expr> = Vec::new();
    for c in &candidates {
        match known_len(c) {
            Some(n) => finite.push((n, c.clone())),
            None => others.push(c.clone()),
        }
    }
    finite.in_order_by(|a, b| a.0.cmp(&b.0));
    let none = candidates.is_empty();
    let mut order = finite.into_iter().map(|(_, c)| c).chain(others);
    let completed = Rc::new(RefCell::new(false));
    let mut current: Option<Items> = None;
    Box::new(std::iter::from_fn(move || {
        loop {
            if let Some(it) = &mut current {
                if let Some(x) = it.next() {
                    return Some(x);
                }
                if *completed.borrow() {
                    return None;
                }
            }
            let Some(set) = order.next() else {
                raise(
                    ErrorKind::TypeError,
                    if none {
                        "None of the constituent sets are iterable"
                    } else {
                        "The computation had not completed because of the undecidable set \
                         membership is found in every candidates."
                    },
                )
            };
            let rest: Vec<Expr> = args.iter().filter(|a| **a != set).cloned().collect();
            let other = super::intersection_with(rest, false);
            *completed.borrow_mut() = true;
            let done = completed.clone();
            current = Some(Box::new(iter(&set).filter(move |x| {
                // `x in other`
                match contains_(&other, x) {
                    Some(c) if c.is_cls(C::BooleanTrue) => true,
                    Some(c) if c.is_cls(C::BooleanFalse) => false,
                    _ => {
                        *done.borrow_mut() = false;
                        false
                    }
                }
            })));
        }
    }))
}

/// `PowerSet.__iter__`.
fn power_set_iter(arg: &Expr) -> Items {
    let found = Rc::new(RefCell::new(vec![s::empty_set()]));
    let rest = iter(arg).flat_map(move |x| {
        let x = super::finite_set(vec![x]);
        let new: Vec<Expr> = found
            .borrow()
            .iter()
            .map(|y| super::union(vec![x.clone(), y.clone()]))
            .collect();
        found.borrow_mut().extend(new.iter().cloned());
        new
    });
    Box::new(std::iter::once(s::empty_set()).chain(rest))
}
