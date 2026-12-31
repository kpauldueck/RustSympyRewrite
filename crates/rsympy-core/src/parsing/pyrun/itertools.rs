//! Python's `itertools`, step by step as it runs there.

use std::collections::VecDeque;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, type_error};
use crate::parsing::pyobj::Obj;

use super::items;
use super::methods::{int, iterator};

fn size(o: &Obj, what: &str) -> usize {
    match eval::index(o).map(|i| i.as_i64()) {
        Some(Some(i)) if i >= 0 => i as usize,
        Some(_) => raise(
            ErrorKind::ValueError,
            format!("{what} must be non-negative"),
        ),
        None => type_error("an integer is required"),
    }
}

/// The tuples of the items at each of these index vectors; `next` changes
/// a vector to the one after it.
fn choices(
    pool: Vec<Obj>,
    first: Option<Vec<usize>>,
    next: impl Fn(&mut Vec<usize>) -> bool + 'static,
) -> Obj {
    let mut at = first;
    iterator(std::iter::from_fn(move || {
        let now = at.as_mut()?;
        let v = Obj::tuple(now.iter().map(|&i| pool[i].clone()).collect());
        if !next(now) {
            at = None;
        }
        Some(v)
    }))
}

fn product(pools: Vec<Vec<Obj>>) -> Obj {
    let sizes: Vec<usize> = pools.iter().map(Vec::len).collect();
    let mut at = (!sizes.contains(&0)).then(|| vec![0; sizes.len()]);
    iterator(std::iter::from_fn(move || {
        let now = at.as_mut()?;
        let v = now.iter().zip(&pools).map(|(&i, p)| p[i].clone());
        let v = Obj::tuple(v.collect());
        let more = (0..now.len()).rev().any(|k| {
            now[k] += 1;
            if now[k] < sizes[k] {
                return true;
            }
            now[k] = 0;
            false
        });
        if !more {
            at = None;
        }
        Some(v)
    }))
}

/// The next arrangement of `r` of `n` items in the order of their places.
fn next_permutation(at: &mut [usize], n: usize) -> bool {
    for k in (0..at.len()).rev() {
        let free = |i: &usize| !at[..k].contains(i);
        if let Some(i) = (at[k] + 1..n).find(free) {
            at[k] = i;
            for j in k + 1..at.len() {
                at[j] = (0..n)
                    .find(|i| !at[..j].contains(i))
                    .expect("there are as many as places");
            }
            return true;
        }
    }
    false
}

fn next_combination(at: &mut [usize], n: usize) -> bool {
    let r = at.len();
    let Some(k) = (0..r).rev().find(|&k| at[k] != k + n - r) else {
        return false;
    };
    at[k] += 1;
    for j in k + 1..r {
        at[j] = at[j - 1] + 1;
    }
    true
}

fn next_multiset(at: &mut [usize], n: usize) -> bool {
    let Some(k) = (0..at.len()).rev().find(|&k| at[k] != n - 1) else {
        return false;
    };
    let i = at[k] + 1;
    at[k..].fill(i);
    true
}

fn is_true(f: &Obj, x: &Obj) -> bool {
    match f {
        Obj::None => x.truthy(),
        f => eval::call(f, vec![x.clone()], vec![]).truthy(),
    }
}

fn group_by(o: &Obj, key: Option<Obj>) -> Obj {
    let mut left = items(o).peekable();
    let key = move |x: &Obj| match &key {
        None | Some(Obj::None) => x.clone(),
        Some(f) => eval::call(f, vec![x.clone()], vec![]),
    };
    iterator(std::iter::from_fn(move || {
        let first = left.next()?;
        let k = key(&first);
        let mut group = vec![first];
        while let Some(x) = left.next_if(|x| eval::py_eq(&key(x), &k)) {
            group.push(x);
        }
        // (what is left of a group is lost with the next step, which none
        // of the callers waits for)
        Some(Obj::tuple(vec![k, iterator(group.into_iter())]))
    }))
}

/// `itertools.<name>(*args)`.
pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "product" => {
            let repeat = args.take("repeat").map_or(1, |r| size(&r, "repeat"));
            args.no_more_keywords();
            let pools: Vec<Vec<Obj>> = args.pos.iter().map(|o| items(o).collect()).collect();
            let n = pools.len().saturating_mul(repeat);
            // (this many are in all of the pools)
            let items: usize = pools.iter().map(|p| p.len() + 1).sum();
            eval::room_for(items.saturating_mul(n));
            product(pools.into_iter().cycle().take(n).collect())
        }
        "permutations" => {
            let [o, r] = args.bind(["iterable", "r"], 1);
            let pool: Vec<Obj> = items(&o.expect("required")).collect();
            let n = pool.len();
            let r = match r {
                None | Some(Obj::None) => n,
                Some(r) => size(&r, "r"),
            };
            let first = (r <= n).then(|| (0..r).collect());
            choices(pool, first, move |at| next_permutation(at, n))
        }
        "combinations" | "combinations_with_replacement" => {
            let [o, r] = args.bind(["iterable", "r"], 2);
            let pool: Vec<Obj> = items(&o.expect("required")).collect();
            let n = pool.len();
            let r = size(&r.expect("required"), "r");
            if name == "combinations" {
                let first = (r <= n).then(|| (0..r).collect());
                choices(pool, first, move |at| next_combination(at, n))
            } else {
                let first = (r == 0 || n > 0).then(|| vec![0; r]);
                choices(pool, first, move |at| next_multiset(at, n))
            }
        }
        "chain" => {
            args.no_more_keywords();
            let parts = args.pos;
            iterator(parts.into_iter().flat_map(|o| items(&o)))
        }
        "chain.from_iterable" => {
            let [o] = args.bind(["iterable"], 1);
            iterator(items(&o.expect("required")).flat_map(|o| items(&o)))
        }
        "islice" => {
            args.no_more_keywords();
            let end = |o: &Obj, other: usize| match o {
                Obj::None => other,
                o => size(o, "Indices for islice()"),
            };
            const ALL: usize = usize::MAX;
            let (o, start, stop, step) = match args.pos.as_slice() {
                [o, stop] => (o, 0, end(stop, ALL), 1),
                [o, a, b] => (o, end(a, 0), end(b, ALL), 1),
                [o, a, b, c] => (o, end(a, 0), end(b, ALL), end(c, 1)),
                _ => type_error("islice expected 2 to 4 arguments"),
            };
            if step == 0 {
                raise(
                    ErrorKind::ValueError,
                    "Step for islice() must be a positive integer or None.",
                );
            }
            // (it takes no item more than it gives)
            let (mut from, mut at, mut wanted) = (items(o), 0, start);
            iterator(std::iter::from_fn(move || {
                if wanted >= stop {
                    from.by_ref().take(stop.saturating_sub(at)).for_each(drop);
                    at = at.max(stop);
                    return None;
                }
                let v = from.nth(wanted - at)?;
                at = wanted + 1;
                wanted = wanted.saturating_add(step);
                Some(v)
            }))
        }
        "count" => {
            let [start, step] = args.bind(["start", "step"], 0);
            let mut n = start.unwrap_or_else(|| int(0));
            let step = step.unwrap_or_else(|| int(1));
            iterator(std::iter::from_fn(move || {
                let next = dispatch::binary("+", &n, &step);
                Some(std::mem::replace(&mut n, next))
            }))
        }
        "repeat" => {
            let [o, times] = args.bind(["object", "times"], 1);
            let o = o.expect("required");
            match times {
                None => iterator(std::iter::repeat(o)),
                Some(n) => {
                    let n = eval::index(&n).and_then(|i| i.as_i64());
                    let n = n.unwrap_or_else(|| type_error("an integer is required"));
                    iterator(std::iter::repeat_n(o, n.max(0) as usize))
                }
            }
        }
        "cycle" => {
            let [o] = args.bind(["iterable"], 1);
            let (mut from, mut seen) = (items(&o.expect("required")), VecDeque::new());
            iterator(std::iter::from_fn(move || {
                let v = from.next().or_else(|| seen.pop_front())?;
                seen.push_back(v.clone());
                Some(v)
            }))
        }
        "accumulate" => {
            let [o, f, initial] = args.bind(["iterable", "func", "initial"], 1);
            let f = f.filter(|f| !matches!(f, Obj::None));
            let add = move |a: &Obj, b: &Obj| match &f {
                None => dispatch::binary("+", a, b),
                Some(f) => eval::call(f, vec![a.clone(), b.clone()], vec![]),
            };
            let mut from = items(&o.expect("required"));
            let mut first = initial.filter(|i| !matches!(i, Obj::None));
            let mut total: Option<Obj> = None;
            iterator(std::iter::from_fn(move || {
                let v = match (&total, first.take()) {
                    (_, Some(v)) => v,
                    (None, None) => from.next()?,
                    (Some(t), None) => add(t, &from.next()?),
                };
                total = Some(v.clone());
                Some(v)
            }))
        }
        "zip_longest" => {
            let fill = args.take("fillvalue").unwrap_or(Obj::None);
            args.no_more_keywords();
            let mut from: Vec<_> = args.pos.iter().map(items).collect();
            iterator(std::iter::from_fn(move || {
                let v: Vec<Option<Obj>> = from.iter_mut().map(Iterator::next).collect();
                let any = v.iter().any(Option::is_some);
                let v = v.into_iter().map(|x| x.unwrap_or_else(|| fill.clone()));
                any.then(|| Obj::tuple(v.collect()))
            }))
        }
        "starmap" => {
            let [f, o] = args.bind(["function", "iterable"], 2);
            let f = f.expect("required");
            iterator(
                items(&o.expect("required"))
                    .map(move |x| eval::call(&f, items(&x).collect(), vec![])),
            )
        }
        "takewhile" | "dropwhile" | "filterfalse" => {
            let [f, o] = args.bind(["predicate", "iterable"], 2);
            let (f, from) = (f.expect("required"), items(&o.expect("required")));
            match name {
                "takewhile" => iterator(from.take_while(move |x| is_true(&f, x))),
                "dropwhile" => iterator(from.skip_while(move |x| is_true(&f, x))),
                _ => iterator(from.filter(move |x| !is_true(&f, x))),
            }
        }
        "compress" => {
            let [o, which] = args.bind(["data", "selectors"], 2);
            let which = items(&which.expect("required"));
            let both = items(&o.expect("required")).zip(which);
            iterator(both.filter(|(_, s)| s.truthy()).map(|(x, _)| x))
        }
        "groupby" => {
            let [o, key] = args.bind(["iterable", "key"], 1);
            group_by(&o.expect("required"), key)
        }
        "batched" => {
            let [o, n] = args.bind(["iterable", "n"], 2);
            let mut from = items(&o.expect("required"));
            let n = size(&n.expect("required"), "n");
            if n == 0 {
                raise(ErrorKind::ValueError, "n must be at least one");
            }
            iterator(std::iter::from_fn(move || {
                let some: Vec<Obj> = from.by_ref().take(n).collect();
                (!some.is_empty()).then(|| Obj::tuple(some))
            }))
        }
        "pairwise" => {
            let [o] = args.bind(["iterable"], 1);
            let mut from = items(&o.expect("required"));
            let mut before = from.next();
            iterator(std::iter::from_fn(move || {
                let next = from.next()?;
                let a = before.replace(next.clone())?;
                Some(Obj::tuple(vec![a, next]))
            }))
        }
        "tee" => {
            let [o, n] = args.bind(["iterable", "n"], 1);
            let n = n.map_or(2, |n| size(&n, "n"));
            // (an endless one can't be read at once)
            if matches!(&o, Some(Obj::Iter(_))) {
                not_ported("itertools.tee of an iterator");
            }
            let v: Vec<Obj> = items(&o.expect("required")).collect();
            Obj::tuple((0..n).map(|_| iterator(v.clone().into_iter())).collect())
        }
        _ => return Err(args),
    })
}
