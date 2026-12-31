//! `sympy.utilities.iterables`.

use super::super::instance::{self, Instance};
use super::*;
use rsympy_num::InOrder;

// ---------------------------------------------------------------------------
// itertools

/// `itertools.permutations(v, r)`.
pub(crate) fn permutations(v: &[Obj], r: usize) -> Vec<Vec<Obj>> {
    let mut out = Vec::new();
    let mut p = Vec::new();
    let mut used = vec![false; v.len()];
    fn go(v: &[Obj], r: usize, used: &mut [bool], p: &mut Vec<Obj>, out: &mut Vec<Vec<Obj>>) {
        rsympy_num::limit::tick();
        if p.len() == r {
            out.push(p.clone());
            return;
        }
        for i in 0..v.len() {
            if !used[i] {
                used[i] = true;
                p.push(v[i].clone());
                go(v, r, used, p, out);
                p.pop();
                used[i] = false;
            }
        }
    }
    if r <= v.len() {
        go(v, r, &mut used, &mut p, &mut out);
    }
    out
}

/// `itertools.combinations(v, r)`, or `combinations_with_replacement`.
pub(crate) fn combinations<T: Clone>(v: &[T], r: usize, repeat: bool) -> Vec<Vec<T>> {
    let mut out = Vec::new();
    let mut p = Vec::new();
    fn go<T: Clone>(
        v: &[T],
        from: usize,
        r: usize,
        repeat: bool,
        p: &mut Vec<T>,
        out: &mut Vec<Vec<T>>,
    ) {
        rsympy_num::limit::tick();
        if p.len() == r {
            out.push(p.clone());
            return;
        }
        for i in from..v.len() {
            p.push(v[i].clone());
            go(v, if repeat { i } else { i + 1 }, r, repeat, p, out);
            p.pop();
        }
    }
    go(v, 0, r, repeat, &mut p, &mut out);
    out
}

/// `itertools.product(v, repeat=n)`.
fn product(v: &[Obj], n: usize) -> Vec<Vec<Obj>> {
    let mut out = vec![vec![]];
    for _ in 0..n {
        out = out
            .iter()
            .flat_map(|head: &Vec<Obj>| {
                v.iter().map(move |x| {
                    let mut t = head.clone();
                    t.push(x.clone());
                    t
                })
            })
            .collect();
    }
    out
}

// ---------------------------------------------------------------------------
// grouping

/// `group(seq, multiple=False)`.
fn group(seq: &[Obj]) -> Vec<(Obj, i64)> {
    let mut out: Vec<(Obj, i64)> = Vec::new();
    for o in seq {
        match out.last_mut() {
            Some((k, n)) if py_eq(k, o) => *n += 1,
            _ => out.push((o.clone(), 1)),
        }
    }
    out
}

/// `multiset(seq)`, which raises `TypeError` for unhashable items.
fn multiset(seq: &[Obj]) -> Vec<(Obj, i64)> {
    let mut out: Vec<(Obj, i64)> = Vec::new();
    for o in seq {
        eval::check_hashable(o);
        let same = |k: &Obj| {
            rsympy_num::limit::tick();
            py_eq(k, o)
        };
        match out.iter_mut().find(|(k, _)| same(k)) {
            Some((_, n)) => *n += 1,
            None => out.push((o.clone(), 1)),
        }
    }
    out
}

/// `(k, m[k]) for k in ordered(m)`, a count that is no int being an error.
fn ordered_counts(m: Vec<(Obj, i64)>) -> Vec<(Obj, i64)> {
    let keys = ordered(m.iter().map(|(k, _)| k.clone()).collect());
    keys.into_iter()
        .map(|k| {
            let n = m.iter().find(|(x, _)| py_eq(x, &k)).expect("a key").1;
            (k, n)
        })
        .collect()
}

/// The counts of a `{item: count}` dict.
fn dict_counts(o: &Obj) -> Option<Vec<(Obj, i64)>> {
    let Obj::Dict(d) = o else { return None };
    let v: Vec<(Obj, i64)> = d
        .borrow()
        .iter()
        .map(|(k, v)| {
            let n = as_int(v, true);
            if n.is_negative() {
                value_error("counts cannot be negative");
            }
            (k.clone(), small(&Obj::Int(n), "a count"))
        })
        .collect();
    Some(v)
}

fn has_variety(v: &[Obj]) -> bool {
    v.iter().skip(1).any(|o| !py_eq(o, &v[0]))
}

/// The items in the order of their first places (`set(seq)`, but for the
/// order).
fn distinct(seq: &[Obj]) -> Vec<Obj> {
    let mut out: Vec<Obj> = Vec::new();
    for o in seq {
        eval::check_hashable(o);
        if !out.iter().any(|x| py_eq(x, o)) {
            out.push(o.clone());
        }
    }
    out
}

/// What `uniq` goes through.
enum Source {
    /// A list, which may change on the way, and its first length.
    Live(Rc<RefCell<Vec<Obj>>>, usize),
    /// An iterator: going on with it goes on where it was.
    Iter(Rc<PyIter>),
    Items(Vec<Obj>),
}

/// `uniq(seq, result=None)`.
///
/// Items are looked up in the set `seen`. An item that is not hashable goes
/// to `result` instead, and SymPy then calls itself for the rest with an
/// empty `seen`: a hashable item that comes again after that is given again.
pub(super) fn uniq(seq: &Obj, result: Option<Obj>) -> impl Iterator<Item = Obj> + use<> {
    let mut source = match seq {
        Obj::List(l) => Source::Live(l.clone(), l.borrow().len()),
        Obj::Iter(i) => Source::Iter(i.clone()),
        // (`except TypeError` uses the loop's variable, which has no value)
        Obj::Int(_) | Obj::Bool(_) | Obj::None | Obj::Float(_) => raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 's' where it is not associated with a value",
        ),
        o => Source::Items(items(o)),
    };
    let result = match result {
        Some(r) if r.truthy() => r.as_list().clone(),
        _ => Rc::default(),
    };
    let mut at = 0;
    let mut seen: Vec<Obj> = Vec::new();
    // an item that was given and is not hashable
    let mut pending: Option<Obj> = None;
    let mut given = false;
    std::iter::from_fn(move || {
        loop {
            if std::mem::take(&mut given)
                && let Source::Live(l, n) = &source
                && l.borrow().len() != *n
            {
                raise(
                    ErrorKind::RuntimeError,
                    "sequence changed size during iteration",
                );
            }
            if let Some(s) = pending.take() {
                result.borrow_mut().push(s);
                slice_rest(&mut source, &mut at);
            }
            let s = match &source {
                Source::Live(l, _) => l.borrow().get(at).cloned(),
                Source::Items(v) => v.get(at).cloned(),
                Source::Iter(i) => i.next(),
            }?;
            at += 1;
            if hashable(&s) {
                if seen.iter().any(|x| py_eq(x, &s)) {
                    continue;
                }
                seen.push(s.clone());
                given = true;
                return Some(s);
            }
            seen.clear();
            let new = !result.borrow().iter().any(|x| py_eq(x, &s));
            if !new {
                // (nothing was given, so the list is as it was)
                slice_rest(&mut source, &mut at);
                continue;
            }
            given = true;
            pending = Some(s.clone());
            return Some(s);
        }
    })
}

/// `seq[i + 1:]`: a list of its own.
fn slice_rest(source: &mut Source, at: &mut usize) {
    if let Source::Live(l, _) = source {
        let rest = l.borrow().get(*at..).unwrap_or(&[]).to_vec();
        *source = Source::Items(rest);
        *at = 0;
    }
}

/// `has_dups(seq)`.
fn has_dups(seq: &Obj) -> bool {
    match seq {
        Obj::Dict(_) | Obj::Set(_) => return false,
        Obj::Expr(e) if e.is_a(Tag::Set) || e.class_name() == "Dict" => return false,
        _ => {}
    }
    let mut unique: Vec<Obj> = Vec::new();
    let mut rest = match seq {
        Obj::Iter(i) => {
            let i = i.clone();
            Box::new(std::iter::from_fn(move || i.next())) as Box<dyn Iterator<Item = Obj>>
        }
        o => Box::new(items(o).into_iter()),
    };
    rest.by_ref()
        .find_map(|s| {
            if !hashable(&s) {
                let n = len(seq); // (a TypeError for an iterator)
                return Some(n != uniq(seq, None).count());
            }
            let again = unique.iter().any(|x| py_eq(x, &s));
            unique.push(s);
            again.then_some(true)
        })
        .unwrap_or(false)
}

/// `secrets.choice(range(n))`: random numbers of the system, as the keys of
/// Rust's hash tables are.
fn system_choice(n: usize) -> usize {
    use std::hash::{BuildHasher, Hasher, RandomState};
    (RandomState::new().build_hasher().finish() % n as u64) as usize
}

/// `random_derangement(t, choice, strict)`; no `choice` is `secrets.choice`.
fn random_derangement(t: &Seq, choice: Option<&Obj>, strict: bool) -> Vec<Obj> {
    // Knuth shuffle
    let shuffle = |rv: &mut Vec<Obj>| {
        for i in (1..rv.len()).rev() {
            let x = match choice {
                Some(f) => eval::call(f, vec![Obj::list(rv[..=i].to_vec())], vec![]),
                None => rv[system_choice(i + 1)].clone(),
            };
            let same = |o: &Obj| {
                rsympy_num::limit::tick();
                py_eq(o, &x)
            };
            let Some(j) = rv.iter().position(same) else {
                value_error("the choice is not in list");
            };
            rv.swap(i, j);
        }
    };
    let ms = multiset(&t.items).into_iter();
    let mut ms: Vec<(Obj, usize)> = ms.map(|(o, c)| (o, c as usize)).collect();
    let tot = t.len();
    compare::py_sort_by(&mut ms, |a, b| a.1 < b.1);
    let Some((most, mx)) = ms.last().cloned() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let n = t.len();
    if 2 * mx > tot {
        let xs = 2 * mx - tot;
        if strict {
            value_error("no derangement possible");
        }
        let mut opts: Vec<Obj> = (0..n)
            .filter(|i| py_eq(&t.items[*i], &most))
            .map(|i| int(i as i64))
            .collect();
        shuffle(&mut opts);
        let mut stay: Vec<usize> = opts[..xs]
            .iter()
            .map(|i| small(i, "an index") as usize)
            .collect();
        stay.sort_unstable();
        let mut rv = t.items.clone();
        for i in stay.iter().rev() {
            rv.remove(*i);
        }
        let rest = Seq {
            items: rv,
            kind: SeqKind::List,
        };
        let mut rv = random_derangement(&rest, choice, true);
        for i in stay {
            rv.insert(i, most.clone());
        }
        return rv;
    }
    if n == ms.len() {
        let mut rv = t.items.clone();
        loop {
            shuffle(&mut rv);
            if rv.iter().zip(&t.items).all(|(i, j)| !py_eq(i, j)) {
                return rv;
            }
        }
    }
    'again: loop {
        let mut rv: Vec<Option<Obj>> = vec![None; n];
        for (e, c) in ms.iter().rev() {
            let mut opts: Vec<Obj> = (0..n)
                .filter(|i| rv[*i].is_none() && !py_eq(&t.items[*i], e))
                .map(|i| int(i as i64))
                .collect();
            if opts.len() < *c {
                continue 'again;
            }
            shuffle(&mut opts);
            for o in &opts[..*c] {
                rv[small(o, "an index") as usize] = Some(e.clone());
            }
        }
        return rv.into_iter().flatten().collect();
    }
}

// ---------------------------------------------------------------------------
// flattening

/// `is_sequence(o, include=set)`: what `flatten` opens by default.
fn reducible(o: &Obj, cls: Option<&Obj>) -> bool {
    match cls {
        Some(c) => crate::parsing::routes::isinstance(o, c),
        None => match o {
            Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) | Obj::PyRange(..) => true,
            Obj::Expr(e) => e.is_cls(crate::ClassId::Tuple),
            _ => false,
        },
    }
}

fn flatten(v: Vec<Obj>, levels: Option<i64>, cls: Option<&Obj>) -> Vec<Obj> {
    let levels = match levels {
        Some(0) => return v,
        Some(n) if n < 0 => value_error("expected non-negative number of levels"),
        n => n.map(|n| n - 1),
    };
    let mut out = Vec::new();
    for el in v {
        if reducible(&el, cls) {
            let inner = match &el {
                Obj::Expr(e) => e.args().iter().cloned().map(Obj::Expr).collect(),
                el @ Obj::Set(_) => dispatch::iterate(el),
                // (`el.args`, of a Basic whose class is Python code's)
                o @ Obj::Inst(i) if instance::is_basic(i) => items(&eval::getattr(o, "args")),
                el => items(el),
            };
            out.extend(flatten(inner, levels, cls));
        } else {
            out.push(el);
        }
    }
    out
}

/// `sum(flatten(how))`.
fn template_sum(how: &Obj) -> i64 {
    flatten(items(how), None, None)
        .iter()
        .map(|o| small(o, "a template"))
        .sum()
}

fn reshape(seq: &Seq, how: &Obj) -> Obj {
    let m = template_sum(how);
    let len = seq.len() as i64;
    if m == 0 {
        raise(ErrorKind::ZeroDivisionError, "division by zero");
    }
    if m < 0 || len % m != 0 {
        value_error("template must sum to positive number that divides the length of the sequence");
    }
    let of = |how: &Obj, v: Vec<Obj>| match how {
        Obj::List(_) => Obj::list(v),
        Obj::Tuple(_) => Obj::tuple(v),
        Obj::Set(_) => eval::new_set(v),
        o => not_ported(format!("a template that is a {}", type_name(o))),
    };
    let parts = match how {
        Obj::Set(s) if s.len() == 1 => s.to_vec(),
        how => items(how),
    };
    let mut i = 0;
    let mut rv = Vec::new();
    let sub = |n: usize, i: &mut usize| {
        let s = Seq {
            items: seq.items[(*i).min(seq.len())..(*i + n).min(seq.len())].to_vec(),
            kind: seq.kind,
        };
        *i += n;
        s
    };
    for _ in 0..len / m {
        let mut row = Vec::new();
        for hi in &parts {
            // (`isinstance(hi, int)`: a bool too)
            if let Obj::Int(_) | Obj::Bool(_) = hi {
                let n = small(hi, "a template");
                if n < 0 {
                    not_ported("reshape with a negative number");
                }
                row.extend(sub(n as usize, &mut i).items);
            } else {
                let n = template_sum(hi);
                if n < 0 {
                    not_ported("reshape with a negative number");
                }
                let inner = reshape(&sub(n as usize, &mut i), hi);
                let Some(first) = items(&inner).into_iter().next() else {
                    raise(ErrorKind::IndexError, "list index out of range");
                };
                row.push(of(hi, items(&first)));
            }
        }
        rv.push(of(how, row));
    }
    if seq.kind == SeqKind::Str {
        not_ported("reshape of a str"); // str(rv) is the list's repr
    }
    seq.make(rv)
}

// ---------------------------------------------------------------------------
// graphs

/// The position of `v` in a graph's vertices.
fn vertex(vs: &[Obj], v: &Obj) -> usize {
    vs.iter()
        .position(|x| py_eq(x, v))
        .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("{v:?}")))
}

fn graph(g: &Obj) -> (Vec<Obj>, Vec<(Obj, Obj)>) {
    let parts = items(g);
    let [v, e] = parts.as_slice() else {
        value_error("not a graph (V, E)");
    };
    let edges = items(e)
        .iter()
        .map(|e| match items(e).as_slice() {
            [a, b] => (a.clone(), b.clone()),
            _ => value_error("not an edge (u, v)"),
        })
        .collect();
    (items(v), edges)
}

fn topological_sort(g: &Obj, key: Option<Obj>) -> Vec<Obj> {
    let (v, mut e) = graph(g);
    let key = |o: &Obj| match &key {
        None => o.clone(),
        Some(k) => eval::call(k, vec![o.clone()], vec![]),
    };
    let mut l = Vec::new();
    let mut s: Vec<(Obj, Obj)> = distinct(&v)
        .into_iter()
        .filter(|x| !e.iter().any(|(_, u)| py_eq(u, x)))
        .map(|x| (key(&x), x))
        .collect();
    for (i, (a, _)) in s.iter().enumerate() {
        if s[..i].iter().any(|(b, _)| py_eq(a, b)) {
            // set(V) gives them in hash order
            not_ported("topological_sort with equal keys");
        }
    }
    compare::py_sort_by_reverse(&mut s, |a, b| lt(&a.0, &b.0));
    while let Some((_, node)) = s.pop() {
        l.push(node.clone());
        for (u, v) in e.clone() {
            if !py_eq(&u, &node) {
                continue;
            }
            let at = e
                .iter()
                .position(|(a, b)| py_eq(a, &u) && py_eq(b, &v))
                .expect("still there");
            e.remove(at);
            if !e.iter().any(|(_, v2)| py_eq(&v, v2)) {
                let kv = key(&v);
                let at = s
                    .iter()
                    .position(|(ks, _)| eval::compare_op(Kind::Gt, &kv, ks).truthy());
                s.insert(at.unwrap_or(s.len()), (kv, v));
            }
        }
    }
    if !e.is_empty() {
        value_error("cycle detected");
    }
    l
}

/// `strongly_connected_components((V, E))` as positions in `V`; `edges[v]`
/// are the vertices that `v` points at, in order.
pub(crate) fn strongly_connected(edges: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = edges.len();
    let mut lowlink = vec![0; n];
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut callstack: Vec<(usize, usize)> = Vec::new();
    let mut components = Vec::new();
    for v in 0..n {
        if indices[v].is_some() {
            continue;
        }
        let mut start = Some(v);
        loop {
            if let Some(v) = start.take() {
                indices[v] = Some(stack.len());
                lowlink[v] = stack.len();
                stack.push(v);
                callstack.push((v, 0));
            }
            let Some((v1, at)) = callstack.last_mut() else {
                break;
            };
            let v1 = *v1;
            match edges[v1].get(*at) {
                None => {
                    if Some(lowlink[v1]) == indices[v1] {
                        let from = stack.iter().position(|x| *x == v1).expect("on the stack");
                        components.push(stack.split_off(from));
                    }
                    callstack.pop();
                    if let Some((up, _)) = callstack.last() {
                        lowlink[*up] = lowlink[*up].min(lowlink[v1]);
                    }
                }
                Some(&v2) => {
                    *at += 1;
                    match indices[v2] {
                        None => start = Some(v2),
                        Some(i) if stack.contains(&v2) => lowlink[v1] = lowlink[v1].min(i),
                        Some(_) => {}
                    }
                }
            }
        }
    }
    components
}

fn components(g: &Obj, both_ways: bool) -> Obj {
    let (v, e) = graph(g);
    v.iter().for_each(eval::check_hashable);
    if distinct(&v).len() != v.len() {
        not_ported("a graph with a repeated vertex");
    }
    let mut edges = vec![Vec::new(); v.len()];
    for (a, b) in e {
        let (a, b) = (vertex(&v, &a), vertex(&v, &b));
        edges[a].push(b);
        if both_ways {
            edges[b].push(a);
        }
    }
    Obj::list(
        strongly_connected(&edges)
            .into_iter()
            .map(|c| Obj::list(c.into_iter().map(|i| v[i].clone()).collect()))
            .collect(),
    )
}

// ---------------------------------------------------------------------------
// rotations

fn rotated(x: &Seq, y: usize) -> Obj {
    if x.len() == 0 {
        return Obj::list(vec![]);
    }
    no_range(x);
    let mut v = x.items.clone();
    v.rotate_left(y);
    x.make(v)
}

/// `x + x`, which ranges do not have.
fn no_range(x: &Seq) {
    if matches!(x.kind, SeqKind::Range(..)) {
        type_error("unsupported operand type(s) for +: 'range' and 'range'");
    }
}

/// `y % len`.
fn modulo(y: i64, len: usize) -> usize {
    y.rem_euclid((len as i64).max(1)) as usize
}

fn keyed(key: &Option<Obj>, o: &Obj) -> Obj {
    match key {
        None => o.clone(),
        Some(k) => eval::call(k, vec![o.clone()], vec![]),
    }
}

fn least_rotation(x: &[Obj], key: &Option<Obj>) -> usize {
    let s: Vec<&Obj> = x.iter().chain(x).collect();
    let mut f = vec![-1i64; s.len()];
    let mut k = 0usize;
    for j in 1..s.len() {
        let sj = s[j];
        let mut i = f[j - k - 1];
        while i != -1 && !py_eq(sj, s[k + i as usize + 1]) {
            if lt(&keyed(key, sj), &keyed(key, s[k + i as usize + 1])) {
                k = j - i as usize - 1;
            }
            i = f[i as usize];
        }
        let at = (k as i64 + i + 1) as usize;
        if !py_eq(sj, s[at]) {
            if lt(&keyed(key, sj), &keyed(key, s[k])) {
                k = j;
            }
            f[j - k] = -1;
        } else {
            f[j - k] = i + 1;
        }
    }
    k
}

fn minlex(seq: &Obj, directed: bool, key: Option<Obj>) -> Obj {
    let seq = Seq::new(seq);
    no_range(&seq);
    let least = |s: &Seq| rotated(s, least_rotation(&s.items, &key));
    let mut best = least(&seq);
    if !directed {
        let rseq = Seq {
            items: seq.items.iter().rev().cloned().collect(),
            kind: seq.kind,
        };
        let rbest = least(&rseq);
        if lt(&keyed(&key, &rbest), &keyed(&key, &best)) {
            best = rbest;
        }
    }
    if seq.kind == SeqKind::Str {
        best
    } else {
        Obj::tuple(items(&best))
    }
}

// ---------------------------------------------------------------------------
// combinations and permutations of multisets

/// `multiset_combinations(None, n, g)`.
fn combinations_of(g: &[(Obj, i64)], n: i64, out: &mut dyn FnMut(Vec<Obj>)) {
    let total: i64 = g.iter().map(|(_, v)| v).sum();
    if n > total || n == 0 {
        out(vec![]);
        return;
    }
    if n < 0 {
        // `[k]*n` of every item
        g.iter().for_each(|_| out(vec![]));
        return;
    }
    for (i, (k, v)) in g.iter().enumerate() {
        let mut v = *v;
        if v >= n {
            out(vec![k.clone(); n as usize]);
            v = n - 1;
        }
        for v in (1..=v.min(n)).rev() {
            combinations_of(&g[i + 1..], n - v, &mut |j| {
                if v as usize + j.len() == n as usize {
                    let mut rv = vec![k.clone(); v as usize];
                    rv.extend(j);
                    out(rv);
                }
            });
        }
    }
}

fn multiset_combinations(m: &Obj, n: i64) -> Vec<Vec<Obj>> {
    let counts = match dict_counts(m) {
        Some(c) => c,
        None => {
            let v = match m {
                Obj::Set(s) => s.to_vec(),
                m => items(m),
            };
            if v.iter().all(hashable) {
                multiset(&v)
            } else {
                // m = list(ordered(m)); g = group(m, multiple=False)
                let total = v.len() as i64;
                if n > total {
                    return vec![];
                }
                let g = group(&ordered(v));
                let mut out = Vec::new();
                combinations_of(&g, n, &mut |c| out.push(c));
                return out;
            }
        }
    };
    if n > counts.iter().map(|(_, v)| v).sum() {
        return vec![];
    }
    let mut out = Vec::new();
    combinations_of(&ordered_counts(counts), n, &mut |c| out.push(c));
    out
}

/// `multiset_permutations(None, size, g)`.
fn permutations_of(g: &[(Obj, i64)], size: Option<i64>, out: &mut dyn FnMut(Vec<Obj>)) {
    let mut todo: Vec<(Obj, i64)> = g.iter().filter(|(_, n)| *n > 0).cloned().collect();
    let sum: i64 = todo.iter().map(|(_, n)| n).sum();
    if todo.is_empty() || size.is_some_and(|s| s > sum || s < 1) {
        if todo.is_empty() && size.is_none() || size == Some(0) {
            out(vec![]);
        }
        return;
    }
    if size == Some(1) {
        todo.iter().for_each(|(k, _)| out(vec![k.clone()]));
    } else if let [(k, v)] = todo.as_slice() {
        out(vec![k.clone(); size.unwrap_or(*v) as usize]);
    } else if todo.iter().all(|(_, v)| *v == 1) {
        let keys: Vec<Obj> = todo.iter().map(|(k, _)| k.clone()).collect();
        permutations(&keys, size.unwrap_or(sum) as usize)
            .into_iter()
            .for_each(out);
    } else {
        let size = size.unwrap_or(sum);
        for i in 0..todo.len() {
            todo[i].1 -= 1;
            let k = todo[i].0.clone();
            permutations_of(&todo, Some(size - 1), &mut |j| {
                if !j.is_empty() {
                    let mut rv = vec![k.clone()];
                    rv.extend(j);
                    out(rv);
                }
            });
            todo[i].1 += 1;
        }
    }
}

pub(super) fn multiset_permutations(m: &Obj, size: Option<i64>) -> Vec<Vec<Obj>> {
    let g = match dict_counts(m) {
        Some(c) => ordered_counts(c),
        None => {
            let v = match m {
                Obj::Set(s) => s.to_vec(),
                m => items(m),
            };
            group(&ordered(v))
        }
    };
    let mut out = Vec::new();
    permutations_of(&g, size, &mut |p| out.push(p));
    out
}

// ---------------------------------------------------------------------------
// partitions

/// `_set_partitions(n)`: `(number of parts, part of each item)`.
fn set_partitions(n: usize, out: &mut dyn FnMut(usize, &[usize])) {
    let mut p = vec![0i64; n + 1];
    let mut q = vec![0usize; n];
    let mut nc = 1;
    out(nc, &q);
    while nc != n {
        if n == 0 {
            raise(ErrorKind::IndexError, "list index out of range");
        }
        let mut m = n;
        let mut i;
        loop {
            m -= 1;
            i = q[m];
            if p[i] != 1 {
                break;
            }
            q[m] = 0;
        }
        i += 1;
        q[m] = i;
        m += 1;
        nc = nc + m - n;
        p[0] += (n - m) as i64;
        if i == nc {
            p[nc] = 0;
            nc += 1;
        }
        p[i - 1] -= 1;
        p[i] += 1;
        out(nc, &q);
    }
}

type Counts = Vec<(i64, i64)>;

/// `partitions(n, m, k)` with the number of parts (`size=True`).
pub(super) fn partitions(
    n: i64,
    m: Option<i64>,
    k: Option<i64>,
    out: &mut dyn FnMut(i64, &Counts),
) {
    let nonzero = |x: Option<i64>| x.filter(|v| *v != 0);
    if n <= 0
        || m.is_some_and(|m| m < 1)
        || k.is_some_and(|k| k < 1)
        || matches!((nonzero(m), nonzero(k)), (Some(m), Some(k)) if m * k < n)
    {
        out(0, &vec![]);
        return;
    }
    let m = m.map_or(n, |m| m.min(n));
    let k = nonzero(k).unwrap_or(n).min(n);
    let (q, r) = (n / k, n % k);
    let mut ms: Counts = vec![(k, q)];
    let mut keys = vec![k];
    if r != 0 {
        ms.push((r, 1));
        keys.push(r);
    }
    let mut room = m - q - i64::from(r != 0);
    let total = |ms: &Counts| ms.iter().map(|(_, c)| c).sum();
    fn set(ms: &mut Counts, k: i64, v: i64) {
        match ms.iter_mut().find(|(x, _)| *x == k) {
            Some(e) => e.1 = v,
            None => ms.push((k, v)),
        }
    }
    out(total(&ms), &ms);
    while keys != [1] {
        let mut reuse = 0;
        if keys.last() == Some(&1) {
            keys.pop();
            let at = ms.iter().position(|(k, _)| *k == 1).expect("a key");
            reuse = ms.remove(at).1;
            room += reuse;
        }
        let need;
        loop {
            let mut i = *keys.last().expect("a part is left");
            let at = ms.iter().position(|(k, _)| *k == i).expect("a key");
            ms[at].1 -= 1;
            reuse += i;
            if ms[at].1 == 0 {
                keys.pop();
                ms.remove(at);
            }
            room += 1;
            i -= 1;
            let (q, r) = (reuse / i, reuse % i);
            let wanted = q + i64::from(r != 0);
            if wanted > room {
                if keys.is_empty() {
                    return;
                }
                continue;
            }
            set(&mut ms, i, q);
            keys.push(i);
            if r != 0 {
                set(&mut ms, r, 1);
                keys.push(r);
            }
            need = wanted;
            break;
        }
        room -= need;
        out(total(&ms), &ms);
    }
}

fn ordered_partitions(n: i64, m: Option<i64>, sort: bool, out: &mut dyn FnMut(i64, Vec<i64>)) {
    if n < 1 || m.is_some_and(|m| m < 1) {
        out(0, vec![]);
        return;
    }
    let Some(m) = m else {
        // Jerome Kelleher's algorithm
        let mut a = vec![1i64; n as usize];
        let mut y = -1;
        let mut v = n as usize;
        while v > 0 {
            v -= 1;
            let mut x = a[v] + 1;
            while y >= 2 * x {
                a[v] = x;
                y -= x;
                v += 1;
            }
            let w = v + 1;
            while x <= y {
                a[v] = x;
                a[w] = y;
                out(0, a[..=w].to_vec());
                x += 1;
                y -= 1;
            }
            a[v] = x + y;
            y = a[v] - 1;
            out(0, a[..w].to_vec());
        }
        return;
    };
    if m == 1 {
        out(0, vec![n]);
    } else if n == m {
        out(0, vec![1; n as usize]);
    } else {
        for b in 1..=n / m {
            let x = n - b * m;
            let mut with = |_: i64, ax: Vec<i64>| {
                let mut a = vec![b; m as usize];
                let from = a.len() - ax.len();
                for (p, i) in a[from..].iter_mut().zip(&ax) {
                    *p = i + b;
                }
                out(b, a);
            };
            if x == 0 {
                if sort {
                    with(0, vec![]);
                }
            } else if !sort && x <= m {
                ordered_partitions(x, None, false, &mut with);
            } else {
                for mi in 1..m {
                    ordered_partitions(x, Some(mi), true, &mut with);
                }
            }
        }
    }
}

fn binary_partitions(n: i64) -> (Vec<Vec<i64>>, Vec<i64>) {
    if n < 1 {
        value_error("math domain error"); // log2(n)
    }
    let mut power = (n as u64).next_power_of_two() as i64;
    let mut acc = 0;
    let mut partition = Vec::new();
    while power > 0 {
        if acc + power <= n {
            partition.push(power);
            acc += power;
        }
        power >>= 1;
    }
    let mut out = Vec::new();
    let mut last = partition.len() as i64 - 1 - (n & 1);
    while last >= 0 {
        out.push(partition.clone());
        let i = last as usize;
        if partition[i] == 2 {
            partition[i] = 1;
            partition.push(1);
            last -= 1;
            continue;
        }
        partition.push(1);
        partition[i] >>= 1;
        let mut x = partition[i];
        partition[i + 1] = x;
        last += 1;
        while x > 1 {
            let len = partition.len() as i64;
            if x < len - last {
                // del partition[-x + 1:]
                partition.truncate((len - x + 1) as usize);
                last += 1;
                partition[last as usize] = x;
            } else {
                x >>= 1;
            }
        }
    }
    (out, partition)
}

/// `[[multiset[j] for j in part] for part in parts]` for an assignment of
/// each item to a part.
fn parts_of(v: &[Obj], nc: usize, q: &[usize]) -> Obj {
    let mut rv = vec![Vec::new(); nc];
    for (o, i) in v.iter().zip(q) {
        rv[*i].push(o.clone());
    }
    Obj::list(rv.into_iter().map(Obj::list).collect())
}

pub(super) fn multiset_partitions(multiset: &Obj, m: Option<i64>) -> Vec<Obj> {
    let mut out = Vec::new();
    // (`if m and m > n`)
    let more = |n: usize| m.is_some_and(|m| m != 0 && m > n as i64);
    let by_sets = |v: &[Obj], out: &mut Vec<Obj>| {
        set_partitions(v.len(), &mut |nc, q| {
            if m.is_none_or(|m| m == nc as i64) {
                out.push(parts_of(v, nc, q));
            }
        });
    };
    if let Obj::Int(_) = multiset {
        let n = small(multiset, "a number of items").max(0) as usize;
        if more(n) {
            return out;
        }
        let v: Vec<Obj> = (0..n as i64).map(int).collect();
        if m == Some(1) {
            return vec![Obj::list(vec![Obj::list(v)])];
        }
        by_sets(&v, &mut out);
        return out;
    }
    let seq = match multiset {
        Obj::Str(s) if s.chars().count() == 1 => Seq::new(&Obj::list(vec![multiset.clone()])),
        // (its slices would be ranges)
        Obj::PyRange(..) if m != Some(1) => {
            let v = crate::parsing::dispatch::iterate(multiset);
            if v.len() < 2 {
                not_ported("the partitions of a short range");
            }
            Seq::new(&Obj::list(v))
        }
        o => Seq::new(o),
    };
    let n = seq.len();
    if !has_variety(&seq.items) {
        if more(n) {
            return out;
        }
        if m == Some(1) {
            return vec![Obj::list(vec![seq.slice(0, n)])];
        }
        partitions(n as i64, m, None, &mut |size, p| {
            if m.is_some_and(|m| m != size) {
                return;
            }
            let mut p = p.clone();
            p.in_order();
            let mut rv = Vec::new();
            for (k, times) in p {
                for _ in 0..times {
                    rv.push(seq.slice(0, k as usize));
                }
            }
            out.push(Obj::list(rv));
        });
        return out;
    }
    let v = ordered(seq.items);
    if more(n) {
        return out;
    }
    if m == Some(1) {
        return vec![Obj::list(vec![Obj::list(v)])];
    }
    let (elements, multiplicities): (Vec<Obj>, Vec<i64>) = group(&v).into_iter().unzip();
    if elements.len() == v.len() {
        by_sets(&v, &mut out);
        return out;
    }
    let mut visit = |s: &enumerative::State| {
        let parts = s.parts().into_iter().map(|part| {
            Obj::list(
                part.into_iter()
                    .flat_map(|(c, n)| vec![elements[c].clone(); n as usize])
                    .collect(),
            )
        });
        out.push(Obj::list(parts.collect()));
    };
    let which = match m {
        Some(m) if m != 0 => enumerative::Which::Range(m - 1, m),
        _ => enumerative::Which::Taocp,
    };
    enumerative::visit(which, &multiplicities, &mut visit);
    out
}

/// `sequence_partitions(l, n)`, or `sequence_partitions_empty`.
fn sequence_partitions(l: &Seq, n: i64, empty: bool) -> Vec<Vec<Obj>> {
    let mut out = Vec::new();
    fn go(l: &Seq, from: usize, n: i64, empty: bool, head: &mut Vec<Obj>, out: &mut Vec<Vec<Obj>>) {
        let len = l.len();
        if empty && n < 1 {
            return;
        }
        if n == 1 && (empty || from < len) {
            head.push(l.slice(from, len));
            out.push(head.clone());
            head.pop();
            return;
        }
        let range = if empty { from..len + 1 } else { from + 1..len };
        for i in range {
            head.push(l.slice(from, i));
            go(l, i, n - 1, empty, head, out);
            head.pop();
        }
    }
    go(l, 0, n, empty, &mut vec![], &mut out);
    out
}

pub(crate) fn kbins(l: &Obj, k: i64, ordered: Option<i64>) -> Vec<Obj> {
    let lists = |v: Vec<Vec<Obj>>| v.into_iter().map(Obj::list).collect::<Vec<_>>();
    match ordered {
        None => lists(sequence_partitions(&Seq::new(l), k, false)),
        Some(11) => multiset_permutations(l, None)
            .into_iter()
            .flat_map(|pl| lists(sequence_partitions(&Seq::new(&Obj::list(pl)), k, false)))
            .collect(),
        Some(0) => multiset_partitions(l, Some(k)),
        Some(10) => multiset_partitions(l, Some(k))
            .into_iter()
            .flat_map(|p| {
                let p = items(&p);
                lists(permutations(&p, p.len()))
            })
            .collect(),
        Some(1) => {
            let mut out = Vec::new();
            partitions(len(l) as i64, Some(k), None, &mut |kgot, p| {
                if kgot != k {
                    return;
                }
                let mut p = p.clone();
                p.in_order();
                for li in multiset_permutations(l, None) {
                    let mut rv = Vec::new();
                    let mut i = 0;
                    for (size, times) in &p {
                        for _ in 0..*times {
                            let j = i + *size as usize;
                            rv.push(Obj::list(li[i..j].to_vec()));
                            i = j;
                        }
                    }
                    out.push(Obj::list(rv));
                }
            });
            out
        }
        Some(_) => value_error("ordered must be one of 00, 01, 10 or 11"),
    }
}

// ---------------------------------------------------------------------------
// permutations of special kinds

/// `generate_bell(n)`.
fn generate_bell(n: i64) -> Vec<Vec<i64>> {
    if n < 1 {
        value_error("n must be a positive integer");
    }
    if n <= 3 {
        let table: &[&[i64]] = match n {
            1 => &[&[0]],
            2 => &[&[0, 1], &[1, 0]],
            _ => &[
                &[0, 1, 2],
                &[0, 2, 1],
                &[2, 0, 1],
                &[2, 1, 0],
                &[1, 2, 0],
                &[1, 0, 2],
            ],
        };
        return table.iter().map(|p| p.to_vec()).collect();
    }
    let n = n as usize;
    rsympy_num::limit::room_of::<i64>(n);
    let mut op = vec![-1i64; n];
    op[0] = 0;
    let mut l: Vec<i64> = (0..n as i64).collect();
    let mut out = Vec::new();
    loop {
        rsympy_num::limit::check();
        out.push(l.clone());
        // the largest item that moves
        let mut big: Option<usize> = None;
        for i in 0..n {
            if op[i] != 0 && big.is_none_or(|b| l[i] > l[b]) {
                big = Some(i);
            }
        }
        let Some(i) = big else {
            return out;
        };
        let j = (i as i64 + op[i]) as usize;
        l.swap(i, j);
        op.swap(i, j);
        if j == 0 || j == n - 1 || l[(j as i64 + op[j]) as usize] > l[j] {
            op[j] = 0;
        }
        for i in 0..j {
            if l[i] > l[j] {
                op[i] = 1;
            }
        }
        for i in j + 1..n {
            if l[i] > l[j] {
                op[i] = -1;
            }
        }
    }
}

/// `_set_derangements(s)`.
fn set_derangements(s: &[Obj]) -> Vec<Vec<Obj>> {
    let pick = |v: &[usize]| v.iter().map(|i| s[*i].clone()).collect::<Vec<_>>();
    match s.len() {
        0 | 1 => vec![],
        2 => vec![pick(&[1, 0])],
        3 => vec![pick(&[1, 2, 0]), pick(&[2, 0, 1])],
        n => permutations(s, n)
            .into_iter()
            .filter(|p| !p.iter().zip(s).any(|(i, j)| py_eq(i, j)))
            .collect(),
    }
}

/// The items of `multiset_derangements(s)`. An iterator is used up by the
/// first look at it, which leads to one error or the other.
fn derangements_source(s: &Obj) -> Vec<Obj> {
    let v = items(s);
    if let Obj::Iter(_) = s {
        if v.is_empty() || !v.iter().all(hashable) {
            value_error("max() iterable argument is empty");
        }
        len(s);
    }
    v
}

fn multiset_derangements(s: &[Obj]) -> Vec<Vec<Obj>> {
    if !s.iter().all(hashable) {
        // number the items, and derange the numbers
        let key = ordered(uniq(&Obj::list(s.to_vec()), None).collect());
        let h: Vec<Obj> = s
            .iter()
            .map(|si| int(key.iter().position(|k| py_eq(k, si)).expect("an item") as i64))
            .collect();
        return multiset_derangements(&h)
            .into_iter()
            .map(|p| {
                p.iter()
                    .map(|j| key[small(j, "a number") as usize].clone())
                    .collect()
            })
            .collect();
    }
    let ms = multiset(s);
    let Some(mx) = ms.iter().map(|(_, n)| *n).max() else {
        value_error("max() iterable argument is empty");
    };
    let mx = mx as usize;
    let n = s.len();
    if mx * 2 > n {
        return vec![];
    }
    if ms.len() == n {
        return set_derangements(s);
    }
    let big = &ms
        .iter()
        .find(|(_, c)| *c as usize == mx)
        .expect("the maximum")
        .0;
    let (in_big, not_big): (Vec<usize>, Vec<usize>) = (0..n).partition(|i| py_eq(&s[*i], big));
    let mut rv: Vec<Option<Obj>> = vec![None; n];
    let mut out = Vec::new();
    let done = |rv: &[Option<Obj>]| -> Vec<Obj> {
        rv.iter()
            .map(|o| o.clone().expect("every place is filled"))
            .collect()
    };
    if 2 * mx == n {
        for &i in &not_big {
            rv[i] = Some(big.clone());
        }
        let rest: Vec<Obj> = not_big.iter().map(|i| s[*i].clone()).collect();
        for p in multiset_permutations(&Obj::list(rest), None) {
            for (i, pi) in in_big.iter().zip(p) {
                rv[*i] = Some(pi);
            }
            out.push(done(&rv));
        }
        return out;
    }
    if n - 2 * mx == 1 && ms.len() == n - mx + 1 {
        for (i, &i1) in not_big.iter().enumerate() {
            let mut ifill = not_big.clone();
            ifill.remove(i);
            for &j in &ifill {
                rv[j] = Some(big.clone());
            }
            let rest: Vec<Obj> = ifill.iter().map(|j| s[*j].clone()).collect();
            for p in permutations(&rest, rest.len()) {
                rv[i1] = Some(s[i1].clone());
                for (j, pi) in in_big.iter().zip(p) {
                    rv[*j] = Some(pi);
                }
                let mut k = i1;
                for &j in &in_big {
                    rv.swap(j, k);
                    out.push(done(&rv));
                    k = j;
                }
            }
        }
        return out;
    }

    // take = sorted(ms.items(), key=lambda x: (x[1], x[0]))
    let mut take = ms.clone();
    compare::py_sort_by(&mut take, |a, b| {
        a.1 < b.1 || a.1 == b.1 && !py_eq(&a.0, &b.0) && lt(&a.0, &b.0)
    });
    struct State<'a> {
        s: &'a [Obj],
        take: Vec<(Obj, i64)>,
        rv: Vec<Option<Obj>>,
        out: Vec<Vec<Obj>>,
    }
    impl State<'_> {
        fn fill(&mut self, places: &[usize], v: Option<&Obj>) {
            for i in places {
                self.rv[*i] = v.cloned();
            }
        }

        fn go(&mut self, j: usize) {
            if j == 1 {
                return self.finish();
            }
            let (m, mx) = self.take[j].clone();
            let open: Vec<usize> = (0..self.s.len())
                .filter(|i| self.rv[*i].is_none() && !py_eq(&self.s[*i], &m))
                .collect();
            for i in combinations(&open, mx as usize, false) {
                self.fill(&i, Some(&m));
                self.go(j - 1);
                self.fill(&i, None);
            }
        }

        fn finish(&mut self) {
            let (a, a_ct) = self.take[1].clone();
            let (b, b_ct) = self.take[0].clone();
            let (mut forced_a, mut forced_b, mut open_free) = (vec![], vec![], vec![]);
            for i in 0..self.s.len() {
                if self.rv[i].is_none() {
                    if py_eq(&self.s[i], &a) {
                        forced_b.push(i);
                    } else if py_eq(&self.s[i], &b) {
                        forced_a.push(i);
                    } else {
                        open_free.push(i);
                    }
                }
            }
            let (a_ct, b_ct) = (a_ct as usize, b_ct as usize);
            if forced_a.len() > a_ct || forced_b.len() > b_ct {
                return;
            }
            self.fill(&forced_a, Some(&a));
            self.fill(&forced_b, Some(&b));
            for a_place in combinations(&open_free, a_ct - forced_a.len(), false) {
                self.fill(&a_place, Some(&a));
                for i in &open_free {
                    if self.rv[*i].is_none() {
                        self.rv[*i] = Some(b.clone());
                    }
                }
                self.out.push(
                    self.rv
                        .iter()
                        .map(|o| o.clone().expect("every place is filled"))
                        .collect(),
                );
                self.fill(&open_free, None);
            }
            self.fill(&forced_a, None);
            self.fill(&forced_b, None);
        }
    }
    let last = take.len() - 1;
    let mut st = State {
        s,
        take,
        rv: vec![None; n],
        out,
    };
    st.go(last);
    st.out
}

/// `necklaces(n, k, free)`.
fn necklaces(n: i64, k: i64, free: bool) -> Vec<Vec<i64>> {
    let mut out = Vec::new();
    if k == 0 && n > 0 {
        return out;
    }
    let n = n.max(0) as usize;
    rsympy_num::limit::room_of::<i64>(n);
    let mut a = vec![0i64; n];
    out.push(a.clone());
    if n == 0 {
        return out;
    }
    loop {
        rsympy_num::limit::tick();
        let mut i = n - 1;
        while a[i] == k - 1 {
            if i == 0 {
                return out;
            }
            i -= 1;
        }
        a[i] += 1;
        for j in 0..n - i - 1 {
            a[j + i + 1] = a[j];
        }
        // no `a[j::-1] + a[-1:j:-1]` is smaller
        let least = || {
            (0..n - 1).all(|j| {
                let turned = a[..=j].iter().rev().chain(a[j + 1..].iter().rev());
                a.iter().le(turned)
            })
        };
        if n.is_multiple_of(i + 1) && (!free || least()) {
            out.push(a.clone());
        }
    }
}

/// `generate_oriented_forest(n)`.
fn generate_oriented_forest(n: usize) -> Vec<Vec<i64>> {
    rsympy_num::limit::room_of::<i64>(n);
    let mut p: Vec<i64> = (-1..n as i64).collect();
    let mut out = Vec::new();
    loop {
        if n > 1 << 12 {
            rsympy_num::limit::check();
        }
        rsympy_num::limit::tick();
        out.push(p[1..].to_vec());
        if p[n] > 0 {
            p[n] = p[p[n] as usize];
            continue;
        }
        let Some(at) = (1..n).rev().find(|i| p[*i] != 0) else {
            return out;
        };
        let target = p[at] - 1;
        // (the loop's variable keeps its last value, 1, when none matches)
        let q = (1..at).rev().find(|q| p[*q] == target).unwrap_or(1);
        let offset = at - q;
        for i in at..=n {
            p[i] = p[i - offset];
        }
    }
}

/// `permute_signs(t)`.
fn permute_signs(t: &[Obj]) -> Vec<Vec<Obj>> {
    let zero = int(0);
    let n = t.iter().filter(|o| !py_eq(o, &zero)).count();
    product(&[int(1), int(-1)], n)
        .into_iter()
        .map(|mut signs| {
            t.iter()
                .map(|i| {
                    if i.truthy() {
                        let sign = signs.pop().expect("one for each nonzero item");
                        eval::binop(Kind::Mult, i, &sign)
                    } else {
                        i.clone()
                    }
                })
                .collect()
        })
        .collect()
}

/// `type(t)(v)`.
fn of_type(t: &Obj, v: Vec<Obj>) -> Obj {
    match t {
        Obj::Tuple(_) => Obj::tuple(v),
        Obj::List(_) => Obj::list(v),
        t => not_ported(format!("signs of a {}", type_name(t))),
    }
}

/// `numbered_symbols(prefix='x', cls=None, start=0, exclude=(), ...)`.
fn numbered_symbols(mut args: Args) -> Obj {
    let mut pos = std::mem::take(&mut args.pos).into_iter();
    let mut param = |name: &str| pos.next().or_else(|| args.take(name));
    let prefix = match param("prefix") {
        None => "x".to_string(),
        Some(Obj::Str(s)) => s.to_string(),
        Some(_) => not_ported("numbered_symbols with this prefix"),
    };
    let given = param("cls").unwrap_or(Obj::None);
    let start = param("start").map_or(Int::from(0), |s| as_int(&s, true));
    let exclude = match param("exclude") {
        None | Some(Obj::None) => vec![],
        Some(Obj::Set(s)) => s.to_vec(),
        Some(o) => items(&o),
    };
    let rest: Vec<Obj> = pos.collect();
    numbered(prefix, given, start, exclude, rest, args.kw)
}

/// `numbered_symbols(prefix, cls, start, exclude, *args, **assumptions)`.
pub(crate) fn numbered(
    prefix: String,
    cls: Obj,
    start: Int,
    exclude: Vec<Obj>,
    args: Vec<Obj>,
    kw: Vec<(String, Obj)>,
) -> Obj {
    // (the generator puts Symbol for `None` when it starts)
    let begun = match &cls {
        Obj::None => dispatch::object("sympy.core.symbol.Symbol", true),
        cls => cls.clone(),
    };
    let at = Rc::new(RefCell::new((cls, start)));
    let state = {
        let assumptions = kw.iter().map(|(k, v)| (Obj::str(k), v.clone()));
        let assumptions: Vec<_> = assumptions.collect();
        let (at, prefix) = (at.clone(), Obj::str(&prefix));
        let (exclude, args) = (exclude.clone(), args.clone());
        move || {
            let (cls, next) = at.borrow().clone();
            [
                prefix.clone(),
                cls,
                Obj::Int(next),
                Obj::set(exclude.clone()),
                Obj::tuple(args.clone()),
                Obj::dict(assumptions.clone()),
            ]
        }
    };
    let next = move || loop {
        let n = at.borrow().1.clone();
        let mut a = vec![Obj::str(&format!("{prefix}{n}"))];
        a.extend(args.iter().cloned());
        let s = eval::call(&begun, a, kw.clone());
        *at.borrow_mut() = (begun.clone(), &n + &Int::from(1));
        if !exclude.iter().any(|x| py_eq(x, &s)) {
            return Some(s);
        }
    };
    Obj::Iter(Rc::new(PyIter::numbered(std::iter::from_fn(next), state)))
}

// ---------------------------------------------------------------------------
// calls

/// `f(seqs...)` for `common_prefix` and `common_suffix`.
fn common(args: Args, suffix: bool) -> Obj {
    args.no_more_keywords();
    if !args.pos.iter().all(Obj::truthy) {
        return Obj::list(vec![]);
    }
    if let [one] = args.pos.as_slice() {
        return one.clone();
    }
    let seqs: Vec<Seq> = args.pos.iter().map(Seq::new).collect();
    let Some(shortest) = seqs.iter().map(Seq::len).min() else {
        value_error("min() iterable argument is empty");
    };
    let at = |s: &Seq, i: usize| {
        let i = if suffix { s.len() - 1 - i } else { i };
        s.items[i].clone()
    };
    let n = (0..shortest)
        .take_while(|i| {
            let first = at(&seqs[0], *i);
            seqs.iter().all(|s| py_eq(&at(s, *i), &first))
        })
        .count();
    let first = &seqs[0];
    match (suffix, n) {
        (true, 0) => Obj::list(vec![]),
        (true, n) => first.slice(first.len() - n, first.len()),
        (false, n) => first.slice(0, n),
    }
}

/// The functions with a `yield`: their parameters, and how many of them must
/// be given. (`uniq` and `numbered_symbols` make each item when it is asked
/// for.)
const GENERATORS: &[(&str, &[&str], usize)] = &[
    ("prefixes", &["seq"], 1),
    ("postfixes", &["seq"], 1),
    ("multiset_combinations", &["m", "n", "g"], 2),
    ("multiset_permutations", &["m", "size", "g"], 1),
    ("_set_partitions", &["n"], 1),
    ("multiset_partitions", &["multiset", "m"], 1),
    ("partitions", &["n", "m", "k", "size"], 1),
    ("ordered_partitions", &["n", "m", "sort"], 1),
    ("binary_partitions", &["n"], 1),
    ("generate_bell", &["n"], 1),
    ("generate_involutions", &["n"], 1),
    ("multiset_derangements", &["s"], 1),
    ("generate_derangements", &["s"], 1),
    ("necklaces", &["n", "k", "free"], 2),
    ("bracelets", &["n", "k"], 2),
    ("generate_oriented_forest", &["n"], 1),
    ("sequence_partitions", &["l", "n"], 2),
    ("sequence_partitions_empty", &["l", "n"], 2),
    ("kbins", &["l", "k", "ordered"], 2),
    ("permute_signs", &["t"], 1),
    ("rotations", &["s", "dir"], 1),
];

/// Whether Python can bind these arguments.
fn binds(args: &Args, names: &[&str], required: usize) -> bool {
    let given = args.pos.len();
    let by_name = |n: &&str| args.kw.iter().any(|(k, _)| k == n);
    given <= names.len()
        && !names[..given].iter().any(by_name)
        && (args.kw.iter()).all(|(k, _)| names.contains(&k.as_str()))
        && names[..required].iter().skip(given).all(by_name)
}

pub(super) fn call(name: &str, args: Args) -> Result<Obj, Args> {
    let generator = GENERATORS.iter().find(|g| g.0 == name);
    let Some((name, _, _)) = generator.filter(|(_, names, n)| binds(&args, names, *n)) else {
        return call_now(name, args);
    };
    // the body runs when the first item is asked for
    let mut args = Some(args);
    let mut running = None;
    Ok(Obj::iter(std::iter::from_fn(move || {
        if let Some(args) = args.take() {
            let made = call_now(name, args);
            running = Some(made.unwrap_or_else(|_| unreachable!("it is ported")));
        }
        match &running {
            Some(Obj::Iter(i)) => i.next(),
            _ => None,
        }
    })))
}

fn call_now(name: &str, mut args: Args) -> Result<Obj, Args> {
    let lists = |v: Vec<Vec<Obj>>| generator(v.into_iter().map(Obj::list).collect());
    let int_tuple = |v: Vec<i64>| Obj::tuple(v.into_iter().map(int).collect());
    let int_list = |v: Vec<i64>| Obj::list(v.into_iter().map(int).collect());
    Ok(match name {
        "capture" => {
            let [f] = args.bind(["func"], 1);
            Obj::str(&super::super::pyrun::capture(&f.expect("required")))
        }
        // (deprecated names for functions of the core)
        "ordered" | "default_sort_key" => {
            crate::ctx::warn_deprecated();
            let f = dispatch::object(&format!("sympy.core.sorting.{name}"), false);
            dispatch::call(&f, args.pos, args.kw)
        }
        "is_palindromic" => {
            let [s, i, j] = args.bind(["s", "i", "j"], 1);
            let s = Seq::new(&s.expect("required"));
            // slice(i, j).indices(len(s))
            let n = s.len() as i64;
            let bound = |v: Option<i64>, default: i64| match v {
                None => default,
                Some(v) if v < 0 => (v + n).max(0),
                Some(v) => v.min(n),
            };
            let i = bound(small_or_none(i, "an index"), 0);
            let j = bound(small_or_none(j, "an index"), n);
            let m = (j - i).div_euclid(2);
            Obj::Bool(
                (0..m).all(|k| py_eq(&s.items[(i + k) as usize], &s.items[(j - 1 - k) as usize])),
            )
        }
        "flatten" => {
            let [it, levels, cls] = args.bind(["iterable", "levels", "cls"], 1);
            let it = it.expect("required");
            let levels = small_or_none(levels, "a number of levels");
            if levels == Some(0) {
                return Ok(it);
            }
            let cls = cls.filter(|c| !matches!(c, Obj::None));
            Obj::list(flatten(items(&it), levels, cls.as_ref()))
        }
        "unflatten" => {
            let [it, n] = args.bind(["iter", "n"], 1);
            let v = Seq::new(&it.expect("required"));
            let n = n.map_or(2, |n| small(&n, "a size"));
            if n < 1 || v.len() as i64 % n != 0 {
                value_error(format!("iter length is not a multiple of {n}"));
            }
            Obj::list(
                v.items
                    .chunks(n as usize)
                    .map(|c| Obj::tuple(c.to_vec()))
                    .collect(),
            )
        }
        "reshape" => {
            let [seq, how] = args.bind(["seq", "how"], 2);
            reshape(&Seq::new(&seq.expect("required")), &how.expect("required"))
        }
        "group" => {
            let [seq, multiple] = args.bind(["seq", "multiple"], 1);
            let v = items(&seq.expect("required"));
            let groups = group(&v);
            if multiple.is_none_or(|m| m.truthy()) {
                let mut rest = v.into_iter();
                Obj::list(
                    groups
                        .into_iter()
                        .map(|(_, n)| Obj::list(rest.by_ref().take(n as usize).collect()))
                        .collect(),
                )
            } else {
                Obj::list(
                    groups
                        .into_iter()
                        .map(|(k, n)| Obj::tuple(vec![k, int(n)]))
                        .collect(),
                )
            }
        }
        "iproduct" => {
            args.no_more_keywords();
            // sets may be infinite
            let sets: Option<Vec<crate::Expr>> = args
                .pos
                .iter()
                .map(|a| match a {
                    Obj::Expr(e)
                        if e.is_a(Tag::Set) && !e.is_cls(crate::generated::ClassId::ProductSet) =>
                    {
                        Some(e.clone())
                    }
                    _ => None,
                })
                .collect();
            if let Some(sets) = sets.filter(|s| !s.is_empty()) {
                let tuples = crate::sets::iter::iproduct(sets)
                    .map(|t| Obj::tuple(t.into_iter().map(Obj::Expr).collect()));
                return Ok(Obj::Iter(Rc::new(PyIter::new(tuples))));
            }
            fn pairs(a: &[Obj], b: &[Vec<Obj>]) -> Vec<Vec<Obj>> {
                // along the diagonals, as _iproduct2 goes
                let mut out = Vec::new();
                for n in 0..a.len() + b.len() {
                    for m in 0..=n {
                        if let (Some(x), Some(y)) = (a.get(n - m), b.get(m)) {
                            let mut t = vec![x.clone()];
                            t.extend(y.iter().cloned());
                            out.push(t);
                        }
                    }
                }
                out
            }
            let mut out: Option<Vec<Vec<Obj>>> = None;
            for a in args.pos.iter().rev() {
                let a = items(a);
                out = Some(match out {
                    None => a.into_iter().map(|x| vec![x]).collect(),
                    Some(rest) => pairs(&a, &rest),
                });
            }
            let out = out.unwrap_or_else(|| vec![vec![]]);
            generator(out.into_iter().map(Obj::tuple).collect())
        }
        "multiset" => {
            let [seq] = args.bind(["seq"], 1);
            let v = multiset(&items(&seq.expect("required")));
            dict(v.into_iter().map(|(k, n)| (k, int(n))).collect())
        }
        "ibin" => {
            let [n, bits, text] = args.bind(["n", "bits", "str"], 1);
            let n = n.expect("required");
            if lt(&n, &int(0)) {
                value_error("negative numbers are not allowed");
            }
            let n = as_int(&n, true);
            let Some(v) = n.as_u64() else {
                not_ported("ibin of a large number");
            };
            let width = if v == 0 { 0 } else { v.ilog2() as i64 + 1 };
            let bits = match bits {
                None | Some(Obj::None) => 0,
                Some(b) => {
                    match crate::error::catch_kind(ErrorKind::ValueError, || as_int(&b, true)) {
                        None => {
                            let n = small(&Obj::Int(n), "a number of bits") as usize;
                            let all = product(&[int(0), int(1)], n);
                            let as_text = |v: Vec<Obj>| {
                                let bit = |o: &Obj| if o.truthy() { '1' } else { '0' };
                                Obj::str(&v.iter().map(bit).collect::<String>())
                            };
                            let text = text.is_some_and(|t| t.truthy());
                            let all = all.into_iter();
                            // (`"0"` for no bits: bin(0) has one)
                            if text && n == 0 {
                                return Ok(generator(vec![Obj::str("0")]));
                            }
                            return Ok(generator(if text {
                                all.map(as_text).collect()
                            } else {
                                all.map(Obj::tuple).collect()
                            }));
                        }
                        Some(b) => {
                            let b = small(&Obj::Int(b), "a number of bits");
                            if width > b {
                                value_error(format!("`bits` must be >= {width}"));
                            }
                            b
                        }
                    }
                }
            };
            let s = format!("{v:b}");
            let s = "0".repeat((bits - s.len() as i64).max(0) as usize) + &s;
            if text.is_some_and(|t| t.truthy()) {
                Obj::str(&s)
            } else {
                Obj::list(s.chars().map(|c| int(i64::from(c == '1'))).collect())
            }
        }
        "variations" => {
            let [seq, n, repetition] = args.bind(["seq", "n", "repetition"], 2);
            let v = items(&seq.expect("required"));
            let n = small(&n.expect("required"), "a size");
            if n < 0 {
                value_error("r must be non-negative");
            }
            let v = if repetition.is_some_and(|r| r.truthy()) {
                product(&v, n as usize)
            } else {
                permutations(&v, n as usize)
            };
            generator(v.into_iter().map(Obj::tuple).collect())
        }
        "subsets" => {
            let [seq, k, repetition] = args.bind(["seq", "k", "repetition"], 1);
            let seq = seq.expect("required");
            if matches!(&seq, Obj::Set(v) | Obj::FrozenSet(v) if v.len() > 1) {
                crate::error::needs_set_order(
                    "the subsets of a set, in the order of its hash table",
                );
            }
            if matches!(k, None | Some(Obj::None)) {
                len(&seq); // (a TypeError for an iterator)
            }
            let v = items(&seq);
            let repeat = repetition.is_some_and(|r| r.truthy());
            let sizes = match small_or_none(k, "a size") {
                None => 0..=v.len(),
                Some(k) if k < 0 => value_error("r must be non-negative"),
                Some(k) => k as usize..=k as usize,
            };
            generator(
                sizes
                    .flat_map(|k| combinations(&v, k, repeat))
                    .map(Obj::tuple)
                    .collect(),
            )
        }
        "filter_symbols" => {
            let [it, exclude] = args.bind(["iterator", "exclude"], 2);
            let exclude = match exclude.expect("required") {
                Obj::Set(s) => s.to_vec(),
                o => items(&o),
            };
            let keep = move |s: &Obj| !exclude.iter().any(|x| py_eq(x, s));
            match it.expect("required") {
                Obj::Iter(it) => Obj::Iter(Rc::new(PyIter::new(std::iter::from_fn(move || {
                    loop {
                        let s = it.next()?;
                        if keep(&s) {
                            return Some(s);
                        }
                    }
                })))),
                o => generator(items(&o).into_iter().filter(keep).collect()),
            }
        }
        "numbered_symbols" => numbered_symbols(args),
        "sift" => {
            let [seq, key, binary] = args.bind(["seq", "keyfunc", "binary"], 2);
            let v = items(&seq.expect("required"));
            let key = key.expect("required");
            let of = |o: &Obj| eval::call(&key, vec![o.clone()], vec![]);
            if binary.is_some_and(|b| b.truthy()) {
                let (mut t, mut f) = (vec![], vec![]);
                for o in v {
                    match eval::index(&of(&o)).and_then(|i| i.as_i64()) {
                        Some(1 | -1) => t.push(o),
                        Some(0 | -2) => f.push(o),
                        _ => value_error("keyfunc gave non-binary output"),
                    }
                }
                Obj::tuple(vec![Obj::list(t), Obj::list(f)])
            } else {
                let mut m: Vec<(Obj, Vec<Obj>)> = Vec::new();
                for o in v {
                    let k = of(&o);
                    eval::check_hashable(&k);
                    match m.iter_mut().find(|(x, _)| py_eq(x, &k)) {
                        Some((_, l)) => l.push(o),
                        None => m.push((k, vec![o])),
                    }
                }
                Obj::Inst(Instance::new(
                    "collections.defaultdict",
                    dict(m.into_iter().map(|(k, l)| (k, Obj::list(l))).collect()),
                    vec![("default_factory", dispatch::object("builtins.list", true))],
                ))
            }
        }
        "take" => {
            let [it, n] = args.bind(["iter", "n"], 2);
            let n = small(&n.expect("required"), "a number of items").max(0) as usize;
            Obj::list(match it.expect("required") {
                Obj::Iter(it) => (0..n).map_while(|_| it.next()).collect(),
                o => items(&o).into_iter().take(n).collect(),
            })
        }
        "dict_merge" => {
            args.no_more_keywords();
            let mut out: Vec<(Obj, Obj)> = Vec::new();
            for d in &args.pos {
                let Obj::Dict(d) = d else {
                    // (a TypeError for what is not iterable)
                    items(d);
                    not_ported("dict_merge of other than dicts");
                };
                for (k, v) in d.borrow().iter() {
                    match out.iter_mut().find(|(x, _)| py_eq(x, k)) {
                        Some(e) => e.1 = v.clone(),
                        None => out.push((k.clone(), v.clone())),
                    }
                }
            }
            dict(out)
        }
        "common_prefix" => common(args, false),
        "common_suffix" => common(args, true),
        "prefixes" | "postfixes" => {
            let [seq] = args.bind(["seq"], 1);
            let s = Seq::new(&seq.expect("required"));
            let n = s.len();
            generator(
                (0..n)
                    .map(|i| {
                        if name == "prefixes" {
                            s.slice(0, i + 1)
                        } else {
                            s.slice(n - i - 1, n)
                        }
                    })
                    .collect(),
            )
        }
        "topological_sort" => {
            let [g, key] = args.bind(["graph", "key"], 1);
            let key = key.filter(|k| !matches!(k, Obj::None));
            Obj::list(topological_sort(&g.expect("required"), key))
        }
        "strongly_connected_components" => {
            let [g] = args.bind(["G"], 1);
            components(&g.expect("required"), false)
        }
        "connected_components" => {
            let [g] = args.bind(["G"], 1);
            components(&g.expect("required"), true)
        }
        "rotate_left" | "rotate_right" => {
            let [x, y] = args.bind(["x", "y"], 2);
            let x = Seq::new(&x.expect("required"));
            let y = modulo(small(&y.expect("required"), "a shift"), x.len());
            rotated(
                &x,
                if name == "rotate_left" {
                    y
                } else {
                    x.len() - y
                },
            )
        }
        "least_rotation" => {
            let [x, key] = args.bind(["x", "key"], 1);
            let key = key.filter(|k| !matches!(k, Obj::None));
            let x = Seq::new(&x.expect("required"));
            no_range(&x);
            int(least_rotation(&x.items, &key) as i64)
        }
        "multiset_combinations" => {
            let [m, n, g] = args.bind(["m", "n", "g"], 2);
            if g.is_some_and(|g| !matches!(g, Obj::None)) {
                not_ported("multiset_combinations with g");
            }
            let n = small(&n.expect("required"), "a size");
            lists(multiset_combinations(&m.expect("required"), n))
        }
        "multiset_permutations" => {
            let [m, size, g] = args.bind(["m", "size", "g"], 1);
            if g.is_some_and(|g| !matches!(g, Obj::None)) {
                not_ported("multiset_permutations with g");
            }
            let size = small_or_none(size, "a size");
            lists(multiset_permutations(&m.expect("required"), size))
        }
        "_partition" => {
            let [seq, vector, m] = args.bind(["seq", "vector", "m"], 2);
            let seq = Seq::new(&seq.expect("required"));
            let (vector, m) = match (vector.expect("required"), m) {
                (v, None | Some(Obj::None)) => (v, None),
                (Obj::Int(n), Some(v)) => (v, Some(Obj::Int(n))),
                (v, m) => (v, m),
            };
            let vector: Vec<i64> = items(&vector).iter().map(|v| small(v, "a part")).collect();
            let m = match m {
                Some(m) => small(&m, "a number of parts"),
                None => vector.iter().max().map_or_else(
                    || value_error("max() iterable argument is empty"),
                    |m| m + 1,
                ),
            };
            let mut p = vec![Vec::new(); m.max(0) as usize];
            for (i, v) in vector.iter().enumerate() {
                let v = if *v < 0 { v + m } else { *v };
                match (p.get_mut(v as usize), seq.items.get(i)) {
                    (Some(part), Some(o)) => part.push(o.clone()),
                    _ => raise(ErrorKind::IndexError, "list index out of range"),
                }
            }
            Obj::list(p.into_iter().map(Obj::list).collect())
        }
        "_set_partitions" => {
            let [n] = args.bind(["n"], 1);
            let n = small(&n.expect("required"), "a number of items").max(0);
            let mut out = Vec::new();
            let mut counts = Vec::new();
            // (after the last one q stays as it is)
            let mut last = Vec::new();
            let r = crate::error::catch(|| {
                set_partitions(n as usize, &mut |nc, q| {
                    counts.push(int(nc as i64));
                    last = q.iter().map(|i| int(*i as i64)).collect::<Vec<_>>();
                    out.push((0, last.clone()));
                });
            });
            let q = changing(out, vec![last]);
            let mut counts = counts.into_iter();
            let mut error = r.err();
            Obj::iter(std::iter::from_fn(move || match counts.next() {
                Some(nc) => Some(Obj::tuple(vec![nc, dispatch::next(&q)?])),
                None => match error.take() {
                    Some(e) => crate::error::reraise(e),
                    None => None,
                },
            }))
        }
        "multiset_partitions" => {
            let [ms, m] = args.bind(["multiset", "m"], 1);
            let m = small_or_none(m, "a number of parts");
            let ms = match ms.expect("required") {
                // (a slice of a range would be one, the parts are lists)
                o @ Obj::PyRange(..) if m != Some(1) => {
                    let v = items(&o);
                    if v.len() == 1 && m.is_none_or(|m| m == 0) {
                        // (`x*k`, x the range)
                        type_error("unsupported operand type(s) for *: 'range' and 'int'");
                    }
                    Obj::list(v)
                }
                o => o,
            };
            generator(multiset_partitions(&ms, m))
        }
        "partitions" => {
            let [n, m, k, size] = args.bind(["n", "m", "k", "size"], 1);
            let size = size.is_some_and(|s| s.truthy());
            let mut out = Vec::new();
            partitions(
                small(&n.expect("required"), "a number"),
                small_or_none(m, "a number of parts"),
                small_or_none(k, "a largest part"),
                &mut |parts, ms| {
                    let d = dict(ms.iter().map(|(k, n)| (int(*k), int(*n))).collect());
                    out.push(if size {
                        Obj::tuple(vec![int(parts), d])
                    } else {
                        d
                    });
                },
            );
            generator(out)
        }
        "ordered_partitions" => {
            let [n, m, sort] = args.bind(["n", "m", "sort"], 1);
            let n = small(&n.expect("required"), "a number");
            let m = small_or_none(m, "a number of parts");
            let sort = sort.is_none_or(|s| s.truthy());
            let ints = |p: Vec<i64>| p.into_iter().map(int).collect::<Vec<_>>();
            match m {
                // `a`, one list for each smallest part b
                Some(m) if m > 1 && n >= 1 && n != m => {
                    let (mut out, mut ends) = (Vec::new(), Vec::new());
                    ordered_partitions(n, Some(m), sort, &mut |b, p| {
                        while ends.len() < b as usize {
                            ends.push(ints(vec![ends.len() as i64 + 1; m as usize]));
                        }
                        out.push((b as usize - 1, ints(p)));
                    });
                    changing(out, ends)
                }
                _ => {
                    let mut out = Vec::new();
                    ordered_partitions(n, m, sort, &mut |_, p| out.push(int_list(p)));
                    generator(out)
                }
            }
        }
        "binary_partitions" => {
            let [n] = args.bind(["n"], 1);
            let n = small(&n.expect("required"), "a number");
            let ints = |p: Vec<i64>| p.into_iter().map(int).collect::<Vec<_>>();
            let (steps, end) = binary_partitions(n);
            let steps = steps.into_iter().map(|p| (0, ints(p)));
            // (the last one is a list of its own)
            let ones = vec![int(1); n as usize];
            changing(
                steps.chain([(1, ones.clone())]).collect(),
                vec![ints(end), ones],
            )
        }
        "random_derangement" => {
            let [t, choice, strict] = args.bind(["t", "choice", "strict"], 1);
            let t = t.expect("required");
            let choice = choice.filter(|c| !matches!(c, Obj::None));
            let seq = Seq::new(&t);
            let strict = strict.is_none_or(|s| s.truthy());
            let rv = random_derangement(&seq, choice.as_ref(), strict);
            // (only a derangement that leaves items in place is made a str)
            let stays = multiset(&seq.items)
                .iter()
                .any(|(_, c)| 2 * *c as usize > seq.len());
            if stays {
                seq.make_str(rv)
            } else {
                Obj::list(rv)
            }
        }
        "has_dups" => {
            let [seq] = args.bind(["seq"], 1);
            Obj::Bool(has_dups(&seq.expect("required")))
        }
        "has_variety" => {
            let [seq] = args.bind(["seq"], 1);
            Obj::Bool(has_variety(&items(&seq.expect("required"))))
        }
        "uniq" => {
            let [seq, result] = args.bind(["seq", "result"], 1);
            let seq = seq.expect("required");
            let mut found = None;
            Obj::iter(std::iter::from_fn(move || {
                let found = found.get_or_insert_with(|| uniq(&seq, result.clone()));
                found.next()
            }))
        }
        "generate_bell" => {
            let [n] = args.bind(["n"], 1);
            let n = small(
                &Obj::Int(as_int(&n.expect("required"), true)),
                "a number of items",
            );
            generator(generate_bell(n).into_iter().map(int_tuple).collect())
        }
        "generate_involutions" => {
            let [n] = args.bind(["n"], 1);
            let n = small(&n.expect("required"), "a number of items").max(0);
            let idx: Vec<Obj> = (0..n).map(int).collect();
            let involution = |p: &Vec<Obj>| {
                let at = |i: usize| small(&p[i], "an index") as usize;
                (0..p.len()).all(|i| at(at(i)) == i)
            };
            generator(
                permutations(&idx, idx.len())
                    .into_iter()
                    .filter(involution)
                    .map(Obj::tuple)
                    .collect(),
            )
        }
        "multiset_derangements" => {
            let [s] = args.bind(["s"], 1);
            let s = derangements_source(&s.expect("required"));
            let found = multiset_derangements(&s);
            // `rv`, one list that ends as `[None]*n`
            if s.iter().all(hashable) && multiset(&s).len() < s.len() {
                let steps = found.into_iter().map(|v| (0, v)).collect();
                changing(steps, vec![vec![Obj::None; s.len()]])
            } else {
                lists(found)
            }
        }
        "generate_derangements" => {
            let [s] = args.bind(["s"], 1);
            let s = s.expect("required");
            lists(if has_dups(&s) {
                multiset_derangements(&derangements_source(&s))
            } else {
                len(&s); // (a TypeError for an iterator)
                set_derangements(&items(&s))
            })
        }
        "necklaces" | "bracelets" => {
            let [n, k, free] = if name == "necklaces" {
                args.bind(["n", "k", "free"], 2)
            } else {
                let [n, k] = args.bind(["n", "k"], 2);
                [n, k, Some(Obj::Bool(true))]
            };
            let n = small(&n.expect("required"), "a length");
            let k = small(&k.expect("required"), "a number of colours");
            if n < 0 {
                return Ok(delayed(|out| {
                    out.push(Obj::tuple(vec![]));
                    raise(ErrorKind::IndexError, "list index out of range");
                }));
            }
            if k < 0 && n > 0 {
                not_ported("necklaces of a negative number of colours"); // (no end)
            }
            let v = necklaces(n, k, free.is_some_and(|f| f.truthy()));
            generator(v.into_iter().map(int_tuple).collect())
        }
        "generate_oriented_forest" => {
            let [n] = args.bind(["n"], 1);
            let n = small(&n.expect("required"), "a number of nodes");
            if n < 0 {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            generator(
                generate_oriented_forest(n as usize)
                    .into_iter()
                    .map(int_list)
                    .collect(),
            )
        }
        "minlex" => {
            let [seq, directed, key] = args.bind(["seq", "directed", "key"], 1);
            let directed = directed.is_none_or(|d| d.truthy());
            let key = key.filter(|k| !matches!(k, Obj::None));
            minlex(&seq.expect("required"), directed, key)
        }
        "runs" => {
            let [seq, op] = args.bind(["seq", "op"], 1);
            let grows = |a: &Obj, b: &Obj| match &op {
                None => eval::compare_op(Kind::Gt, a, b).truthy(),
                Some(f) => eval::call(f, vec![a.clone(), b.clone()], vec![]).truthy(),
            };
            let mut out: Vec<Vec<Obj>> = Vec::new();
            for o in items(&seq.expect("required")) {
                match out.last_mut() {
                    Some(run) if grows(&o, run.last().expect("not empty")) => run.push(o),
                    _ => out.push(vec![o]),
                }
            }
            Obj::list(out.into_iter().map(Obj::list).collect())
        }
        "sequence_partitions" | "sequence_partitions_empty" => {
            let [l, n] = args.bind(["l", "n"], 2);
            lists(sequence_partitions(
                &Seq::new(&l.expect("required")),
                small(&n.expect("required"), "a number of parts"),
                name.ends_with("empty"),
            ))
        }
        "kbins" => {
            let [l, k, ordered] = args.bind(["l", "k", "ordered"], 2);
            generator(kbins(
                &l.expect("required"),
                small(&k.expect("required"), "a number of bins"),
                small_or_none(ordered, "ordered"),
            ))
        }
        "permute_signs" => {
            let [t] = args.bind(["t"], 1);
            let t = t.expect("required");
            generator(
                permute_signs(&items(&t))
                    .into_iter()
                    .map(|v| of_type(&t, v))
                    .collect(),
            )
        }
        "signed_permutations" => {
            let [t] = args.bind(["t"], 1);
            let t = t.expect("required");
            generator(
                multiset_permutations(&t, None)
                    .iter()
                    .flat_map(|j| permute_signs(j))
                    .map(|v| of_type(&t, v))
                    .collect(),
            )
        }
        "rotations" => {
            let [s, dir] = args.bind(["s", "dir"], 1);
            let mut v = items(&s.expect("required"));
            let dir = modulo(dir.map_or(1, |d| small(&d, "a shift")), v.len());
            let mut out = Vec::new();
            for _ in 0..v.len() {
                out.push(Obj::list(v.clone()));
                v.rotate_left(dir);
            }
            generator(out)
        }
        "roundrobin" => {
            args.no_more_keywords();
            let mut its: Vec<_> = args.pos.iter().map(|o| items(o).into_iter()).collect();
            let mut out = Vec::new();
            while !its.is_empty() {
                its.retain_mut(|it| match it.next() {
                    Some(o) => {
                        out.push(o);
                        true
                    }
                    None => false,
                });
            }
            generator(out)
        }
        "iterable" => {
            let [i, exclude] = args.bind(["i", "exclude"], 1);
            let i = i.expect("required");
            match exclude {
                None => Obj::Bool(iterable(&i)),
                Some(Obj::None) => {
                    Obj::Bool(matches!(i, Obj::Str(_) | Obj::Dict(_)) || iterable(&i))
                }
                Some(c) => Obj::Bool(
                    (matches!(i, Obj::Str(_) | Obj::Dict(_)) || iterable(&i))
                        && !crate::parsing::routes::isinstance(&i, &c),
                ),
            }
        }
        "is_sequence" => {
            let [i, include] = args.bind(["i", "include"], 1);
            let i = i.expect("required");
            let has_getitem = match &i {
                Obj::Matrix(_) => true,
                Obj::Expr(e) if crate::matrices::expressions::is_matrix(e) => true,
                Obj::Expr(e) if eval::is_plain(e) => false,
                Obj::Iter(_) => false,
                o => crate::parsing::members::hasattr(o, "__getitem__")
                    .unwrap_or_else(|| not_ported(format!("is_sequence of a {}", type_name(o)))),
            };
            Obj::Bool(
                has_getitem && iterable(&i)
                    || include
                        .is_some_and(|c| c.truthy() && crate::parsing::routes::isinstance(&i, &c)),
            )
        }
        _ => return Err(args),
    })
}
