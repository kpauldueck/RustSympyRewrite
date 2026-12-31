//! `sympy.utilities`: functions on Python's own lists, strings, dicts and
//! ints, so they work on [`Obj`]s.
//!
//! Generators give an [`Obj::Iter`]. Where SymPy yields one list again and
//! again and changes it in between, every item here is a list of its own.

pub(crate) mod counting;
pub mod enumerative;
pub(crate) mod iterables;
pub(crate) use iterables::kbins;
mod decorators;
pub(super) mod misc;
pub(crate) mod partition_objects;
pub(super) use partition_objects::{OBJECTS, PART, TRAVERSER};
pub mod textwrap;

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::{HashMap, Int};

use crate::compare::{self, SortKey};
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::Tag;

use super::ast::Kind;
use super::dispatch;
use super::eval::{self, Args, py_eq, type_error, type_name};
use super::pyobj::{Obj, PyIter};

pub(super) use misc::{as_int, replaced};

/// Calls `sympy.utilities.<target>`.
pub(super) fn call(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("iterables.") {
        return iterables::call(name, args);
    }
    if let Some(name) = target.strip_prefix("source.") {
        return misc::source(name, args);
    }
    if let Some(name) = target.strip_prefix("misc.") {
        return misc::call(name, args);
    }
    if let "decorator.threaded_factory"
    | "decorator.threaded"
    | "decorator.xthreaded"
    | "decorator.conserve_mpmath_dps"
    | "timeutils.timed"
    | "memoization.recurrence_memo"
    | "memoization.assoc_recurrence_memo" = target
    {
        return decorators::call(target, args);
    }
    Err(args)
}

fn int(i: i64) -> Obj {
    Obj::Int(Int::from(i))
}

/// What a generator function yields.
pub(super) fn generator(items: Vec<Obj>) -> Obj {
    Obj::Iter(Rc::new(PyIter::new(items.into_iter())))
}

/// A generator function's result: `f` runs when the first item is asked
/// for, and an error comes after the items before it.
fn delayed(f: impl FnOnce(&mut Vec<Obj>) + 'static) -> Obj {
    let mut f = Some(f);
    let mut found = Vec::new().into_iter();
    let mut error = None;
    Obj::iter(std::iter::from_fn(move || {
        if let Some(f) = f.take() {
            let mut out = Vec::new();
            error = crate::error::catch(|| f(&mut out)).err();
            found = out.into_iter();
        }
        found.next().or_else(|| match error.take() {
            Some(e) => crate::error::reraise(e),
            None => None,
        })
    }))
}

/// What a generator yields that gives a list and goes on to change it: each
/// step is the number of the list and what it holds then; `ends` is what the
/// lists hold when the generator has left them. So `list(g)` has one list
/// many times, as in SymPy.
fn changing(steps: Vec<(usize, Vec<Obj>)>, ends: Vec<Vec<Obj>>) -> Obj {
    let lists: Vec<Obj> = ends.iter().map(|_| Obj::list(vec![])).collect();
    let mut steps = steps.into_iter();
    let mut ends = ends.into_iter().enumerate().peekable();
    Obj::iter(std::iter::from_fn(move || {
        let step = steps.next();
        let now = step.as_ref().map_or(usize::MAX, |s| s.0);
        while let Some((i, end)) = ends.next_if(|(i, _)| *i < now) {
            *lists[i].as_list().borrow_mut() = end;
        }
        let (i, items) = step?;
        *lists[i].as_list().borrow_mut() = items;
        Some(lists[i].clone())
    }))
}

/// `len(o)`.
fn len(o: &Obj) -> usize {
    match o {
        Obj::Str(s) => s.chars().count(),
        Obj::Tuple(t) => t.len(),
        Obj::List(l) => l.borrow().len(),
        Obj::Set(s) => s.len(),
        Obj::Dict(d) => d.borrow().len(),
        Obj::Expr(e) if e.is_cls(crate::ClassId::Tuple) => e.args().len(),
        Obj::Int(_) | Obj::Bool(_) | Obj::None | Obj::Float(_) | Obj::Iter(_) => {
            type_error(format!("object of type '{}' has no len()", type_name(o)))
        }
        Obj::PyRange(..) => eval::py_range_len(o),
        o => not_ported(format!("len() of a {}", type_name(o))),
    }
}

/// The items of `for x in o`.
pub(super) fn items(o: &Obj) -> Vec<Obj> {
    if let Obj::Int(_) | Obj::Bool(_) | Obj::None | Obj::Float(_) = o {
        type_error(format!("'{}' object is not iterable", type_name(o)));
    }
    dispatch::iterate(o)
}

/// A sequence that can be indexed and sliced: `str`, `list` or `tuple`.
#[derive(Clone)]
struct Seq {
    items: Vec<Obj>,
    kind: SeqKind,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SeqKind {
    Str,
    List,
    Tuple,
    /// `range(a, b, c)`: only its slices are ranges.
    Range(i64, i64, i64),
}

impl Seq {
    fn new(o: &Obj) -> Seq {
        let kind = match o {
            Obj::Str(_) => SeqKind::Str,
            Obj::List(_) => SeqKind::List,
            Obj::Tuple(_) => SeqKind::Tuple,
            Obj::PyRange(a, b, c) => SeqKind::Range(*a, *b, *c),
            // (an iterator has no len() either)
            Obj::Int(_) | Obj::Bool(_) | Obj::None | Obj::Float(_) | Obj::Iter(_) => {
                type_error(format!("'{}' object is not subscriptable", type_name(o)))
            }
            o => not_ported(format!("indexing a {}", type_name(o))),
        };
        Seq {
            items: items(o),
            kind,
        }
    }

    fn len(&self) -> usize {
        self.items.len()
    }

    /// The Python object of the same type with these items.
    fn make(&self, items: Vec<Obj>) -> Obj {
        match self.kind {
            SeqKind::List => Obj::list(items),
            SeqKind::Tuple => Obj::tuple(items),
            SeqKind::Range(..) => type_error("'list' object cannot be interpreted as an integer"),
            SeqKind::Str => {
                let mut text = String::new();
                for o in &items {
                    let Obj::Str(s) = o else {
                        unreachable!("a str has characters")
                    };
                    text.push_str(s);
                }
                Obj::str(&text)
            }
        }
    }

    /// `''.join(items)` if this is a `str`, else the list.
    fn make_str(&self, items: Vec<Obj>) -> Obj {
        match self.kind {
            SeqKind::Str => self.make(items),
            _ => Obj::list(items),
        }
    }

    /// `o[a:b]` for bounds in range.
    fn slice(&self, a: usize, b: usize) -> Obj {
        if let SeqKind::Range(from, _, step) = self.kind {
            let at = |i: usize| from + i as i64 * step;
            return Obj::PyRange(at(a), at(b), step);
        }
        self.make(self.items[a.min(b)..b].to_vec())
    }
}

/// `a < b`.
fn lt(a: &Obj, b: &Obj) -> bool {
    eval::compare_op(Kind::Lt, a, b).truthy()
}

/// Whether `hash(o)` works (`TypeError: unhashable type`).
fn hashable(o: &Obj) -> bool {
    crate::error::catch_kind(ErrorKind::TypeError, || eval::check_hashable(o)).is_some()
}

/// `default_sort_key(o)`.
pub(super) fn default_sort_key(o: &Obj) -> SortKey {
    use SortKey as K;
    let one = || match compare::default_sort_key(&crate::numbers::s::one(), None) {
        k @ K::Tuple(_) => k,
        _ => unreachable!("a sort key is a tuple"),
    };
    let with = |index: i64, args: K, name: &str| {
        K::tuple(vec![
            K::tuple(vec![K::Int(index), K::Int(0), K::Str(name.to_string())]),
            args,
            one(),
            K::Num(crate::numbers::s::one()),
        ])
    };
    let sequence = |v: Vec<K>, name: &str| {
        with(
            10,
            K::tuple(vec![K::Int(v.len() as i64), K::tuple(v)]),
            name,
        )
    };
    match o {
        Obj::Expr(e) => compare::default_sort_key(e, None),
        Obj::List(_) | Obj::Tuple(_) | Obj::PyRange(..) => sequence(
            items(o).iter().map(default_sort_key).collect(),
            &type_name(o),
        ),
        // (it is iterable, and no Basic)
        Obj::Matrix(m) => {
            let v = m.borrow().flat();
            let v = v.iter().map(|e| compare::default_sort_key(e, None));
            sequence(v.collect(), &type_name(o))
        }
        Obj::Set(_) | Obj::Dict(_) => {
            let v = match o {
                Obj::Set(v) => v.to_vec(),
                Obj::Dict(d) => d
                    .borrow()
                    .iter()
                    .map(|(k, v)| Obj::tuple(vec![k.clone(), v.clone()]))
                    .collect(),
                _ => unreachable!(),
            };
            let mut v: Vec<K> = v.iter().map(default_sort_key).collect();
            compare::py_sort_by(&mut v, compare::key_lt);
            sequence(v, &type_name(o))
        }
        Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) | Obj::Complex(..) => {
            compare::default_sort_key(&eval::sympify_strict(o), None)
        }
        Obj::Str(_) | Obj::None => {
            let text = match o {
                Obj::Str(s) => s.to_string(),
                _ => "None".to_string(),
            };
            with(
                0,
                K::tuple(vec![K::Int(1), K::tuple(vec![K::Str(text)])]),
                &type_name(o),
            )
        }
        o => not_ported(format!("default_sort_key of a {}", type_name(o))),
    }
}

/// `_nodes(o)`.
fn nodes(o: &Obj) -> f64 {
    match o {
        Obj::Expr(e) => compare::nodes(e),
        // iterable(o) excludes strings and dicts
        Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) => {
            let v = match o {
                Obj::Set(v) => v.to_vec(),
                o => items(o),
            };
            1.0 + v.iter().map(nodes).sum::<f64>()
        }
        Obj::Dict(d) => {
            1.0 + d
                .borrow()
                .iter()
                .map(|(k, v)| nodes(k) + nodes(v))
                .sum::<f64>()
        }
        _ => 1.0,
    }
}

/// Groups by a key, the groups sorted by it.
fn grouped<K>(
    seq: Vec<Obj>,
    f: impl Fn(&Obj) -> K,
    // equal for equal keys
    hash: impl Fn(&K) -> u64,
    eq: impl Fn(&K, &K) -> bool,
    lt: impl Fn(&K, &K) -> bool,
) -> Vec<Vec<Obj>> {
    let mut groups: Vec<(K, Vec<Obj>)> = Vec::new();
    let mut places: HashMap<u64, Vec<usize>> = HashMap::default();
    for a in seq {
        let k = f(&a);
        let places = places.entry(hash(&k)).or_default();
        match places.iter().find(|i| eq(&groups[**i].0, &k)) {
            Some(i) => groups[*i].1.push(a),
            None => {
                places.push(groups.len());
                groups.push((k, vec![a]));
            }
        }
    }
    compare::py_sort_by(&mut groups, |a, b| lt(&a.0, &b.0));
    groups.into_iter().map(|(_, v)| v).collect()
}

/// `list(ordered(seq))` for any Python objects.
pub(super) fn ordered(seq: Vec<Obj>) -> Vec<Obj> {
    if seq.len() < 2 {
        return seq;
    }
    let mut out = Vec::new();
    for group in grouped(seq, nodes, |n| n.to_bits(), |a, b| a == b, |a, b| a < b) {
        if group.len() > 1 {
            let groups = grouped(
                group,
                default_sort_key,
                compare::key_hash,
                compare::key_eq,
                compare::key_lt,
            );
            out.extend(groups.into_iter().flatten());
        } else {
            out.extend(group);
        }
    }
    out
}

/// `ordered(seq, keys, default, warn)`.
pub(super) fn ordered_with(seq: Obj, keys: Obj, default: bool, warn: bool) -> Obj {
    delayed(move |out| ordered_into(out, items(&seq), &keys, default, warn))
}

fn ordered_into(out: &mut Vec<Obj>, seq: Vec<Obj>, keys: &Obj, default: bool, warn: bool) {
    if !keys.truthy() {
        if !default {
            value_error("if default=False then keys must be provided");
        }
        return super::routes_core::ordered_into(out, seq, warn);
    }
    let (f, keys) = match keys {
        Obj::List(_) | Obj::Tuple(_) => {
            let mut keys = items(keys);
            (keys.remove(0), keys)
        }
        f => (f.clone(), vec![]),
    };
    let mut d: Vec<(Obj, Vec<Obj>)> = Vec::new();
    for a in seq {
        let k = eval::call(&f, vec![a.clone()], vec![]);
        eval::check_hashable(&k);
        match d.iter_mut().find(|(g, _)| py_eq(g, &k)) {
            Some((_, v)) => v.push(a),
            None => d.push((k, vec![a])),
        }
    }
    compare::py_sort_by(&mut d, |a, b| lt(&a.0, &b.0));
    for (_, value) in d {
        if value.len() == 1 {
            out.extend(value);
        } else if !keys.is_empty() || default {
            ordered_into(out, value, &Obj::list(keys.clone()), default, warn);
        } else {
            if warn {
                let u: Vec<Obj> = iterables::uniq(&Obj::list(value.clone()), None).collect();
                if u.len() > 1 {
                    value_error("not enough keys to break ties");
                }
            }
            out.extend(value);
        }
    }
}

/// `iterable(o)`, with the default exclude of strings and dicts.
pub(crate) fn iterable(o: &Obj) -> bool {
    match o {
        // (an mpf holds its tuple, and has no `__iter__`)
        o if super::core::mpnum::is_ours(o) => false,
        Obj::Inst(_) if let Some(v) = super::pyrun::iterable(o) => v,
        // a `Force` is a tuple
        Obj::Inst(i) if matches!(i.base(), Obj::Tuple(_) | Obj::List(_)) => true,
        Obj::Inst(i) if super::protocol::handles(o).is_some() => ["__iter__", "__getitem__"]
            .iter()
            .any(|n| i.class.lookup(n).is_some()),
        Obj::List(_)
        | Obj::Tuple(_)
        | Obj::Set(_)
        | Obj::Iter(_)
        | Obj::Bytes(_)
        | Obj::PyRange(..) => true,
        // (`__getitem__` makes an iterator)
        Obj::Matrix(_) => true,
        Obj::Expr(e) if crate::matrices::expressions::is_matrix(e) => true,
        Obj::Expr(e) => match e.info().name {
            // Set.__iter__ exists for these, and raises or not when called
            "Tuple" | "FiniteSet" | "Dict" | "EmptySet" => true,
            // (iter() of these gives a generator, whatever they are)
            "Integers" | "Naturals" | "Naturals0" | "Range" => true,
            _ if e.is_a(Tag::Set) => {
                match crate::parsing::members::hasattr(&Obj::Expr(e.clone()), "__iter__") {
                    Some(false) => false,
                    _ => not_ported(format!("iterable() of a {}", e.class_name())),
                }
            }
            _ if eval::is_plain(e) => false,
            "Indexed" | "Idx" | "AccumulationBounds" | "Order" | "Poly" | "PurePoly" => false,
            n => not_ported(format!("iterable() of a {n}")),
        },
        Obj::Entry(e) if e.kind != super::namespace::NsKind::Type => {
            not_ported(format!("iterable() of {}", e.target))
        }
        Obj::Inst(i) => {
            // (a dict is excluded)
            let has = |n: &str| i.class.lookup(n).is_some();
            !i.is("collections.defaultdict") && (has("__iter__") || has("__getitem__"))
        }
        _ => false,
    }
}

/// A fresh list object for an `Obj::Dict` of these pairs.
fn dict(pairs: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(pairs.into())))
}

/// A Python int that is small, as sizes and counts are.
fn small(o: &Obj, what: &str) -> i64 {
    match eval::index(o).and_then(|i| i.as_i64()) {
        Some(i) if i.unsigned_abs() < 1 << 31 => i,
        _ => not_ported(format!("{what} of this type or size")),
    }
}

/// An optional small int; `None` stays `None`.
fn small_or_none(o: Option<Obj>, what: &str) -> Option<i64> {
    match o {
        None | Some(Obj::None) => None,
        Some(o) => Some(small(&o, what)),
    }
}

fn value_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg)
}
