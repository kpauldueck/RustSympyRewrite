//! `sympy.multipledispatch.utils`.

use std::hash::Hash;

use crate::error::{ErrorKind, raise};
use crate::py::PyDict;

/// An item of a signature: a thing, or a tuple of them (a union type).
#[derive(Clone, Debug, PartialEq)]
pub enum Item<T> {
    One(T),
    Tuple(Vec<Item<T>>),
}

/// `expand_tuples(L)`: all ways to pick one item of each tuple. (Only of the
/// outer ones: a picked item can be a tuple again.)
pub fn expand_tuples<T: Clone>(l: &[Item<T>]) -> Vec<Vec<Item<T>>> {
    let Some((first, rest)) = l.split_first() else {
        return vec![vec![]];
    };
    let rest = expand_tuples(rest);
    let with = |item: &Item<T>, t: &Vec<Item<T>>| {
        let mut v = vec![item.clone()];
        v.extend(t.iter().cloned());
        v
    };
    match first {
        Item::One(_) => rest.iter().map(|t| with(first, t)).collect(),
        Item::Tuple(items) => (rest.iter())
            .flat_map(|t| items.iter().map(move |item| with(item, t)))
            .collect(),
    }
}

/// `_toposort(edges)`: Kahn's topological sort. `edges` says for each node
/// the ones that come after it, in the order Python would iterate over them.
pub fn toposort<T: Hash + Eq + Clone>(edges: &PyDict<T, Vec<T>>) -> Vec<T> {
    // (sets in SymPy, which it never iterates over)
    let mut incoming_edges: PyDict<T, PyDict<T, ()>> = reverse_dict(edges)
        .into_iter()
        .map(|(k, val)| (k, val.into_iter().map(|v| (v, ())).collect()))
        .collect();
    let mut s: PyDict<T, ()> = (edges.keys())
        .filter(|v| !incoming_edges.contains_key(v))
        .map(|v| (v.clone(), ()))
        .collect();
    let mut l = Vec::new();
    while let Some((n, ())) = s.popitem() {
        l.push(n.clone());
        for m in edges.get(&n).into_iter().flatten() {
            let incoming = incoming_edges.get_mut(m).expect("reverse_dict has it");
            if incoming.remove(&n).is_none() {
                raise(ErrorKind::AssertionError, "");
            }
            if incoming.is_empty() {
                s.insert(m.clone(), ());
            }
        }
    }
    let left = |v: &T| incoming_edges.get(v).is_some_and(|i| !i.is_empty());
    if edges.keys().any(left) {
        raise(ErrorKind::ValueError, "Input has cycles");
    }
    l
}

/// `reverse_dict(d)`.
pub fn reverse_dict<T: Hash + Eq + Clone>(d: &PyDict<T, Vec<T>>) -> PyDict<T, Vec<T>> {
    let mut result: PyDict<T, Vec<T>> = PyDict::new();
    for (key, vals) in d.iter() {
        for val in vals {
            (result.setdefault_with(val.clone(), Vec::new)).push(key.clone());
        }
    }
    result
}

/// `groupby(func, seq)`.
pub fn groupby<K: Hash + Eq + Clone, T>(
    func: impl Fn(&T) -> K,
    seq: impl IntoIterator<Item = T>,
) -> PyDict<K, Vec<T>> {
    let mut d: PyDict<K, Vec<T>> = PyDict::new();
    for item in seq {
        d.setdefault_with(func(&item), Vec::new).push(item);
    }
    d
}
