//! `sympy.core.containers`: the methods of `Tuple` and `Dict`.
//!
//! A `Dict` node's args are its items, `Tuple(key, value)`, in `ordered`
//! order (`Dict.args`). SymPy also keeps the dict it was made from, whose
//! order `keys()`, `values()` and `items()` follow: the attribute `_dict`,
//! which a node has only if that order is another.

use crate::compare::ordered;
use crate::construct::raw;
use crate::error::{ErrorKind, raise};
use crate::expr::{AttrValue, Expr};
use crate::generated::ClassId as C;
use crate::numbers::py_eq;
use crate::sets::range::slice_indices;

/// `Tuple(*args)`.
pub fn tuple(args: Vec<Expr>) -> Expr {
    raw(C::Tuple, args)
}

/// Python's sequence index: `i`, or `len + i` for a negative one.
fn index_of(len: usize, i: i64) -> Option<usize> {
    let i = if i < 0 { i + len as i64 } else { i };
    usize::try_from(i).ok().filter(|i| *i < len)
}

/// `self[i]`.
pub fn tuple_item(t: &Expr, i: i64) -> Expr {
    match index_of(t.args().len(), i) {
        Some(i) => t.arg(i).clone(),
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

/// `self[start:stop:step]`.
pub fn tuple_slice(t: &Expr, start: Option<i64>, stop: Option<i64>, step: Option<i64>) -> Expr {
    let (start, stop, step) = slice_indices(start, stop, step, t.args().len() as i64);
    let n = if step > 0 {
        (stop - start + step - 1).div_euclid(step)
    } else {
        (start - stop - step - 1).div_euclid(-step)
    };
    let at = |i: i64| t.arg((start + i * step) as usize).clone();
    tuple((0..n).map(at).collect())
}

/// `item in self`.
pub fn tuple_contains(t: &Expr, item: &Expr) -> bool {
    t.args().iter().any(|a| py_eq(a, item))
}

/// `self.tuple_count(value)`.
pub fn tuple_count(t: &Expr, value: &Expr) -> usize {
    t.args().iter().filter(|a| py_eq(a, value)).count()
}

/// `self.index(value, start, stop)`.
pub fn tuple_index(t: &Expr, value: &Expr, start: Option<i64>, stop: Option<i64>) -> usize {
    let len = t.args().len() as i64;
    let clip = |v: i64| {
        if v < 0 {
            (v + len).max(0) as usize
        } else {
            v.min(len) as usize
        }
    };
    if start.is_none() && stop.is_some() {
        raise(
            ErrorKind::TypeError,
            "slice indices must be integers or have an __index__ method",
        );
    }
    let (a, b) = (clip(start.unwrap_or(0)), clip(stop.unwrap_or(len)));
    match (a..b.max(a)).find(|i| py_eq(t.arg(*i), value)) {
        Some(i) => i,
        None => raise(ErrorKind::ValueError, "tuple.index(x): x not in tuple"),
    }
}

/// `self + other` for two Tuples.
pub fn tuple_add(a: &Expr, b: &Expr) -> Expr {
    tuple(a.args().iter().chain(b.args()).cloned().collect())
}

/// `self*other` and `other*self`: `other` must be an integer (`as_int`).
pub fn tuple_mul(t: &Expr, other: &Expr) -> Expr {
    let Some(n) = other.as_int() else {
        raise(
            ErrorKind::TypeError,
            format!(
                "Can't multiply sequence by non-integer of type '{}'",
                other.class_name()
            ),
        )
    };
    let n = if n.signum() <= 0 {
        0
    } else {
        n.as_u64()
            .and_then(|n| usize::try_from(n).ok())
            .unwrap_or_else(|| {
                raise(
                    ErrorKind::OverflowError,
                    "cannot fit 'int' into an index-sized integer",
                )
            })
    };
    rsympy_num::limit::room_of::<Expr>(t.args().len().saturating_mul(n));
    tuple(
        std::iter::repeat_n(t.args(), if t.args().is_empty() { 0 } else { n })
            .flatten()
            .cloned()
            .collect(),
    )
}

// ---------------------------------------------------------------------------
// Dict

/// `Dict((k1, v1), ...)`, each item an object with a length of two, or
/// `Dict(d)`.
pub fn dict(args: Vec<Expr>) -> Expr {
    let items: Vec<Expr> = if let [d] = args.as_slice()
        && d.is_cls(C::Dict)
    {
        let pairs = dict_items(d);
        pairs.into_iter().map(|(k, v)| tuple(vec![k, v])).collect()
    } else {
        let has_len = |a: &Expr| match a.cls() {
            C::Tuple | C::FiniteSet | C::ProductSet => a.args().len(),
            C::EmptySet => 0,
            _ => raise(
                ErrorKind::TypeError,
                format!("object of type '{}' has no len()", a.class_name()),
            ),
        };
        if args.iter().any(|a| has_len(a) != 2) {
            raise(
                ErrorKind::TypeError,
                "Pass Dict args as Dict((k1, v1), ...) or Dict({k1: v1, ...})",
            );
        }
        args.iter().map(|a| tuple(a.args().to_vec())).collect()
    };
    let sorted = ordered(items.clone());
    let insertion = pairs(&items);
    if pairs(&sorted) == insertion {
        return raw(C::Dict, sorted);
    }
    with_dict(sorted, insertion)
}

/// `{k: v for k, v in items}`.
fn pairs(items: &[Expr]) -> Vec<(Expr, Expr)> {
    let mut out: crate::py::PyDict<Expr, Expr> = crate::py::PyDict::new();
    for i in items {
        out.insert(i.arg(0).clone(), i.arg(1).clone());
    }
    out.iter().map(|(k, v)| (k.clone(), v.clone())).collect()
}

/// The `Dict` with these args and this `_dict`.
pub(crate) fn with_dict(args: Vec<Expr>, dict: Vec<(Expr, Expr)>) -> Expr {
    let dict = dict
        .into_iter()
        .map(|(k, v)| (AttrValue::Expr(k), AttrValue::Expr(v)))
        .collect();
    Expr::make_with_attrs(C::Dict, args, vec![("_dict", AttrValue::Dict(dict))])
}

/// `self.items()`: the items, the last one for a repeated key.
pub fn dict_items(d: &Expr) -> Vec<(Expr, Expr)> {
    if let Some(AttrValue::Dict(v)) = d.attr("_dict") {
        let expr = |x: &AttrValue| match x {
            AttrValue::Expr(e) => e.clone(),
            _ => unreachable!("a Dict holds expressions"),
        };
        return v.iter().map(|(k, v)| (expr(k), expr(v))).collect();
    }
    pairs(d.args())
}

/// `self.keys()` (and `iter(self)`).
pub fn dict_keys(d: &Expr) -> Vec<Expr> {
    dict_items(d).into_iter().map(|(k, _)| k).collect()
}

/// `self.values()`.
pub fn dict_values(d: &Expr) -> Vec<Expr> {
    dict_items(d).into_iter().map(|(_, v)| v).collect()
}

/// `self.get(key)`.
pub fn dict_get(d: &Expr, key: &Expr) -> Option<Expr> {
    dict_items(d)
        .into_iter()
        .find_map(|(k, v)| (k == *key).then_some(v))
}

/// `self[key]`.
pub fn dict_item(d: &Expr, key: &Expr) -> Expr {
    dict_get(d, key).unwrap_or_else(|| raise(ErrorKind::KeyError, key.to_string()))
}
