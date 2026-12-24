//! `sympy.multipledispatch.conflict`: which signature goes first.

use crate::combinatorics::pyset::{PyHash, PySet};
use crate::error::{ErrorKind, raise};
use crate::py::PyDict;

use super::classes::Class;
use super::utils::{groupby, toposort};

/// A tuple of classes.
pub type Signature = Vec<Class>;

/// What [`ambiguities`] gives: a `set` of pairs of signatures.
pub type Ambiguities = PySet<(Signature, Signature)>;

/// `supercedes(a, b)`: A is consistent and strictly more specific than B.
/// (Or the same.)
pub fn supercedes(a: &[Class], b: &[Class]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(a, b)| a.is_subclass(b))
}

/// `consistent(a, b)`: an argument list could satisfy both A and B.
pub fn consistent(a: &[Class], b: &[Class]) -> bool {
    let either = |(aa, bb): (&Class, &Class)| aa.is_subclass(bb) || bb.is_subclass(aa);
    a.len() == b.len() && a.iter().zip(b).all(either)
}

/// `ambiguous(a, b)`: A is consistent with B but neither is more specific.
pub fn ambiguous(a: &[Class], b: &[Class]) -> bool {
    consistent(a, b) && !(supercedes(a, b) || supercedes(b, a))
}

/// `hash(signature)`.
fn hash(a: &Signature) -> i64 {
    a.py_hash() as i64
}

/// `ambiguities(signatures)`: all pairs such that A is ambiguous with B.
pub fn ambiguities(signatures: &[Signature]) -> Ambiguities {
    let mut found = PySet::new();
    for a in signatures {
        for b in signatures {
            if hash(a) < hash(b)
                && ambiguous(a, b)
                && !(signatures.iter()).any(|c| supercedes(c, a) && supercedes(c, b))
            {
                found.add((a.clone(), b.clone()));
            }
        }
    }
    found
}

/// `super_signature(signatures)`: a signature that would break ambiguities.
/// The first of the longest MROs at each place.
pub fn super_signature(signatures: &[Signature]) -> Signature {
    let Some(first) = signatures.first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let n = first.len();
    if signatures.iter().any(|s| s.len() != n) {
        raise(ErrorKind::AssertionError, "");
    }
    let longest = |i: usize| {
        let mut best = &first[i];
        for sig in signatures {
            if sig[i].mro().len() > best.mro().len() {
                best = &sig[i];
            }
        }
        best.clone()
    };
    (0..n).map(longest).collect()
}

/// `edge(a, b)`: A should be checked before B, the tie broken by `hash`.
pub fn edge(a: &Signature, b: &Signature) -> bool {
    edge_with(a, b, hash)
}

/// `edge(a, b, tie_breaker)`.
pub fn edge_with<K: PartialOrd>(
    a: &Signature,
    b: &Signature,
    tie_breaker: impl Fn(&Signature) -> K,
) -> bool {
    if supercedes(a, b) {
        if supercedes(b, a) {
            return tie_breaker(a) > tie_breaker(b);
        }
        return true;
    }
    false
}

/// `ordering(signatures)`: a sane ordering of signatures to check, first to
/// last. (A signature that is given twice fails an `assert` if it has an
/// edge to another.)
pub fn ordering(signatures: &[Signature]) -> Vec<Signature> {
    let edges = signatures.iter().flat_map(|a| {
        let after = signatures.iter().filter(move |b| edge(a, b));
        after.map(move |b| (a.clone(), b.clone()))
    });
    let mut edges: PyDict<Signature, Vec<Signature>> = groupby(|x: &(_, _)| x.0.clone(), edges)
        .into_iter()
        .map(|(k, v)| (k, v.into_iter().map(|(_, b)| b).collect()))
        .collect();
    for s in signatures {
        edges.setdefault_with(s.clone(), Vec::new);
    }
    toposort(&edges)
}
