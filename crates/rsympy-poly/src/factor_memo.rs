//! The factors of the polynomials that were factored lately.
//!
//! Simplification tries its rules on many forms of an expression, and most
//! of them lead to the same few polynomials: `solve(diff(csc(7*x), x), x)`
//! factors 73 different ones 1,153 times.
//!
//! Wang's algorithm may take numbers from the generator that all of SymPy
//! shares. They change the way to the factors, not the factors. But a
//! program that has seeded the generator must get the same numbers from it
//! as in SymPy, so then a factorization that took some is not kept.

use std::cell::RefCell;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher};

use rsympy_ntheory::with_nt;

use crate::domain::Dom;
use crate::el::El;
use crate::sqfreetools::FactorList;

/// How many are kept, each at the place that its hash gives: a power of two.
const KEPT: usize = 1 << 8;
/// A polynomial with more coefficients than this is not kept.
const MOST_COEFFS: usize = 1 << 11;

struct Entry {
    hash: u64,
    u: usize,
    dom: Dom,
    f: Vec<El>,
    factors: (El, FactorList),
}

thread_local! {
    static TABLE: RefCell<Vec<Option<Entry>>> = const { RefCell::new(vec![]) };
}

/// Forgets everything.
pub fn clear() {
    drop(TABLE.take());
}

/// How many coefficients f has, zeros and empty levels too; at most `most`.
fn size(f: &[El], u: usize, most: usize) -> usize {
    if u == 0 {
        return f.len().min(most);
    }
    let mut n = 0;
    for c in f {
        n += 1 + size(c.list(), u - 1, most);
        if n >= most {
            return most;
        }
    }
    n
}

/// The value of `make()`, which are the factors of f.
pub(crate) fn factors(
    f: &[El],
    u: usize,
    k: &Dom,
    make: impl FnOnce() -> (El, FactorList),
) -> (El, FactorList) {
    let exact = matches!(k, Dom::ZZ | Dom::QQ | Dom::ZZI | Dom::QQI | Dom::Alg(_));
    if !exact || u == 0 && f.len() < 3 || size(f, u, MOST_COEFFS) == MOST_COEFFS {
        return make();
    }
    let hash = BuildHasherDefault::<DefaultHasher>::default().hash_one((u, f));
    let at = hash as usize & (KEPT - 1);
    let known = TABLE.with_borrow(|t| {
        let e = t.get(at)?.as_ref()?;
        let same = e.hash == hash && e.u == u && e.dom == *k && e.f == f;
        same.then(|| e.factors.clone())
    });
    if let Some(known) = known {
        return known;
    }
    let place = || with_nt(|nt| nt.rng.position());
    let first = place();
    let factors = make();
    if place() == first || !with_nt(|nt| nt.seeded) {
        let entry = Entry {
            hash,
            u,
            dom: k.clone(),
            f: f.to_vec(),
            factors: factors.clone(),
        };
        let old = TABLE.with_borrow_mut(|t| {
            if t.is_empty() {
                t.resize_with(KEPT, || None);
            }
            t[at].replace(entry)
        });
        drop(old);
    }
    factors
}
