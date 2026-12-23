//! `sympy.strategies`: rules and the functions that combine them.
//!
//! A rule is a function from an object to an object; the functions here
//! take rules and give rules back. In Rust a rule is a [`Rule`], a shared
//! closure, so a caller writes
//!
//! ```
//! use rsympy_core::{Expr, numbers::s};
//! use rsympy_core::strategies::{rule, core::{do_one, exhaust}, rl};
//!
//! let canonicalize = exhaust(do_one(vec![
//!     rl::rm_id(|e| *e == s::zero(), rl::basic_new()),
//!     rule(rl::unpack),
//! ]));
//! # let _ = canonicalize;
//! ```
//!
//! | module | SymPy source |
//! |---|---|
//! | [`core`] | `strategies.core` |
//! | [`rl`] | `strategies.rl` |
//! | [`tools`] | `strategies.tools` |
//! | [`traverse`] | `strategies.traverse` |
//! | [`tree`] | `strategies.tree` |
//! | [`util`] | `strategies.util` |
//! | [`branch`] | `strategies.branch` |

pub mod branch;
pub mod core;
pub mod fixed;
pub mod rl;
pub(crate) mod routes;
pub mod tools;
pub mod traverse;
pub mod tree;
pub mod util;

use std::rc::Rc;

use rsympy_num::Int;

use crate::compare::{SortKey, key_lt};

/// A rule: a Python function of one argument.
pub type Rule<S, T = S> = Rc<dyn Fn(&S) -> T>;

/// A [`Rule`] from a closure or function.
pub fn rule<S, T>(f: impl Fn(&S) -> T + 'static) -> Rule<S, T> {
    Rc::new(f)
}

/// Python's `<`, for what `min` and `sorted` compare.
pub trait PyLt {
    fn py_lt(&self, other: &Self) -> bool;
}

macro_rules! ordered {
    ($($t:ty),*) => {$(
        impl PyLt for $t {
            fn py_lt(&self, other: &Self) -> bool {
                self < other
            }
        }
    )*};
}

ordered!(Int, i32, i64, usize, bool, f64, String);

impl PyLt for SortKey {
    fn py_lt(&self, other: &Self) -> bool {
        key_lt(self, other)
    }
}

impl<A: PyLt + PartialEq, B: PyLt> PyLt for (A, B) {
    fn py_lt(&self, other: &Self) -> bool {
        if self.0 == other.0 {
            self.1.py_lt(&other.1)
        } else {
            self.0.py_lt(&other.0)
        }
    }
}

/// `min(items, key=objective)`: the first of the smallest.
pub fn min_by_key<T, K: PyLt>(items: impl IntoIterator<Item = T>, key: impl Fn(&T) -> K) -> T {
    let mut items = items.into_iter();
    let Some(mut best) = items.next() else {
        crate::error::raise(
            crate::ErrorKind::ValueError,
            "min() iterable argument is empty",
        )
    };
    let mut best_key = key(&best);
    for item in items {
        let k = key(&item);
        if k.py_lt(&best_key) {
            (best, best_key) = (item, k);
        }
    }
    best
}
