//! Python's recursion limit, for the few questions that SymPy asks itself
//! again and again until it reaches it.

use std::cell::Cell;
use std::thread::LocalKey;

use crate::error::{ErrorKind, raise};

/// One open call of a function that may be open only so many times at once.
pub(super) struct Nested(&'static LocalKey<Cell<usize>>);

impl Nested {
    /// Raises `RecursionError` when `max` calls are open already.
    pub(super) fn enter(open: &'static LocalKey<Cell<usize>>, max: usize) -> Nested {
        if open.get() >= max {
            too_deep();
        }
        open.set(open.get() + 1);
        Nested(open)
    }
}

impl Drop for Nested {
    fn drop(&mut self) {
        self.0.set(self.0.get() - 1);
    }
}

/// Raises Python's `RecursionError`.
pub(super) fn too_deep() -> ! {
    raise(
        ErrorKind::RecursionError,
        "maximum recursion depth exceeded",
    )
}
