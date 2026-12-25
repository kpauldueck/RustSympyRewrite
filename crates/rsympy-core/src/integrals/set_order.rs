//! Integrals that depend on the order in which SymPy iterates a set, and so
//! on Python's hash seed.
//!
//! An integral for which the orders disagree raises `NotPortedYet`, since
//! SymPy has no one answer. But a caller such as `dsolve` often comes to the
//! same answer from each of them: [`in_both_orders`] runs it with either
//! order in every such place, and raises only if its own answers differ.

use std::cell::Cell;

use crate::error::{SympyError, catch, needs_set_order, not_ported, reraise};

thread_local! {
    /// Inside [`in_both_orders`]: which order to take, and whether one was
    /// needed.
    static ORDER: Cell<Option<(bool, bool)>> = const { Cell::new(None) };
}

struct Restore(Option<(bool, bool)>);

impl Drop for Restore {
    fn drop(&mut self) {
        ORDER.set(self.0);
    }
}

/// The orders of a set in the function `what` give different answers:
/// whether to take the one of the reversed order.
pub(crate) fn take_reversed(what: &str) -> bool {
    let Some((reversed, _)) = ORDER.get() else {
        needs_set_order(format!("{what}: the answer depends on the order of a set"));
        return false;
    };
    ORDER.set(Some((reversed, true)));
    reversed
}

/// `f()`, if the order of the sets in the integrals that it needs does not
/// change it.
pub fn in_both_orders<T>(f: impl Fn() -> T, same: impl Fn(&T, &T) -> bool) -> T {
    if ORDER.get().is_some() || crate::ctx::any_set_order() {
        return f(); // (the outer call compares, or nobody asks)
    }
    let _restore = Restore(None);
    let run = |reversed: bool| -> (Result<T, SympyError>, bool) {
        ORDER.set(Some((reversed, false)));
        let v = catch(&f);
        (v, ORDER.get().is_some_and(|(_, used)| used))
    };
    let (first, used) = run(false);
    if used {
        let agree = match (&first, &run(true).0) {
            (Ok(a), Ok(b)) => same(a, b),
            (Err(a), Err(b)) => a.kind == b.kind,
            _ => false,
        };
        if !agree {
            not_ported("an integral that depends on the order of a set");
        }
    }
    first.unwrap_or_else(|e| reraise(e))
}
