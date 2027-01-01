//! Whether SymPy's mistakes are repaired.
//!
//! rsympy copies SymPy, with its mistakes. For those that are listed and
//! proved in `docs/SYMPY_MISTAKES.md` it also knows the right answer, and gives
//! it on a thread where this is on. It is one switch for all of them, as one
//! mistake can lead to another. Off, the answers are SymPy's.

use std::cell::Cell;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
}

/// Whether this thread repairs SymPy's mistakes.
pub fn on() -> bool {
    ON.get()
}

/// Turns the repairs of this thread on or off. (`rsympy_core::ctx::set_fixes`
/// also forgets the answers that were kept.)
pub fn set(on: bool) {
    ON.set(on);
}
