//! The [`NtCtx`] of this thread: SymPy's process-global `rng` and
//! `factor_cache`, shared by the polynomial crate and the expression core.

use std::cell::RefCell;

use crate::NtCtx;

thread_local! {
    static NT: RefCell<NtCtx> = RefCell::new(NtCtx::default());
}

/// Runs `f` on this thread's state.
pub fn with_nt<T>(f: impl FnOnce(&mut NtCtx) -> T) -> T {
    NT.with(|nt| f(&mut nt.borrow_mut()))
}

/// Puts the state back to that of a process seeded with 0.
pub fn reset_nt() {
    NT.with(|nt| *nt.borrow_mut() = NtCtx::default());
}
