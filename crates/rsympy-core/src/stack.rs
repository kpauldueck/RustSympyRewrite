//! Python's recursion limit: what recurses without end raises a
//! `RecursionError` instead of ending the program.

use std::cell::Cell;

use crate::error::{ErrorKind, raise};

thread_local! {
    /// The lowest address the stack may reach (0: not limited).
    static LOWEST: Cell<usize> = const { Cell::new(0) };
    /// What [`check`] compares with: `LOWEST`, or every address while there
    /// is a time limit too, so that without one there is a single comparison.
    static LOOK_BELOW: Cell<usize> = const { Cell::new(0) };
}

/// Room for what runs on after the limit, and for the unwinding.
const RESERVE: usize = 1 << 20;

fn here() -> usize {
    let x = 0u8;
    std::ptr::from_ref(std::hint::black_box(&x)).addr()
}

/// From now on, what recurses until this thread's stack of `size` bytes is
/// nearly full raises Python's `RecursionError`. Call it first in a thread;
/// Rust cannot tell how large the stack is, so without it nothing is limited
/// and the program ends as any other whose stack overflows.
pub fn limit_stack(size: usize) {
    let room = size.saturating_sub(RESERVE.max(size / 8));
    LOWEST.set(here().saturating_sub(room));
    set_look();
}

fn set_look() {
    let timed = rsympy_num::limit::deadline().is_some();
    LOOK_BELOW.set(if timed { usize::MAX } else { LOWEST.get() });
}

/// Until when this thread may calculate; `None` for as long as it takes.
/// After it, calculations unwind with [`rsympy_num::limit::TimeUp`].
pub fn set_deadline(deadline: Option<std::time::Instant>) {
    rsympy_num::limit::set_deadline(deadline);
    set_look();
}

/// Raises the error if the stack is nearly full, and stops when the time is
/// up.
#[inline]
pub(crate) fn check() {
    if here() < LOOK_BELOW.get() {
        look();
    }
}

#[cold]
fn look() {
    rsympy_num::limit::tick();
    if is_full() {
        too_deep();
    }
}

/// Whether [`check`] raises it now.
#[inline]
pub(crate) fn is_full() -> bool {
    here() < LOWEST.get()
}

pub(crate) fn too_deep() -> ! {
    raise(
        ErrorKind::RecursionError,
        "maximum recursion depth exceeded",
    )
}

/// Whether [`check`] can raise it in this thread.
pub(crate) fn is_limited() -> bool {
    LOWEST.get() != 0
}
