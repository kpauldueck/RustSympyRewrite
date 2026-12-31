//! A time limit for the work of a thread.
//!
//! Long calculations call [`tick`] as they go. When the time that
//! [`set_deadline`] gave is over, it unwinds with [`TimeUp`], which is no
//! error of SymPy's: nothing that catches those stops it. Without a deadline,
//! which is the usual case, a tick reads one number of its thread.

use std::cell::Cell;

use crate::clock::Instant;

/// What a tick unwinds with after the deadline.
#[derive(Debug)]
pub struct TimeUp;

/// Ticks for one look at the clock.
const TICKS: u32 = 64;

/// More bits than this are not worked out under a deadline: a single product
/// of such numbers cannot be stopped.
const MOST_BITS: u64 = 1 << 28;

thread_local! {
    static DEADLINE: Cell<Option<Instant>> = const { Cell::new(None) };
    /// The ticks up to the next look at the clock (0: there is no deadline).
    static LEFT: Cell<u32> = const { Cell::new(0) };
}

/// Until when this thread may calculate; `None` for as long as it takes.
pub fn set_deadline(deadline: Option<Instant>) {
    DEADLINE.set(deadline);
    LEFT.set(u32::from(deadline.is_some()));
}

pub fn deadline() -> Option<Instant> {
    DEADLINE.get()
}

/// One more step of something that may take long.
#[inline]
pub fn tick() {
    let left = LEFT.get();
    if left != 0 {
        count(left);
    }
}

#[cold]
fn count(left: u32) {
    if left > 1 {
        LEFT.set(left - 1);
        return;
    }
    LEFT.set(TICKS);
    check();
}

/// Looks at the clock now.
pub fn check() {
    if DEADLINE.get().is_some_and(|d| Instant::now() >= d) && !std::thread::panicking() {
        // (the next one looks again: something may have caught this one)
        LEFT.set(1);
        std::panic::panic_any(TimeUp);
    }
}

/// Before a number of so many bits is worked out in one go.
pub(crate) fn before_bits(bits: u64) {
    if LEFT.get() != 0 && bits > MOST_BITS && !std::thread::panicking() {
        std::panic::panic_any(TimeUp);
    }
    tick();
}
