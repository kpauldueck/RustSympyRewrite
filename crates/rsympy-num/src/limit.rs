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

/// What asking for too much memory unwinds with: the text of Python's
/// `MemoryError`. An allocation that fails would end the program.
#[derive(Debug)]
pub struct TooLarge(pub String);

/// Ticks for one look at the clock.
const TICKS: u32 = 64;

/// More bits than this are not worked out under a deadline: a single product
/// of such numbers cannot be stopped.
const MOST_BITS: u64 = 1 << 26;

/// The most bytes for one block of memory: with a deadline, what is filled in
/// less than a second, and without one what a large computer has. (With 32 bits
/// a block of half the addresses ends the program.)
const MOST_BYTES: [u64; 2] = [1 << 29, if usize::BITS == 32 { 1 << 30 } else { 1 << 34 }];

thread_local! {
    static DEADLINE: Cell<Option<Instant>> = const { Cell::new(None) };
    /// The most bytes for one block if the application says so.
    static MEMORY: Cell<Option<u64>> = const { Cell::new(None) };
    /// The ticks up to the next look at the clock (0: there is no deadline).
    static LEFT: Cell<u32> = const { Cell::new(0) };
}

/// Until when this thread may calculate; `None` for as long as it takes.
pub fn set_deadline(deadline: Option<Instant>) {
    DEADLINE.set(deadline);
    LEFT.set(u32::from(deadline.is_some()));
}

/// The most bytes that this thread may ask for at once; `None` for the usual
/// limits.
pub fn set_memory(most: Option<u64>) {
    MEMORY.set(most);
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

/// A step that looks at `n` things.
#[inline]
pub fn steps(n: usize) {
    if n > 256 { check() } else { tick() }
}

/// Looks at the clock now.
pub fn check() {
    if DEADLINE.get().is_some_and(|d| Instant::now() >= d) && !std::thread::panicking() {
        // (the next one looks again: something may have caught this one)
        LEFT.set(1);
        std::panic::panic_any(TimeUp);
    }
}

/// Before `n` things of `each` bytes are put into memory at once. `what` gives
/// the text of the error.
pub fn before_items(n: usize, each: usize, what: impl FnOnce() -> String) {
    let usual = MOST_BYTES[usize::from(LEFT.get() == 0)];
    let most = MEMORY.get().unwrap_or(usual);
    if (n as u64).saturating_mul(each as u64) > most && !std::thread::panicking() {
        std::panic::panic_any(TooLarge(what()));
    }
    // (filling so much takes as long as many ticks)
    if n > 1 << 12 { check() } else { tick() }
}

/// Python's `MemoryError`, which has no text, if `bytes` are too many.
pub fn room(bytes: usize) {
    before_items(bytes, 1, String::new);
}

/// The same for a list of `n` things.
pub fn room_of<T>(n: usize) {
    before_items(n, size_of::<T>(), String::new);
}

/// `itertools.repeat(x, n)`, with room for all of them.
pub fn repeated<T: Clone>(x: T, n: usize) -> std::iter::RepeatN<T> {
    room_of::<T>(n);
    std::iter::repeat_n(x, n)
}

/// After a number of so many words was worked out. (A few products of
/// enormous numbers take longer than all the ticks between two looks.)
#[inline]
pub(crate) fn made(words: usize) {
    if words < 1 << 10 {
        tick();
    } else {
        before_bits(u64::from(dashu_int::Word::BITS) * words as u64);
        check();
    }
}

/// Before a number of so many bits is worked out in one go.
pub(crate) fn before_bits(bits: u64) {
    if LEFT.get() != 0 && bits > MOST_BITS && !std::thread::panicking() {
        std::panic::panic_any(TimeUp);
    }
    tick();
}
