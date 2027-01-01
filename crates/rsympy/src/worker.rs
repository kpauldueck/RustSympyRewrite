//! Where calculations run.
//!
//! SymPy's algorithms recurse deeply, raise exceptions and may take for ever.
//! So each thread that calls this crate gets a thread of its own with a large
//! stack, started by the first call, on which its calls run one after the
//! other. The caller waits, at most as long as its time limit says.
//!
//! WebAssembly has no threads that can be counted on. There the calls run on
//! the caller's thread, with the same limits, and the stack is what the
//! engine has: a browser gives about a megabyte.

use std::any::Any;
use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::Once;
use std::time::Duration;

use rsympy_core::{catch, ctx};
use rsympy_num::clock::Instant;
use rsympy_num::limit::{Held, TimeUp, Total};

use crate::error::{Error, Result};

thread_local! {
    /// Whether this is a thread that calculates, or a call is running in it.
    static IS_WORKER: Cell<bool> = const { Cell::new(false) };
    static LIKE_SYMPY: Cell<bool> = const { Cell::new(false) };
    static TIME_LIMIT: Cell<Option<Duration>> = const { Cell::new(None) };
    static MEMORY_LIMIT: Cell<Option<usize>> = const { Cell::new(None) };
    static TOTAL_LIMIT: Cell<Option<Total>> = const { Cell::new(None) };
    static CALL_LIMIT: Cell<Option<Held>> = const { Cell::new(None) };
}

/// Whether calls from this thread answer exactly like SymPy 1.14, with its
/// mistakes. `false`, as it is at first: where SymPy is known and proved to be
/// wrong, the answer is the right one. `docs/SYMPY_MISTAKES.md` lists these
/// places; everything else is as in SymPy either way.
///
/// It is meant for comparisons with SymPy. Set it before the first
/// calculation: an expression keeps what was found out about it earlier.
///
/// ```
/// use rsympy::{evaluate, set_like_sympy};
///
/// let sum = "resultant(x + 1, x**3 + 2, x)";
/// assert_eq!(evaluate(sum)?.into_expr()?.to_string(), "1");
/// set_like_sympy(true);
/// assert_eq!(evaluate(sum)?.into_expr()?.to_string(), "-1");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn set_like_sympy(like_sympy: bool) {
    LIKE_SYMPY.set(like_sympy);
}

/// Whether calls from this thread answer exactly like SymPy, with its mistakes.
pub fn like_sympy() -> bool {
    LIKE_SYMPY.get()
}

/// From now on, calls from this thread end after `limit` with
/// [`Error::TimeLimit`]. `None`, as it is at first: they take as long as they
/// take, and some of SymPy's algorithms take for ever.
///
/// ```
/// use std::time::Duration;
/// use rsympy::{Error, parse, set_time_limit};
///
/// set_time_limit(Some(Duration::from_millis(200)));
/// assert_eq!(parse("factorial(10**9)"), Err(Error::TimeLimit));
/// assert_eq!(parse("factorial(5)")?.to_string(), "120");
/// # Ok::<(), Error>(())
/// ```
pub fn set_time_limit(limit: Option<Duration>) {
    TIME_LIMIT.set(limit);
}

/// The time limit for each call from this thread.
pub fn time_limit() -> Option<Duration> {
    TIME_LIMIT.get()
}

/// From now on, a call from this thread that asks for a single block of more
/// than so many bytes ends with [`Error::Raised`] of the kind `MemoryError`, as
/// Python does it. `None`, as it is at first: 512 MB with a
/// [time limit](set_time_limit) and 16 GB without one.
///
/// This is not a limit for all blocks together, which a text can use to fill
/// several gigabytes in a second: see [`set_total_memory_limit`].
///
/// ```
/// use rsympy::{Error, ErrorKind, evaluate, set_memory_limit};
///
/// set_memory_limit(Some(10 << 20));
/// let got = evaluate("len('a'*10**8)");
/// assert!(matches!(got, Err(Error::Raised { kind: ErrorKind::MemoryError, .. })));
/// ```
pub fn set_memory_limit(limit: Option<usize>) {
    MEMORY_LIMIT.set(limit);
}

/// From now on, a call from this thread ends with a `MemoryError` when the
/// whole program uses more than so many bytes. `used` says how many it uses:
/// only the application can count them, as it chooses the allocator. With the
/// crate [`cap`](https://docs.rs/cap) that takes one line.
///
/// It is looked at as often as the clock, so a little more can be in use for a
/// moment. What other threads use counts as well, and they all change one
/// counter, which takes time when several calculate: a server should rather
/// use [`set_call_memory_limit`].
///
/// ```
/// use std::alloc::System;
/// use cap::Cap;
/// use rsympy::{Error, ErrorKind, evaluate, set_total_memory_limit};
///
/// #[global_allocator]
/// static MEMORY: Cap<System> = Cap::new(System, usize::MAX);
///
/// fn main() {
///     set_total_memory_limit(Some(300 << 20), || MEMORY.allocated());
///     let got = evaluate("str(['a'*10**6]*10**6)");
///     assert!(matches!(got, Err(Error::Raised { kind: ErrorKind::MemoryError, .. })));
/// }
/// ```
pub fn set_total_memory_limit(limit: Option<usize>, used: fn() -> usize) {
    TOTAL_LIMIT.set(limit.map(|most| (most, used)));
}

/// From now on, a call from this thread ends with a `MemoryError` when it
/// holds more than so many bytes, whatever other threads use. `count` says how
/// many bytes the thread that asks has got and not given back; it may be less
/// than 0, as only what is added during the call matters. The crate
/// [`alloc-metrics`](https://docs.rs/alloc-metrics) counts that for each thread
/// (with `default-features = false, features = ["thread"]`: its other counter
/// is one for all threads, and slow).
///
/// So all calls together use at most this limit times the number of threads,
/// and a call that needs much does not end those of others.
///
/// ```ignore
/// use std::alloc::System;
/// use alloc_metrics::{MetricAlloc, thread_metrics};
/// use rsympy::{Error, ErrorKind, evaluate, set_call_memory_limit};
///
/// #[global_allocator]
/// static MEMORY: MetricAlloc<System> = MetricAlloc::new(System);
///
/// fn main() {
///     set_call_memory_limit(Some(200 << 20), || thread_metrics().allocated_bytes);
///     let got = evaluate("str(['a'*10**6]*10**6)");
///     assert!(matches!(got, Err(Error::Raised { kind: ErrorKind::MemoryError, .. })));
/// }
/// ```
pub fn set_call_memory_limit(limit: Option<usize>, count: fn() -> isize) {
    CALL_LIMIT.set(limit.map(|most| (isize::try_from(most).unwrap_or(isize::MAX), count)));
}

/// Runs `f` as one call: the time limit of this thread holds for all of it,
/// and what panics in it, such as `&a + &b` with nonsense, is an error.
/// Many small calls are faster in one `run`, as they do not change threads.
///
/// ```
/// use rsympy::{expand, parse, run};
///
/// let text = run(|| {
///     let x = parse("x")?;
///     Ok(expand(&((&x + 1) * (&x - 1)))?.to_string())
/// })?;
/// assert_eq!(text, "x**2 - 1");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn run<T: Send + 'static>(f: impl FnOnce() -> Result<T> + Send + 'static) -> Result<T> {
    run_for(TIME_LIMIT.get(), f)
}

/// [`run`] with a time limit for this one call.
pub fn run_within<T: Send + 'static>(
    limit: Duration,
    f: impl FnOnce() -> Result<T> + Send + 'static,
) -> Result<T> {
    run_for(Some(limit), f)
}

fn run_for<T: Send + 'static>(
    limit: Option<Duration>,
    f: impl FnOnce() -> Result<T> + Send + 'static,
) -> Result<T> {
    if IS_WORKER.get() {
        return nested(limit, f);
    }
    ctx::trim();
    // (a limit that the clock cannot tell is none)
    let deadline = limit.and_then(|l| Instant::now().checked_add(l));
    let memory = MEMORY_LIMIT.get().map(|n| n as u64);
    let fixes = !LIKE_SYMPY.get();
    let (total, held) = (TOTAL_LIMIT.get(), CALL_LIMIT.get());
    place::run(deadline, move || {
        fresh();
        ctx::set_fixes(fixes);
        rsympy_num::limit::set_memory(memory);
        rsympy_num::limit::set_total(total);
        rsympy_num::limit::set_held(held);
        rsympy_core::set_deadline(deadline);
        let got = guarded(f);
        rsympy_core::set_deadline(None);
        rsympy_num::limit::set_total(None);
        rsympy_num::limit::set_held(None);
        got
    })
}

/// A call within a call: no thread changes, and it can only have less time.
fn nested<T>(limit: Option<Duration>, f: impl FnOnce() -> Result<T>) -> Result<T> {
    let outer = rsympy_num::limit::deadline();
    let own = limit.and_then(|l| Instant::now().checked_add(l));
    let Some(own) = own.filter(|own| outer.is_none_or(|outer| *own < outer)) else {
        return guarded(f);
    };
    rsympy_core::set_deadline(Some(own));
    let got = guarded(f);
    rsympy_core::set_deadline(outer);
    got
}

/// `f()`, with everything that unwinds from it as an error.
fn guarded<T>(f: impl FnOnce() -> Result<T>) -> Result<T> {
    match catch_unwind(AssertUnwindSafe(|| catch(f))) {
        Ok(Ok(got)) => got,
        Ok(Err(raised)) => Err(raised.into()),
        Err(payload) if payload.is::<TimeUp>() => Err(Error::TimeLimit),
        Err(payload) => Err(Error::Bug(message(&*payload))),
    }
}

fn message(payload: &(dyn Any + Send)) -> String {
    let text = payload.downcast_ref::<String>().cloned();
    text.or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
        .unwrap_or_else(|| "a panic without a message".into())
}

fn install() {
    static INSTALL: Once = Once::new();
    INSTALL.call_once(rsympy_solvers::install);
}

/// A thread for each caller.
#[cfg(not(target_family = "wasm"))]
mod place {
    use std::cell::RefCell;
    use std::sync::atomic::{AtomicU64, Ordering};
    use std::sync::mpsc::{self, RecvTimeoutError, Sender};

    use super::*;

    /// Only what is used of it takes memory.
    const STACK: usize = 256 << 20;

    /// What a calculation gets to stop by itself after its time.
    const GRACE: Duration = Duration::from_millis(50);

    type Job = Box<dyn FnOnce() + Send>;

    thread_local! {
        /// The thread that calculates for this one.
        static WORKER: RefCell<Option<Sender<Job>>> = const { RefCell::new(None) };
    }

    pub fn run<T: Send + 'static>(
        deadline: Option<Instant>,
        call: impl FnOnce() -> Result<T> + Send + 'static,
    ) -> Result<T> {
        let (answer, answered) = mpsc::sync_channel(1);
        send(Box::new(move || {
            // (nobody listens any more if it came too late)
            let _ = answer.send(call());
        }))?;
        let got = match deadline {
            None => answered.recv().map_err(|_| RecvTimeoutError::Disconnected),
            Some(d) => answered.recv_timeout(d.saturating_duration_since(Instant::now()) + GRACE),
        };
        match got {
            Ok(got) => {
                // (whatever state a mistake left behind goes with its thread)
                if matches!(got, Err(Error::Bug(_))) {
                    WORKER.take();
                }
                got
            }
            // It is in a step that does not look at the clock. It ends with that
            // step; the next call gets another thread.
            Err(RecvTimeoutError::Timeout) => {
                WORKER.take();
                Err(Error::TimeLimit)
            }
            Err(RecvTimeoutError::Disconnected) => {
                WORKER.take();
                Err(Error::Bug("the calculation ended without an answer".into()))
            }
        }
    }

    fn send(job: Job) -> Result<()> {
        WORKER.with_borrow_mut(|worker| {
            let job = match worker {
                None => job,
                Some(jobs) => match jobs.send(job) {
                    Ok(()) => return Ok(()),
                    Err(unsent) => unsent.0,
                },
            };
            let jobs = start()?;
            let sent = jobs.send(job);
            *worker = Some(jobs);
            sent.map_err(|_| Error::Bug("the thread for calculations ended".into()))
        })
    }

    fn start() -> Result<Sender<Job>> {
        install();
        static STARTED: AtomicU64 = AtomicU64::new(0);
        // (each numbers its own `Dummy`s: those of two threads must not be equal)
        let first_dummy = STARTED.fetch_add(1, Ordering::Relaxed) << 40;
        let (jobs, queue) = mpsc::channel::<Job>();
        let thread = std::thread::Builder::new()
            .name("rsympy".into())
            .stack_size(STACK);
        // (it ends when the caller's thread does)
        let work = move || {
            IS_WORKER.set(true);
            rsympy_core::limit_stack(STACK);
            ctx::set_dummy_count(first_dummy);
            queue.into_iter().for_each(|job| job());
        };
        match thread.spawn(work) {
            Ok(_) => Ok(jobs),
            Err(e) => Err(Error::Bug(format!("no thread for calculations: {e}"))),
        }
    }
}

/// The caller's thread.
#[cfg(target_family = "wasm")]
mod place {
    use super::*;

    pub fn run<T>(_: Option<Instant>, call: impl FnOnce() -> Result<T>) -> Result<T> {
        install();
        rsympy_core::limit_stack(rsympy_core::stack_left());
        IS_WORKER.set(true);
        let got = call();
        IS_WORKER.set(false);
        got
    }
}

/// As in a new Python process, so that an answer does not depend on earlier
/// calls, not even on what the text of a stranger changed in SymPy.
fn fresh() {
    let dummies = ctx::dummy_count();
    ctx::reset();
    ctx::reset_modules();
    rsympy_core::parsing::instance::forget();
    rsympy_core::polys::rootoftools::clear_cache();
    ctx::set_dummy_count(dummies);
    ctx::allow_any_set_order();
    ctx::allow_files(false);
}
