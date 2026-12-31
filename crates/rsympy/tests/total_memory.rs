//! `set_total_memory_limit`, in a program of its own: it chooses the
//! allocator, and what other tests use would count as well.

use std::alloc::System;
use std::time::{Duration, Instant};

use cap::Cap;
use rsympy::{
    Error, ErrorKind, evaluate, parse, run, set_memory_limit, set_time_limit,
    set_total_memory_limit,
};

#[global_allocator]
static MEMORY: Cap<System> = Cap::new(System, usize::MAX);

const MOST: usize = 200 << 20;

#[test]
fn many_small_blocks_are_too_much_together() {
    // (with the time limit and without)
    for time in [Some(Duration::from_secs(60)), None] {
        set_time_limit(time);
        set_memory_limit(Some(50 << 20));
        set_total_memory_limit(Some(MOST), || MEMORY.allocated());
        for text in [
            "str(['a'*10**6]*10**6)",
            "eye(10**5).tolist()",
            "lambdify([], '[[0]*10**6 for i in range(10**5)]')()",
            "lambdify([], '[list(range(9000)) for i in range(10**5)]')()",
            "Tuple(*Range(10**6))*50",
            "srepr([[1]*1000]*10**6)",
        ] {
            let start = Instant::now();
            let got = run(move || {
                rsympy::core::parsing::numpy::install(true);
                evaluate(text)
            });
            assert!(
                matches!(
                    got,
                    Err(Error::Raised {
                        kind: ErrorKind::MemoryError,
                        ..
                    })
                ),
                "{text} gave {got:?}"
            );
            assert!(start.elapsed() < Duration::from_secs(50), "{text}");
            // what it had is free again, and the next call works
            assert!(MEMORY.allocated() < MOST / 2, "after {text}");
            assert_eq!(parse("1 + 1"), Ok(2.into()), "after {text}");
        }
        set_total_memory_limit(None, || 0);
        assert_eq!(parse("2**10"), Ok(1024.into()));
    }
}
