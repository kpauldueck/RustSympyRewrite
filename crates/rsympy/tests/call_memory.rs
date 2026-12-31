//! `set_call_memory_limit`, in a program of its own, as it chooses the
//! allocator. This one counts for all threads together, so only one thread
//! may take much at a time.

use std::alloc::System;
use std::time::Duration;

use cap::Cap;
use rsympy::{Error, ErrorKind, evaluate, parse, set_call_memory_limit, set_time_limit};

#[global_allocator]
static MEMORY: Cap<System> = Cap::new(System, usize::MAX);

fn limit() {
    set_time_limit(Some(Duration::from_secs(60)));
    set_call_memory_limit(Some(100 << 20), || MEMORY.allocated().cast_signed());
}

fn is_too_much(text: &str) -> bool {
    matches!(
        evaluate(text),
        Err(Error::Raised {
            kind: ErrorKind::MemoryError,
            ..
        })
    )
}

#[test]
fn each_call_counts_what_it_holds_itself() {
    limit();
    // (what the program holds elsewhere is not the call's)
    let other = vec![1u8; 300 << 20];
    for text in [
        "str(['a'*10**6]*10**6)",
        "eye(10**5).tolist()",
        "Tuple(*Range(10**6))*50",
        "srepr([[1]*1000]*10**6)",
    ] {
        assert!(is_too_much(text), "{text}");
        assert_eq!(parse("1 + 1"), Ok(2.into()), "after {text}");
    }
    assert_eq!(other.len(), 300 << 20);

    // answers that this thread keeps do not add up to a call's limit
    let kept: Vec<_> = (0..40)
        .map(|_| evaluate("'a'*(5*10**6)").expect("a short call"))
        .collect();
    assert_eq!(kept.len(), 40);

    set_call_memory_limit(None, || 0);
    assert_eq!(parse("2**10"), Ok(1024.into()));
}
