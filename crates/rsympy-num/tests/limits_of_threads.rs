//! What a thread may hold goes on with a thread that works for it.

use std::cell::Cell;
use std::panic::catch_unwind;

use rsympy_num::limit;

thread_local! {
    static HELD: Cell<isize> = const { Cell::new(0) };
}

fn holds(bytes: isize) -> bool {
    HELD.set(bytes);
    catch_unwind(limit::check).is_ok()
}

#[test]
fn a_helper_may_hold_what_is_left() {
    HELD.set(500);
    limit::set_held(Some((100, || HELD.get())));
    assert!(holds(600) && !holds(601));
    HELD.set(570);
    let limits = limit::here();
    let helper = std::thread::spawn(move || {
        // (it counts for itself)
        HELD.set(-7);
        limits.hold();
        holds(23) && !holds(24)
    });
    assert!(helper.join().expect("no panic"));
    limit::set_held(None);
    assert!(holds(1 << 40));
}
