//! What a page asks of rsympy, for its web worker (`worker.js`).

use std::time::Duration;

use rsympy::{equivalent, latex, num::clock, parse, set_time_limit, simplify};
use wasm_bindgen::prelude::*;

#[wasm_bindgen]
extern "C" {
    /// The milliseconds since the worker started, without the time that it
    /// waited for the second part of the program (`worker.js`).
    #[wasm_bindgen(js_name = rsympy_now)]
    fn now() -> f64;
}

/// Once, before anything else: Rust has no clock of its own in a browser.
#[wasm_bindgen]
pub fn start(seconds: f64) {
    clock::set_clock(|| Duration::from_secs_f64(now() / 1000.0));
    set_time_limit(Some(Duration::from_secs_f64(seconds)));
    // (the errors that are caught inside would all be reported otherwise)
    std::panic::set_hook(Box::new(|_| {}));
}

type Answer<T> = Result<T, String>;

/// The LaTeX of a formula, simplified.
#[wasm_bindgen]
pub fn simplified(text: &str) -> Answer<String> {
    let answer = parse(text).and_then(simplify).and_then(latex);
    answer.map_err(|e| e.to_string())
}

/// The LaTeX of anything that SymPy can read, such as `integrate(x**2, x)`.
#[wasm_bindgen]
pub fn evaluated(text: &str) -> Answer<String> {
    parse(text).and_then(latex).map_err(|e| e.to_string())
}

/// Whether two formulas are the same.
#[wasm_bindgen]
pub fn same(a: &str, b: &str) -> Answer<bool> {
    let answer = parse(a).and_then(|a| equivalent(a, parse(b)?));
    answer.map_err(|e| e.to_string())
}
