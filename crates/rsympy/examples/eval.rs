//! Evaluate Python expressions with SymPy's names, one per argument, and
//! print each answer (or the error):
//!
//!     cargo run --release -p rsympy --example eval -- "solve(Symbol('x')**2 - 2)"
//!
//! `x`, `y`, ... are Symbols, as in `parse_expr`. With `RSYMPY_TRACE=1
//! RUST_BACKTRACE=1` it shows where each error is raised.

use rsympy::core::parsing::{STANDARD_TRANSFORMATIONS, parse_expr_with};
use rsympy::core::printing::{obj_from_py, str::sstr_obj};
use rsympy::raw::StrSettings;

fn main() {
    rsympy::raw::install();
    for text in std::env::args().skip(1) {
        rsympy::core::ctx::reset();
        let t = std::time::Instant::now();
        let run = || {
            let o = parse_expr_with(&text, None, &STANDARD_TRANSFORMATIONS, None, true);
            sstr_obj(&obj_from_py(&o), StrSettings::default())
        };
        match rsympy::raw::catch(run) {
            Ok(answer) => println!("{answer}"),
            Err(e) => println!("{}: {}", e.kind.python_name(), e.message),
        }
        println!("  ({:.2?})", t.elapsed());
    }
}
