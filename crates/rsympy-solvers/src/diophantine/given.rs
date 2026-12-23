//! Answers of the functions that are not ported yet, set by a test.
//!
//! `diophantine` factors almost every equation, so the code behind
//! `factor_list` could not run before polys lands. The vectors of
//! `oracle/gen_diff_dioph.py` bring SymPy's own answers for each call, and
//! the test puts them here. Nothing else fills this table; without it the
//! functions raise `NotPortedYet` as usual.

use std::cell::RefCell;
use std::collections::HashMap;

use rsympy_core::expr::Expr;
use rsympy_core::testing;

thread_local! {
    static ANSWERS: RefCell<HashMap<(String, String), String>> = RefCell::default();
}

/// Sets the answers: `(function, argument, answer)`, as `testing::encode`
/// writes them.
pub fn set(answers: Vec<(String, String, String)>) {
    ANSWERS.with_borrow_mut(|a| {
        *a = answers.into_iter().map(|(f, x, y)| ((f, x), y)).collect();
    });
}

pub(super) fn get(function: &str, argument: &Expr) -> Option<Expr> {
    ANSWERS.with_borrow(|a| {
        if a.is_empty() {
            return None;
        }
        a.get(&(function.to_string(), testing::encode(argument)))
            .map(|t| testing::parse(t))
    })
}
