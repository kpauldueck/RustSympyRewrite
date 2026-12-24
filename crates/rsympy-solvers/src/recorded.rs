//! Answers SymPy gave for functions that are not ported yet, so that the
//! differential tests can run the code around them.
//!
//! The placeholders of `need.rs` ask here. Outside such a test no answer is
//! set and they raise `NotPortedYet`. Inside one, a question SymPy did not
//! ask is a failure of the test: the port called the function with something
//! else than SymPy did. When a function lands, its placeholder and its
//! recorded answers go, and the vectors keep checking the results.

use std::cell::RefCell;
use std::collections::HashMap;

use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::{Tag, basic, testing};

/// What a function returned: the class of the exception it raised, or rows
/// of encoded expressions (one row for a value, or one for each dict).
#[derive(Clone, Debug)]
pub enum Answer {
    Raised(ErrorKind),
    Rows(Vec<Vec<String>>),
}

thread_local! {
    static ANSWERS: RefCell<Option<HashMap<String, Answer>>> = const { RefCell::new(None) };
}

/// Sets the answers for this thread; `None` for the normal behaviour. The
/// keys are `name|flags|arg|arg...`, with the arguments encoded and their
/// Dummies numbered from 1 in the order of their indices.
pub fn set(answers: Option<HashMap<String, Answer>>) {
    ANSWERS.with(|a| *a.borrow_mut() = answers);
}

fn index(d: &Expr) -> Option<u64> {
    d.symbol_data().and_then(|s| s.dummy_index)
}

/// The indices of the Dummies in `exprs`, in order.
fn dummies(exprs: &[&Expr]) -> Vec<u64> {
    let mut found: Vec<u64> = exprs
        .iter()
        .flat_map(|e| basic::atoms(e, &[basic::Pattern::Tag(Tag::Symbol)]))
        .filter_map(|d| index(&d))
        .collect();
    found.sort_unstable();
    found.dedup();
    found
}

/// Whether answers are set.
pub(crate) fn active() -> bool {
    ANSWERS.with(|a| a.borrow().is_some())
}

/// Takes the answers away until the guard is dropped: for code whose own
/// questions the vectors do not hold.
#[cfg(test)]
pub(crate) fn pause() -> impl Drop {
    struct Paused(Option<HashMap<String, Answer>>);
    impl Drop for Paused {
        fn drop(&mut self) {
            set(self.0.take());
        }
    }
    Paused(ANSWERS.with(|a| a.borrow_mut().take()))
}

/// `text` with each `dummy_index` replaced by `f` of it.
pub fn renumber(text: &str, mut f: impl FnMut(u64) -> u64) -> String {
    const KEY: &str = "dummy_index=";
    let mut out = String::new();
    let mut rest = text;
    while let Some(i) = rest.find(KEY) {
        let (head, tail) = rest.split_at(i + KEY.len());
        let end = tail
            .find(|c: char| !c.is_ascii_digit())
            .unwrap_or(tail.len());
        let n: u64 = tail[..end].parse().expect("an index");
        out.push_str(head);
        out.push_str(&f(n).to_string());
        rest = &tail[end..];
    }
    out + rest
}

/// The recorded answer of `name(*args)`, as rows.
pub(crate) fn rows(name: &str, args: &[&Expr], flags: &str) -> Vec<Vec<Expr>> {
    let known = ANSWERS.with(|a| a.borrow().clone());
    let Some(known) = known else { not_ported(name) };
    let dummies = dummies(args);
    let mut key = format!("{name}|{flags}");
    for a in args {
        key.push('|');
        key.push_str(&renumber(&testing::encode(a), |n| {
            let at = dummies.iter().position(|d| *d == n);
            at.map_or(n, |i| i as u64 + 1)
        }));
    }
    let rows = match known.get(&key) {
        Some(Answer::Rows(rows)) => rows,
        Some(Answer::Raised(kind)) => raise(*kind, name),
        None => panic!("SymPy did not ask {key}"),
    };
    let back = |text: &String| {
        testing::parse(&renumber(text, |n| {
            // (a Dummy that the function made gets a large index)
            let old = dummies.get((n as usize).wrapping_sub(1));
            old.copied().unwrap_or(n + 100_000_000)
        }))
    };
    rows.iter().map(|r| r.iter().map(back).collect()).collect()
}

/// The recorded answer of a function that returns one expression.
pub(crate) fn expr(name: &str, args: &[&Expr]) -> Expr {
    rows(name, args, "")[0][0].clone()
}

/// The recorded answer inside a test that sets them, else `f()`.
pub(crate) fn or(name: &str, args: &[&Expr], f: impl FnOnce() -> Expr) -> Expr {
    or_flags(name, args, "", f)
}

/// [`or`] for a call with flags.
pub(crate) fn or_flags(name: &str, args: &[&Expr], flags: &str, f: impl FnOnce() -> Expr) -> Expr {
    if active() {
        rows(name, args, flags)[0][0].clone()
    } else {
        f()
    }
}

/// A row of keys and values.
pub(crate) fn pairs(row: &[Expr]) -> Vec<(Expr, Expr)> {
    row.chunks(2)
        .map(|c| (c[0].clone(), c[1].clone()))
        .collect()
}

/// A Python int in a row.
pub(crate) fn small(e: &Expr) -> i64 {
    e.as_int().and_then(|i| i.as_i64()).expect("an int")
}
