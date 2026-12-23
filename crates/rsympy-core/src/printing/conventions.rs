//! `sympy.printing.conventions`: `split_super_sub` and `requires_partial`.

use crate::expr::Expr;
use crate::generated_printing::{PY_DECIMAL, PY_WORD_NOT_DECIMAL};

fn in_ranges(table: &[(u32, u32)], c: char) -> bool {
    let c = c as u32;
    let i = table.partition_point(|&(_, hi)| hi < c);
    i < table.len() && table[i].0 <= c
}

/// Whether Python's `re` matches `c` with `\d`.
pub(crate) fn re_digit(c: char) -> bool {
    in_ranges(PY_DECIMAL, c)
}

/// `split_super_sub(text)`: a symbol name's actual name, superscripts
/// (after `^` or `__`) and subscripts (after `_`).
pub fn split_super_sub(text: &str) -> (String, Vec<String>, Vec<String>) {
    let mut supers: Vec<String> = Vec::new();
    let mut subs: Vec<String> = Vec::new();
    if text.is_empty() {
        return (String::new(), supers, subs);
    }
    let text: Vec<char> = text.chars().collect();
    let mut pos = 0;
    let mut name: Option<String> = None;
    while pos < text.len() {
        let mut start = pos + 1;
        if text[pos..].starts_with(&['_', '_']) {
            start += 1;
        }
        let pos_next = (start..text.len())
            .find(|&i| matches!(text[i], '^' | '_'))
            .unwrap_or(text.len());
        let part: String = text[pos..pos_next].iter().collect();
        pos = pos_next;
        if name.is_none() {
            name = Some(part);
        } else if let Some(rest) = part.strip_prefix('^') {
            supers.push(rest.to_string());
        } else if let Some(rest) = part.strip_prefix("__") {
            supers.push(rest.to_string());
        } else if let Some(rest) = part.strip_prefix('_') {
            subs.push(rest.to_string());
        } else {
            unreachable!("This should never happen.");
        }
    }
    let mut name = name.expect("text is not empty");

    // Make a little exception when a name ends with digits, i.e. treat them
    // as a subscript too: ^([^\W\d_]+)(\d+)$, where `$` also matches before
    // a final newline.
    let body = name.strip_suffix('\n').unwrap_or(&name);
    let split = body
        .char_indices()
        .find(|&(_, c)| !in_ranges(PY_WORD_NOT_DECIMAL, c))
        .map(|(i, _)| i);
    if let Some(i) = split
        && i > 0
        && body[i..].chars().all(re_digit)
    {
        let sub = body[i..].to_string();
        name = body[..i].to_string();
        subs.insert(0, sub);
    }
    (name, supers, subs)
}

/// `requires_partial(expr)`: whether a derivative of `expr` is printed with
/// partial signs, because it has more than one free symbol that is not
/// known to be an integer.
pub fn requires_partial(expr: &Expr) -> bool {
    if expr.is_Derivative() {
        return requires_partial(expr.arg(0));
    }
    expr.free_symbols()
        .iter()
        .filter(|s| s.is_integer() != Some(true))
        .count()
        > 1
}
