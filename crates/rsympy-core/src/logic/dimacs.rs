//! `sympy.logic.utilities.dimacs`: the DIMACS file format.

use rsympy_num::Int;

use super::boolalg::{and, not, or};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::symbol::symbol;

/// `load(s)`: the Boolean expression that `s` describes.
pub fn load(s: &str) -> Expr {
    let mut clauses = Vec::new();
    for line in s.split('\n') {
        // Only deal with lines that aren't comments
        if line.starts_with('c') || is_stats(line) {
            continue;
        }
        let mut list = Vec::new();
        for lit in line.split(' ').filter(|l| !l.is_empty()) {
            let lit = int(lit);
            if lit.is_zero() {
                continue;
            }
            let sym = symbol(&format!("cnf_{}", lit.abs()));
            list.push(if lit.is_negative() { not(&sym) } else { sym });
        }
        if !list.is_empty() {
            clauses.push(or(list));
        }
    }
    and(clauses)
}

/// `re.compile(r'p\s*cnf\s*(\d*)\s*(\d*)').match(line)`.
fn is_stats(line: &str) -> bool {
    line.strip_prefix('p')
        .is_some_and(|rest| rest.trim_start().starts_with("cnf"))
}

/// `int(lit)`.
fn int(lit: &str) -> Int {
    let text = lit.trim();
    let digits = text.strip_prefix(['+', '-']).unwrap_or(text);
    let plain = !digits.is_empty()
        && digits
            .split('_')
            .all(|part| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit()));
    if !plain {
        if text.is_ascii() {
            raise(
                ErrorKind::ValueError,
                format!("invalid literal for int() with base 10: '{lit}'"),
            );
        }
        crate::error::not_ported("int() of digits that are not ASCII");
    }
    let n: Int = digits.replace('_', "").parse().expect("digits");
    if text.starts_with('-') { -n } else { n }
}
