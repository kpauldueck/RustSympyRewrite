//! `sympy.combinatorics`, as far as other modules need it.
//!
//! [`perm_af`] and [`tensor_can`] work on plain array forms
//! (`Permutation._array_form`); [`permutation`] and [`array_form`] go from
//! and to `Permutation` objects.

use std::sync::Arc;

use crate::error::not_ported;
use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;
use crate::printing::str::StrSettings;

pub mod perm_af;
pub(crate) mod routes;
pub mod tensor_can;

/// `Permutation(array_form)` for a valid array form.
pub fn permutation(p: perm_af::Perm) -> Expr {
    Expr::make(C::Permutation, Data::Permutation(Arc::from(p)), vec![])
}

/// `p._array_form`.
pub fn array_form(p: &Expr) -> &[usize] {
    match p.data() {
        Data::Permutation(p) => p,
        _ => not_ported(format!("a {} as a Permutation", p.class_name())),
    }
}

/// `p.cyclic_form`: the cycles of more than one element, each from its
/// least element.
pub fn cyclic_form(p: &[usize]) -> Vec<Vec<usize>> {
    let mut seen = vec![false; p.len()];
    let mut out = vec![];
    for i in 0..p.len() {
        let mut cycle = vec![];
        let mut j = i;
        while !seen[j] {
            seen[j] = true;
            cycle.push(j);
            j = p[j];
        }
        if cycle.len() > 1 {
            out.push(cycle);
        }
    }
    out
}

/// `StrPrinter._print_Permutation(p)`.
pub(crate) fn permutation_str(p: &Expr, settings: &StrSettings) -> String {
    let p = array_form(p);
    if !settings.perm_cyclic {
        let shown = |v: &[usize]| format!("{v:?}");
        let Some(last) = (0..p.len()).rev().find(|&i| p[i] != i) else {
            return if p.len() < 5 {
                format!("Permutation({})", shown(p))
            } else {
                format!("Permutation([], size={})", p.len())
            };
        };
        let trim = format!("{}, size={}", shown(&p[..=last]), p.len());
        let full = shown(p);
        let short = if trim.len() < full.len() { trim } else { full };
        return format!("Permutation({short})");
    }
    if p.is_empty() {
        return "()".to_string();
    }
    let cycles = cyclic_form(p);
    let big = p.len() - 1;
    let mut s = String::new();
    // the last element, if it is a singleton, comes first
    if p[big] == big {
        s = format!("({big})");
    }
    for c in cycles {
        let c: Vec<String> = c.iter().map(usize::to_string).collect();
        s.push_str(&format!("({})", c.join(" ")));
    }
    s
}
