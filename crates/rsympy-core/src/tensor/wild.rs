//! Matching of tensors: `matches` of the classes of `sympy.tensor.tensor`,
//! and `_WildTensExpr`.
//!
//! `Tensor._get_symmetrized_forms` is a set in SymPy, and the first form in
//! it that matches wins: when several do, and not with the same result,
//! SymPy's answer hangs on the hash seed, and is not given here.

use super::tensor::*;
use crate::basic::Pattern;
use crate::error::{ErrorKind, needs_set_order, raise};
use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;
use crate::matching;
use crate::numbers::s;
use crate::ops;

type Match = Option<Repl>;

fn key_error(e: &Expr) -> ! {
    raise(ErrorKind::KeyError, e.to_string())
}

fn update(d: &mut Repl, m: Repl) {
    for (k, v) in m {
        d.insert(k, v);
    }
}

// ---------------------------------------------------------------------------
// _WildTensExpr

/// `_WildTensExpr(expr)`.
pub fn wild_tens_expr(expr: &Expr) -> Expr {
    if !is_tens_expr(expr) {
        raise(
            ErrorKind::TypeError,
            "_WildTensExpr expects a TensExpr as argument",
        );
    }
    Expr::make(C::WildTensExpr, Data::None, vec![expr.clone()])
}

/// `w(*indices)`: the expression with these free indices.
pub fn call_wild_tens_expr(w: &Expr, indices: &[Expr]) -> Expr {
    let expr = w.arg(0);
    let repl = get_free_indices(expr)
        .into_iter()
        .zip(indices.iter().cloned())
        .collect();
    replace_indices(expr, &repl)
}

/// `-w`.
pub fn neg_wild_tens_expr(w: &Expr) -> Expr {
    wild_tens_expr(&ops::mul(w.arg(0), &s::negative_one()))
}

/// `a + b` where `a` or `b` is a `_WildTensExpr`.
pub fn add_wild_tens_expr(a: &Expr, b: &Expr) -> Expr {
    if a.cls() != b.cls() {
        raise(
            ErrorKind::TypeError,
            format!("Cannot add {} to {}", a.class_name(), b.class_name()),
        );
    }
    wild_tens_expr(&ops::add(a.arg(0), b.arg(0)))
}

// ---------------------------------------------------------------------------
// matches

/// `_get_wilds(expr)`.
fn get_wilds(expr: &Expr) -> Vec<Expr> {
    let types = [
        C::Wild,
        C::WildFunction,
        C::WildTensor,
        C::WildTensorIndex,
        C::WildTensorHead,
    ];
    crate::basic::atoms(expr, &types.map(Pattern::Class))
}

/// `pattern.matches(expr, repl_dict, old)` for the classes of
/// `sympy.tensor.tensor` that have their own.
pub fn matches(pattern: &Expr, expr: &Expr, repl_dict: Option<&Repl>, old: bool) -> Match {
    match pattern.cls() {
        C::Tensor => tensor_matches(pattern, expr, repl_dict, old),
        C::WildTensor => wild_tensor_matches(pattern, expr, repl_dict),
        C::WildTensorIndex => index_matches(pattern, expr, repl_dict),
        C::TensMul => tens_mul_matches(pattern, expr, repl_dict, old),
        C::TensAdd => tens_add_matches(pattern, expr, repl_dict, old),
        _ => matching::basic_matches(pattern, expr, repl_dict, old),
    }
}

fn match1(pattern: &Expr, expr: &Expr) -> Match {
    matching::matches(pattern, expr, None, false)
}

/// `WildTensorIndex.matches(expr, repl_dict)`.
fn index_matches(this: &Expr, expr: &Expr, repl_dict: Option<&Repl>) -> Match {
    if !is_index(expr)
        || this.arg(1) != expr.arg(1)
        || !ignore_updown(this) && this.arg(2) != expr.arg(2)
    {
        return None;
    }
    let mut d = repl_dict.cloned().unwrap_or_default();
    d.insert(this.clone(), expr.clone());
    Some(d)
}

/// `TensExpr._matches_simple(expr, repl_dict)`: `self` has no wilds.
fn matches_simple(this: &Expr, expr: &Expr, repl_dict: &Repl) -> Match {
    let free = get_free_indices(this);
    if !is_tens_expr(expr) {
        if !free.is_empty() {
            return None;
        }
    } else {
        let other = get_free_indices(expr);
        if !free.iter().all(|i| other.contains(i)) || !other.iter().all(|i| free.contains(i)) {
            return None;
        }
    }
    (canon_bp(&ops::sub(this, expr)) == s::zero()).then(|| repl_dict.clone())
}

/// `self._get_symmetrized_forms()`.
fn symmetrized_forms(this: &Expr) -> Vec<Expr> {
    if !is_tensor(this) {
        no_attribute(this, "_get_symmetrized_forms");
    }
    let (_, gens) = symmetry_bsgs(head_symmetry(this.arg(0)));
    let rank = this.arg(0).arg(1).args().len();
    let mut forms = vec![this.clone()];
    let mut i = 0;
    while i < forms.len() {
        for p in &gens {
            let tens = &forms[i];
            let inds = get_indices(tens);
            let map = inds
                .iter()
                .cloned()
                .zip(p[..rank].iter().map(|&i| inds[i].clone()))
                .collect();
            let new = replace_indices(tens, &map);
            let new = mul_of(vec![
                Expr::integer(if p[rank] == rank { 1 } else { -1 }),
                new,
            ]);
            if !forms.contains(&new) {
                forms.push(new);
            }
        }
        i += 1;
    }
    forms
}

/// `Tensor.matches(expr, repl_dict, old)`.
fn tensor_matches(this: &Expr, expr: &Expr, repl_dict: Option<&Repl>, _old: bool) -> Match {
    let mut repl_dict = repl_dict.cloned().unwrap_or_default();
    if this == expr {
        return Some(repl_dict);
    }
    if !is_tensor(expr) || this.arg(0) != expr.arg(0) {
        return None;
    }
    // see if any of the index symmetries of expr allow a match
    let m = the_only(
        symmetrized_forms(expr)
            .iter()
            .filter_map(|e| tensor_matches_as_is(this, e, &repl_dict)),
    )?;
    update(&mut repl_dict, m);
    Some(repl_dict)
}

fn same(a: &Repl, b: &Repl) -> bool {
    a.len() == b.len() && a.iter().all(|(k, v)| b.get(k) == Some(v))
}

/// The one result that the forms in a Python set give.
fn the_only(mut results: impl Iterator<Item = Repl>) -> Match {
    let first = results.next()?;
    if results.any(|r| !same(&r, &first)) {
        needs_set_order(
            "matching a tensor in several ways: the first in the order of a Python set",
        );
    }
    Some(first)
}

/// `Tensor._matches(expr, repl_dict)`: without permuting indices.
fn tensor_matches_as_is(this: &Expr, expr: &Expr, repl_dict: &Repl) -> Match {
    let mut repl_dict = repl_dict.clone();
    if this == expr {
        return Some(repl_dict);
    }
    if !is_tensor(expr) || this.arg(0) != expr.arg(0) {
        return None;
    }
    let (s_indices, e_indices) = (get_indices(this), get_indices(expr));
    if s_indices.len() != e_indices.len() {
        return None;
    }
    for (s_ind, e_ind) in s_indices.iter().zip(&e_indices) {
        let m = match1(s_ind, e_ind)?;
        if conflicts(&repl_dict, s_ind, &m) {
            return None;
        }
        update(&mut repl_dict, m);
    }
    Some(repl_dict)
}

/// `-ind in repl_dict and -repl_dict[-ind] != m[ind]`.
fn conflicts(repl_dict: &Repl, ind: &Expr, m: &Repl) -> bool {
    match repl_dict.get(&neg_index(ind)) {
        None => false,
        Some(x) => neg_index(x) != *m.get(ind).unwrap_or_else(|| key_error(ind)),
    }
}

/// `WildTensor.matches(expr, repl_dict)`.
fn wild_tensor_matches(this: &Expr, expr: &Expr, repl_dict: Option<&Repl>) -> Match {
    if !is_tens_expr(expr) && *expr != s::one() {
        return None;
    }
    let mut repl_dict = repl_dict.cloned().unwrap_or_default();
    let indices = this.arg(1).args();
    if indices.is_empty() {
        // it may match tensors with any number of indices
        repl_dict.insert(this.clone(), expr.clone());
        return Some(repl_dict);
    }
    if !is_tens_expr(expr) {
        return None;
    }
    let expr_indices = get_free_indices(expr);
    if expr_indices.len() != indices.len() {
        return None;
    }
    if this.arg(0).arg(4).truthy() {
        let m = match_indices_ignoring_order(this, expr)?;
        update(&mut repl_dict, m);
    } else {
        for (i, e) in indices.iter().zip(&expr_indices) {
            update(&mut repl_dict, match1(i, e)?);
        }
    }
    repl_dict.insert(this.arg(0).clone(), wild_tens_expr(expr));
    Some(repl_dict)
}

/// `WildTensor._match_indices_ignoring_order(expr)`.
fn match_indices_ignoring_order(this: &Expr, expr: &Expr) -> Match {
    let mut repl_dict = Repl::new();
    let indices = this.arg(1).args();
    let mut matched: Vec<Expr> = vec![];
    // the indices that are not wild first, those that ignore up and down last
    for kind in 0..3 {
        let mine = indices.iter().filter(|i| {
            kind == match i.cls() {
                C::WildTensorIndex if ignore_updown(i) => 2,
                C::WildTensorIndex => 1,
                _ => 0,
            }
        });
        let mut remaining = get_indices(expr);
        remaining.retain(|i| !matched.contains(i));
        for ind in mine {
            let mut hit = false;
            for e_ind in &remaining {
                // (only the indices that are not wild skip what is taken)
                if kind == 0 && matched.contains(e_ind) {
                    continue;
                }
                if let Some(m) = match1(ind, e_ind) {
                    if kind > 0 && conflicts(&repl_dict, ind, &m) {
                        return None;
                    }
                    hit = true;
                    update(&mut repl_dict, m);
                    matched.push(e_ind.clone());
                    break;
                }
            }
            if !hit {
                return None;
            }
        }
    }
    (matched.len() >= indices.len()).then_some(repl_dict)
}

/// `TensAdd.matches(expr, repl_dict, old)`.
fn tens_add_matches(this: &Expr, expr: &Expr, repl_dict: Option<&Repl>, old: bool) -> Match {
    let mut repl_dict = repl_dict.cloned().unwrap_or_default();
    if !expr.is_cls(C::TensAdd) {
        return None;
    }
    if get_wilds(this).is_empty() {
        return matches_simple(this, expr, &repl_dict);
    }
    #[derive(PartialEq)]
    enum Kind {
        NonWild,
        OtherWild,
        WildTensor,
        Indexless,
    }
    let kind = |arg: &Expr| {
        let wilds = get_wilds(arg);
        if wilds.is_empty() {
            return Kind::NonWild;
        }
        let mut tensors = wilds.iter().filter(|w| w.is_cls(C::WildTensor)).peekable();
        if tensors.peek().is_none() {
            Kind::OtherWild
        } else if tensors.any(|w| get_indices(w).is_empty()) {
            Kind::Indexless
        } else {
            Kind::WildTensor
        }
    };
    let query = |k: Kind| -> Vec<&Expr> { this.args().iter().filter(|a| kind(a) == k).collect() };
    let targets: Vec<&Expr> = expr
        .args()
        .iter()
        .filter(|a| kind(a) == Kind::NonWild)
        .collect();
    // first the terms without wild tensors
    let mut matched: Vec<&Expr> = vec![];
    for q in query(Kind::NonWild) {
        let (e, m) = targets
            .iter()
            .filter(|e| !matched.contains(e))
            .find_map(|e| Some((*e, matching::matches(q, e, Some(&repl_dict), old)?)))?;
        update(&mut repl_dict, m);
        matched.push(e);
    }
    for k in [Kind::OtherWild, Kind::WildTensor, Kind::Indexless] {
        let by_component = k != Kind::OtherWild;
        let remaining: Vec<&Expr> = targets
            .iter()
            .filter(|e| !matched.contains(e))
            .copied()
            .collect();
        for w in query(k) {
            for e in &remaining {
                let Some(mut m) = match1(w, e) else { continue };
                matched.push(e);
                let key = if !by_component {
                    w
                } else if is_tensor(w) {
                    w.arg(0)
                } else {
                    no_attribute(w, "component")
                };
                if let Some(old) = repl_dict.get(key).cloned() {
                    let new = m.remove(key).unwrap_or_else(|| key_error(key));
                    repl_dict.insert(key.clone(), ops::add(&old, &new));
                }
                update(&mut repl_dict, m);
            }
        }
    }
    targets
        .iter()
        .all(|e| matched.contains(e))
        .then_some(repl_dict)
}

/// `TensMul.matches(expr, repl_dict, old)`, with `_matches_commutative`.
fn tens_mul_matches(this: &Expr, expr: &Expr, repl_dict: Option<&Repl>, old: bool) -> Match {
    let mut repl_dict = repl_dict.cloned().unwrap_or_default();
    if !expr
        .args()
        .iter()
        .all(|a| !is_tensor(a) || head_comm(a.arg(0)) == 0)
    {
        raise(
            ErrorKind::NotImplementedError,
            "Tensor matching not implemented for non-commuting tensors",
        );
    }
    let expr = if expr.is_cls(C::TensMul) {
        expr.clone()
    } else if expr.is_a(crate::generated::Tag::Expr) {
        tens_mul(vec![expr.clone()], false)
    } else {
        return None;
    };
    // none of the dummy indices may conflict with the values that are in
    // repl_dict already
    let taken: Vec<Expr> = repl_dict
        .values()
        .filter(|k| is_index(k))
        .cloned()
        .collect();
    let dedupe = |e: &Expr| dedupe_indices(e, &taken).unwrap_or_else(|| e.clone());
    let (this, expr) = (dedupe(this), dedupe(&expr));

    let expr_coeff = expr
        .args()
        .iter()
        .filter(|a| !is_tens_expr(a))
        .fold(s::one(), |a, b| ops::mul(&a, b));
    if this == expr {
        return Some(repl_dict);
    }
    if get_wilds(&this).is_empty() {
        return matches_simple(&this, &expr, &repl_dict);
    }
    // sift
    let part = |e: &Expr, f: &dyn Fn(&Expr) -> bool| -> Vec<Expr> {
        e.args().iter().filter(|a| f(a)).cloned().collect()
    };
    let is_wild = |a: &Expr| a.is_cls(C::WildTensor);
    let is_plain = |a: &Expr| is_tens_expr(a) && !is_wild(a);
    let query_wild = part(&this, &is_wild);
    let query_tensors = part(&this, &is_plain);
    let query_coeff = part(&this, &|a| !is_tens_expr(a));
    let expr_tensors = part(&expr, &is_plain);
    let expr_coeffs = part(&expr, &|a| !is_tens_expr(a));
    for (v, c) in [
        (query_coeff, coeff(&this)),
        (expr_coeffs, expr_coeff.clone()),
    ] {
        if !v.is_empty() && mul_of(v) != c {
            raise(
                ErrorKind::NotImplementedError,
                "Found something that we do not know to handle",
            );
        }
    }
    let heads = |v: &[Expr]| -> Vec<Vec<Expr>> {
        v.iter()
            .map(|x| try_components(x).unwrap_or_default())
            .collect()
    };
    let expr_heads = heads(&expr_tensors);
    if !heads(&query_tensors).iter().all(|h| expr_heads.contains(h)) {
        // some tensor heads in self are not present in the expr
        return None;
    }

    // match all non-wild tensors of self with tensors that compose expr
    if let Some(q_tensor) = query_tensors.first() {
        let forms = symmetrized_forms(q_tensor);
        let results = forms.iter().filter_map(|q_tens| {
            expr_tensors.iter().find_map(|e| {
                let sign = Expr::integer(if q_tens.is_cls(C::TensMul) { -1 } else { 1 });
                // (the sign is put into rem_query)
                let positive = ops::mul(&sign, q_tens);
                if !is_tensor(&positive) {
                    no_attribute(&positive, "_matches");
                }
                let m = tensor_matches_as_is(&positive, e, &Repl::new())?;
                let mut rest = vec![sign];
                rest.extend(part(&this, &|a| a != q_tensor));
                let rem_query = mul_of(rest);
                let rem_expr = mul_of(part(&expr, &|a| a != e));
                let mut tmp_repl = repl_dict.clone();
                update(&mut tmp_repl, m);
                let rem_m = matching::matches(&rem_query, &rem_expr, Some(&tmp_repl), false)?;
                // contracted indices must not be mapped to different ones
                let consistent = rem_m.iter().all(|(k, v)| {
                    !is_index(k) || rem_m.get(&neg_index(k)).is_none_or(|x| *x == neg_index(v))
                });
                consistent.then_some(rem_m)
            })
        });
        let rem_m = the_only(results)?;
        update(&mut repl_dict, rem_m);
        return Some(repl_dict);
    }

    // match the WildTensor instances which have indices
    let mut matched: Vec<Expr> = vec![];
    let (indexless, wilds): (Vec<Expr>, Vec<Expr>) = query_wild
        .into_iter()
        .partition(|x| get_free_indices(x).is_empty());
    for w in &wilds {
        let free_this_wild = get_free_indices(w);
        let to_try: Vec<Expr> = expr_tensors
            .iter()
            .filter(|t| {
                get_free_indices(t)
                    .iter()
                    .all(|i| free_this_wild.iter().any(|j| match1(j, i).is_some()))
            })
            .cloned()
            .collect();
        let m = match1(w, &mul_of(to_try.clone()))?;
        matched.extend(to_try);
        update(&mut repl_dict, m);
    }
    // match the indexless ones
    let mut remaining: Vec<Expr> = expr_tensors
        .into_iter()
        .filter(|t| !matched.contains(t))
        .collect();
    if let Some(w) = indexless.first() {
        remaining.insert(0, s::one());
        update(&mut repl_dict, match1(w, &mul_of(remaining))?);
    } else if !remaining.is_empty() {
        return None;
    }
    // match the coefficient
    let m = matching::matches(&coeff(&this), &expr_coeff, None, old)?;
    update(&mut repl_dict, m);
    Some(repl_dict)
}
