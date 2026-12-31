//! `substitute_dummies`: a canonical choice of the summation indices, and
//! `PermutationOperator`.

use rsympy_num::InOrder;
use rsympy_num::{HashMap, HashSet};

use crate::add::add;
use crate::basic::{Pattern, SubsArgs, atoms, has, subs};
use crate::compare::{SortKey, default_sort_key, key_lt, py_sort_by, sorted_default};
use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{AssumptionKey, Expr};
use crate::functions::Hints;
use crate::functions::tensor::{above, below};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::protocol::dict_get;
use crate::printing::obj_from_py;
use crate::printing::str::StrPrinter;
use crate::py::PyDict;
use crate::symbol::{dummy, dummy_keys, symbol};

use super::operators::is_annihilator;
use super::operators::is_creator;

const DUMMY: Pattern = Pattern::Class(C::Dummy);

/// `substitute_dummies(expr)`
pub(crate) fn substitute_dummies(expr: &Expr) -> Expr {
    substitute_dummies_with(expr, false, None)
}

/// `letters[number]`, or a numbered name past their end.
fn letter(letters: &[String], prefix: &str, number: usize) -> String {
    match letters.get(number) {
        Some(l) => l.clone(),
        None => format!("{prefix}_{}", number - letters.len()),
    }
}

/// `substitute_dummies(expr, new_indices, pretty_indices)`
pub(crate) fn substitute_dummies_with(
    expr: &Expr,
    new_indices: bool,
    pretty_indices: Option<&Obj>,
) -> Expr {
    // setup the replacing dummies: above, below the Fermi level, general
    let letters = ["above", "below", "general"].map(|side| -> Vec<String> {
        let given = pretty_indices.and_then(|p| dict_get(p.as_dict(), &Obj::str(side)));
        let given = given.map_or(vec![], |v| dispatch::iterate(&v));
        given.iter().map(|l| obj_from_py(l).py_str()).collect()
    });
    let kind = |d: &Expr| match (above(d), below(d)) {
        (true, _) => 0,
        (_, true) => 1,
        _ => 2,
    };
    let mut dummies = atoms(expr, &[DUMMY]);
    if !new_indices {
        sorted_default(&mut dummies);
    }
    let mut indices: [Vec<Expr>; 3] = Default::default();
    for d in dummies {
        let k = kind(&d);
        let l1 = &mut indices[k];
        l1.push(if new_indices {
            let sym = letter(&letters[k], ["a", "i", "p"][k], l1.len());
            let assum = d.symbol_data().expect("a Dummy").assumptions0_items();
            let assum: Vec<_> = assum
                .into_iter()
                .map(|(k, v)| (AssumptionKey::new(k), v))
                .collect();
            dummy_keys(Some(&sym), None, &assum)
        } else {
            d
        });
    }

    let expr = expr.expand(true, &Hints::default());
    let terms = expr.add_args();
    let new_terms = terms.iter().map(|term| {
        let mut left = [0; 3];
        let mut subsdict: PyDict<Expr, Expr> = PyDict::new();
        for d in get_ordered_dummies(term, 0) {
            // (what is below and above counts as below here)
            let k = if below(&d) { 1 } else { kind(&d) };
            let Some(new) = indices[k].get(left[k]) else {
                not_ported("substitute_dummies: more dummies than before expand()")
            };
            left[k] += 1;
            subsdict.insert(d, new.clone());
        }
        subs(term, SubsArgs::Sequence(substitutions(&subsdict)), false)
    });
    add(new_terms.collect())
}

/// The order in which `substitute_dummies` replaces, so that one replacement
/// does not undo another.
fn substitutions(subsdict: &PyDict<Expr, Expr>) -> Vec<(Expr, Expr)> {
    let mut subslist = vec![];
    let mut final_subs = vec![];
    for (k, v) in subsdict.iter() {
        if k == v {
            continue;
        }
        match subsdict.get(v) {
            // We have a sequence of substitutions
            Some(next) if subsdict.contains_key(next) => {
                // (x, y) -> (y, x), we need a temporary variable
                let x = dummy(Some("x"), &[]);
                subslist.push((k.clone(), x.clone()));
                final_subs.push((x, v.clone()));
            }
            // (x, y) -> (y, a),  x->y must be done last but before
            // temporary variables are resolved
            Some(_) => final_subs.insert(0, (k.clone(), v.clone())),
            None => subslist.push((k.clone(), v.clone())),
        }
    }
    subslist.extend(final_subs);
    subslist
}

/// An entry of `pos_val`. Python cannot order a string and a number.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Pos {
    Side(char),
    At(usize),
}

/// What `_key(d)` gives: the mask, the masked factors, and the first and last
/// position if those do not say enough.
type DummyKey = (char, Vec<String>, Option<(Pos, Pos)>);

fn pos_lt(a: &Pos, b: &Pos) -> bool {
    match (a, b) {
        (Pos::Side(a), Pos::Side(b)) => a < b,
        (Pos::At(a), Pos::At(b)) => a < b,
        _ => raise(
            ErrorKind::TypeError,
            "'<' not supported between instances of 'str' and 'int'",
        ),
    }
}

/// `a < b` for the tuples.
fn dummy_key_lt(a: &DummyKey, b: &DummyKey) -> bool {
    match (&a.0, &a.1).cmp(&(&b.0, &b.1)) {
        std::cmp::Ordering::Less => return true,
        std::cmp::Ordering::Greater => return false,
        std::cmp::Ordering::Equal => {}
    }
    match (&a.2, &b.2) {
        (Some(a), Some(b)) if a.0 != b.0 => pos_lt(&a.0, &b.0),
        (Some(a), Some(b)) if a.1 != b.1 => pos_lt(&a.1, &b.1),
        (None, Some(_)) => true,
        _ => false,
    }
}

fn has_dups<T: std::hash::Hash + Eq>(items: impl IntoIterator<Item = T>) -> bool {
    let mut seen = HashSet::default();
    items.into_iter().any(|i| !seen.insert(i))
}

/// The factors of a term, with what `_get_ordered_dummies` knows of each.
struct Factor {
    fac: Expr,
    dums: Vec<Expr>,
    text: String,
}

/// `_get_ordered_dummies(mul)`: the Dummies in the canonical order of the
/// term. `counter` is `_symbol_factory._counter`.
pub(crate) fn get_ordered_dummies(mul: &Expr, counter: usize) -> Vec<Expr> {
    let printer = StrPrinter::key_printer();
    let mut factors: Vec<Factor> = vec![];
    for fac in mul.mul_args() {
        if factors.iter().all(|f| f.fac != fac) {
            factors.push(Factor {
                dums: atoms(&fac, &[DUMMY]),
                text: printer.doprint(&fac),
                fac,
            });
        }
    }
    // (a set in SymPy: the order of Dummies that nothing tells apart is not
    // fixed there)
    let mut all_dums: Vec<Expr> = vec![];
    for d in factors.iter().flat_map(|f| &f.dums) {
        if !all_dums.contains(d) {
            all_dums.push(d.clone());
        }
    }
    let texts: HashMap<&Expr, (String, char)> = all_dums
        .iter()
        .map(|d| {
            let mask = match (below(d), above(d)) {
                (true, _) => '0',
                (_, true) => '1',
                _ => '2',
            };
            (d, (printer.doprint(d), mask))
        })
        .collect();

    let dumkey: Vec<(Expr, DummyKey)> = all_dums
        .iter()
        .map(|d| (d.clone(), dummy_key(d, &factors, &texts)))
        .collect();
    let mut result = dumkey.clone();
    py_sort_by(&mut result, |a, b| dummy_key_lt(&a.1, &b.1));
    let result = result.into_iter().map(|(d, _)| d).collect();
    if !has_dups(dumkey.iter().map(|(_, k)| k)) {
        return result;
    }

    // We have ambiguities
    let mut unordered: PyDict<DummyKey, Vec<Expr>> = PyDict::new();
    for (d, k) in dumkey {
        unordered.setdefault_with(k, Vec::new).push(d);
    }
    let mut groups: Vec<(&DummyKey, &Vec<Expr>)> =
        unordered.iter().filter(|(_, v)| v.len() > 1).collect();
    py_sort_by(&mut groups, |a, b| dummy_key_lt(a.0, b.0));
    let groups = groups.into_iter().map(|(_, v)| v.clone()).collect();
    determine_ambiguous(mul, result, groups, counter)
}

/// `_key(d)` of `_get_ordered_dummies`
fn dummy_key(d: &Expr, factors: &[Factor], texts: &HashMap<&Expr, (String, char)>) -> DummyKey {
    let mask = |text: &str, d: &Expr| {
        let (name, mask) = &texts[d];
        text.replace(name.as_str(), &mask.to_string())
    };
    // (the factor, its text with the other dummies masked, with all masked)
    let mut dumstruct: Vec<(&Factor, String, String)> = vec![];
    let with_d: Vec<&Factor> = factors.iter().filter(|f| f.dums.contains(d)).collect();
    let other_dums: Vec<&Expr> = with_d
        .iter()
        .flat_map(|f| &f.dums)
        .filter(|d2| *d2 != d)
        .collect();
    for f in with_d {
        let masked = other_dums.iter().fold(f.text.clone(), |t, d2| mask(&t, d2));
        let all_masked = mask(&masked, d);
        dumstruct.push((f, masked, all_masked));
    }
    let dup = has_dups(dumstruct.iter().map(|(_, _, t)| t));
    let kind = texts[d].1;
    // (a stable sort by the masked text, of the factors and the texts)
    dumstruct.in_order_by(|a, b| a.2.cmp(&b.2));
    let all_masked = dumstruct.iter().map(|(_, _, t)| t.clone()).collect();
    // dup of the masked factors: the positions say nothing more
    if dup {
        return (kind, all_masked, None);
    }

    let mut pos_val = vec![];
    for (f, masked, _) in &dumstruct {
        let fac = &f.fac;
        match fac.cls() {
            C::AntiSymmetricTensor => {
                if fac.arg(1).args().contains(d) {
                    pos_val.push(Pos::Side('u'));
                }
                if fac.arg(2).args().contains(d) {
                    pos_val.push(Pos::Side('l'));
                }
            }
            _ if is_creator(fac) => pos_val.push(Pos::Side('u')),
            _ if is_annihilator(fac) => pos_val.push(Pos::Side('l')),
            C::NO => {
                let ops = fac.arg(0).args().iter();
                for op in ops.filter(|op| has(op, &[Pattern::Expr(d.clone())])) {
                    pos_val.push(Pos::Side(if is_creator(op) { 'u' } else { 'l' }));
                }
            }
            // fallback to position in string representation
            _ => {
                let at = masked.match_indices(texts[d].0.as_str());
                pos_val.extend(at.map(|(i, _)| Pos::At(masked[..i].chars().count())));
            }
        }
    }
    let (Some(first), Some(last)) = (pos_val.first(), pos_val.last()) else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    (kind, all_masked, Some((first.clone(), last.clone())))
}

/// `_determine_ambiguous(term, ordered, ambiguous_groups)`: replaces one
/// Dummy that is settled by a symbol, which tells others apart, and starts
/// again.
fn determine_ambiguous(
    term: &Expr,
    mut ordered: Vec<Expr>,
    mut ambiguous_groups: Vec<Vec<Expr>>,
    mut counter: usize,
) -> Vec<Expr> {
    // ambiguous_groups are to be sorted; the settled Dummies are not in any
    let mut all_ordered: Vec<Expr> = ordered
        .iter()
        .filter(|d| !ambiguous_groups.iter().any(|g| g.contains(d)))
        .cloned()
        .collect();
    if all_ordered.is_empty() {
        // If all are ambiguous, we may just pick one
        let d = ordered
            .iter()
            .find(|d| ambiguous_groups[0].contains(d))
            .expect("a group has dummies")
            .clone();
        ambiguous_groups[0].retain(|e| *e != d);
        all_ordered.push(d);
    }
    let subslist = ordered.iter().filter(|d| all_ordered.contains(d)).map(|d| {
        let nondum = symbol(&format!("_]\"]_{counter}"));
        counter += 1;
        (d.clone(), nondum)
    });
    let newterm = subs(term, SubsArgs::Sequence(subslist.collect()), false);
    let neworder = get_ordered_dummies(&newterm, counter);

    // update ordering with new information
    for group in ambiguous_groups {
        let mut ordered_group = neworder.iter().filter(|d| group.contains(d));
        for d in &mut ordered {
            if group.contains(d) {
                let Some(next) = ordered_group.next() else {
                    raise(ErrorKind::IndexError, "pop from empty list");
                };
                *d = next.clone();
            }
        }
    }
    ordered
}

// ---------------------------------------------------------------------------
// PermutationOperator

/// `PermutationOperator(i, j)`
pub(crate) fn permutation_operator(i: Expr, j: Expr) -> Expr {
    let mut ij = [i, j];
    sorted_default(&mut ij);
    raw(C::PermutationOperator, ij.to_vec())
}

/// `PermutationOperator.get_permuted(expr)`: `-expr` with permuted indices.
pub(crate) fn get_permuted(e: &Expr, expr: &Expr) -> Expr {
    let (i, j) = (e.arg(0), e.arg(1));
    let contains = |i: &Expr| has(expr, &[Pattern::Expr(i.clone())]);
    if !(contains(i) && contains(j)) {
        return expr.clone();
    }
    let tmp = dummy(None, &[]);
    let expr = expr.subs(i, &tmp).subs(j, i).subs(&tmp, j);
    ops::mul(&s::negative_one(), &expr)
}

/// `_get_indices(expr, ind)`
fn get_indices(expr: &Expr, ind: &[Expr], out: &mut Vec<Expr>) {
    for arg in expr.args() {
        if ind.contains(arg) {
            out.push(arg.clone());
        } else {
            get_indices(arg, ind, out);
        }
    }
}

/// `_choose_one_to_keep(a, b, ind)`: the term whose indices come first.
fn choose_one_to_keep(a: Expr, b: Expr, ind: &[Expr]) -> Expr {
    // default_sort_key of the list of indices: its length, then each
    let key = |e: &Expr| {
        let mut found = vec![];
        get_indices(e, ind, &mut found);
        SortKey::tuple(vec![
            SortKey::Int(found.len() as i64),
            SortKey::tuple(
                found
                    .iter()
                    .map(|i| default_sort_key(i, None))
                    .collect::<Vec<_>>(),
            ),
        ])
    };
    if key_lt(&key(&b), &key(&a)) { b } else { a }
}

/// `simplify_index_permutations(expr, permutation_operators)`
pub(crate) fn simplify_index_permutations(expr: &Expr, permutation_operators: &[Expr]) -> Expr {
    let expr = expr.expand(true, &Hints::default());
    if !expr.is_Add() {
        return expr;
    }
    // (sets in SymPy)
    let mut terms: Vec<Expr> = expr.args().to_vec();
    for p in permutation_operators {
        if !p.is_cls(C::PermutationOperator) {
            super::no_attribute(p, "get_permuted");
        }
        let mut new_terms: Vec<Expr> = vec![];
        let mut on_hold: Vec<Expr> = vec![];
        let put = |set: &mut Vec<Expr>, e: Expr| {
            if !set.contains(&e) {
                set.push(e);
            }
        };
        while !terms.is_empty() {
            let term = terms.remove(0);
            let permuted = get_permuted(p, &term);
            let mut take = |e: &Expr| {
                [&mut terms, &mut on_hold].into_iter().any(|set| {
                    let at = set.iter().position(|t| t == e);
                    at.map(|i| set.remove(i)).is_some()
                })
            };
            if take(&permuted) {
                let keep = choose_one_to_keep(term, permuted, p.args());
                put(&mut new_terms, ops::mul(p, &keep));
                continue;
            }
            // Some terms must get a second chance because the permuted term
            // may already have canonical dummy ordering
            let canonical = substitute_dummies(&permuted);
            if canonical == permuted {
                put(&mut on_hold, term);
            } else if take(&canonical) {
                let keep = choose_one_to_keep(term, canonical, p.args());
                put(&mut new_terms, ops::mul(p, &keep));
            } else {
                put(&mut new_terms, term);
            }
        }
        for t in on_hold {
            put(&mut new_terms, t);
        }
        terms = new_terms;
    }
    add(terms)
}
