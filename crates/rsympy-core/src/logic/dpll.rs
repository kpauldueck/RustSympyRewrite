//! `sympy.logic.algorithms.dpll`: the first of SymPy's SAT solvers.

use std::collections::BTreeSet;

use crate::compare::sorted_default;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;

use super::boolalg::{
    conjuncts, disjuncts, find_predicates, invert, not, or, to_cnf, to_int_repr,
};
use super::inference::{Model, literal_symbol, pl_true};

/// What each number is.
pub type IntModel = Vec<(i64, bool)>;
type Clauses = Vec<BTreeSet<i64>>;

/// `dpll_satisfiable(expr)`; `None` for `False`.
pub fn dpll_satisfiable(expr: &Expr) -> Option<Model> {
    let clauses = conjuncts(&to_cnf(expr, false, false));
    if clauses.iter().any(|c| c.is_cls(C::BooleanFalse)) {
        return None;
    }
    let mut symbols = find_predicates(expr);
    sorted_default(&mut symbols);
    let ints = (1..=symbols.len() as i64).collect();
    let clauses = to_int_repr(&clauses, &symbols)
        .into_iter()
        .map(|c| c.into_iter().collect())
        .collect();
    let result = dpll_int_repr(clauses, ints, Vec::new())?;
    Some(
        result
            .into_iter()
            .map(|(k, v)| (symbols[k as usize - 1].clone(), v))
            .collect(),
    )
}

fn get<K: PartialEq>(model: &[(K, bool)], k: &K) -> Option<bool> {
    model.iter().find(|(x, _)| x == k).map(|(_, v)| *v)
}

fn set<K: PartialEq>(model: &mut Vec<(K, bool)>, k: K, v: bool) {
    match model.iter_mut().find(|(x, _)| *x == k) {
        Some(e) => e.1 = v,
        None => model.push((k, v)),
    }
}

/// `dpll_int_repr(clauses, symbols, model)`.
pub fn dpll_int_repr(
    mut clauses: Clauses,
    mut symbols: BTreeSet<i64>,
    mut model: IntModel,
) -> Option<IntModel> {
    let mut unit = find_unit_clause_int_repr(&clauses, &model);
    while let Some((p, value)) = unit {
        set(&mut model, p, value);
        remove(&mut symbols, p);
        clauses = unit_propagate_int_repr(&clauses, if value { p } else { -p });
        unit = find_unit_clause_int_repr(&clauses, &model);
    }
    let mut pure = find_pure_symbol_int_repr(&symbols, &clauses);
    while let Some((p, value)) = pure {
        set(&mut model, p, value);
        remove(&mut symbols, p);
        clauses = unit_propagate_int_repr(&clauses, if value { p } else { -p });
        pure = find_pure_symbol_int_repr(&symbols, &clauses);
    }
    let mut unknown = Vec::new();
    for c in clauses {
        match pl_true_int_repr(&c, &model) {
            Some(false) => return None,
            Some(true) => {}
            None => unknown.push(c),
        }
    }
    if unknown.is_empty() {
        return Some(model);
    }
    let Some(p) = symbols.pop_first() else {
        raise(ErrorKind::KeyError, "pop from an empty set")
    };
    let with = |v: bool| {
        let mut m = model.clone();
        set(&mut m, p, v);
        let clauses = unit_propagate_int_repr(&unknown, if v { p } else { -p });
        dpll_int_repr(clauses, symbols.clone(), m)
    };
    // (`or` also goes on after an empty model, which can't be here)
    with(true).or_else(|| with(false))
}

fn remove(symbols: &mut BTreeSet<i64>, p: i64) {
    if !symbols.remove(&p) {
        raise(ErrorKind::KeyError, p.to_string());
    }
}

/// `pl_true_int_repr(clause, model)`.
pub fn pl_true_int_repr(clause: &BTreeSet<i64>, model: &[(i64, bool)]) -> Option<bool> {
    let mut result = Some(false);
    for lit in clause {
        match get(model, &lit.abs()).map(|p| p != (*lit < 0)) {
            Some(true) => return Some(true),
            None => result = None,
            _ => {}
        }
    }
    result
}

/// `unit_propagate_int_repr(clauses, s)`.
pub fn unit_propagate_int_repr(clauses: &[BTreeSet<i64>], s: i64) -> Clauses {
    clauses
        .iter()
        .filter(|c| !c.contains(&s))
        .map(|c| c.iter().copied().filter(|x| *x != -s).collect())
        .collect()
}

/// `find_pure_symbol_int_repr(symbols, unknown_clauses)`; of more than
/// one, the smallest.
pub fn find_pure_symbol_int_repr(
    symbols: &BTreeSet<i64>,
    unknown: &[BTreeSet<i64>],
) -> Option<(i64, bool)> {
    let has = |l: i64| unknown.iter().any(|c| c.contains(&l));
    let pure = |value: bool| {
        symbols
            .iter()
            .copied()
            .find(|s| has(if value { *s } else { -s }) && !has(if value { -s } else { *s }))
            .map(|s| (s, value))
    };
    pure(true).or_else(|| pure(false))
}

/// `find_unit_clause_int_repr(clauses, model)`.
pub fn find_unit_clause_int_repr(
    clauses: &[BTreeSet<i64>],
    model: &[(i64, bool)],
) -> Option<(i64, bool)> {
    clauses.iter().find_map(|c| {
        let mut unbound = c.iter().filter(|l| get(model, &l.abs()).is_none());
        match (unbound.next(), unbound.next()) {
            (Some(p), None) => Some((p.abs(), *p > 0)),
            _ => None,
        }
    })
}

/// `dpll(clauses, symbols, model)`.
pub fn dpll(mut clauses: Vec<Expr>, mut symbols: Vec<Expr>, mut model: Model) -> Option<Model> {
    let remove = |symbols: &mut Vec<Expr>, p: &Expr| match symbols.iter().position(|x| x == p) {
        Some(i) => drop(symbols.remove(i)),
        None => raise(ErrorKind::ValueError, "list.remove(x): x not in list"),
    };
    let signed = |p: Expr, value: bool| if value { p } else { invert(&p) };
    while let Some((p, value)) = find_unit_clause(&clauses, &model) {
        set(&mut model, p.clone(), value);
        remove(&mut symbols, &p);
        clauses = unit_propagate(&clauses, &signed(p, value));
    }
    while let Some((p, value)) = find_pure_symbol(&symbols, &clauses) {
        set(&mut model, p.clone(), value);
        remove(&mut symbols, &p);
        clauses = unit_propagate(&clauses, &signed(p, value));
    }
    let mut unknown = Vec::new();
    for c in clauses {
        match pl_true(&c, &model, false) {
            Some(false) => return None,
            Some(true) => {}
            None => unknown.push(c),
        }
    }
    if unknown.is_empty() {
        return Some(model);
    }
    let Some(p) = symbols.pop() else {
        raise(ErrorKind::IndexError, "pop from empty list")
    };
    let mut yes = model.clone();
    set(&mut yes, p.clone(), true);
    set(&mut model, p.clone(), false);
    dpll(unit_propagate(&unknown, &p), symbols.clone(), yes)
        .or_else(|| dpll(unit_propagate(&unknown, &not(&p)), symbols, model))
}

/// `unit_propagate(clauses, symbol)`.
pub fn unit_propagate(clauses: &[Expr], symbol: &Expr) -> Vec<Expr> {
    let negated = invert(symbol);
    let mut out = Vec::new();
    for c in clauses {
        if !c.is_cls(C::Or) {
            out.push(c.clone());
            continue;
        }
        match c.args().iter().find(|a| **a == negated || *a == symbol) {
            Some(a) if *a == negated => out.push(or(c
                .args()
                .iter()
                .filter(|x| **x != negated)
                .cloned()
                .collect())),
            Some(_) => {}
            None => out.push(c.clone()),
        }
    }
    out
}

/// `find_pure_symbol(symbols, unknown_clauses)`.
pub fn find_pure_symbol(symbols: &[Expr], unknown: &[Expr]) -> Option<(Expr, bool)> {
    symbols.iter().find_map(|sym| {
        let has = |x: &Expr| unknown.iter().any(|c| disjuncts(c).contains(x));
        let (pos, neg) = (has(sym), has(&not(sym)));
        (pos != neg).then(|| (sym.clone(), pos))
    })
}

/// `find_unit_clause(clauses, model)`.
pub fn find_unit_clause(clauses: &[Expr], model: &[(Expr, bool)]) -> Option<(Expr, bool)> {
    clauses.iter().find_map(|clause| {
        let mut found = None;
        let mut n = 0;
        for literal in disjuncts(clause) {
            let sym = literal_symbol(&literal);
            if get(model, &sym).is_none() {
                n += 1;
                found = Some((sym, !literal.is_cls(C::Not)));
            }
        }
        found.filter(|_| n == 1)
    })
}
