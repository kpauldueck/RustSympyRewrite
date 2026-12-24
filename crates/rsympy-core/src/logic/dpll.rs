//! `sympy.logic.algorithms.dpll`: the first of SymPy's SAT solvers.

use crate::compare::sorted_default;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::py::PyIntSet;

use rsympy_num::Int;

use super::boolalg::{conjuncts, disjuncts, find_predicates, invert, not, or, to_cnf, to_int_repr};
use super::inference::{Model, literal_symbol, pl_true};

/// What each number is.
pub type IntModel = Vec<(i64, bool)>;
type Clauses = Vec<PyIntSet>;

/// `dpll_satisfiable(expr)`; `None` for `False`.
pub fn dpll_satisfiable(expr: &Expr) -> Option<Model> {
    let clauses = conjuncts(&to_cnf(expr, false, false));
    if clauses.iter().any(|c| c.is_cls(C::BooleanFalse)) {
        return None;
    }
    let mut symbols = find_predicates(expr);
    sorted_default(&mut symbols);
    let ints = (1..=symbols.len() as i64).map(Int::from).collect();
    let clauses = to_int_repr(&clauses, &symbols)
        .into_iter()
        .map(|c| c.into_iter().map(Int::from).collect())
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

fn int(lit: &Int) -> i64 {
    lit.as_i64().expect("a literal")
}

/// `dpll_int_repr(clauses, symbols, model)`.
pub fn dpll_int_repr(
    mut clauses: Clauses,
    mut symbols: PyIntSet,
    mut model: IntModel,
) -> Option<IntModel> {
    let step =
        |found: (i64, bool), clauses: &mut Clauses, symbols: &mut PyIntSet, model: &mut _| {
            let (p, value) = found;
            set(model, p, value);
            if !symbols.discard(&Int::from(p)) {
                raise(ErrorKind::KeyError, p.to_string());
            }
            *clauses = unit_propagate_int_repr(clauses, if value { p } else { -p });
        };
    while let Some(found) = find_unit_clause_int_repr(&clauses, &model) {
        step(found, &mut clauses, &mut symbols, &mut model);
    }
    while let Some(found) = find_pure_symbol_int_repr(&symbols, &clauses) {
        step(found, &mut clauses, &mut symbols, &mut model);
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
    let Some(p) = symbols.pop() else {
        raise(ErrorKind::KeyError, "'pop from an empty set'")
    };
    let p = int(&p);
    let mut without = model.clone();
    set(&mut model, p, true);
    set(&mut without, p, false);
    let copy = symbols.copy();
    // (`or` also goes on after an empty model, which can't be here)
    dpll_int_repr(unit_propagate_int_repr(&unknown, p), symbols, model)
        .or_else(|| dpll_int_repr(unit_propagate_int_repr(&unknown, -p), copy, without))
}

/// `pl_true_int_repr(clause, model)`.
pub fn pl_true_int_repr(clause: &PyIntSet, model: &[(i64, bool)]) -> Option<bool> {
    let mut result = Some(false);
    for lit in clause.iter().map(int) {
        match get(model, &lit.abs()).map(|p| p != (lit < 0)) {
            Some(true) => return Some(true),
            None => result = None,
            _ => {}
        }
    }
    result
}

/// `unit_propagate_int_repr(clauses, s)`.
pub fn unit_propagate_int_repr(clauses: &[PyIntSet], s: i64) -> Clauses {
    let negated = PyIntSet::from_iter([Int::from(-s)]);
    let s = Int::from(s);
    clauses
        .iter()
        .filter(|c| !c.contains(&s))
        .map(|c| c.difference(&negated))
        .collect()
}

/// `find_pure_symbol_int_repr(symbols, unknown_clauses)`.
pub fn find_pure_symbol_int_repr(symbols: &PyIntSet, unknown: &[PyIntSet]) -> Option<(i64, bool)> {
    let mut all = PyIntSet::new();
    for clause in unknown {
        all.merge(clause);
    }
    let found_pos = all.intersection(symbols);
    // (with a list, which is gone through in its order)
    let found_neg: PyIntSet = symbols
        .iter()
        .map(|s| -s)
        .filter(|s| all.contains(s))
        .collect();
    let pure = |found: &PyIntSet, others: &PyIntSet| {
        found.iter().find(|p| !others.contains(&-*p)).map(int)
    };
    pure(&found_pos, &found_neg)
        .map(|p| (p, true))
        .or_else(|| pure(&found_neg, &found_pos).map(|p| (-p, false)))
}

/// `find_unit_clause_int_repr(clauses, model)`.
pub fn find_unit_clause_int_repr(
    clauses: &[PyIntSet],
    model: &[(i64, bool)],
) -> Option<(i64, bool)> {
    clauses.iter().find_map(|c| {
        let mut unbound = c.iter().map(int).filter(|l| get(model, &l.abs()).is_none());
        match (unbound.next(), unbound.next()) {
            (Some(p), None) => Some((p.abs(), p > 0)),
            _ => None,
        }
    })
}

/// `dpll(clauses, symbols, model)`.
/// It removes the symbols that it sets from `symbols`.
pub fn dpll(mut clauses: Vec<Expr>, symbols: &mut Vec<Expr>, mut model: Model) -> Option<Model> {
    let remove = |symbols: &mut Vec<Expr>, p: &Expr| match symbols.iter().position(|x| x == p) {
        Some(i) => drop(symbols.remove(i)),
        None => raise(ErrorKind::ValueError, "list.remove(x): x not in list"),
    };
    let signed = |p: Expr, value: bool| if value { p } else { invert(&p) };
    while let Some((p, value)) = find_unit_clause(&clauses, &model) {
        set(&mut model, p.clone(), value);
        remove(symbols, &p);
        clauses = unit_propagate(&clauses, &signed(p, value));
    }
    while let Some((p, value)) = find_pure_symbol(symbols, &clauses) {
        set(&mut model, p.clone(), value);
        remove(symbols, &p);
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
    // (`symbols_copy = symbols[:]`)
    let mut copy = symbols.clone();
    dpll(unit_propagate(&unknown, &p), symbols, yes)
        .or_else(|| dpll(unit_propagate(&unknown, &not(&p)), &mut copy, model))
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
