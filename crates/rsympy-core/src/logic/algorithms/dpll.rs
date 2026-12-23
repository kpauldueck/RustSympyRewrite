//! `sympy.logic.algorithms.dpll`: the plain DPLL algorithm, on ints and on
//! expressions.

use crate::assumptions::cnf::{argset, in_any_order};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::logic::boolalg::{conjuncts, disjuncts, find_predicates, not, or, to_cnf};
use crate::logic::inference::{PlTrue, literal_symbol, pl_true};
use crate::numbers::s;
use crate::py::PyDict;
use crate::pyhash::PySet;

/// A partial assignment.
pub type Assignment<K> = PyDict<K, bool>;

/// `dpll_satisfiable(expr)`: a model, or `None` (SymPy: `False`).
pub fn dpll_satisfiable(expr: &Expr) -> Option<Assignment<Expr>> {
    let mut models = in_any_order(|| find_model(expr));
    let items = |m: &Option<Assignment<Expr>>| -> Option<Vec<(Expr, bool)>> {
        Some(m.as_ref()?.iter().map(|(k, v)| (k.clone(), *v)).collect())
    };
    let first = items(&models[0]);
    if models[1..].iter().any(|m| items(m) != first) {
        not_ported("a model that depends on how an And or Or was made");
    }
    models.swap_remove(0)
}

fn find_model(expr: &Expr) -> Option<Assignment<Expr>> {
    let clauses = argset(&conjuncts(&to_cnf(expr, false, false)));
    if clauses.contains(&s::false_()) {
        return None;
    }
    let mut symbols = find_predicates(expr);
    crate::compare::sorted_default(&mut symbols);
    let symbols_int_repr = (1..=symbols.len() as i64).collect();
    let clauses_int_repr = clauses
        .iter()
        .map(|c| clause_int_repr(c, &symbols))
        .collect();
    let result = dpll_int_repr(clauses_int_repr, symbols_int_repr, PyDict::new())?;
    Some(
        result
            .into_iter()
            .map(|(key, value)| (symbols[key as usize - 1].clone(), value))
            .collect(),
    )
}

/// A clause of `to_int_repr(clauses, symbols)`, in the order of its set.
fn clause_int_repr(clause: &Expr, symbols: &[Expr]) -> PySet<i64> {
    let number = |e: &Expr| -> i64 {
        match symbols.iter().position(|x| x == e) {
            Some(i) => i as i64 + 1,
            None => raise(ErrorKind::KeyError, format!("{e}")),
        }
    };
    argset(&disjuncts(clause))
        .iter()
        .map(|arg| {
            if arg.is_cls(C::Not) {
                -number(arg.arg(0))
            } else {
                number(arg)
            }
        })
        .collect()
}

/// `dpll(clauses, symbols, model)`: satisfiability in a partial model.
pub fn dpll(
    mut clauses: Vec<Expr>,
    mut symbols: Vec<Expr>,
    mut model: Assignment<Expr>,
) -> Option<Assignment<Expr>> {
    let set = |model: &mut Assignment<Expr>, symbols: &mut Vec<Expr>, p: Expr, value: bool| {
        model.insert(p.clone(), value);
        match symbols.iter().position(|x| *x == p) {
            Some(i) => symbols.remove(i),
            None => raise(ErrorKind::ValueError, "list.remove(x): x not in list"),
        };
        if value { p } else { not(&p) }
    };
    // compute DP kernel
    while let Some((p, value)) = find_unit_clause(&clauses, &model) {
        let p = set(&mut model, &mut symbols, p, value);
        clauses = unit_propagate(&clauses, &p);
    }
    while let Some((p, value)) = find_pure_symbol(&symbols, &clauses) {
        let p = set(&mut model, &mut symbols, p, value);
        clauses = unit_propagate(&clauses, &p);
    }
    // end DP kernel
    let given: PyDict<Expr, Option<bool>> =
        model.iter().map(|(k, v)| (k.clone(), Some(*v))).collect();
    let mut unknown_clauses = Vec::new();
    for c in &clauses {
        match pl_true(c, &given, false) {
            PlTrue::Bool(Some(false)) => return None,
            PlTrue::Bool(Some(true)) => {}
            _ => unknown_clauses.push(c.clone()),
        }
    }
    if unknown_clauses.is_empty() || clauses.is_empty() {
        return Some(model);
    }
    let Some(p) = symbols.pop() else {
        raise(ErrorKind::IndexError, "pop from empty list");
    };
    let mut model_copy = model.clone();
    model.insert(p.clone(), true);
    model_copy.insert(p.clone(), false);
    dpll(unit_propagate(&unknown_clauses, &p), symbols.clone(), model).or_else(|| {
        dpll(
            unit_propagate(&unknown_clauses, &not(&p)),
            symbols,
            model_copy,
        )
    })
}

/// `dpll_int_repr(clauses, symbols, model)`.
pub fn dpll_int_repr(
    mut clauses: Vec<PySet<i64>>,
    mut symbols: PySet<i64>,
    mut model: Assignment<i64>,
) -> Option<Assignment<i64>> {
    let set = |model: &mut Assignment<i64>, symbols: &mut PySet<i64>, p: i64, value: bool| {
        model.insert(p, value);
        if !symbols.discard(&p) {
            raise(ErrorKind::KeyError, p.to_string());
        }
        if value { p } else { -p }
    };
    // compute DP kernel
    while let Some((p, value)) = find_unit_clause_int_repr(&clauses, &model) {
        let p = set(&mut model, &mut symbols, p, value);
        clauses = unit_propagate_int_repr(&clauses, p);
    }
    loop {
        let negated: Vec<i64> = symbols.iter().map(|s| -s).collect();
        let Some((p, value)) = pure_symbol(&clauses, |all| all.intersection(&symbols), &negated)
        else {
            break;
        };
        let p = set(&mut model, &mut symbols, p, value);
        clauses = unit_propagate_int_repr(&clauses, p);
    }
    // end DP kernel
    let mut unknown_clauses = Vec::new();
    for c in clauses {
        match pl_true_int_repr(c.iter().copied(), &model) {
            Some(false) => return None,
            Some(true) => {}
            None => unknown_clauses.push(c),
        }
    }
    if unknown_clauses.is_empty() {
        return Some(model);
    }
    let Some(p) = symbols.pop() else {
        raise(ErrorKind::KeyError, "pop from an empty set");
    };
    let mut model_copy = model.clone();
    model.insert(p, true);
    model_copy.insert(p, false);
    let symbols_copy = symbols.copy();
    dpll_int_repr(unit_propagate_int_repr(&unknown_clauses, p), symbols, model).or_else(|| {
        dpll_int_repr(
            unit_propagate_int_repr(&unknown_clauses, -p),
            symbols_copy,
            model_copy,
        )
    })
}

/// `pl_true_int_repr(clause, model)`.
pub fn pl_true_int_repr(
    clause: impl IntoIterator<Item = i64>,
    model: &Assignment<i64>,
) -> Option<bool> {
    let mut result = Some(false);
    for lit in clause {
        let p = model.get(&lit.abs()).map(|p| *p != (lit < 0));
        match p {
            Some(true) => return Some(true),
            Some(false) => {}
            None => result = None,
        }
    }
    result
}

/// `unit_propagate(clauses, symbol)`: the clauses that `symbol` does not
/// satisfy, without its negation.
pub fn unit_propagate(clauses: &[Expr], symbol: &Expr) -> Vec<Expr> {
    let negated = not(symbol);
    let mut output = Vec::new();
    'clauses: for c in clauses {
        if c.is_cls(C::Or) {
            for arg in c.args() {
                if *arg == negated {
                    let rest = c.args().iter().filter(|x| **x != negated);
                    output.push(or(rest.cloned().collect()));
                    continue 'clauses;
                }
                if arg == symbol {
                    continue 'clauses;
                }
            }
        }
        output.push(c.clone());
    }
    output
}

/// `unit_propagate_int_repr(clauses, s)`.
pub fn unit_propagate_int_repr(clauses: &[PySet<i64>], s: i64) -> Vec<PySet<i64>> {
    let negated: PySet<i64> = [-s].into_iter().collect();
    clauses
        .iter()
        .filter(|c| !c.contains(&s))
        .map(|c| c.difference(&negated))
        .collect()
}

/// `find_pure_symbol(symbols, unknown_clauses)`: a symbol that appears only
/// as a positive literal, or only as a negative one, with that sign.
pub fn find_pure_symbol(symbols: &[Expr], unknown_clauses: &[Expr]) -> Option<(Expr, bool)> {
    let clauses: Vec<Vec<Expr>> = unknown_clauses.iter().map(disjuncts).collect();
    for sym in symbols {
        let negated = not(sym);
        let found_pos = clauses.iter().any(|c| c.contains(sym));
        let found_neg = clauses.iter().any(|c| c.contains(&negated));
        if found_pos != found_neg {
            return Some((sym.clone(), found_pos));
        }
    }
    None
}

/// `find_pure_symbol_int_repr(symbols, unknown_clauses)`, for a list of
/// symbols.
pub fn find_pure_symbol_int_repr(
    symbols: &[i64],
    unknown_clauses: &[PySet<i64>],
) -> Option<(i64, bool)> {
    let negated: Vec<i64> = symbols.iter().map(|s| -s).collect();
    pure_symbol(unknown_clauses, |all| common(all, symbols), &negated)
}

/// `all.intersection(list)`.
fn common(all: &PySet<i64>, list: &[i64]) -> PySet<i64> {
    list.iter().copied().filter(|k| all.contains(k)).collect()
}

fn pure_symbol(
    clauses: &[PySet<i64>],
    found_pos: impl Fn(&PySet<i64>) -> PySet<i64>,
    negated: &[i64],
) -> Option<(i64, bool)> {
    let mut all_symbols = PySet::new();
    for c in clauses {
        all_symbols.update(c);
    }
    let found_pos = found_pos(&all_symbols);
    let found_neg = common(&all_symbols, negated);
    if let Some(p) = found_pos.iter().find(|p| !found_neg.contains(&-**p)) {
        return Some((*p, true));
    }
    let p = found_neg.iter().find(|p| !found_pos.contains(&-**p))?;
    Some((-p, false))
}

/// `find_unit_clause(clauses, model)`: the symbol and the value of a clause
/// with only one variable that is not in the model.
pub fn find_unit_clause(clauses: &[Expr], model: &Assignment<Expr>) -> Option<(Expr, bool)> {
    for clause in clauses {
        let mut unbound = Vec::new();
        for literal in disjuncts(clause) {
            let sym = literal_symbol(&literal);
            if !model.contains_key(&sym) {
                unbound.push((sym, !literal.is_cls(C::Not)));
            }
        }
        if unbound.len() == 1 {
            return unbound.pop();
        }
    }
    None
}

/// `find_unit_clause_int_repr(clauses, model)`.
pub fn find_unit_clause_int_repr(
    clauses: &[PySet<i64>],
    model: &Assignment<i64>,
) -> Option<(i64, bool)> {
    // bound = set(model) | {-sym for sym in model}
    let bound = |lit: &i64| model.contains_key(lit) || model.contains_key(&-lit);
    for clause in clauses {
        let mut unbound = clause.iter().filter(|lit| !bound(lit));
        if let (Some(p), None) = (unbound.next(), unbound.next()) {
            return Some((p.abs(), *p >= 0));
        }
    }
    None
}
