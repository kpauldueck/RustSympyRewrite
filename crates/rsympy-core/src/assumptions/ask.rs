//! `sympy.assumptions.ask`: the `ask` function.

use std::rc::Rc;

use super::assume::{eval_ask, global_assumptions};
use super::cnf::{CNF, Clause, EncodedCNF, EncodedClause, Literal, clause};
use super::lra_satask::lra_satask;
use super::relation::equality::binrelpred;
use super::satask::{satask, satisfiable};
use super::{
    ALL_KNOWN_FACTS, KNOWN_FACTS_DICT, P, apply, arguments, function, has_boolean_kind, is_applied,
    is_predicate,
};
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::printing::str::sstr;
use crate::pyhash::PySet;
use crate::relational::Fuzzy;

/// `ask(proposition, assumptions)` in the context of the global assumptions:
/// whether the proposition is true, `None` if that cannot be determined.
/// Without assumptions, `assumptions` is `S.true`.
///
/// Raises `TypeError` for what is no logical expression and `ValueError` for
/// inconsistent assumptions.
pub fn ask(proposition: &Expr, assumptions: &Expr) -> Option<bool> {
    ask_in(proposition, assumptions, &global_assumptions())
}

/// `ask(proposition, assumptions, context)`.
pub fn ask_in(proposition: &Expr, assumptions: &Expr, context: &[Expr]) -> Option<bool> {
    for (e, what) in [(proposition, "proposition"), (assumptions, "assumptions")] {
        if is_predicate(e) || !has_boolean_kind(e) {
            raise(
                ErrorKind::TypeError,
                format!("{what} must be a valid logical expression"),
            );
        }
    }

    let (key, args) = if is_applied(proposition) {
        (function(proposition).clone(), arguments(proposition))
    } else if let Some(p) = binrelpred(proposition.cls()) {
        (p.expr(), proposition.args())
    } else {
        (P::IsTrue.expr(), std::slice::from_ref(proposition))
    };

    // the relevant facts of local and global assumptions, with respect to args
    let mut assumed = CNF::from_prop(assumptions);
    assumed.extend(context);
    let local_facts = extract_all_facts(&assumed, args);

    if !local_facts.is_empty() {
        let mut cnf = known_facts().copy();
        for clause in local_facts.iter() {
            let clause = cnf.encode(clause);
            cnf.data.push(EncodedClause::Set(clause));
        }
        if !satisfiable(&cnf, false) {
            raise(
                ErrorKind::ValueError,
                format!("inconsistent assumptions {}", sstr(assumptions)),
            );
        }
    }

    // quick computation for single fact
    if let Some(v) = ask_single_fact(&key, &local_facts) {
        return Some(v);
    }

    // direct resolution method, no logic
    match eval_ask(&apply(&key, args.to_vec()), assumptions) {
        Fuzzy::Py(None) => {}
        Fuzzy::Py(Some(v)) => return Some(v),
        Fuzzy::Sym(e) => return Some(e.truthy()),
    }

    // using satask (still costly)
    if let Some(v) = satask(proposition, assumptions, context, true, None) {
        return Some(v);
    }
    catch_kind(ErrorKind::UnhandledInput, || {
        lra_satask(proposition, assumptions, context)
    })
    .unwrap_or(None)
}

/// `EncodedCNF(CNF(get_all_known_facts()))`.
fn known_facts() -> Rc<EncodedCNF> {
    thread_local! {
        static ENCODED: Rc<EncodedCNF> = {
            let mut cnf = CNF::new();
            for c in ALL_KNOWN_FACTS {
                let literals = c.iter().map(|(p, is_not)| Literal::new(&p.expr(), *is_not));
                cnf.clauses.add(clause(literals));
            }
            Rc::new(EncodedCNF::from_cnf(&cnf))
        };
    }
    ENCODED.with(Rc::clone)
}

/// `_extract_all_facts(assump, exprs)`: the clauses that are only about
/// unary predicates of one of the expressions, as clauses of predicates.
fn extract_all_facts(assump: &CNF, exprs: &[Expr]) -> PySet<Clause> {
    let fact = |l: &Literal| {
        (is_applied(&l.lit)
            && arguments(&l.lit).len() == 1
            && exprs.contains(&arguments(&l.lit)[0]))
        .then(|| Literal::new(function(&l.lit), l.is_not))
    };
    let clauses = assump.clauses.iter();
    clauses
        .filter_map(|c| c.iter().map(fact).collect::<Option<Vec<_>>>())
        .filter(|literals| !literals.is_empty())
        .map(clause)
        .collect()
}

/// `_ask_single_fact(key, local_facts)`.
fn ask_single_fact(key: &Expr, local_facts: &PySet<Clause>) -> Option<bool> {
    let known = |p: &Expr| P::of(p).and_then(|p| KNOWN_FACTS_DICT[p as usize]);
    let contains = |list: &[P], p: &Expr| P::of(p).is_some_and(|p| list.contains(&p));
    let single = |c: &Clause| (c.len() == 1).then(|| c.iter().next().cloned()).flatten();
    if local_facts.len() == 1
        && let Some(f) = local_facts.iter().find_map(single)
        && f.is_not
        && known(key).is_some_and(|(req, _)| contains(req, &f.lit))
    {
        // the prerequisite of the proposition is rejected
        return Some(false);
    }
    for f in local_facts.iter().filter_map(single) {
        if !f.is_not
            && let Some((req, rej)) = known(&f.lit)
        {
            if contains(req, key) {
                return Some(true);
            }
            if contains(rej, key) {
                return Some(false);
            }
        }
    }
    None
}
