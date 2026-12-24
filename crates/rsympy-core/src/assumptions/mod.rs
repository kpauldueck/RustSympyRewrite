//! `sympy.assumptions`: the predicates `Q.*`, `ask`, `refine`, `satask`.
//!
//! | module | SymPy source |
//! |---|---|
//! | here | `assume.py`, `ask.py`, `relation/`, `wrapper.py` |
//! | [`cnf`] | `cnf.py` |
//! | [`facts`] | `facts.py`, `ask_generated.py` |
//! | [`handlers`] | `handlers/` |
//! | [`satask`] | `satask.py`, `sathandlers.py` |
//! | [`lra_satask`] | `lra_satask.py` |
//! | [`refine`] | `refine.py` |
//!
//! A predicate is a node of its class without args; an applied predicate
//! has the predicate and then its arguments as args, as in SymPy. The
//! names, known facts and dispatch orders are generated
//! (oracle/gen_tables_assumptions.py).

use std::cell::RefCell;
use std::collections::HashMap;
use std::sync::LazyLock;

use crate::construct::raw;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::generated_assumptions::{KNOWN_DICT, KNOWN_FACTS, NAMES, Q_ATTRIBUTES};
use crate::logic::boolalg::{conjuncts, not};
use crate::logic::dpll2;
use crate::numbers::s;
use crate::parsing::pyrun::predicates;

pub mod cnf;
pub mod facts;
pub mod handlers;
pub mod lra_satask;
pub mod refine;
pub mod satask;

pub use facts::single_fact_lookup;

use cnf::{Clause, Cnf, EncodedCnf, Literal};

/// The predicate `Q.<cls>`.
pub fn predicate(cls: C) -> Expr {
    raw(cls, Vec::new())
}

/// `Q.<name>`.
pub fn q_attribute(name: &str) -> Option<Expr> {
    let i = Q_ATTRIBUTES.binary_search_by_key(&name, |(n, _)| n).ok()?;
    Some(predicate(Q_ATTRIBUTES[i].1))
}

/// `predicate.name`.
pub fn name(p: &Expr) -> String {
    if p.python().is_some() {
        return predicates::name(p);
    }
    if p.is_cls(C::UndefinedPredicate) {
        return p.arg(0).to_string();
    }
    NAMES
        .iter()
        .find(|(c, _)| p.is_cls(*c))
        .map(|(_, n)| n.to_string())
        .expect("a predicate")
}

/// Whether the predicate is a `BinaryRelation`.
fn relates(p: &Expr) -> bool {
    match p.python() {
        Some(_) => predicates::is_relation(p),
        None => is_binary_relation(p.cls()),
    }
}

/// Whether the class is a `BinaryRelation`.
pub fn is_binary_relation(cls: C) -> bool {
    matches!(
        cls,
        C::EqualityPredicate
            | C::UnequalityPredicate
            | C::StrictGreaterThanPredicate
            | C::GreaterThanPredicate
            | C::StrictLessThanPredicate
            | C::LessThanPredicate
    )
}

/// `predicate(*args)`.
pub fn apply(p: &Expr, args: Vec<Expr>) -> Expr {
    let mut all = Vec::with_capacity(args.len() + 1);
    let cls = if relates(p) {
        if args.len() != 2 {
            raise(
                ErrorKind::ValueError,
                format!(
                    "Binary relation takes two arguments, but got {}.",
                    args.len()
                ),
            );
        }
        C::AppliedBinaryRelation
    } else {
        if p.is_cls(C::UndefinedPredicate) && p.python().is_none() && args.len() != 1 {
            raise(
                ErrorKind::TypeError,
                "UndefinedPredicate.__call__() takes 2 positional arguments",
            );
        }
        C::AppliedPredicate
    };
    all.push(p.clone());
    all.extend(args);
    raw(cls, all)
}

/// `AppliedPredicate(predicate, *args)` or the class of a relation.
pub fn new_applied(cls: C, args: Vec<Expr>) -> Expr {
    match args.first() {
        None => raise(
            ErrorKind::TypeError,
            "AppliedPredicate.__new__() missing 1 required positional argument: 'predicate'",
        ),
        Some(p) if !p.is_a(Tag::Predicate) => {
            raise(ErrorKind::TypeError, format!("{p} is not a Predicate."))
        }
        _ => raw(cls, args),
    }
}

/// `Q.<cls>(x)`.
pub fn q(cls: C, x: &Expr) -> Expr {
    raw(C::AppliedPredicate, vec![predicate(cls), x.clone()])
}

/// `Q.eq(a, b)` and the other relations.
pub fn relation(cls: C, a: &Expr, b: &Expr) -> Expr {
    raw(
        C::AppliedBinaryRelation,
        vec![predicate(cls), a.clone(), b.clone()],
    )
}

/// `isinstance(e, AppliedPredicate)`.
pub fn is_applied(e: &Expr) -> bool {
    e.is_a(Tag::AppliedPredicate)
}

/// `expr.function`.
pub fn function(e: &Expr) -> &Expr {
    e.arg(0)
}

/// `expr.arguments`.
pub fn arguments(e: &Expr) -> &[Expr] {
    &e.args()[1..]
}

/// `binrelpreds[type(e)]`: the predicate class of a Relational.
pub fn relation_class(cls: C) -> Option<C> {
    Some(match cls {
        C::Equality => C::EqualityPredicate,
        C::Unequality => C::UnequalityPredicate,
        C::StrictGreaterThan => C::StrictGreaterThanPredicate,
        C::StrictLessThan => C::StrictLessThanPredicate,
        C::GreaterThan => C::GreaterThanPredicate,
        C::LessThan => C::LessThanPredicate,
        _ => return None,
    })
}

/// `Q.<rel>.reversed` of a relation's predicate.
pub fn reversed_predicate(cls: C) -> C {
    match cls {
        C::StrictGreaterThanPredicate => C::StrictLessThanPredicate,
        C::StrictLessThanPredicate => C::StrictGreaterThanPredicate,
        C::GreaterThanPredicate => C::LessThanPredicate,
        C::LessThanPredicate => C::GreaterThanPredicate,
        c => c,
    }
}

/// `Q.<rel>.negated` of a relation's predicate.
pub fn negated_predicate(cls: C) -> C {
    match cls {
        C::EqualityPredicate => C::UnequalityPredicate,
        C::UnequalityPredicate => C::EqualityPredicate,
        C::StrictGreaterThanPredicate => C::LessThanPredicate,
        C::StrictLessThanPredicate => C::GreaterThanPredicate,
        C::GreaterThanPredicate => C::StrictLessThanPredicate,
        C::LessThanPredicate => C::StrictGreaterThanPredicate,
        c => unreachable!("{c:?} is not a relation"),
    }
}

/// `rel.reversed`, `rel.negated`, `rel.reversedsign` of an
/// AppliedBinaryRelation.
pub fn reversed(e: &Expr) -> Expr {
    if function(e).python().is_some() {
        return match predicates::reversed(function(e)) {
            Some(p) => apply(&p, vec![e.arg(2).clone(), e.arg(1).clone()]),
            None => e.clone(),
        };
    }
    relation(reversed_predicate(function(e).cls()), e.arg(2), e.arg(1))
}

/// See [`reversed`].
pub fn negated(e: &Expr) -> Expr {
    if function(e).python().is_some() {
        return match predicates::negated(function(e)) {
            Some(p) => apply(&p, arguments(e).to_vec()),
            None => raw(C::Not, vec![e.clone()]),
        };
    }
    relation(negated_predicate(function(e).cls()), e.arg(1), e.arg(2))
}

/// See [`reversed`].
pub fn reversedsign(e: &Expr) -> Expr {
    if arguments(e).iter().any(is_boolean_kind) {
        return e.clone();
    }
    let [a, b] = [e.arg(1), e.arg(2)].map(crate::ops::neg);
    if function(e).python().is_some() {
        return match predicates::reversed(function(e)) {
            Some(p) => apply(&p, vec![a, b]),
            None => e.clone(),
        };
    }
    relation(reversed_predicate(function(e).cls()), &a, &b)
}

/// `e.binary_symbols` of an applied predicate.
pub fn binary_symbols(e: &Expr) -> Vec<Expr> {
    let args = arguments(e);
    match function(e).cls() {
        C::IsTruePredicate => {
            let i = &args[0];
            if i.is_Boolean() || i.is_Symbol() {
                return crate::relational::binary_symbols(i);
            }
        }
        C::EqualityPredicate | C::UnequalityPredicate
            if args.contains(&s::true_()) || args.contains(&s::false_()) =>
        {
            if args[0].is_Symbol() {
                return vec![args[0].clone()];
            } else if args[1].is_Symbol() {
                return vec![args[1].clone()];
            }
        }
        _ => {}
    }
    Vec::new()
}

/// `e.kind is BooleanKind`.
pub fn is_boolean_kind(e: &Expr) -> bool {
    e.is_a(Tag::Boolean) && !e.is_a(Tag::Symbol)
}

thread_local! {
    /// `global_assumptions`.
    static GLOBAL: RefCell<Vec<Expr>> = const { RefCell::new(Vec::new()) };
}

/// `global_assumptions`, in the order they were added.
pub fn global_assumptions() -> Vec<Expr> {
    GLOBAL.with(|g| g.borrow().clone())
}

/// Makes `facts` the `global_assumptions`.
pub fn set_global_assumptions(facts: Vec<Expr>) {
    let mut unique: Vec<Expr> = Vec::with_capacity(facts.len());
    for f in facts {
        if !unique.contains(&f) {
            unique.push(f);
        }
    }
    GLOBAL.with(|g| *g.borrow_mut() = unique);
}

/// `with assuming(*facts): f()`.
pub fn assuming<T>(facts: Vec<Expr>, f: impl FnOnce() -> T) -> T {
    struct Restore(Vec<Expr>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let old = std::mem::take(&mut self.0);
            GLOBAL.with(|g| *g.borrow_mut() = old);
        }
    }
    let old = global_assumptions();
    let _restore = Restore(old.clone());
    set_global_assumptions(old.into_iter().chain(facts).collect());
    f()
}

// ===========================================================================
// ask
// ===========================================================================

/// `_extract_all_facts(assump, exprs)`: the clauses that only state unary
/// predicates of `exprs`, with the predicates not applied.
pub fn extract_all_facts(assump: &Cnf, exprs: &[Expr]) -> Cnf {
    let mut facts = Cnf::default();
    for clause in assump.clauses() {
        let args: Option<Vec<Literal>> = clause
            .literals()
            .iter()
            .map(|l| {
                let unary = is_applied(&l.lit) && arguments(&l.lit).len() == 1;
                (unary && exprs.contains(l.lit.arg(1))).then(|| Literal {
                    lit: function(&l.lit).clone(),
                    is_not: l.is_not,
                })
            })
            .collect();
        if let Some(args) = args.filter(|a| !a.is_empty()) {
            facts.add_clause(Clause::new(args));
        }
    }
    facts
}

/// `get_all_known_facts()`, encoded.
static KNOWN: LazyLock<EncodedCnf> = LazyLock::new(|| EncodedCnf::of_table(&KNOWN_FACTS));

/// What a predicate implies and what it rejects.
fn known_dict(cls: C) -> Option<(&'static [C], &'static [C])> {
    static INDEX: LazyLock<HashMap<C, usize>> = LazyLock::new(|| {
        KNOWN_DICT
            .iter()
            .enumerate()
            .map(|(i, (c, ..))| (*c, i))
            .collect()
    });
    INDEX
        .get(&cls)
        .map(|i| (KNOWN_DICT[*i].1, KNOWN_DICT[*i].2))
}

/// `_ask_single_fact(key, local_facts)`.
pub fn ask_single_fact(key: &Expr, local_facts: &Cnf) -> Option<bool> {
    let clauses = local_facts.clauses();
    if let [cl] = clauses
        && let [f] = cl.literals()
    {
        // when `f` is negated, it rejects what implies it
        let req = known_dict(key.cls()).map_or(&[][..], |(req, _)| req);
        if f.is_not && req.contains(&f.lit.cls()) {
            return Some(false);
        }
    }
    for clause in clauses {
        if let [f] = clause.literals()
            && !f.is_not
            && let Some((req, rej)) = known_dict(f.lit.cls())
        {
            if req.contains(&key.cls()) {
                return Some(true);
            } else if rej.contains(&key.cls()) {
                return Some(false);
            }
        }
    }
    None
}

/// `ask(proposition, assumptions)` in the current `global_assumptions`.
pub fn ask(proposition: &Expr, assumptions: &Expr) -> Option<bool> {
    ask_in(proposition, assumptions, &global_assumptions())
}

/// `ask(proposition, assumptions, context)`.
pub fn ask_in(proposition: &Expr, assumptions: &Expr, context: &[Expr]) -> Option<bool> {
    let logical = |e: &Expr| !e.is_a(Tag::Predicate) && is_boolean_kind(e);
    if !logical(proposition) {
        raise(
            ErrorKind::TypeError,
            "proposition must be a valid logical expression",
        );
    }
    if !logical(assumptions) {
        raise(
            ErrorKind::TypeError,
            "assumptions must be a valid logical expression",
        );
    }
    let (key, args) = if is_applied(proposition) {
        (
            function(proposition).clone(),
            arguments(proposition).to_vec(),
        )
    } else if let Some(p) = relation_class(proposition.cls()) {
        (predicate(p), proposition.args().to_vec())
    } else {
        (predicate(C::IsTruePredicate), vec![proposition.clone()])
    };

    // convert local and global assumptions to CNF
    let mut assump_cnf = Cnf::from_prop(assumptions);
    assump_cnf.extend(context);

    // extract the relevant facts from assumptions with respect to args
    let local_facts = extract_all_facts(&assump_cnf, &args);

    // check consistency
    if !local_facts.clauses().is_empty() {
        let mut enc = KNOWN.clone();
        enc.add_from_cnf(&local_facts);
        if !dpll2::is_satisfiable(&enc) {
            raise(
                ErrorKind::ValueError,
                format!("inconsistent assumptions {assumptions}"),
            );
        }
    }

    // quick computation for single fact
    if let Some(r) = ask_single_fact(&key, &local_facts) {
        return Some(r);
    }

    // direct resolution method, no logic
    let applied = apply(&key, args);
    if let Some(r) = eval_ask(&applied, assumptions) {
        return Some(r);
    }

    // using satask (still costly)
    if let Some(r) = satask::satask_in(proposition, assumptions, context, true, None) {
        return Some(r);
    }
    match crate::error::catch(|| lra_satask::lra_satask_in(proposition, assumptions, context)) {
        Ok(r) => r,
        Err(e) if e.kind == ErrorKind::UnhandledInput => None,
        Err(e) => raise(e.kind, e.message),
    }
}

/// `expr._eval_ask(assumptions)` of an applied predicate.
pub fn eval_ask(e: &Expr, assumptions: &Expr) -> Option<bool> {
    if !e.is_cls(C::AppliedBinaryRelation) {
        return eval(function(e), arguments(e), assumptions);
    }
    // After CNF in assumptions module is modified to take polyadic
    // predicate, this will be removed
    let conj: Vec<Expr> = conjuncts(assumptions)
        .into_iter()
        .map(|a| match relation_class(a.cls()) {
            Some(p) => relation(p, a.arg(0), a.arg(1)),
            None => a,
        })
        .collect();
    let rev = reversed(e);
    if [e, &rev].iter().any(|r| conj.contains(r)) {
        return Some(true);
    }
    let neg = |x: &Expr| raw(C::Not, vec![x.clone()]);
    let neg_rels = [negated(e), negated(&rev), neg(e), neg(&rev)];
    if neg_rels.iter().any(|r| conj.contains(r)) {
        return Some(false);
    }
    // evaluation using multipledispatching
    if let Some(r) = eval(function(e), arguments(e), assumptions) {
        return Some(r);
    }
    // simplify the args and try again
    let args: Vec<Expr> = arguments(e)
        .iter()
        .map(crate::relational::simplify)
        .collect();
    if args == arguments(e) {
        return None; // the same question again
    }
    eval(function(e), &args, assumptions)
}

/// `predicate.eval(args, assumptions)`.
pub fn eval(p: &Expr, args: &[Expr], assumptions: &Expr) -> Option<bool> {
    use crate::relational as r;
    if p.python().is_some() {
        return predicates::evaluate(p, args, assumptions);
    }
    if p.is_cls(C::UndefinedPredicate) {
        // it asks the deprecated `handlers`
        crate::ctx::warn_deprecated();
        if args.len() != 1 {
            raise(ErrorKind::ValueError, "not enough values to unpack");
        }
        let name = p.arg(0).to_string();
        return predicates::ask_handlers(&name, &args[0], assumptions);
    }
    if let Some(v) = predicates::added_case(p, args, assumptions) {
        return v;
    }
    if !is_binary_relation(p.cls()) {
        return handlers::eval(p.cls(), args, assumptions);
    }
    let [a, b] = args else {
        raise(ErrorKind::TypeError, "a relation takes two arguments")
    };
    let given = (!assumptions.is_cls(C::BooleanTrue)).then_some(assumptions);
    match p.cls() {
        C::EqualityPredicate => r::is_eq_with(a, b, given).known(),
        C::UnequalityPredicate => r::is_eq_with(a, b, given).fuzzy_not(),
        C::GreaterThanPredicate => r::is_ge_with(a, b, given).known(),
        C::LessThanPredicate => r::is_ge_with(b, a, given).known(),
        C::StrictLessThanPredicate => r::is_ge_with(a, b, given).fuzzy_not(),
        _ => r::is_ge_with(b, a, given).fuzzy_not(),
    }
}

/// `bool(rel)` of an AppliedBinaryRelation.
pub fn truth(e: &Expr) -> bool {
    ask(e, &s::true_()).unwrap_or_else(|| {
        raise(
            ErrorKind::TypeError,
            format!("Cannot determine truth value of {e}"),
        )
    })
}

/// `~x` for a proposition.
pub(crate) fn inv(x: &Expr) -> Expr {
    not(x)
}

// ===========================================================================
// AssumptionsWrapper
// ===========================================================================

/// `AssumptionsWrapper(expr, assumptions)`.
pub fn wrap(expr: &Expr, assumptions: Option<&Expr>) -> Expr {
    match assumptions {
        None => expr.clone(),
        Some(a) => raw(C::AssumptionsWrapper, vec![expr.clone(), a.clone()]),
    }
}

/// `is_infinite(obj, assumptions)`, `is_extended_real(obj, assumptions)`, ...:
/// the old assumptions without `assumptions`, else `ask`.
pub fn is_given(e: &Expr, fact: crate::facts::Fact, assumptions: Option<&Expr>) -> Option<bool> {
    match assumptions {
        None => e.is(fact),
        Some(a) => {
            let p = q_attribute(fact.name()).expect("a predicate for every fact");
            ask(&apply(&p, vec![e.clone()]), a)
        }
    }
}

/// `AssumptionsWrapper._eval_is_<fact>`.
pub(crate) fn wrapper_handler(e: &Expr, fact: crate::facts::Fact) -> Option<bool> {
    let p = q_attribute(fact.name())?;
    ask(&apply(&p, vec![e.arg(0).clone()]), e.arg(1))
}
