//! `sympy.assumptions.satask`: evaluating a proposition with a SAT solver.

use std::cell::OnceCell;
use std::rc::Rc;
use std::sync::LazyLock;

use super::cnf::{CNF, EncodedCNF, EncodedClause, Literal, clause};
use super::sathandlers::class_facts;
use super::{ALL_KNOWN_FACTS, P, apply, arguments, facts, is_applied};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::logic::algorithms::dpll2::dpll_satisfiable;
use crate::logic::boolalg::not;
use crate::numbers::s;
use crate::pyhash::PySet;

/// `satisfiable(enc_cnf, use_lra_theory=...)` as a truth value.
pub fn satisfiable(cnf: &EncodedCNF, use_lra_theory: bool) -> bool {
    dpll_satisfiable(cnf, use_lra_theory).next().is_some()
}

/// `satask(proposition, assumptions, context, use_known_facts, iterations)`,
/// where no `iterations` is infinitely many. Raises `ValueError` for
/// inconsistent assumptions.
pub fn satask(
    proposition: &Expr,
    assumptions: &Expr,
    context: &[Expr],
    use_known_facts: bool,
    iterations: Option<i64>,
) -> Option<bool> {
    let props = CNF::from_prop(proposition);
    let neg_props = CNF::from_prop(&not(proposition));
    let assumptions = CNF::from_prop(assumptions);
    let mut context_cnf = CNF::new();
    context_cnf.extend(context);

    let mut sat = get_all_relevant_facts(
        &props,
        &assumptions,
        &context_cnf,
        use_known_facts,
        iterations,
    );
    sat.add_from_cnf(&assumptions);
    if !context.is_empty() {
        sat.add_from_cnf(&context_cnf);
    }

    let mut sat_true = sat.copy();
    let mut sat_false = sat.copy();
    sat_true.add_from_cnf(&props);
    sat_false.add_from_cnf(&neg_props);
    verdict(
        satisfiable(&sat_true, false),
        satisfiable(&sat_false, false),
    )
}

/// The end of `check_satisfiability`.
pub(super) fn verdict(can_be_true: bool, can_be_false: bool) -> Option<bool> {
    match (can_be_true, can_be_false) {
        (true, true) => None,
        (false, false) => raise(ErrorKind::ValueError, "Inconsistent assumptions"),
        (can_be_true, _) => Some(can_be_true),
    }
}

/// `find_symbols(pred)`: every Symbol in it.
fn find_symbols(pred: &Expr) -> PySet<Expr> {
    crate::basic::atoms(pred, &[crate::basic::Pattern::Tag(Tag::Symbol)])
        .into_iter()
        .collect()
}

/// `extract_predargs(proposition, assumptions, context)`: the arguments of
/// the predicates that have to do with the proposition.
pub fn extract_predargs(
    proposition: &CNF,
    assumptions: Option<&CNF>,
    context: Option<&CNF>,
) -> PySet<Expr> {
    let mut keys = proposition.all_predicates();
    let mut req_keys = PySet::new();
    for a in keys.iter() {
        req_keys.update(&find_symbols(a));
    }
    let mut lkeys = PySet::new();
    for cnf in [assumptions, context].into_iter().flatten() {
        lkeys.update(&cnf.all_predicates());
    }
    let lkeys = lkeys.difference(&[s::true_(), s::false_()].into_iter().collect());
    let symbols: Vec<PySet<Expr>> = lkeys.iter().map(find_symbols).collect();
    loop {
        let mut tmp = PySet::new();
        for syms in &symbols {
            if !syms.intersection(&req_keys).is_empty() {
                tmp.update(syms);
            }
        }
        let tmp_keys = tmp.difference(&req_keys);
        if tmp_keys.is_empty() {
            break;
        }
        req_keys.update(&tmp_keys);
    }
    let related = lkeys
        .iter()
        .zip(&symbols)
        .filter(|(_, syms)| !syms.intersection(&req_keys).is_empty())
        .map(|(l, _)| l.clone());
    keys.update(&related.collect());

    let mut exprs = PySet::new();
    for key in keys.iter() {
        if is_applied(key) {
            exprs.update(&arguments(key).iter().cloned().collect());
        } else {
            exprs.add(key.clone());
        }
    }
    exprs
}

/// `get_relevant_clsfacts(exprs, relevant_facts)`: the expressions to look
/// at next, and `relevant_facts` with the facts about the classes of `exprs`.
pub fn get_relevant_clsfacts(exprs: &PySet<Expr>, relevant_facts: CNF) -> (PySet<Expr>, CNF) {
    let mut relevant_facts = relevant_facts;
    let mut newexprs = PySet::new();
    for expr in exprs.iter() {
        for fact in class_facts(expr) {
            let newfact = CNF::to_cnf(&fact);
            relevant_facts = relevant_facts.and(&newfact);
            for key in newfact.all_predicates().iter() {
                if is_applied(key) {
                    newexprs.update(&arguments(key).iter().cloned().collect());
                }
            }
        }
    }
    (newexprs.difference(exprs), relevant_facts)
}

/// Clauses of predicates, each with whether it is negated.
type FactClauses = Vec<&'static [(P, bool)]>;

/// The clauses of [`ALL_KNOWN_FACTS`] about numbers
/// (`get_all_known_number_facts()`) and those about matrices
/// (`get_all_known_matrix_facts()`).
static KNOWN_FACTS: LazyLock<[FactClauses; 2]> = LazyLock::new(|| {
    let about_matrices = crate::basic::atoms(&facts::get_matrix_facts(&P::Real.expr()), &[]);
    let (matrix, number) = ALL_KNOWN_FACTS
        .iter()
        .partition(|c| c.iter().any(|(p, _)| about_matrices.contains(&p.expr())));
    [number, matrix]
});

/// The known facts about matrices, about numbers, or both, encoded.
fn known_facts(matrix: bool, number: bool) -> Rc<EncodedCNF> {
    thread_local! {
        static ENCODED: [OnceCell<Rc<EncodedCNF>>; 4] = const { [const { OnceCell::new() }; 4] };
    }
    let encode = || {
        let mut cnf = CNF::new();
        for (wanted, facts) in [(matrix, &KNOWN_FACTS[1]), (number, &KNOWN_FACTS[0])] {
            if wanted {
                let literal = |(p, is_not): &(P, bool)| Literal::new(&p.expr(), *is_not);
                cnf.add_clauses(
                    &facts
                        .iter()
                        .map(|c| clause(c.iter().map(literal)))
                        .collect(),
                );
            }
        }
        Rc::new(EncodedCNF::from_cnf(&cnf))
    };
    let i = usize::from(matrix) * 2 + usize::from(number);
    ENCODED.with(|e| e[i].get_or_init(encode).clone())
}

/// Whether `expr.kind` is `MatrixKind(NumberKind)`, and whether it is
/// `NumberKind` or `UndefinedKind`.
pub(super) fn is_matrix(expr: &Expr) -> bool {
    if expr.is_Matrix() {
        not_ported(format!("{}.kind", expr.class_name()));
    }
    false
}

/// `get_all_relevant_facts(proposition, assumptions, context,
/// use_known_facts, iterations)`.
pub fn get_all_relevant_facts(
    proposition: &CNF,
    assumptions: &CNF,
    context: &CNF,
    use_known_facts: bool,
    iterations: Option<i64>,
) -> EncodedCNF {
    let mut i = 0;
    let mut relevant_facts = CNF::new();
    let mut all_exprs: PySet<Expr> = PySet::new();
    let mut exprs = extract_predargs(proposition, Some(assumptions), Some(context));
    loop {
        all_exprs.update(&exprs);
        (exprs, relevant_facts) = get_relevant_clsfacts(&exprs, relevant_facts);
        i += 1;
        if iterations.is_some_and(|n| i >= n) || exprs.is_empty() {
            break;
        }
    }

    let mut ctx = EncodedCNF::default();
    if use_known_facts {
        let matrices: Vec<bool> = all_exprs.iter().map(is_matrix).collect();
        let number = |(e, matrix): (&Expr, &bool)| !matrix && !super::has_boolean_kind(e);
        let kf_encoded = known_facts(
            matrices.contains(&true),
            all_exprs.iter().zip(&matrices).any(number),
        );
        let n_lit = kf_encoded.symbols.len() as i64;
        let mut data = Vec::new();
        let mut symbols = Vec::new();
        for (i, expr) in all_exprs.iter().enumerate() {
            symbols.extend(
                kf_encoded
                    .symbols
                    .iter()
                    .map(|pred| apply(pred, vec![expr.clone()])),
            );
            let delta = i as i64 * n_lit;
            for c in &kf_encoded.data {
                let moved = c
                    .literals()
                    .into_iter()
                    .map(|lit| lit + delta * lit.signum());
                data.push(EncodedClause::Set(moved.collect()));
            }
        }
        ctx = EncodedCNF::new(data, symbols.into_iter().zip(1..).collect());
    }
    ctx.add_from_cnf(&relevant_facts);
    ctx
}
