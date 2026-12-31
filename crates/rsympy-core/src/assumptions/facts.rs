//! `sympy.assumptions.facts`: what the unary predicates imply, and the
//! functions that make the tables of `ask_generated.py` of it.

use super::*;
use crate::logic::boolalg::{and, equivalent, exclusive, implies, or, to_cnf};
use crate::logic::inference::satisfiable;

/// `get_known_facts(x)`.
pub fn known_facts(x: &Expr) -> Expr {
    and(vec![number_facts(x), matrix_facts(x)])
}

/// `get_number_facts(x)`.
pub fn number_facts(x: &Expr) -> Expr {
    let is = |c: C| q(c, x);
    and(vec![
        // primitive predicates for extended real exclude each other.
        exclusive(vec![
            is(C::NegativeInfinitePredicate),
            is(C::NegativePredicate),
            is(C::ZeroPredicate),
            is(C::PositivePredicate),
            is(C::PositiveInfinitePredicate),
        ]),
        // build complex plane
        exclusive(vec![is(C::RealPredicate), is(C::ImaginaryPredicate)]),
        implies(vec![
            or(vec![is(C::RealPredicate), is(C::ImaginaryPredicate)]),
            is(C::ComplexPredicate),
        ]),
        // other subsets of complex
        exclusive(vec![
            is(C::TranscendentalPredicate),
            is(C::AlgebraicPredicate),
        ]),
        equivalent(vec![
            is(C::RealPredicate),
            or(vec![is(C::RationalPredicate), is(C::IrrationalPredicate)]),
        ]),
        exclusive(vec![is(C::IrrationalPredicate), is(C::RationalPredicate)]),
        implies(vec![is(C::RationalPredicate), is(C::AlgebraicPredicate)]),
        // integers
        exclusive(vec![is(C::EvenPredicate), is(C::OddPredicate)]),
        implies(vec![is(C::IntegerPredicate), is(C::RationalPredicate)]),
        implies(vec![is(C::ZeroPredicate), is(C::EvenPredicate)]),
        exclusive(vec![is(C::CompositePredicate), is(C::PrimePredicate)]),
        implies(vec![
            or(vec![is(C::CompositePredicate), is(C::PrimePredicate)]),
            and(vec![is(C::IntegerPredicate), is(C::PositivePredicate)]),
        ]),
        implies(vec![
            and(vec![
                is(C::EvenPredicate),
                is(C::PositivePredicate),
                not(&is(C::PrimePredicate)),
            ]),
            is(C::CompositePredicate),
        ]),
        // hermitian and antihermitian
        implies(vec![is(C::RealPredicate), is(C::HermitianPredicate)]),
        implies(vec![
            is(C::ImaginaryPredicate),
            is(C::AntihermitianPredicate),
        ]),
        implies(vec![
            is(C::ZeroPredicate),
            or(vec![
                is(C::HermitianPredicate),
                is(C::AntihermitianPredicate),
            ]),
        ]),
        // define finity and infinity, and build extended real line
        exclusive(vec![is(C::InfinitePredicate), is(C::FinitePredicate)]),
        implies(vec![is(C::ComplexPredicate), is(C::FinitePredicate)]),
        implies(vec![
            or(vec![
                is(C::NegativeInfinitePredicate),
                is(C::PositiveInfinitePredicate),
            ]),
            is(C::InfinitePredicate),
        ]),
        // commutativity
        implies(vec![
            or(vec![is(C::FinitePredicate), is(C::InfinitePredicate)]),
            is(C::CommutativePredicate),
        ]),
    ])
}

/// `get_matrix_facts(x)`.
pub fn matrix_facts(x: &Expr) -> Expr {
    let is = |c: C| q(c, x);
    and(vec![
        // matrices
        implies(vec![
            is(C::OrthogonalPredicate),
            is(C::PositiveDefinitePredicate),
        ]),
        implies(vec![is(C::OrthogonalPredicate), is(C::UnitaryPredicate)]),
        implies(vec![
            and(vec![is(C::UnitaryPredicate), is(C::RealElementsPredicate)]),
            is(C::OrthogonalPredicate),
        ]),
        implies(vec![is(C::UnitaryPredicate), is(C::NormalPredicate)]),
        implies(vec![is(C::UnitaryPredicate), is(C::InvertiblePredicate)]),
        implies(vec![is(C::NormalPredicate), is(C::SquarePredicate)]),
        implies(vec![is(C::DiagonalPredicate), is(C::NormalPredicate)]),
        implies(vec![
            is(C::PositiveDefinitePredicate),
            is(C::InvertiblePredicate),
        ]),
        implies(vec![
            is(C::DiagonalPredicate),
            is(C::UpperTriangularPredicate),
        ]),
        implies(vec![
            is(C::DiagonalPredicate),
            is(C::LowerTriangularPredicate),
        ]),
        implies(vec![
            is(C::LowerTriangularPredicate),
            is(C::TriangularPredicate),
        ]),
        implies(vec![
            is(C::UpperTriangularPredicate),
            is(C::TriangularPredicate),
        ]),
        implies(vec![
            is(C::TriangularPredicate),
            or(vec![
                is(C::UpperTriangularPredicate),
                is(C::LowerTriangularPredicate),
            ]),
        ]),
        implies(vec![
            and(vec![
                is(C::UpperTriangularPredicate),
                is(C::LowerTriangularPredicate),
            ]),
            is(C::DiagonalPredicate),
        ]),
        implies(vec![is(C::DiagonalPredicate), is(C::SymmetricPredicate)]),
        implies(vec![
            is(C::UnitTriangularPredicate),
            is(C::TriangularPredicate),
        ]),
        implies(vec![is(C::InvertiblePredicate), is(C::FullRankPredicate)]),
        implies(vec![is(C::InvertiblePredicate), is(C::SquarePredicate)]),
        implies(vec![is(C::SymmetricPredicate), is(C::SquarePredicate)]),
        implies(vec![
            and(vec![is(C::FullRankPredicate), is(C::SquarePredicate)]),
            is(C::InvertiblePredicate),
        ]),
        equivalent(vec![
            is(C::InvertiblePredicate),
            not(&is(C::SingularPredicate)),
        ]),
        implies(vec![
            is(C::IntegerElementsPredicate),
            is(C::RealElementsPredicate),
        ]),
        implies(vec![
            is(C::RealElementsPredicate),
            is(C::ComplexElementsPredicate),
        ]),
    ])
}

/// `get_known_facts_keys()`: the unary predicates of `Q`.
pub fn known_facts_keys() -> Vec<Expr> {
    crate::generated_assumptions::KNOWN_FACTS_KEYS
        .iter()
        .map(|c| predicate(*c))
        .collect()
}

/// `generate_known_facts_dict(keys, fact)`: for each predicate, what it
/// implies and what it rejects.
pub fn generate_known_facts_dict(keys: &[Expr], fact: &Expr) -> Vec<(Expr, Vec<Expr>, Vec<Expr>)> {
    let fact_cnf = to_cnf(fact, false, false);
    single_fact_lookup(keys, &fact_cnf)
        .into_iter()
        .map(|(key, value)| {
            let mut implied = Vec::new();
            let mut rejected = Vec::new();
            for e in &value {
                if is_applied(e) {
                    implied.push(function(e).clone());
                } else if e.is_cls(C::Not) {
                    rejected.push(function(e.arg(0)).clone());
                }
            }
            (function(&key).clone(), implied, rejected)
        })
        .collect()
}

/// `single_fact_lookup(known_facts_keys, known_facts_cnf)`: for each key,
/// the set of the keys it implies and the negated ones.
pub fn single_fact_lookup(keys: &[Expr], known_facts_cnf: &Expr) -> Vec<(Expr, Vec<Expr>)> {
    let first = |(i, key): &(usize, &Expr)| !keys[..*i].contains(key);
    keys.iter()
        .enumerate()
        .filter(first)
        .map(|(_, key)| {
            let mut found = vec![key.clone()];
            for other in keys.iter().filter(|o| *o != key) {
                for p in [other.clone(), not(other)] {
                    if ask_full_inference(&p, key, known_facts_cnf) == Some(true) {
                        found.push(p);
                    }
                }
            }
            (key.clone(), found)
        })
        .collect()
}

/// `ask_full_inference(proposition, assumptions, known_facts_cnf)`.
pub fn ask_full_inference(
    proposition: &Expr,
    assumptions: &Expr,
    known_facts_cnf: &Expr,
) -> Option<bool> {
    let possible = |p: Expr| {
        let all = and(vec![known_facts_cnf.clone(), assumptions.clone(), p]);
        // (an empty model is falsy)
        satisfiable(&all).is_some_and(|m| !m.is_empty())
    };
    if !possible(proposition.clone()) {
        return Some(false);
    }
    if !possible(not(proposition)) {
        return Some(true);
    }
    None
}

/// `get_all_known_facts()`, `get_all_known_number_facts()` and
/// `get_all_known_matrix_facts()` by name.
pub fn all_known_facts(name: &str) -> Option<Vec<Clause>> {
    use crate::generated_assumptions::{KNOWN_MATRIX_FACTS, KNOWN_NUMBER_FACTS};
    let table = match name {
        "get_all_known_facts" => &KNOWN_FACTS[..],
        "get_all_known_number_facts" => &KNOWN_NUMBER_FACTS[..],
        "get_all_known_matrix_facts" => &KNOWN_MATRIX_FACTS[..],
        _ => return None,
    };
    let literal = |(c, n): &(C, bool)| Literal {
        lit: predicate(*c),
        is_not: *n,
    };
    Some(
        table
            .iter()
            .map(|c| Clause::new(c.iter().map(literal).collect()))
            .collect(),
    )
}

/// `get_known_facts_dict()`.
pub fn known_facts_dict() -> Vec<(Expr, Vec<Expr>, Vec<Expr>)> {
    let all = |v: &[C]| v.iter().map(|c| predicate(*c)).collect();
    KNOWN_DICT
        .iter()
        .map(|(c, implied, rejected)| (predicate(*c), all(implied), all(rejected)))
        .collect()
}
