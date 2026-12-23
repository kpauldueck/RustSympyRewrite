//! `sympy.assumptions.facts`: the facts between unary predicates.
//!
//! What SymPy generates from them (`ask_generated.py`) is in
//! [`super::ALL_KNOWN_FACTS`] and [`super::KNOWN_FACTS_DICT`].

use super::{P, q};
use crate::expr::Expr;
use crate::generated_assumptions::COMPOSITE_PREDICATES;
use crate::logic::boolalg::{and, equivalent, exclusive, implies, not, or};

/// `get_composite_predicates().get(p)`: the primitive predicates that `p` is
/// the disjunction of.
pub fn composite_predicate(p: P) -> Option<&'static [P]> {
    COMPOSITE_PREDICATES
        .iter()
        .find(|(key, _)| *key == p)
        .map(|(_, parts)| *parts)
}

/// `get_known_facts(x)`: facts between unary predicates.
pub fn get_known_facts(x: &Expr) -> Expr {
    and(vec![get_number_facts(x), get_matrix_facts(x)])
}

/// `get_number_facts(x)`: facts between unary number predicates.
pub fn get_number_facts(x: &Expr) -> Expr {
    let q = |p| q(p, x);
    let implies = |a: Expr, b: Expr| implies(vec![a, b]);
    let exclusive = |ps: &[P]| exclusive(ps.iter().map(|p| q(*p)).collect());
    let either = |a, b| or(vec![q(a), q(b)]);
    and(vec![
        // primitive predicates for extended real exclude each other.
        exclusive(&[
            P::NegativeInfinite,
            P::Negative,
            P::Zero,
            P::Positive,
            P::PositiveInfinite,
        ]),
        // build complex plane
        exclusive(&[P::Real, P::Imaginary]),
        implies(either(P::Real, P::Imaginary), q(P::Complex)),
        // other subsets of complex
        exclusive(&[P::Transcendental, P::Algebraic]),
        equivalent(vec![q(P::Real), either(P::Rational, P::Irrational)]),
        exclusive(&[P::Irrational, P::Rational]),
        implies(q(P::Rational), q(P::Algebraic)),
        // integers
        exclusive(&[P::Even, P::Odd]),
        implies(q(P::Integer), q(P::Rational)),
        implies(q(P::Zero), q(P::Even)),
        exclusive(&[P::Composite, P::Prime]),
        implies(
            either(P::Composite, P::Prime),
            and(vec![q(P::Integer), q(P::Positive)]),
        ),
        implies(
            and(vec![q(P::Even), q(P::Positive), not(&q(P::Prime))]),
            q(P::Composite),
        ),
        // hermitian and antihermitian
        implies(q(P::Real), q(P::Hermitian)),
        implies(q(P::Imaginary), q(P::Antihermitian)),
        implies(q(P::Zero), either(P::Hermitian, P::Antihermitian)),
        // define finity and infinity, and build extended real line
        exclusive(&[P::Infinite, P::Finite]),
        implies(q(P::Complex), q(P::Finite)),
        implies(
            either(P::NegativeInfinite, P::PositiveInfinite),
            q(P::Infinite),
        ),
        // commutativity
        implies(either(P::Finite, P::Infinite), q(P::Commutative)),
    ])
}

/// `get_matrix_facts(x)`: facts between unary matrix predicates.
pub fn get_matrix_facts(x: &Expr) -> Expr {
    let q = |p| q(p, x);
    let implies = |a: Expr, b: Expr| implies(vec![a, b]);
    let both = |a, b| and(vec![q(a), q(b)]);
    and(vec![
        implies(q(P::Orthogonal), q(P::PositiveDefinite)),
        implies(q(P::Orthogonal), q(P::Unitary)),
        implies(both(P::Unitary, P::RealElements), q(P::Orthogonal)),
        implies(q(P::Unitary), q(P::Normal)),
        implies(q(P::Unitary), q(P::Invertible)),
        implies(q(P::Normal), q(P::Square)),
        implies(q(P::Diagonal), q(P::Normal)),
        implies(q(P::PositiveDefinite), q(P::Invertible)),
        implies(q(P::Diagonal), q(P::UpperTriangular)),
        implies(q(P::Diagonal), q(P::LowerTriangular)),
        implies(q(P::LowerTriangular), q(P::Triangular)),
        implies(q(P::UpperTriangular), q(P::Triangular)),
        implies(
            q(P::Triangular),
            or(vec![q(P::UpperTriangular), q(P::LowerTriangular)]),
        ),
        implies(both(P::UpperTriangular, P::LowerTriangular), q(P::Diagonal)),
        implies(q(P::Diagonal), q(P::Symmetric)),
        implies(q(P::UnitTriangular), q(P::Triangular)),
        implies(q(P::Invertible), q(P::Fullrank)),
        implies(q(P::Invertible), q(P::Square)),
        implies(q(P::Symmetric), q(P::Square)),
        implies(both(P::Fullrank, P::Square), q(P::Invertible)),
        equivalent(vec![q(P::Invertible), not(&q(P::Singular))]),
        implies(q(P::IntegerElements), q(P::RealElements)),
        implies(q(P::RealElements), q(P::ComplexElements)),
    ])
}
