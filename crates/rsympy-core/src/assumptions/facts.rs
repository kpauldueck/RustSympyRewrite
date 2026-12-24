//! `sympy.assumptions.facts`: the lookup table of what each predicate says.

use crate::expr::Expr;
use crate::logic::boolalg::{and, not};
use crate::logic::inference::satisfiable;

/// `single_fact_lookup(known_facts_keys, known_facts_cnf)`: with each
/// predicate what follows from it.
pub fn single_fact_lookup(keys: &[Expr], known: &Expr) -> Vec<(Expr, Vec<Expr>)> {
    // ask_full_inference
    let follows = |proposition: &Expr, key: &Expr| {
        let model = |p: Expr| satisfiable(&and(vec![known.clone(), key.clone(), p]));
        model(proposition.clone()).is_some() && model(not(proposition)).is_none()
    };
    let row = |key: &Expr| {
        let mut out = vec![key.clone()];
        for other in keys.iter().filter(|k| *k != key) {
            let negated = not(other);
            for p in [other, &negated] {
                if follows(p, key) {
                    out.push(p.clone());
                }
            }
        }
        (key.clone(), out)
    };
    keys.iter().map(row).collect()
}
