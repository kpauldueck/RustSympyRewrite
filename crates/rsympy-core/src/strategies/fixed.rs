//! Trees of rules that are plain functions, run greedily with an objective
//! that is only borrowed: what `simplify.fu` needs of `strategies.tree` and
//! `strategies.core`.
//!
//! `debug` is not here: SymPy wraps rules in it only under `SYMPY_DEBUG`,
//! to log them, and it never changes a result.

use crate::expr::Expr;

/// A rewriting rule.
pub type Rule = fn(&Expr) -> Expr;

/// A tree of rewriting rules.
pub enum Tree {
    /// A rule by itself.
    Rule(Rule),
    /// A Python `tuple`: the rules one after the other.
    Chain(Vec<Tree>),
    /// A Python `list`: every rule on the same input, keeping the result
    /// with the smallest objective.
    Choice(Vec<Tree>),
}

/// `identity(x)`.
pub fn identity(x: &Expr) -> Expr {
    x.clone()
}

/// `min(items, key=key)`: the first of the smallest items.
pub fn min_by_key<K: PartialOrd>(items: Vec<Expr>, key: &dyn Fn(&Expr) -> K) -> Expr {
    let mut items = items.into_iter();
    let mut best = items.next().expect("min() of at least one item");
    let mut best_key = key(&best);
    for item in items {
        let k = key(&item);
        if k < best_key {
            (best, best_key) = (item, k);
        }
    }
    best
}

/// `greedy(tree, objective)(expr)`.
pub fn greedy<K: PartialOrd>(tree: &Tree, objective: &dyn Fn(&Expr) -> K, expr: &Expr) -> Expr {
    match tree {
        Tree::Rule(rule) => rule(expr),
        Tree::Chain(rules) => rules
            .iter()
            .fold(expr.clone(), |e, rule| greedy(rule, objective, &e)),
        Tree::Choice(rules) => min_by_key(
            rules
                .iter()
                .map(|rule| greedy(rule, objective, expr))
                .collect(),
            objective,
        ),
    }
}
