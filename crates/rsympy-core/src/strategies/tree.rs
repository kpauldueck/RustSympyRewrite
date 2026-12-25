//! `sympy.strategies.tree`: strategies written as nested lists (choices)
//! and tuples (sequences).

use std::hash::Hash;
use std::rc::Rc;

use super::branch::{self, BRule, yieldify};
use super::core::{chain, minimize};
use super::{PyLt, Rule, min_by_key, rule};

/// A strategic tree.
#[derive(Clone, Debug)]
pub enum Tree<F> {
    Leaf(F),
    /// `[a, b]`: a selection among these.
    List(Vec<Tree<F>>),
    /// `(a, b)`: these in sequence.
    Tuple(Vec<Tree<F>>),
}

/// `treeapply(tree, {list: list, tuple: tuple}, leaf)`.
pub fn treeapply<F, R>(
    tree: &Tree<F>,
    list: &dyn Fn(Vec<R>) -> R,
    tuple: &dyn Fn(Vec<R>) -> R,
    leaf: &dyn Fn(&F) -> R,
) -> R {
    let below = |v: &[Tree<F>]| v.iter().map(|t| treeapply(t, list, tuple, leaf)).collect();
    match tree {
        Tree::Leaf(f) => leaf(f),
        Tree::List(v) => list(below(v)),
        Tree::Tuple(v) => tuple(below(v)),
    }
}

/// `greedy(tree, objective)`: at each list the alternative whose result
/// has the smallest objective, without regard to what comes next.
pub fn greedy<T: Clone + 'static, K: PyLt + 'static>(
    tree: &Tree<Rule<T>>,
    objective: impl Fn(&T) -> K + 'static,
) -> Rule<T> {
    let objective: Rc<dyn Fn(&T) -> K> = Rc::new(objective);
    treeapply(
        tree,
        &|rules| minimize(rules, objective.clone()),
        &chain,
        &Rc::clone,
    )
}

/// `allresults(tree)`: every possible result, each made when it is asked
/// for.
pub fn allresults<T: Clone + Hash + Eq + 'static>(tree: &Tree<Rule<T>>) -> BRule<T> {
    treeapply(tree, &branch::multiplex, &branch::chain, &|f| {
        yieldify(f.clone())
    })
}

/// `brute(tree, objective)`: the smallest of [`allresults`].
pub fn brute<T: Clone + Hash + Eq + 'static, K: PyLt + 'static>(
    tree: &Tree<Rule<T>>,
    objective: impl Fn(&T) -> K + 'static,
) -> Rule<T> {
    let all = allresults(tree);
    rule(move |expr| min_by_key(all(expr), &objective))
}
