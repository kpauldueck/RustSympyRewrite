//! `sympy.liealgebras.root_system`.

use crate::error::{ErrorKind, raise};

use super::cartan_type::CartanType;
use super::{Coef, Root, place};

/// `RootSystem(cartan_type).simple_roots()`: `{i: root}` from 1 on.
pub fn simple_roots(t: &CartanType) -> Vec<Root> {
    let roots = (1..=t.rank()).map(|i| t.simple_root(i).expect("i <= rank"));
    roots.collect()
}

/// `all_roots()`: the positive roots, then their negatives.
pub fn all_roots(t: &CartanType) -> Vec<Root> {
    let mut alpha = t.positive_roots();
    for k in 0..alpha.len() {
        alpha.push(alpha[k].iter().map(Coef::neg).collect());
    }
    alpha
}

/// `root_space()`.
pub fn root_space(t: &CartanType) -> String {
    let alphas: Vec<String> = (1..=t.rank()).map(|i| format!("alpha[{i}]")).collect();
    alphas.join(" + ")
}

/// `[a + b for a, b in zip(root1, root2)]`.
fn add(root1: &[Coef], root2: &[Coef]) -> Root {
    root1.iter().zip(root2).map(|(a, b)| a.add(b)).collect()
}

/// `add_simple_roots(root1, root2)`: the sum of two simple roots, given by
/// their numbers.
pub fn add_simple_roots(t: &CartanType, root1: i64, root2: i64) -> Root {
    let alpha = simple_roots(t);
    let n = alpha.len() as i64;
    if root1 > n || root2 > n {
        raise(
            ErrorKind::ValueError,
            "You've used a root that doesn't exist!",
        );
    }
    if root1 < 1 || root2 < 1 {
        // alpha is a dict from 1 on
        raise(ErrorKind::KeyError, root1.min(root2).to_string());
    }
    let at = |i: i64| &alpha[place(alpha.len(), i - 1)];
    add(at(root1), at(root2))
}

/// `add_as_roots(root1, root2)`: the sum if it is a root. (SymPy gives the
/// text `The sum of these two roots is not a root` where this is `None`.)
pub fn add_as_roots(t: &CartanType, root1: &[Coef], root2: &[Coef]) -> Option<Root> {
    let newroot = add(root1, root2);
    all_roots(t).contains(&newroot).then_some(newroot)
}
