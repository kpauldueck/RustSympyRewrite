//! `sympy.strategies.traverse`: applying a rule throughout a tree.

use super::core::do_one;
use super::util::Fns;
use super::{Rule, rule};

/// `top_down(rule, fns)`: runs the rule on the top nodes first.
pub fn top_down<T: Clone + 'static>(rl: Rule<T>, fns: Fns<T>) -> Rule<T> {
    // chain(rule, lambda expr: sall(top_down(rule, fns), fns)(expr))
    fn down<T: Clone>(rl: &Rule<T>, fns: &Fns<T>, expr: &T) -> T {
        all(&|x| down(rl, fns, x), fns, &rl(expr))
    }
    rule(move |expr| down(&rl, &fns, expr))
}

/// `bottom_up(rule, fns)`: runs the rule on the bottom nodes first.
pub fn bottom_up<T: Clone + 'static>(rl: Rule<T>, fns: Fns<T>) -> Rule<T> {
    fn up<T: Clone>(rl: &Rule<T>, fns: &Fns<T>, expr: &T) -> T {
        rl(&all(&|x| up(rl, fns, x), fns, expr))
    }
    rule(move |expr| up(&rl, &fns, expr))
}

/// `top_down_once(rule, fns)`: stops where the rule has an effect on the
/// top. (Below the top, SymPy goes on with `top_down`.)
pub fn top_down_once<T: Clone + PartialEq + 'static>(rl: Rule<T>, fns: Fns<T>) -> Rule<T> {
    let below = sall(top_down(rl.clone(), fns.clone()), fns);
    do_one(vec![rl, below])
}

/// `bottom_up_once(rule, fns)`: the rule runs on the top only if it had no
/// effect below. (Below the top, SymPy uses `bottom_up`.)
pub fn bottom_up_once<T: Clone + PartialEq + 'static>(rl: Rule<T>, fns: Fns<T>) -> Rule<T> {
    let below = sall(bottom_up(rl.clone(), fns.clone()), fns);
    do_one(vec![below, rl])
}

/// `sall(rule, fns)`: applies the rule to the args.
pub fn sall<T: Clone + 'static>(rl: Rule<T>, fns: Fns<T>) -> Rule<T> {
    rule(move |expr| all(&*rl, &fns, expr))
}

fn all<T: Clone>(rl: &dyn Fn(&T) -> T, fns: &Fns<T>, expr: &T) -> T {
    if (fns.leaf)(expr) {
        expr.clone()
    } else {
        (fns.new)(expr, (fns.children)(expr).iter().map(rl).collect())
    }
}
