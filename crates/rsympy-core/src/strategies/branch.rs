//! `sympy.strategies.branch`: rules that give any number of results, as
//! Python generators do.

use std::collections::HashSet;
use std::fmt::Display;
use std::hash::Hash;
use std::iter;
use std::rc::Rc;

use super::Rule;
use super::util::Fns;

/// What a branching rule yields. Nothing runs before it is asked for.
pub type Results<T> = Box<dyn Iterator<Item = T>>;

/// A branching rule: a Python generator function of one argument.
pub type BRule<T> = Rc<dyn Fn(&T) -> Results<T>>;

/// A [`BRule`] from a function that gives all results at once.
pub fn brule<T: 'static>(f: impl Fn(&T) -> Vec<T> + 'static) -> BRule<T> {
    Rc::new(move |expr| Box::new(f(expr).into_iter()))
}

/// The results of `f`, called when the first one is asked for: a
/// generator's body does not run when it is made.
fn lazy<T: 'static>(f: impl FnOnce() -> Results<T> + 'static) -> Results<T> {
    Box::new(iter::once_with(f).flatten())
}

/// `identity(x)`.
pub fn identity<T: Clone + 'static>() -> BRule<T> {
    Rc::new(|x| Box::new(iter::once(x.clone())))
}

/// `exhaust(brule)`: applies a branching rule until it has no effect.
pub fn exhaust<T: Clone + Hash + Eq + 'static>(brl: BRule<T>) -> BRule<T> {
    fn go<T: Clone + Hash + Eq + 'static>(brl: BRule<T>, expr: T) -> Results<T> {
        lazy(move || {
            let mut seen = HashSet::from([expr.clone()]);
            let mut results = brl(&expr);
            let mut below: Results<T> = Box::new(iter::empty());
            let mut done = false;
            Box::new(iter::from_fn(move || {
                loop {
                    if let Some(x) = below.next() {
                        return Some(x);
                    }
                    if done {
                        return None;
                    }
                    match results.next() {
                        Some(nexpr) => {
                            if seen.insert(nexpr.clone()) {
                                below = go(brl.clone(), nexpr);
                            }
                        }
                        None => {
                            done = true;
                            below = Box::new(iter::empty());
                            if seen.len() == 1 {
                                return Some(expr.clone());
                            }
                        }
                    }
                }
            }))
        })
    }
    Rc::new(move |expr| go(brl.clone(), expr.clone()))
}

/// `onaction(brule, fn)`: calls `f(expr, result)` for each result that
/// differs from the argument. (SymPy also hands it the rule.)
pub fn onaction<T: Clone + PartialEq + 'static>(
    brl: BRule<T>,
    f: impl Fn(&T, &T) + 'static,
) -> BRule<T> {
    let f = Rc::new(f);
    Rc::new(move |expr| {
        let (brl, f, expr) = (brl.clone(), f.clone(), expr.clone());
        lazy(move || {
            Box::new(brl(&expr).inspect(move |result| {
                if *result != expr {
                    f(&expr, result);
                }
            }))
        })
    })
}

/// `debug(brule, file)`: `name` is `brule.__name__`, `write` is
/// `file.write`.
pub fn debug<T: Clone + PartialEq + Display + 'static>(
    brl: BRule<T>,
    name: &str,
    write: impl Fn(&str) + 'static,
) -> BRule<T> {
    let name = name.to_string();
    onaction(brl, move |expr, result| {
        write(&format!("Rule: {name}\n"));
        write(&format!("In: {expr}\nOut: {result}\n\n"));
    })
}

/// `multiplex(*brules)`: the results of all rules, without repeats.
pub fn multiplex<T: Clone + Hash + Eq + 'static>(brules: Vec<BRule<T>>) -> BRule<T> {
    Rc::new(move |expr| {
        let expr = expr.clone();
        let mut seen = HashSet::new();
        Box::new(
            brules
                .clone()
                .into_iter()
                .flat_map(move |brl| brl(&expr))
                .filter(move |nexpr| seen.insert(nexpr.clone())),
        )
    })
}

/// `condition(cond, brule)`: applies the rule only where `cond` holds;
/// elsewhere there are no results.
pub fn condition<T: Clone + 'static>(
    cond: impl Fn(&T) -> bool + 'static,
    brl: BRule<T>,
) -> BRule<T> {
    let cond = Rc::new(cond);
    Rc::new(move |expr| {
        let (cond, brl, expr) = (cond.clone(), brl.clone(), expr.clone());
        lazy(move || {
            if cond(&expr) {
                brl(&expr)
            } else {
                Box::new(iter::empty())
            }
        })
    })
}

/// `sfilter(pred, brule)`: the results that satisfy `pred`.
pub fn sfilter<T: Clone + 'static>(
    pred: impl Fn(&T) -> bool + 'static,
    brl: BRule<T>,
) -> BRule<T> {
    let pred = Rc::new(pred);
    Rc::new(move |expr| {
        let (pred, brl, expr) = (pred.clone(), brl.clone(), expr.clone());
        lazy(move || Box::new(brl(&expr).filter(move |x| pred(x))))
    })
}

/// `notempty(brule)`: the argument itself if there is no result.
pub fn notempty<T: Clone + 'static>(brl: BRule<T>) -> BRule<T> {
    do_one(vec![brl, identity()])
}

/// `do_one(*brules)`: the results of the first rule that has any.
pub fn do_one<T: Clone + 'static>(brules: Vec<BRule<T>>) -> BRule<T> {
    Rc::new(move |expr| {
        let (brules, expr) = (brules.clone(), expr.clone());
        lazy(move || {
            for brl in &brules {
                let mut results = brl(&expr);
                if let Some(first) = results.next() {
                    return Box::new(iter::once(first).chain(results));
                }
            }
            Box::new(iter::empty())
        })
    })
}

/// `chain(*brules)`: each result of a rule goes to the next one.
pub fn chain<T: Clone + 'static>(brules: Vec<BRule<T>>) -> BRule<T> {
    fn go<T: Clone + 'static>(brules: Rc<Vec<BRule<T>>>, i: usize, expr: T) -> Results<T> {
        lazy(move || match brules.get(i) {
            None => Box::new(iter::once(expr)),
            Some(head) => {
                let results = head(&expr);
                Box::new(results.flat_map(move |nexpr| go(brules.clone(), i + 1, nexpr)))
            }
        })
    }
    let brules = Rc::new(brules);
    Rc::new(move |expr| go(brules.clone(), 0, expr.clone()))
}

/// `yieldify(rl)`: a rule as a branching rule.
pub fn yieldify<T: Clone + 'static>(rl: Rule<T>) -> BRule<T> {
    Rc::new(move |expr| {
        let (rl, expr) = (rl.clone(), expr.clone());
        Box::new(iter::once_with(move || rl(&expr)))
    })
}

/// `branch.tools.canon(*rules)`: applies the rules throughout the tree
/// until nothing changes.
pub fn canon<T: Clone + Hash + Eq + 'static>(rules: Vec<BRule<T>>, fns: &Fns<T>) -> BRule<T> {
    let all = rules
        .into_iter()
        .map(|r| traverse::top_down(r, fns.clone()));
    exhaust(multiplex(all.collect()))
}

/// `sympy.strategies.branch.traverse`.
pub mod traverse {
    use super::{BRule, Fns, Rc, Results, chain, do_one, identity, iter, lazy};

    /// `top_down(brule, fns)`: runs the rule on the top nodes first.
    pub fn top_down<T: Clone + 'static>(brl: BRule<T>, fns: Fns<T>) -> BRule<T> {
        let below = {
            let (brl, fns) = (brl.clone(), fns.clone());
            let f: BRule<T> =
                Rc::new(move |expr| sall(top_down(brl.clone(), fns.clone()), fns.clone())(expr));
            f
        };
        chain(vec![do_one(vec![brl, identity()]), below])
    }

    /// `sall(brule, fns)`: applies the rule to the args; one result for
    /// each combination of theirs.
    pub fn sall<T: Clone + 'static>(brl: BRule<T>, fns: Fns<T>) -> BRule<T> {
        Rc::new(move |expr| {
            let (brl, fns, expr) = (brl.clone(), fns.clone(), expr.clone());
            lazy(move || {
                if (fns.leaf)(&expr) {
                    return Box::new(iter::once(expr));
                }
                // itertools.product reads all its inputs first
                let options: Vec<Vec<T>> = (fns.children)(&expr)
                    .iter()
                    .map(|c| brl(c).collect())
                    .collect();
                let new = fns.new.clone();
                Box::new(product(options).map(move |args| new(&expr, args)))
            })
        })
    }

    /// `itertools.product(*options)`.
    fn product<T: Clone + 'static>(options: Vec<Vec<T>>) -> Results<Vec<T>> {
        let mut at = vec![0; options.len()];
        let mut done = options.iter().any(Vec::is_empty);
        Box::new(iter::from_fn(move || {
            if done {
                return None;
            }
            let item = at.iter().zip(&options).map(|(i, o)| o[*i].clone());
            let item = item.collect();
            done = true;
            for (i, o) in at.iter_mut().zip(&options).rev() {
                *i += 1;
                if *i < o.len() {
                    done = false;
                    break;
                }
                *i = 0;
            }
            Some(item)
        }))
    }
}
