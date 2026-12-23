//! `sympy.strategies.core`: generic strategies, for objects of any type.

use std::cell::RefCell;
use std::collections::HashMap;
use std::fmt::Display;
use std::hash::Hash;
use std::rc::Rc;

use crate::error::{self, ErrorKind};
use crate::py::PyDict;

use super::{PyLt, Rule, min_by_key, rule};

/// `identity(x)`.
pub fn identity<T: Clone>(x: &T) -> T {
    x.clone()
}

/// `exhaust(rule)`: applies a rule until it has no effect.
pub fn exhaust<T: PartialEq + 'static>(rl: Rule<T>) -> Rule<T> {
    rule(move |expr| {
        let mut new = rl(expr);
        if new == *expr {
            return new;
        }
        loop {
            let old = new;
            new = rl(&old);
            if new == old {
                return new;
            }
        }
    })
}

/// `memoize(rule)`: remembers the results of a rule.
pub fn memoize<S: Hash + Eq + Clone + 'static, T: Clone + 'static>(rl: Rule<S, T>) -> Rule<S, T> {
    let cache: RefCell<HashMap<S, T>> = RefCell::default();
    rule(move |expr: &S| {
        if let Some(r) = cache.borrow().get(expr) {
            return r.clone();
        }
        // (the rule may call this one)
        let result = rl(expr);
        cache.borrow_mut().insert(expr.clone(), result.clone());
        result
    })
}

/// `condition(cond, rule)`: applies a rule only where `cond` holds.
pub fn condition<T: Clone + 'static>(cond: impl Fn(&T) -> bool + 'static, rl: Rule<T>) -> Rule<T> {
    rule(move |expr| if cond(expr) { rl(expr) } else { expr.clone() })
}

/// `chain(*rules)`: applies the rules one after the other.
pub fn chain<T: Clone + 'static>(rules: Vec<Rule<T>>) -> Rule<T> {
    rule(move |expr: &T| {
        let mut expr = expr.clone();
        for rl in &rules {
            expr = rl(&expr);
        }
        expr
    })
}

/// `debug(rule, file)`: writes what goes in and out each time the rule
/// changes its argument. `name` is `rule.__name__`, `write` is
/// `file.write`.
pub fn debug<T: PartialEq + Display + 'static>(
    rl: Rule<T>,
    name: &str,
    write: impl Fn(&str) + 'static,
) -> Rule<T> {
    let name = name.to_string();
    rule(move |expr| {
        let result = rl(expr);
        if result != *expr {
            write(&format!("Rule: {name}\n"));
            write(&format!("In:   {expr}\nOut:  {result}\n\n"));
        }
        result
    })
}

/// `null_safe(rule)`: gives the argument back where the rule returns
/// `None`.
pub fn null_safe<T: Clone + 'static>(rl: Rule<T, Option<T>>) -> Rule<T> {
    rule(move |expr| rl(expr).unwrap_or_else(|| expr.clone()))
}

/// `tryit(rule, exception)`: gives the argument back where the rule raises
/// one of these exceptions.
pub fn tryit<T: Clone + 'static>(rl: Rule<T>, exceptions: &[ErrorKind]) -> Rule<T> {
    let exceptions = exceptions.to_vec();
    rule(move |expr| match error::catch(|| rl(expr)) {
        Ok(r) => r,
        Err(e) if exceptions.iter().any(|k| e.kind.is_subclass_of(*k)) => expr.clone(),
        Err(e) => error::reraise(e),
    })
}

/// `do_one(*rules)`: tries the rules until one has an effect.
pub fn do_one<T: Clone + PartialEq + 'static>(rules: Vec<Rule<T>>) -> Rule<T> {
    rule(move |expr| {
        for rl in &rules {
            let result = rl(expr);
            if result != *expr {
                return result;
            }
        }
        expr.clone()
    })
}

/// `switch(key, ruledict)`: selects a rule by the value of `key`.
pub fn switch<S: Clone + 'static, K: Hash + Eq + Clone + 'static>(
    key: impl Fn(&S) -> K + 'static,
    ruledict: PyDict<K, Rule<S>>,
) -> Rule<S> {
    rule(move |expr| match ruledict.get(&key(expr)) {
        Some(rl) => rl(expr),
        None => expr.clone(),
    })
}

/// `minimize(*rules, objective=objective)`: the result of the rules for
/// which `objective` is smallest.
pub fn minimize<S: 'static, T: 'static, K: PyLt>(
    rules: Vec<Rule<S, T>>,
    objective: Rc<dyn Fn(&T) -> K>,
) -> Rule<S, T>
where
    K: 'static,
{
    rule(move |expr| {
        // (all rules run before min() looks at the results)
        let results: Vec<T> = rules.iter().map(|rl| rl(expr)).collect();
        min_by_key(results, |r| objective(r))
    })
}
