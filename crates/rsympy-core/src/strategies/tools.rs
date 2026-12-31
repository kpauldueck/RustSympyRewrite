//! `sympy.strategies.tools`.

use crate::expr::{Expr, UndefData};
use crate::generated::ClassId;
use crate::py::PyDict;
use std::sync::Arc;

use super::core::{do_one, exhaust, identity, switch};
use super::traverse::top_down;
use super::util::{Fns, basic_fns};
use super::{Rule, rl, rule};

/// `subs(d, **kwargs)`: replaces the keys of `d` by their values, exactly
/// and all at once.
pub fn subs_with(d: &PyDict<Expr, Expr>, fns: Fns<Expr>) -> Rule<Expr> {
    if d.is_empty() {
        return rule(identity);
    }
    let rules = d.iter().map(|(a, b)| rl::subs(a.clone(), b.clone()));
    top_down(do_one(rules.collect()), fns)
}

/// `subs(d)`.
pub fn subs(d: &PyDict<Expr, Expr>) -> Rule<Expr> {
    subs_with(d, basic_fns())
}

/// `canon(*rules, **kwargs)`: applies the rules throughout the tree until
/// nothing changes.
pub fn canon<T: Clone + PartialEq + 'static>(rules: Vec<Rule<T>>, fns: Fns<T>) -> Rule<T> {
    exhaust(top_down(exhaust(do_one(rules)), fns))
}

/// A class as the key of [`typed`]: `type(expr)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Type {
    Class(ClassId),
    /// An undefined function `f`, the class of `f(x)`.
    Undef(Arc<UndefData>),
}

impl Type {
    /// `type(e)`.
    pub fn of(e: &Expr) -> Type {
        match e.undef_data() {
            Some(u) => Type::Undef(u.clone()),
            None => Type::Class(e.cls()),
        }
    }
}

/// `typed(ruletypes)`: selects the rule by the class of the object.
pub fn typed(ruletypes: PyDict<Type, Rule<Expr>>) -> Rule<Expr> {
    switch(Type::of, ruletypes)
}

/// [`typed`] for SymPy's own classes.
pub fn typed_classes(ruletypes: Vec<(ClassId, Rule<Expr>)>) -> Rule<Expr> {
    typed(
        ruletypes
            .into_iter()
            .map(|(c, r)| (Type::Class(c), r))
            .collect(),
    )
}
