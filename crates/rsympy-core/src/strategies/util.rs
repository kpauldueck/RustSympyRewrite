//! `sympy.strategies.util`: how a tree is taken apart and put together.

use std::hash::Hash;
use std::rc::Rc;

use crate::assume::fuzzy_and;
use crate::construct::{node_with_commutative, raw};
use crate::error::not_ported;
use crate::expr::{Data, Expr};
use crate::generated::{CLASSES, ClassId as C, Tag};

use crate::py::PyDict;

use super::Rule;

/// `new(type(expr), *args)`: the first argument is an object of the class.
pub type New<T> = Rc<dyn Fn(&T, Vec<T>) -> T>;

/// `Basic.__new__(type(e), *args)`: a node of the class of `e` with these
/// args as they are.
pub fn basic_new(e: &Expr, args: Vec<Expr>) -> Expr {
    match (e.cls(), e.data()) {
        (c @ C::AppliedUndef, d @ Data::Undef(u)) => {
            Expr::make_with_kb(c, d.clone(), args, u.assumptions)
        }
        // (what makes these numbers is in the class)
        (C::Zero | C::One | C::NegativeOne | C::Half, _) if args.is_empty() => e.clone(),
        (c, Data::None | Data::Subs(_) | Data::SubsUnknown) => basic_new_class(c, args),
        _ => not_ported(format!("Basic.__new__({}, *args)", e.class_name())),
    }
}

/// `Basic.__new__(cls, *args)`.
///
/// Unlike [`raw`] it leaves an `Add` or `Mul` of one arg or none alone.
/// (SymPy's node has no `is_commutative` then, and reading it raises
/// `AttributeError`; ours works it out from the args.)
pub fn basic_new_class(cls: C, args: Vec<Expr>) -> Expr {
    match cls {
        C::Add | C::Mul => {
            let commutative = fuzzy_and(args.iter().map(Expr::is_commutative));
            node_with_commutative(cls, args, commutative)
        }
        C::Pow if args.len() != 2 => not_ported("Basic.__new__(Pow) without two args"),
        C::AppliedUndef | C::Symbol | C::Dummy | C::Wild | C::Str => {
            not_ported("Basic.__new__ of a class whose objects hold more than args")
        }
        _ if CLASSES[cls as usize].tags >> Tag::Number as u8 & 1 == 1 => {
            not_ported("Basic.__new__ of a number")
        }
        _ => raw(cls, args),
    }
}

/// `assoc(d, k, v)`: a copy of the dict with `d[k] = v`.
pub fn assoc<K: Hash + Eq + Clone, V: Clone>(d: &PyDict<K, V>, k: K, v: V) -> PyDict<K, V> {
    let mut d = d.clone();
    d.insert(k, v);
    d
}

/// The dictionaries `basic_fns` and `expr_fns`: `op` and `new` in one.
#[derive(Clone)]
pub struct Fns<T> {
    /// `new(op(x), *args)`
    pub new: New<T>,
    pub leaf: Rule<T, bool>,
    pub children: Rule<T, Vec<T>>,
}

/// `basic_fns`: rebuilds nodes with `Basic.__new__`.
pub fn basic_fns() -> Fns<Expr> {
    Fns {
        new: Rc::new(basic_new),
        leaf: Rc::new(|e| e.is_Atom()),
        children: Rc::new(|e| e.args().to_vec()),
    }
}

/// `expr_fns`: rebuilds nodes by calling their class, which evaluates.
pub fn expr_fns() -> Fns<Expr> {
    Fns {
        new: Rc::new(|e, args| e.func(args)),
        ..basic_fns()
    }
}
