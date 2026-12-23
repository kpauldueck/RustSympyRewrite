//! `sympy.strategies.util`: how a tree is taken apart and put together.

use std::rc::Rc;

use crate::assume::fuzzy_and;
use crate::construct::{node_with_commutative, raw};
use crate::error::not_ported;
use crate::expr::{Data, Expr};
use crate::generated::ClassId as C;

/// `new(type(expr), *args)`: the first argument is an object of the class.
pub type New<T> = Rc<dyn Fn(&T, Vec<T>) -> T>;

/// `Basic.__new__(type(e), *args)`: a node of the class of `e` with these
/// args as they are.
///
/// Unlike [`raw`] it leaves an `Add` or `Mul` of one arg or none alone.
/// (SymPy's node has no `is_commutative` then, and reading it raises
/// `AttributeError`; ours works it out from the args.)
pub fn basic_new(e: &Expr, args: Vec<Expr>) -> Expr {
    match (e.cls(), e.data()) {
        (c @ (C::Add | C::Mul), _) => {
            let commutative = fuzzy_and(args.iter().map(Expr::is_commutative));
            node_with_commutative(c, args, commutative)
        }
        (C::Pow, _) if args.len() != 2 => not_ported("Basic.__new__(Pow) without two args"),
        (c @ C::AppliedUndef, d @ Data::Undef(u)) => {
            Expr::make_with_kb(c, d.clone(), args, u.assumptions)
        }
        (c, Data::None | Data::Subs(_) | Data::SubsUnknown) => raw(c, args),
        _ => not_ported(format!("Basic.__new__({}, *args)", e.class_name())),
    }
}

/// The dictionaries `basic_fns` and `expr_fns`: `op` and `new` in one.
#[derive(Clone)]
pub struct Fns<T> {
    /// `new(op(x), *args)`
    pub new: New<T>,
    pub leaf: Rc<dyn Fn(&T) -> bool>,
    pub children: Rc<dyn Fn(&T) -> Vec<T>>,
}

/// `basic_fns`: rebuilds nodes with `Basic.__new__`.
pub fn basic_fns() -> Fns<Expr> {
    Fns {
        new: Rc::new(|e, args| basic_new(e, args)),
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
