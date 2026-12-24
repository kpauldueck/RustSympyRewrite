//! `_imp_`: the numerical implementation that `implemented_function` gives
//! an undefined function.

use std::cell::RefCell;

use crate::error::{ErrorKind, catch_any, not_ported};
use crate::expr::Expr;
use crate::parsing::Obj;
use crate::parsing::instance;

thread_local! {
    /// The `staticmethod` objects, by [`Imp`].
    static ALL: RefCell<Vec<Obj>> = const { RefCell::new(Vec::new()) };
}

/// One `staticmethod(implementation)`. Two of them are never equal in
/// Python, also not around the same function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Imp(u32);

impl Imp {
    /// `staticmethod(implementation)`.
    pub fn new(implementation: Obj) -> Imp {
        ALL.with_borrow_mut(|v| {
            v.push(implementation);
            Imp(u32::try_from(v.len() - 1).expect("not that many functions"))
        })
    }

    /// The one that a text means which writes the object out each time: the
    /// last with this very implementation, or a new one.
    pub fn written(implementation: Obj) -> Imp {
        let same = |o: &Obj| match (o, &implementation) {
            (Obj::Lambda(a), Obj::Lambda(b)) => std::rc::Rc::ptr_eq(a, b),
            (Obj::Expr(a), Obj::Expr(b)) => a == b,
            (Obj::Entry(a), Obj::Entry(b)) => std::ptr::eq(*a, *b),
            _ => false,
        };
        let known = ALL.with_borrow(|v| v.iter().rposition(same));
        match known {
            Some(i) => Imp(i as u32),
            None => Imp::new(implementation),
        }
    }

    /// `f._imp_`: the implementation.
    pub fn get(self) -> Obj {
        ALL.with_borrow(|v| v.get(self.0 as usize).cloned())
            .unwrap_or_else(|| not_ported("an _imp_ of another thread"))
    }

    /// `, _imp_=Static_(...)`, as the recordings write it.
    pub fn text(self) -> String {
        format!("Static_({})", instance::encode(&self.get()))
    }
}

/// The fall-back of `Function._eval_evalf(prec)`:
/// `Float(imp(*[i.evalf(prec) for i in args]), prec)`.
pub(super) fn evalf(imp: Imp, e: &Expr, prec: i64) -> Option<Expr> {
    let float = || {
        // (prec counts digits here)
        let args = e
            .args()
            .iter()
            .map(|i| Obj::Expr(crate::evalf::evalf(i, prec)));
        let v = crate::parsing::dispatch::call(&imp.get(), args.collect(), vec![]);
        let digits = Obj::Int(prec.into());
        match crate::parsing::dispatch::call(
            &crate::parsing::dispatch::object("sympy.core.numbers.Float", true),
            vec![v, digits],
            vec![],
        ) {
            Obj::Expr(e) => e,
            _ => unreachable!("a Float"),
        }
    };
    catch_any(&[ErrorKind::TypeError, ErrorKind::ValueError], float).ok()
}
