//! `_imp_`: the numerical implementation that `implemented_function` gives
//! an undefined function.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::{Expr, UndefData};
use crate::parsing::Obj;
use crate::parsing::instance;
use crate::parsing::pyrun::PyObj;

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
        match ALL.with_borrow(|v| v.get(self.0 as usize).cloned()) {
            Some(Obj::Ellipsis) => raise(
                ErrorKind::AttributeError,
                "type object has no attribute '_imp_'",
            ),
            Some(o) => o,
            None => not_ported("an _imp_ of another thread"),
        }
    }

    /// `del f._imp_`.
    pub fn delete(self) {
        self.get();
        ALL.with_borrow_mut(|v| v[self.0 as usize] = Obj::Ellipsis);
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
    let caught = [
        ErrorKind::AttributeError,
        ErrorKind::TypeError,
        ErrorKind::ValueError,
    ];
    catch_any(&caught, float).ok()
}

/// A function among the keywords of `Function('f', **kwargs)`, which becomes
/// a method of the class.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ClassFunction {
    function: Imp,
    is_classmethod: bool,
}

impl ClassFunction {
    /// `None` for an object that is neither a function nor a classmethod.
    pub fn new(o: &Obj) -> Option<ClassFunction> {
        let (f, is_classmethod) = match o {
            Obj::Lambda(_) => (o.clone(), false),
            Obj::Run(p) => match &**p {
                PyObj::ClassMethod(f) => (f.clone(), true),
                _ => return None,
            },
            _ => return None,
        };
        Some(ClassFunction {
            function: Imp::written(f),
            is_classmethod,
        })
    }

    /// The function, or `classmethod(f)`.
    pub fn object(self) -> Obj {
        let f = self.function.get();
        match self.is_classmethod {
            true => Obj::Run(Rc::new(PyObj::ClassMethod(f))),
            false => f,
        }
    }

    /// `cls.name(*args)` with the class (or for a plain function the object
    /// `me`) for the first argument.
    pub fn call(self, class: &Arc<UndefData>, me: Option<&Expr>, args: Vec<Obj>) -> Obj {
        let mut pos = match (self.is_classmethod, me) {
            (true, _) => vec![Obj::UndefFunction(class.clone())],
            (false, Some(e)) => vec![Obj::Expr(e.clone())],
            (false, None) => vec![],
        };
        pos.extend(args);
        crate::parsing::dispatch::call(&self.function.get(), pos, vec![])
    }
}
