//! `_imp_`, the numerical implementation that
//! `implemented_function` attaches to an undefined function.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use crate::error::{self, ErrorKind};
use crate::expr::{Expr, UndefData};
use crate::parsing::Obj;
use crate::parsing::eval;
use crate::parsing::pyrun::PyObj;

thread_local! {
    /// The Python callables that are implementations. (An `Expr` cannot
    /// hold them itself.)
    static CALLABLES: RefCell<Vec<Obj>> = const { RefCell::new(Vec::new()) };
}

/// What `staticmethod(implementation)` holds.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Implementation {
    /// A SymPy `Lambda`, or another callable expression.
    Expr(Expr),
    /// The number of a Python callable.
    Callable(usize),
}

impl Implementation {
    pub fn new(f: &Obj) -> Implementation {
        if let Obj::Expr(e) = f {
            return Implementation::Expr(e.clone());
        }
        Implementation::Callable(CALLABLES.with_borrow_mut(|all| {
            let known = all.iter().position(|g| eval::is_same_object(f, g));
            known.unwrap_or_else(|| {
                all.push(f.clone());
                all.len() - 1
            })
        }))
    }

    pub fn object(&self) -> Obj {
        match self {
            Implementation::Expr(e) => Obj::Expr(e.clone()),
            Implementation::Callable(i) => CALLABLES.with_borrow(|all| all[*i].clone()),
        }
    }

    /// `_imp_(*args)` where `_imp_` is a `Lambda`, as the code printers
    /// inline it.
    pub fn inlined(&self, args: &[Expr]) -> Option<Obj> {
        match self {
            Implementation::Expr(e) if e.is_cls(crate::generated::ClassId::Lambda) => {
                Some(self.call(args))
            }
            _ => None,
        }
    }

    fn call(&self, args: &[Expr]) -> Obj {
        let args = args.iter().cloned().map(Obj::Expr).collect();
        eval::call(&self.object(), args, vec![])
    }

    /// The fallback of `Function._eval_evalf`. (`prec` bits are given to
    /// `Float` as a number of digits.)
    pub fn evalf(&self, args: &[Expr], prec: i64) -> Option<Expr> {
        let value = error::catch(|| {
            let args: Vec<Expr> = args.iter().map(|a| crate::evalf::evalf(a, prec)).collect();
            let v = self.call(&args);
            let dps = Obj::Int(rsympy_num::Int::from(prec));
            eval::call_global("Float", vec![v, dps], vec![])
        });
        match value {
            Ok(v) => v.as_expr().cloned(),
            Err(e) if matches!(e.kind, ErrorKind::TypeError | ErrorKind::ValueError) => None,
            Err(e) => error::reraise(e),
        }
    }
}

/// A function among the keywords of `Function('f', **kwargs)`, which becomes
/// a method of the class.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ClassFunction {
    function: Implementation,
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
            function: Implementation::new(&f),
            is_classmethod,
        })
    }

    /// The function, or `classmethod(f)`.
    pub fn object(&self) -> Obj {
        let f = self.function.object();
        match self.is_classmethod {
            true => Obj::Run(Rc::new(PyObj::ClassMethod(f))),
            false => f,
        }
    }

    /// `cls.name(*args)` with the class (or for a plain function the object
    /// `me`) for the first argument.
    pub fn call(&self, class: &Arc<UndefData>, me: Option<&Expr>, args: Vec<Obj>) -> Obj {
        let mut pos = match (self.is_classmethod, me) {
            (true, _) => vec![Obj::UndefFunction(class.clone())],
            (false, Some(e)) => vec![Obj::Expr(e.clone())],
            (false, None) => vec![],
        };
        pos.extend(args);
        eval::call(&self.function.object(), pos, vec![])
    }
}
