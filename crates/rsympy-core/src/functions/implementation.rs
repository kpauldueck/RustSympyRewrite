//! `_imp_`, the numerical implementation that
//! `implemented_function` attaches to an undefined function.

use std::cell::RefCell;

use crate::error::{self, ErrorKind};
use crate::expr::Expr;
use crate::parsing::Obj;
use crate::parsing::eval;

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
