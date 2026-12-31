//! Python's arithmetic on expressions, for formulas long enough that
//! `ops::add(&ops::mul(..), ..)` would hide them.

use std::ops::{Add, Deref, Div, Mul, Neg, Sub};

use rsympy_core::expr::Expr;
use rsympy_core::ops;

/// An expression with Python's operators.
#[derive(Clone, Debug)]
pub(crate) struct X(pub(crate) Expr);

impl Deref for X {
    type Target = Expr;
    fn deref(&self) -> &Expr {
        &self.0
    }
}

impl X {
    pub(crate) fn int(i: i64) -> X {
        X(Expr::integer(i))
    }

    /// `self.subs(old, new)`
    pub(crate) fn sub_s(&self, old: &Expr, new: &Expr) -> X {
        X(self.0.subs(old, new))
    }

    /// `self ** e`
    pub(crate) fn pw(&self, e: &Expr) -> X {
        X(ops::pow(&self.0, e))
    }

    /// `diff(self, v)`
    pub(crate) fn d(&self, v: &Expr) -> X {
        X(self.0.diff(v))
    }

    /// `sqrt(self)`
    pub(crate) fn sqrt(&self) -> X {
        self.pw(&Expr::rational(1, 2))
    }
}

impl From<&Expr> for X {
    fn from(e: &Expr) -> X {
        X(e.clone())
    }
}

macro_rules! operator {
    ($($trait:ident $method:ident),*) => {$(
        impl $trait<&X> for &X {
            type Output = X;
            fn $method(self, o: &X) -> X {
                X(ops::$method(&self.0, &o.0))
            }
        }
        impl $trait<X> for &X {
            type Output = X;
            fn $method(self, o: X) -> X {
                X(ops::$method(&self.0, &o.0))
            }
        }
        impl $trait<&X> for X {
            type Output = X;
            fn $method(self, o: &X) -> X {
                X(ops::$method(&self.0, &o.0))
            }
        }
        impl $trait<X> for X {
            type Output = X;
            fn $method(self, o: X) -> X {
                X(ops::$method(&self.0, &o.0))
            }
        }
    )*};
}

operator!(Add add, Sub sub, Mul mul, Div div);

impl Neg for &X {
    type Output = X;
    fn neg(self) -> X {
        X(ops::neg(&self.0))
    }
}

impl Neg for X {
    type Output = X;
    fn neg(self) -> X {
        X(ops::neg(&self.0))
    }
}
