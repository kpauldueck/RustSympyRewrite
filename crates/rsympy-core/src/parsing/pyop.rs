//! [`P`]: a Python object with Python's operators, for ports of functions
//! that are written in terms of SymPy's public ones and mix `int`, `float`
//! and expressions.

use std::ops::{Add, Div, Mul, Neg, Rem, Sub};
use std::rc::Rc;

use rsympy_num::Int;

use crate::expr::Expr;

use super::ast::Kind;
use super::pyobj::Obj;
use super::{dispatch, eval};

#[derive(Clone, Debug)]
pub(crate) struct P(pub Obj);

impl From<i64> for P {
    fn from(n: i64) -> P {
        P(Obj::Int(Int::from(n)))
    }
}

impl From<i32> for P {
    fn from(n: i32) -> P {
        P::from(i64::from(n))
    }
}

impl From<usize> for P {
    fn from(n: usize) -> P {
        P::from(n as i64)
    }
}

impl From<Expr> for P {
    fn from(e: Expr) -> P {
        P(Obj::Expr(e))
    }
}

impl From<&str> for P {
    fn from(t: &str) -> P {
        P(Obj::str(t))
    }
}

impl From<Vec<P>> for P {
    fn from(v: Vec<P>) -> P {
        P(Obj::list(v.into_iter().map(|x| x.0).collect()))
    }
}

impl From<Obj> for P {
    fn from(o: Obj) -> P {
        P(o)
    }
}

fn raw(v: &[&P]) -> Vec<Obj> {
    v.iter().map(|x| x.0.clone()).collect()
}

fn keywords(kw: &[(&str, &P)]) -> Vec<(String, Obj)> {
    kw.iter()
        .map(|(k, v)| (k.to_string(), v.0.clone()))
        .collect()
}

/// `name(*args)` for a function of `from sympy import *`.
pub(super) fn call(name: &str, args: &[&P]) -> P {
    P(eval::call_global(name, raw(args), vec![]))
}

pub(super) fn call_with(name: &str, args: &[&P], kw: &[(&str, &P)]) -> P {
    P(eval::call_global(name, raw(args), keywords(kw)))
}

/// The function `target` by its module and name.
pub(super) fn call_path(target: &str, args: &[&P]) -> P {
    P(eval::call(
        &dispatch::object(target, false),
        raw(args),
        vec![],
    ))
}

pub(super) fn none() -> P {
    P(Obj::None)
}

pub(super) fn tuple(v: Vec<P>) -> P {
    P(Obj::tuple(v.into_iter().map(|x| x.0).collect()))
}

impl P {
    /// `self.name(*args)`.
    pub fn m(&self, name: &str, args: &[&P]) -> P {
        P(dispatch::method(&self.0, name, raw(args), vec![]))
    }

    pub fn m_with(&self, name: &str, args: &[&P], kw: &[(&str, &P)]) -> P {
        P(dispatch::method(&self.0, name, raw(args), keywords(kw)))
    }

    /// `self.name`.
    pub fn a(&self, name: &str) -> P {
        P(eval::getattr(&self.0, name))
    }

    /// `self[index]`.
    pub fn at(&self, index: impl Into<P>) -> P {
        P(eval::subscript(&self.0, &index.into().0))
    }

    /// `self[i, j]`.
    pub fn at2(&self, i: impl Into<P>, j: impl Into<P>) -> P {
        self.at(tuple(vec![i.into(), j.into()]))
    }

    /// `self[index] = value`.
    pub fn set(&self, index: impl Into<P>, value: &P) {
        dispatch::set_subscript(&self.0, &index.into().0, &value.0);
    }

    pub fn set2(&self, i: impl Into<P>, j: impl Into<P>, value: &P) {
        self.set(tuple(vec![i.into(), j.into()]), value);
    }

    pub fn pow(&self, n: impl Into<P>) -> P {
        P(eval::binop(Kind::Pow, &self.0, &n.into().0))
    }

    pub fn floordiv(&self, n: impl Into<P>) -> P {
        P(eval::binop(Kind::FloorDiv, &self.0, &n.into().0))
    }

    pub fn truth(&self) -> bool {
        self.0.truthy()
    }

    /// `self == other`.
    pub fn eq(&self, other: impl Into<P>) -> bool {
        eval::py_eq(&self.0, &other.into().0)
    }

    fn compare(&self, sign: &str, other: P) -> bool {
        dispatch::binary(sign, &self.0, &other.0).truthy()
    }

    pub fn lt(&self, other: impl Into<P>) -> bool {
        self.compare("<", other.into())
    }

    pub fn gt(&self, other: impl Into<P>) -> bool {
        self.compare(">", other.into())
    }

    pub fn ge(&self, other: impl Into<P>) -> bool {
        self.compare(">=", other.into())
    }

    /// `str(self)` or `repr(self)`.
    pub fn text(&self, repr: bool) -> String {
        let f = if repr {
            "builtins.repr"
        } else {
            "builtins.str"
        };
        let f = dispatch::object(f, !repr);
        match eval::call(&f, vec![self.0.clone()], vec![]) {
            Obj::Str(t) => t.to_string(),
            _ => unreachable!("a str"),
        }
    }

    /// `list(self)`.
    pub fn items(&self) -> Vec<P> {
        dispatch::iterate(&self.0).into_iter().map(P).collect()
    }

    /// `list(self.items())` of a `dict`.
    pub fn pairs(&self) -> Vec<(P, P)> {
        let keys = self.items().into_iter();
        keys.map(|k| (k.clone(), self.at(k))).collect()
    }

    /// The value of a small `int`.
    pub fn int(&self) -> i64 {
        eval::index(&self.0)
            .and_then(|n| n.as_i64())
            .unwrap_or_else(|| {
                eval::type_error(format!(
                    "'{}' object cannot be interpreted as an integer",
                    eval::type_name(&self.0)
                ))
            })
    }
}

/// `start:stop`.
pub(super) fn slice(start: Option<i64>, stop: Option<i64>) -> P {
    let end = |n: Option<i64>| n.map_or(Obj::None, |n| P::from(n).0);
    P(Obj::Slice(Rc::new((end(start), end(stop), Obj::None))))
}

macro_rules! operators {
    ($($trait:ident $method:ident $kind:ident,)*) => {$(
        impl<T: Into<P>> $trait<T> for &P {
            type Output = P;
            fn $method(self, other: T) -> P {
                P(eval::binop(Kind::$kind, &self.0, &other.into().0))
            }
        }

        impl<T: Into<P>> $trait<T> for P {
            type Output = P;
            fn $method(self, other: T) -> P {
                P(eval::binop(Kind::$kind, &self.0, &other.into().0))
            }
        }
    )*};
}

operators! {
    Add add Add,
    Sub sub Sub,
    Mul mul Mult,
    Div div Div,
    Rem rem Mod,
}

impl From<&P> for P {
    fn from(p: &P) -> P {
        p.clone()
    }
}

impl Neg for &P {
    type Output = P;
    fn neg(self) -> P {
        P(eval::unary(Kind::USub, &self.0))
    }
}

impl Neg for P {
    type Output = P;
    fn neg(self) -> P {
        -&self
    }
}
