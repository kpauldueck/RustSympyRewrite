//! Python values with Python's operators, to port code that computes with
//! whatever it is given (numbers, expressions, matrices, lists).
//!
//! `&a * &b + 1` on [`V`]s runs the evaluator's operators, so each class's
//! own `__mul__` is found, as in Python. `a.attr("args")`, `a.m("subs",
//! args![x, 0])` and `f("cos", args![x])` are attribute, method and function
//! calls. What is not ported raises `NotPortedYet` in there.

use std::ops::{Add, Div, Mul, Neg, Sub};

use crate::expr::Expr;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, call_global, py_eq};
use crate::parsing::instance::int;
use crate::parsing::pyobj::Obj;

/// A Python value.
#[derive(Clone, Debug)]
pub(crate) struct V(pub Obj);

/// What can be used as a Python value.
pub(crate) trait Py {
    fn py(&self) -> Obj;
}

impl Py for V {
    fn py(&self) -> Obj {
        self.0.clone()
    }
}
impl Py for Obj {
    fn py(&self) -> Obj {
        self.clone()
    }
}
impl Py for Expr {
    fn py(&self) -> Obj {
        Obj::Expr(self.clone())
    }
}
impl Py for i64 {
    fn py(&self) -> Obj {
        int(*self)
    }
}
impl Py for bool {
    fn py(&self) -> Obj {
        Obj::Bool(*self)
    }
}
impl Py for str {
    fn py(&self) -> Obj {
        Obj::str(self)
    }
}
impl Py for String {
    fn py(&self) -> Obj {
        Obj::str(self)
    }
}
impl<T: Py> Py for Vec<T> {
    fn py(&self) -> Obj {
        Obj::list(self.iter().map(Py::py).collect())
    }
}
impl<T: Py + ?Sized> Py for &T {
    fn py(&self) -> Obj {
        (*self).py()
    }
}

/// The arguments of a call.
macro_rules! args {
    ($($a:expr),* $(,)?) => { vec![$($crate::physics::pyval::Py::py(&$a)),*] };
}
pub(crate) use args;

macro_rules! operators {
    ($($tr:ident $method:ident $sign:literal),*) => { $(
        impl<T: Py> $tr<T> for &V {
            type Output = V;
            fn $method(self, other: T) -> V {
                self.op($sign, other)
            }
        }
        impl<T: Py> $tr<T> for V {
            type Output = V;
            fn $method(self, other: T) -> V {
                self.op($sign, other)
            }
        }
        impl $tr<&V> for i64 {
            type Output = V;
            fn $method(self, other: &V) -> V {
                v(self).op($sign, other)
            }
        }
        impl $tr<V> for i64 {
            type Output = V;
            fn $method(self, other: V) -> V {
                v(self).op($sign, other)
            }
        }
    )* };
}
operators!(Add add "+", Sub sub "-", Mul mul "*", Div div "/");

impl Neg for &V {
    type Output = V;
    fn neg(self) -> V {
        V(dispatch::unary("-", &self.0))
    }
}
impl Neg for V {
    type Output = V;
    fn neg(self) -> V {
        -&self
    }
}

impl<T: Py> PartialEq<T> for V {
    /// `self == other`.
    fn eq(&self, other: &T) -> bool {
        py_eq(&self.0, &other.py())
    }
}

impl V {
    pub fn op(&self, sign: &str, other: impl Py) -> V {
        V(dispatch::binary(sign, &self.0, &other.py()))
    }

    /// `self ** other`.
    pub fn pow(&self, other: impl Py) -> V {
        self.op("**", other)
    }

    /// `bool(self <sign> other)`.
    pub fn cmp(&self, sign: &str, other: impl Py) -> bool {
        self.op(sign, other).truthy()
    }

    /// `self.name`.
    pub fn attr(&self, name: &str) -> V {
        V(dispatch::attribute(&self.0, name))
    }

    /// `self.name(*args)`.
    pub fn m(&self, name: &str, args: Vec<Obj>) -> V {
        self.mk(name, args, vec![])
    }

    /// `self.name(*args, **kwargs)`.
    pub fn mk(&self, name: &str, args: Vec<Obj>, kwargs: Vec<(&str, Obj)>) -> V {
        V(dispatch::method(&self.0, name, args, owned(kwargs)))
    }

    /// `self[i]`.
    pub fn at(&self, i: impl Py) -> V {
        V(dispatch::subscript(&self.0, &i.py()))
    }

    /// `list(self)`.
    pub fn items(&self) -> Vec<V> {
        dispatch::iterate(&self.0).into_iter().map(V).collect()
    }

    pub fn truthy(&self) -> bool {
        self.0.truthy()
    }

    pub fn is_none(&self) -> bool {
        matches!(self.0, Obj::None)
    }

    /// `self is True`, for a property that may be `None`.
    pub fn is_true(&self) -> bool {
        matches!(self.0, Obj::Bool(true))
    }

    /// `isinstance(self, cls)` for a class by its dotted path.
    pub fn is_a(&self, path: &str) -> bool {
        match &self.0 {
            Obj::Expr(e) => e.is_instance(path),
            Obj::Inst(i) => i.is_instance(path),
            _ => false,
        }
    }

    /// `type(self).__name__`.
    pub fn type_name(&self) -> String {
        eval::type_name(&self.0)
    }

    /// The SymPy object it is.
    pub fn expr(&self) -> Expr {
        match &self.0 {
            Obj::Expr(e) => e.clone(),
            o => crate::error::not_ported(format!(
                "a {} where an expression is expected",
                eval::type_name(o)
            )),
        }
    }

    /// `str(self)`.
    pub fn str(&self) -> String {
        match f_builtin("str", vec![self.0.clone()]) {
            Obj::Str(s) => s.to_string(),
            _ => unreachable!("str() gives a str"),
        }
    }

    /// `repr(self)`.
    pub fn repr(&self) -> String {
        match f_builtin("repr", vec![self.0.clone()]) {
            Obj::Str(s) => s.to_string(),
            _ => unreachable!("repr() gives a str"),
        }
    }
}

fn f_builtin(name: &str, args: Vec<Obj>) -> Obj {
    dispatch::call(
        &dispatch::object(&format!("builtins.{name}"), name == "str"),
        args,
        vec![],
    )
}

fn owned(kwargs: Vec<(&str, Obj)>) -> Vec<(String, Obj)> {
    kwargs
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect()
}

pub(crate) fn v(x: impl Py) -> V {
    V(x.py())
}

/// `name(*args)` for a name of `from sympy import *`.
pub(crate) fn f(name: &str, args: Vec<Obj>) -> V {
    fk(name, args, vec![])
}

/// `name(*args, **kwargs)` for a name of `from sympy import *`.
pub(crate) fn fk(name: &str, args: Vec<Obj>, kwargs: Vec<(&str, Obj)>) -> V {
    V(call_global(name, args, owned(kwargs)))
}

/// `path(*args)` for a class or function by its `module.qualname`.
pub(crate) fn call(path: &str, args: Vec<Obj>, kwargs: Vec<(&str, Obj)>) -> V {
    let name = path.rsplit('.').next().unwrap_or_default();
    let class = name.starts_with(|c: char| c.is_ascii_uppercase());
    V(dispatch::call(
        &dispatch::object(path, class),
        args,
        owned(kwargs),
    ))
}

/// `sympify(x)`.
pub(crate) fn sympify(x: &Obj) -> V {
    V(eval::sympify(x))
}

/// `_sympify(x)`.
pub(crate) fn strict(x: &Obj) -> V {
    V(Obj::Expr(eval::sympify_strict(x)))
}

/// `sum(items)`.
pub(crate) fn sum(items: impl IntoIterator<Item = V>) -> V {
    items.into_iter().fold(v(0), |a, b| a + b)
}

/// The argument, or its default when it was not given.
pub(crate) fn or(o: Option<Obj>, default: impl Py) -> Obj {
    o.unwrap_or_else(|| default.py())
}
