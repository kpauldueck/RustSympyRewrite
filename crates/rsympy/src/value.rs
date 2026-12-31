//! Calls of every function of SymPy, by its name.

use rsympy_core::Expr;
use rsympy_core::parsing::eval::convert;
use rsympy_core::parsing::{Obj, dispatch, import_from};
use rsympy_core::printing::{obj_from_py, str::sstr_obj};
use rsympy_num::Int;

use crate::error::{Error, Result};
use crate::matrix::Matrix;
use crate::worker::run;

/// What a function of SymPy takes and gives: an expression, or an object of
/// Python.
#[derive(Clone, Debug, PartialEq)]
#[non_exhaustive]
pub enum Value {
    /// Python's `None`.
    None,
    /// `True` or `False`.
    Bool(bool),
    /// A Python `int`, of any size.
    Int(Int),
    /// A Python `float`.
    Float(f64),
    /// A `str`.
    Text(String),
    /// An expression of SymPy, a set, a figure, ...
    Expr(Expr),
    /// A matrix.
    Matrix(Matrix),
    /// A `list`.
    List(Vec<Value>),
    /// A `tuple`.
    Tuple(Vec<Value>),
    /// In no special order.
    Set(Vec<Value>),
    /// A `dict`, in its order.
    Dict(Vec<(Value, Value)>),
    /// Any other object, as Python's `str` shows it. It cannot be given to a
    /// function again; do both calls in one text of [`crate::evaluate`].
    Other(String),
}

impl Value {
    /// It as an expression, as `sympify` makes it: `2` is `Integer(2)`.
    pub fn into_expr(self) -> Result<Expr> {
        match self {
            Value::Expr(e) => Ok(e),
            Value::Bool(_) | Value::Int(_) | Value::Float(_) | Value::Matrix(_) => {
                run(|| expr_of(&self.into_obj()?))
            }
            other => Err(other.unexpected()),
        }
    }

    /// `True` or `False`, Python's or SymPy's.
    pub fn into_bool(self) -> Result<bool> {
        match self {
            Value::Bool(b) => Ok(b),
            Value::Expr(e) if e == rsympy_core::s::true_() => Ok(true),
            Value::Expr(e) if e == rsympy_core::s::false_() => Ok(false),
            other => Err(other.unexpected()),
        }
    }

    /// The items of a list, a tuple or a set.
    pub fn into_items(self) -> Result<Vec<Value>> {
        match self {
            Value::List(v) | Value::Tuple(v) | Value::Set(v) => Ok(v),
            other => Err(other.unexpected()),
        }
    }

    pub(crate) fn unexpected(&self) -> Error {
        Error::OtherKind(match self {
            Value::None => "None".into(),
            Value::Bool(b) => format!("the truth value {b}"),
            Value::Int(_) | Value::Float(_) => "a number".into(),
            Value::Text(_) => "a text".into(),
            Value::Expr(e) => format!("of the class {}", e.class_name()),
            Value::Matrix(_) => "a matrix".into(),
            Value::List(_) => "a list".into(),
            Value::Tuple(_) => "a tuple".into(),
            Value::Set(_) => "a set".into(),
            Value::Dict(_) => "a dict".into(),
            Value::Other(text) => text.clone(),
        })
    }

    pub(crate) fn into_obj(self) -> Result<Obj> {
        let all = |v: Vec<Value>| v.into_iter().map(Value::into_obj).collect::<Result<_>>();
        Ok(match self {
            Value::None => Obj::None,
            Value::Bool(b) => Obj::Bool(b),
            Value::Int(i) => Obj::Int(i),
            Value::Float(x) => Obj::Float(x),
            Value::Text(s) => Obj::str(&s),
            Value::Expr(e) => Obj::Expr(e),
            Value::Matrix(m) => m.into_obj(),
            Value::List(v) => Obj::list(all(v)?),
            Value::Tuple(v) => Obj::tuple(all(v)?),
            Value::Set(v) => Obj::set(all(v)?),
            Value::Dict(v) => {
                let pair = |(k, v): (Value, Value)| Ok((k.into_obj()?, v.into_obj()?));
                Obj::dict(v.into_iter().map(pair).collect::<Result<_>>()?)
            }
            Value::Other(text) => {
                return Err(Error::OtherKind(format!(
                    "{text}, which cannot be given back"
                )));
            }
        })
    }

    pub(crate) fn from_obj(o: &Obj) -> Value {
        let all = |v: &[Obj]| v.iter().map(Value::from_obj).collect();
        match o {
            Obj::None => Value::None,
            Obj::Bool(b) => Value::Bool(*b),
            Obj::Int(i) => Value::Int(i.clone()),
            Obj::Float(x) => Value::Float(*x),
            Obj::Str(s) => Value::Text(s.to_string()),
            Obj::Expr(e) => Value::Expr(e.clone()),
            Obj::Matrix(m) => Value::Matrix(Matrix::from_mat(m.borrow().clone())),
            Obj::List(v) => Value::List(all(&v.borrow())),
            Obj::Tuple(v) => Value::Tuple(all(v)),
            Obj::Set(v) | Obj::FrozenSet(v) => Value::Set(all(&v.to_vec())),
            Obj::Dict(d) => {
                let pair = |(k, v): &(Obj, Obj)| (Value::from_obj(k), Value::from_obj(v));
                Value::Dict(d.borrow().iter().map(pair).collect())
            }
            // (a dict that can be called: the distribution of a sum)
            Obj::Inst(i) if i.path() == "sympy.stats.frv.FiniteDensity" => {
                Value::from_obj(&i.base())
            }
            other => Value::Other(sstr_obj(&obj_from_py(other), Default::default())),
        }
    }
}

macro_rules! from {
    ($($t:ty: $x:ident => $v:expr;)*) => {$(
        impl From<$t> for Value {
            fn from($x: $t) -> Value {
                $v
            }
        }
    )*};
}
from! {
    Expr: e => Value::Expr(e);
    &Expr: e => Value::Expr(e.clone());
    Matrix: m => Value::Matrix(m);
    &Matrix: m => Value::Matrix(m.clone());
    bool: b => Value::Bool(b);
    i32: i => Value::Int(Int::from(i64::from(i)));
    i64: i => Value::Int(Int::from(i));
    Int: i => Value::Int(i);
    f64: x => Value::Float(x);
    &str: s => Value::Text(s.into());
    String: s => Value::Text(s);
}

impl<T: Into<Value>> From<Vec<T>> for Value {
    fn from(v: Vec<T>) -> Value {
        Value::List(v.into_iter().map(Into::into).collect())
    }
}

impl From<&[Expr]> for Value {
    fn from(v: &[Expr]) -> Value {
        v.to_vec().into()
    }
}

/// Expressions, or what becomes one, as arguments.
pub(crate) fn values(items: impl IntoIterator<Item = impl Into<Expr>>) -> Vec<Value> {
    items.into_iter().map(|e| Value::Expr(e.into())).collect()
}

/// The function or class with this name: one of `from sympy import *`
/// (`"solve"`), or of a module of SymPy (`"physics.units.convert_to"`).
fn named(name: &str) -> Obj {
    let path = name.strip_prefix("sympy.").unwrap_or(name);
    match path.rsplit_once('.') {
        Some(("builtins", _)) => dispatch::object(path, true),
        None => import_from("sympy", path),
        Some((module, name)) => import_from(&format!("sympy.{module}"), name),
    }
}

/// Calls it with objects of the evaluator, on the thread for calculations.
pub(crate) fn call_objects(name: &str, args: Vec<Obj>, options: Vec<(String, Obj)>) -> Obj {
    dispatch::call(&named(name), args, options)
}

pub(crate) fn expr_of(o: &Obj) -> Result<Expr> {
    match o {
        Obj::Expr(e) => Ok(e.clone()),
        Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) | Obj::Matrix(_) => {
            convert(o).ok_or_else(|| Value::from_obj(o).unexpected())
        }
        other => Err(Value::from_obj(other).unexpected()),
    }
}

/// An answer that is an expression.
pub(crate) fn call_expr(
    name: &'static str,
    args: Vec<Value>,
    options: Vec<(&'static str, Value)>,
) -> Result<Expr> {
    run(move || {
        let (args, options) = objects(args, options)?;
        expr_of(&call_objects(name, args, options))
    })
}

type Objects = (Vec<Obj>, Vec<(String, Obj)>);

fn objects<S: Into<String>>(args: Vec<Value>, options: Vec<(S, Value)>) -> Result<Objects> {
    let args = args
        .into_iter()
        .map(Value::into_obj)
        .collect::<Result<_>>()?;
    let option = |(k, v): (S, Value)| Ok((k.into(), v.into_obj()?));
    let options = options.into_iter().map(option).collect::<Result<_>>()?;
    Ok((args, options))
}

/// Calls any function or class of SymPy: one of `from sympy import *`, or one
/// of its modules by the path below `sympy`.
///
/// ```
/// use rsympy::{Value, call, parse};
///
/// let n = call("binomial", [Value::from(5), 2.into()])?;
/// assert_eq!(n.into_expr()?.to_string(), "10");
/// let p = call("geometry.Point", [Value::from(3), 4.into()])?;
/// let q = call("geometry.Point", [Value::from(0), 0.into()])?;
/// let d = rsympy::call_method(p, "distance", [q])?;
/// assert_eq!(d, parse("5")?.into());
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn call(name: &str, args: impl IntoIterator<Item = Value>) -> Result<Value> {
    call_with(name, args, [])
}

/// [`call`] with keyword arguments.
///
/// ```
/// use rsympy::{Value, call_with, parse};
///
/// let e = parse("exp(x*y)*exp(y)")?;
/// let got = call_with("powsimp", [e.into()], [("deep", true.into())])?;
/// assert_eq!(got.into_expr()?.to_string(), "exp(x*y + y)");
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn call_with<'a>(
    name: &str,
    args: impl IntoIterator<Item = Value>,
    options: impl IntoIterator<Item = (&'a str, Value)>,
) -> Result<Value> {
    let name = name.to_string();
    let args: Vec<Value> = args.into_iter().collect();
    let options: Vec<(String, Value)> = options
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();
    run(move || {
        let (args, options) = objects(args, options)?;
        Ok(Value::from_obj(&call_objects(&name, args, options)))
    })
}

/// `a <sign> b` for operands of every kind, with the signs of Python:
/// `"+"`, `"*"`, `"**"`, `"%"`, `"<="`, ...
///
/// ```
/// use rsympy::{Matrix, functions::pi, operate};
///
/// let m = operate(Matrix::identity(2)?, "*", pi())?.into_matrix()?;
/// assert_eq!(m.get(1, 1), Some(pi()));
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn operate(a: impl Into<Value>, sign: &str, b: impl Into<Value>) -> Result<Value> {
    let (a, sign, b) = (a.into(), sign.to_string(), b.into());
    run(move || {
        let got = dispatch::binary(&sign, &a.into_obj()?, &b.into_obj()?);
        Ok(Value::from_obj(&got))
    })
}

/// `object.name(*args)`.
///
/// ```
/// use rsympy::{call_method, parse};
///
/// let got = call_method(parse("x*y + 2")?, "as_independent", [parse("x")?.into()])?;
/// assert_eq!(got.into_items()?.len(), 2);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn call_method(
    object: impl Into<Value>,
    name: &str,
    args: impl IntoIterator<Item = Value>,
) -> Result<Value> {
    let (object, name) = (object.into(), name.to_string());
    let args: Vec<Value> = args.into_iter().collect();
    run(move || {
        let (args, _) = objects::<String>(args, vec![])?;
        let got = dispatch::method(&object.into_obj()?, &name, args, vec![]);
        Ok(Value::from_obj(&got))
    })
}

/// `object.name`, for what is no method: `is_positive`, `args`, `lhs`.
///
/// ```
/// use rsympy::{Value, attribute, parse};
///
/// assert_eq!(attribute(parse("sqrt(2)")?, "is_irrational")?, Value::Bool(true));
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn attribute(object: impl Into<Value>, name: &str) -> Result<Value> {
    let (object, name) = (object.into(), name.to_string());
    run(move || {
        let got = dispatch::attribute(&object.into_obj()?, &name);
        Ok(Value::from_obj(&got))
    })
}
