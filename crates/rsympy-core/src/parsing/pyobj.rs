//! The Python objects `parse_expr` handles: SymPy objects, the Python
//! values its code can produce (`int`, `float`, `str`, containers, ...),
//! and the namespace objects (classes and functions) known by identity.

use std::cell::RefCell;
use std::fmt;
use std::rc::Rc;
use std::sync::Arc;

use rsympy_num::Int;

use crate::error::not_ported;
use crate::expr::{Expr, UndefData};
use crate::generated::Tag;
use crate::tensor::array::NDimArray;

use super::generated_namespace::CALLABLE_CLASSES;
use super::namespace::{NsEntry, NsKind, Truth};

/// A Python `range` object.
#[derive(Clone, Debug)]
pub struct PyRange {
    pub start: Int,
    pub stop: Int,
    pub step: Int,
}

impl PyRange {
    /// `[start, stop, step]` as Integers.
    pub fn map_expr(&self) -> [Expr; 3] {
        [&self.start, &self.stop, &self.step].map(|i| Expr::integer(i.clone()))
    }

    /// `len(self)`; not ported past 2**24.
    pub fn len(&self) -> usize {
        let (span, step) = if self.step.is_negative() {
            (&self.start - &self.stop, -self.step.clone())
        } else {
            (&self.stop - &self.start, self.step.clone())
        };
        if !span.is_positive() {
            return 0;
        }
        let n = (span + &step - Int::ONE).floor_div(&step).expect("no zero");
        match n.as_usize() {
            Some(n) if n <= 1 << 24 => n,
            _ => not_ported("a very long range"),
        }
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// `list(self)`.
    pub fn items(&self) -> Vec<Obj> {
        let mut i = self.start.clone();
        (0..self.len())
            .map(|_| {
                let item = Obj::Int(i.clone());
                i = &i + &self.step;
                item
            })
            .collect()
    }
}

/// A Python object.
#[derive(Clone)]
pub enum Obj {
    None,
    Bool(bool),
    Int(Int),
    Float(f64),
    /// `complex(real, imag)`.
    Complex(f64, f64),
    Str(Rc<str>),
    Bytes(Rc<[u8]>),
    Ellipsis,
    Tuple(Rc<Vec<Obj>>),
    List(Rc<RefCell<Vec<Obj>>>),
    /// A `dict`, as `(key, value)` pairs in insertion order.
    Dict(Rc<RefCell<Vec<(Obj, Obj)>>>),
    /// A `set`, without repeated items. Its order here is not Python's:
    /// nothing may depend on it.
    Set(Rc<Vec<Obj>>),
    /// `slice(start, stop, step)`.
    Slice(Rc<(Obj, Obj, Obj)>),
    /// `range(start, stop, step)`.
    Range(Rc<PyRange>),
    /// A mutable N-dim array (an immutable one is an [`Obj::Expr`]).
    Array(Rc<RefCell<NDimArray>>),
    /// A SymPy object (`Basic` instance).
    Expr(Expr),
    /// `Function('f')`: an `UndefinedFunction` class.
    UndefFunction(Arc<UndefData>),
    /// An object of the default namespace or of `builtins` without a
    /// richer model, by identity.
    Entry(&'static NsEntry),
    /// A function made by a `lambda` in the evaluated code.
    Lambda(Rc<super::eval::PyLambda>),
    /// `obj.name`, a bound method.
    Method(Rc<(Obj, String)>),
}

impl fmt::Debug for Obj {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Obj::None => f.write_str("None"),
            Obj::Bool(b) => write!(f, "{}", if *b { "True" } else { "False" }),
            Obj::Int(i) => write!(f, "{i}"),
            Obj::Float(x) => write!(f, "{}", super::pyrepr::float_repr(*x)),
            Obj::Complex(r, i) => write!(f, "complex({r}, {i})"),
            Obj::Str(s) => write!(f, "{}", super::pyrepr::str_repr(s)),
            Obj::Bytes(b) => write!(f, "bytes({b:?})"),
            Obj::Ellipsis => f.write_str("Ellipsis"),
            Obj::Tuple(t) => f.debug_tuple("").field(&t).finish(),
            Obj::List(l) => f.debug_list().entries(l.borrow().iter()).finish(),
            Obj::Dict(d) => f
                .debug_map()
                .entries(d.borrow().iter().map(|(k, v)| (k.clone(), v.clone())))
                .finish(),
            Obj::Set(v) => f.debug_set().entries(v.iter()).finish(),
            Obj::Slice(s) => write!(f, "slice({:?}, {:?}, {:?})", s.0, s.1, s.2),
            Obj::Range(r) if r.step == 1 => write!(f, "range({}, {})", r.start, r.stop),
            Obj::Range(r) => write!(f, "range({}, {}, {})", r.start, r.stop, r.step),
            Obj::Array(a) => write!(f, "{}{:?}", a.borrow().class().name(), a.borrow().values()),
            Obj::Expr(e) => write!(f, "{e:?}"),
            Obj::UndefFunction(u) => write!(f, "Function({:?})", &*u.name),
            Obj::Entry(e) => write!(f, "<{}>", e.target),
            Obj::Lambda(_) => f.write_str("<lambda>"),
            Obj::Method(m) => write!(f, "<method {:?}.{}>", m.0, m.1),
        }
    }
}

impl Obj {
    pub fn str(s: &str) -> Obj {
        Obj::Str(Rc::from(s))
    }

    pub fn list(v: Vec<Obj>) -> Obj {
        Obj::List(Rc::new(RefCell::new(v)))
    }

    pub fn tuple(v: Vec<Obj>) -> Obj {
        Obj::Tuple(Rc::new(v))
    }

    /// The namespace entry's object: a Basic instance rsympy models is
    /// built from its encoding.
    pub fn from_entry(e: &'static NsEntry) -> Obj {
        if let Some(text) = e.target.strip_prefix("basic:") {
            return Obj::Expr(crate::testing::parse(text));
        }
        Obj::Entry(e)
    }

    /// `obj is null` for `sympy_parser`'s `null = ''` (the empty `str`
    /// is a singleton in CPython).
    pub fn is_null(&self) -> bool {
        matches!(self, Obj::Str(s) if s.is_empty())
    }

    /// `bool(obj)`.
    pub fn truthy(&self) -> bool {
        match self {
            Obj::None => false,
            Obj::Bool(b) => *b,
            Obj::Int(i) => !i.is_zero(),
            Obj::Float(x) => *x != 0.0,
            Obj::Complex(r, i) => *r != 0.0 || *i != 0.0,
            Obj::Str(s) => !s.is_empty(),
            Obj::Bytes(b) => !b.is_empty(),
            Obj::Ellipsis => true,
            Obj::Tuple(t) => !t.is_empty(),
            Obj::List(l) => !l.borrow().is_empty(),
            Obj::Dict(d) => !d.borrow().is_empty(),
            Obj::Set(v) => !v.is_empty(),
            Obj::Slice(_) => true,
            Obj::Range(r) => !r.is_empty(),
            Obj::Array(a) => !a.borrow().is_empty(),
            Obj::Expr(e) => e.truthy(),
            Obj::UndefFunction(_) | Obj::Lambda(_) | Obj::Method(_) => true,
            Obj::Entry(e) => match e.truthy {
                Truth::T => true,
                Truth::F => false,
                Truth::N => not_ported(format!("bool() of {}", e.target)),
            },
        }
    }

    /// `callable(obj)`.
    pub fn callable(&self) -> bool {
        match self {
            Obj::Entry(e) => e.callable,
            Obj::Expr(e) => CALLABLE_CLASSES.contains(&e.info().name),
            Obj::UndefFunction(_) | Obj::Lambda(_) | Obj::Method(_) => true,
            _ => false,
        }
    }

    /// `isinstance(obj, Symbol)`.
    pub fn is_symbol_instance(&self) -> bool {
        match self {
            Obj::Entry(e) => e.is_symbol,
            Obj::Expr(e) => e.is_a(Tag::Symbol),
            _ => false,
        }
    }

    /// `isinstance(obj, (AssumptionKeys, Basic, type)) or callable(obj)`,
    /// `auto_symbol`'s test for a defined global name.
    pub fn defined_for_auto_symbol(&self) -> bool {
        match self {
            Obj::Entry(e) => e.defined,
            Obj::Expr(_) | Obj::UndefFunction(_) => true,
            _ => self.callable(),
        }
    }

    /// `isinstance(obj, type)`.
    pub fn is_type(&self) -> bool {
        match self {
            Obj::Entry(e) => e.kind == NsKind::Type,
            Obj::UndefFunction(_) => true,
            _ => false,
        }
    }

    pub fn as_expr(&self) -> Option<&Expr> {
        match self {
            Obj::Expr(e) => Some(e),
            _ => None,
        }
    }
}
