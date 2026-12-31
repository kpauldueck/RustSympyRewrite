//! The Python objects `parse_expr` handles: SymPy objects, the Python
//! values its code can produce (`int`, `float`, `str`, containers, ...),
//! and the namespace objects (classes and functions) known by identity.

use std::cell::{Cell, RefCell};
use std::fmt;
use std::rc::Rc;
use std::sync::Arc;

use rsympy_num::Int;
use rsympy_poly::{Dom, El, Order, PolyRing};

use crate::error::not_ported;
use crate::expr::{Expr, UndefData};
use crate::generated::Tag;
use crate::polys::options::Options;
use crate::polys::{DMP, Poly};
use crate::tensor::array::NDimArray;

use super::generated_namespace::CALLABLE_CLASSES;
use super::instance::Inst;
use super::namespace::{NsEntry, NsKind, Truth};
use super::pydict::PyDict;
pub use super::pyset::PySet;

/// A printer of `sympy.printing` (or `LatexPrinter`) as an object.
pub struct PrinterObj {
    /// Its class, by the dotted path, or the class of SymPy that `python`
    /// derives from.
    pub class: &'static str,
    /// The class that Python code derived from it.
    pub python: Option<Rc<super::pyrun::PyClass>>,
    /// `_settings`, a `dict`.
    pub(crate) settings: RefCell<Obj>,
    /// `mangled_symbols` of an `FCodePrinter`: what it has printed so far
    /// decides the names of the next symbols.
    pub mangled: RefCell<Vec<(Expr, Expr)>>,
    /// `_print_level`.
    pub(crate) level: Cell<usize>,
    /// What else was set on the object.
    pub(crate) attributes: RefCell<Vec<(String, Obj)>>,
    /// The printer at work, while it calls Python code.
    pub(crate) running: RefCell<Option<Rc<crate::printing::codeprinter::CodePrinter>>>,
    /// `module_imports`, a `defaultdict`.
    pub modules: Obj,
    /// `reserved_words` of a `CodePrinter`, which has its own set.
    pub reserved: RefCell<Vec<String>>,
    /// Whether `doprint` was called: it makes `_not_supported` and
    /// `_number_symbols`.
    pub printed: Cell<bool>,
    /// Whether `doprint` is running a method of a Python object.
    pub inside: Cell<bool>,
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
    /// A text file open for reading: what is left to read.
    TextFile(Rc<RefCell<String>>),
    /// `range(start, stop, step)`.
    PyRange(i64, i64, i64),
    Ellipsis,
    Tuple(Rc<Vec<Obj>>),
    List(Rc<RefCell<Vec<Obj>>>),
    /// A `dict`, as `(key, value)` pairs in insertion order.
    Dict(Rc<RefCell<PyDict>>),
    /// A `set`, without repeated items. Its order here is not Python's:
    /// nothing may depend on it.
    Set(PySet),
    /// `slice(start, stop, step)`.
    Slice(Rc<(Obj, Obj, Obj)>),
    /// A mutable N-dim array (an immutable one is an [`Obj::Expr`]).
    Array(Rc<RefCell<NDimArray>>),
    /// A SymPy object (`Basic` instance).
    Expr(Expr),
    /// A mutable matrix.
    Matrix(Rc<RefCell<crate::matrices::Mat>>),
    /// `expr.kind`.
    Kind(Rc<crate::kind::Kind>),
    /// `Function('f')`: an `UndefinedFunction` class.
    UndefFunction(Arc<UndefData>),
    /// An object of the default namespace or of `builtins` without a
    /// richer model, by identity.
    Entry(&'static NsEntry),
    /// A function that Python code defines (`lambda` or `def`).
    Lambda(Rc<super::pyrun::Function>),
    /// A class that Python code defines, or another object of the
    /// interpreter.
    Run(Rc<super::pyrun::PyObj>),
    /// `obj.name`, a bound method.
    Method(Rc<(Obj, String)>),
    /// An object of a Python class that is no `Basic`, from a crate built
    /// on this one.
    Py(Rc<dyn super::ext::PyObject>),
    /// `gruntz.SubsSet`, a `dict` with an attribute `rewrites`.
    SubsSet(Rc<crate::series::gruntz::SubsSet>),
    /// A `frozenset`.
    FrozenSet(PySet),
    /// A generator.
    Iter(Rc<PyIter>),
    /// Any other object: a `FreeGroup`, a `Sieve`, ...
    Inst(Rc<super::instance::Instance>),
    /// A class that SymPy made as it ran.
    MadeClass(Rc<super::instance::MadeClass>),
    /// `sympy.printing.numpy.NumPyPrinter(settings)`: the class and all its
    /// settings.
    Printer(Rc<PrinterObj>),
    /// A `Domain` of `sympy.polys`.
    Domain(Dom),
    /// A `PolyRing` of `sympy.polys.rings`.
    Ring(Arc<PolyRing>),
    /// A `FracField` of `sympy.polys.fields`.
    Field(Arc<PolyRing>),
    /// A `MonomialOrder`.
    Order(Order),
    /// An `Options` of `polyoptions`.
    Options(Rc<Options>),
    /// An element of a domain that is no `int` and no SymPy object:
    /// `PythonMPQ`, `PolyElement`, `ModularInteger`, ...
    Elem(Rc<(Dom, El)>),
    /// A `DMP`.
    Dmp(Rc<DMP>),
}

/// The items a generator has yet to give.
pub struct PyIter {
    items: RefCell<Box<dyn Iterator<Item = Obj>>>,
    /// Of `numbered_symbols(...)`: the arguments that make a generator that
    /// goes on where this one is.
    numbered: Option<Box<dyn Fn() -> [Obj; 6]>>,
    /// Of `preorder_traversal(...)`: set by its method `skip`.
    skips: Option<Rc<Cell<bool>>>,
    /// Of a generator function: runs it on.
    resume: Option<Rc<dyn Fn(Resume) -> Option<Obj>>>,
    /// What the generator function returned at its end.
    returned: Rc<RefCell<Obj>>,
    /// Not a generator, but an iterator of Python's own, such as `iter([1])`.
    pub(crate) builtin: bool,
}

/// How a generator goes on after its last `yield`.
pub(crate) enum Resume {
    Send(Obj),
    Throw(crate::error::SympyError),
    /// `it.close()`
    Close,
}

impl PyIter {
    pub fn new(it: impl Iterator<Item = Obj> + 'static) -> PyIter {
        PyIter {
            items: RefCell::new(Box::new(it)),
            numbered: None,
            skips: None,
            resume: None,
            returned: Rc::new(RefCell::new(Obj::None)),
            builtin: false,
        }
    }

    /// A generator with `send` and `throw`, which leaves what its function
    /// returns in `returned`.
    pub(crate) fn resumed(
        resume: impl Fn(Resume) -> Option<Obj> + 'static,
        returned: Rc<RefCell<Obj>>,
    ) -> PyIter {
        let resume = Rc::new(resume);
        let next = resume.clone();
        PyIter {
            resume: Some(resume),
            returned,
            ..PyIter::new(std::iter::from_fn(move || next(Resume::Send(Obj::None))))
        }
    }

    /// `it.send(v)` and `it.throw(e)`; `None` without such a method.
    pub(crate) fn resume(&self, how: Resume) -> Option<Option<Obj>> {
        self.resume.as_ref().map(|f| f(how))
    }

    /// The value of `yield from it` once `it` has ended.
    pub(crate) fn returned(&self) -> Obj {
        self.returned.borrow().clone()
    }

    /// `iter([1, 2])`, `map(...)`, `zip(...)` and the others.
    pub(crate) fn builtin(it: impl Iterator<Item = Obj> + 'static) -> PyIter {
        PyIter {
            builtin: true,
            ..PyIter::new(it)
        }
    }

    /// `numbered_symbols(prefix, cls, start, exclude, *args, **assumptions)`;
    /// `state` gives these six as they are now.
    pub fn numbered(
        it: impl Iterator<Item = Obj> + 'static,
        state: impl Fn() -> [Obj; 6] + 'static,
    ) -> PyIter {
        PyIter {
            numbered: Some(Box::new(state)),
            ..PyIter::new(it)
        }
    }

    /// One with a method `skip`, which sets `flag`.
    pub fn skipping(it: impl Iterator<Item = Obj> + 'static, flag: Rc<Cell<bool>>) -> PyIter {
        PyIter {
            skips: Some(flag),
            ..PyIter::new(it)
        }
    }

    /// `it.skip()`; false if it has no such method.
    pub fn skip(&self) -> bool {
        if let Some(flag) = &self.skips {
            flag.set(true);
        }
        self.skips.is_some()
    }

    /// The six arguments of [`PyIter::numbered`].
    pub fn numbered_state(&self) -> Option<[Obj; 6]> {
        self.numbered.as_ref().map(|f| f())
    }

    /// `next(it)`; `None` at the end.
    #[allow(clippy::should_implement_trait)]
    pub fn next(&self) -> Option<Obj> {
        rsympy_num::limit::tick();
        self.items.borrow_mut().next()
    }
}

impl fmt::Debug for Obj {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Obj::None => f.write_str("None"),
            Obj::Py(o) => write!(f, "<{}>", o.class()),
            Obj::Bool(b) => write!(f, "{}", if *b { "True" } else { "False" }),
            Obj::Int(i) => write!(f, "{i}"),
            Obj::Float(x) => write!(f, "{}", super::pyrepr::float_repr(*x)),
            Obj::Complex(r, i) => write!(f, "complex({r}, {i})"),
            Obj::Str(s) => write!(f, "{}", super::pyrepr::str_repr(s)),
            Obj::Bytes(b) => write!(f, "bytes({b:?})"),
            Obj::TextFile(_) => f.write_str("<_io.TextIOWrapper>"),
            Obj::PyRange(a, b, 1) => write!(f, "range({a}, {b})"),
            Obj::PyRange(a, b, c) => write!(f, "range({a}, {b}, {c})"),
            Obj::Ellipsis => f.write_str("Ellipsis"),
            Obj::Tuple(t) => f.debug_tuple("").field(&t).finish(),
            Obj::List(l) => f.debug_list().entries(l.borrow().iter()).finish(),
            Obj::Dict(d) => f
                .debug_map()
                .entries(d.borrow().iter().map(|(k, v)| (k.clone(), v.clone())))
                .finish(),
            Obj::Set(v) => f.debug_set().entries(v.iter()).finish(),
            Obj::Slice(s) => write!(f, "slice({:?}, {:?}, {:?})", s.0, s.1, s.2),
            Obj::Array(a) => write!(f, "{}{:?}", a.borrow().class().name(), a.borrow().values()),
            Obj::Expr(e) => write!(f, "{e:?}"),
            Obj::Matrix(m) => write!(f, "{}({:?})", m.borrow().cls.name(), m.borrow().tolist()),
            Obj::Kind(k) => write!(f, "{k}"),
            Obj::UndefFunction(u) => write!(f, "Function({:?})", &*u.name),
            Obj::Entry(e) => write!(f, "<{}>", e.target),
            Obj::Lambda(l) => write!(f, "<function {}>", l.name),
            Obj::Run(p) => write!(f, "<{}>", p.type_name()),
            Obj::Method(m) => write!(f, "<method {:?}.{}>", m.0, m.1),
            Obj::SubsSet(s) => write!(f, "{s:?}"),
            Obj::FrozenSet(v) => {
                f.write_str("frozenset(")?;
                f.debug_list().entries(v.iter()).finish()?;
                f.write_str(")")
            }
            Obj::Iter(_) => f.write_str("<generator>"),
            Obj::Inst(i) => write!(f, "<{}>", i.path()),
            Obj::MadeClass(c) => write!(f, "<class {}>", c.name),
            Obj::Printer(p) => write!(f, "<{}>", p.name()),
            Obj::Domain(d) => write!(f, "{d:?}"),
            Obj::Ring(r) => write!(f, "{r:?}"),
            Obj::Field(r) => write!(f, "field {r:?}"),
            Obj::Order(o) => write!(f, "{o:?}"),
            Obj::Options(_) => f.write_str("Options"),
            Obj::Elem(e) => write!(f, "{:?} in {:?}", e.1, e.0),
            Obj::Dmp(p) => write!(f, "{p:?}"),
        }
    }
}

/// The items of `range(start, stop, step)`.
pub(crate) fn py_range(start: i64, stop: i64, step: i64) -> impl Iterator<Item = i64> {
    std::iter::successors(Some(start), move |i| i.checked_add(step)).take_while(move |i| {
        rsympy_num::limit::tick();
        if step > 0 { *i < stop } else { *i > stop }
    })
}

impl Obj {
    /// The length of a string of nothing but ASCII characters, each of which
    /// is one byte. (A loop over the places of a long one asks each time.)
    pub(super) fn ascii_len(s: &Rc<str>) -> Option<usize> {
        thread_local! {
            static LAST: RefCell<Option<(Rc<str>, bool)>> = const { RefCell::new(None) };
        }
        let is_ascii = if s.len() < 64 {
            s.is_ascii()
        } else {
            LAST.with_borrow_mut(|last| match last {
                Some((t, is)) if Rc::ptr_eq(s, t) => *is,
                _ => last.insert((s.clone(), s.is_ascii())).1,
            })
        };
        is_ascii.then_some(s.len())
    }

    pub fn str(s: &str) -> Obj {
        thread_local! {
            /// The strings of one ASCII character.
            static LETTERS: [Rc<str>; 128] =
                std::array::from_fn(|i| Rc::from((i as u8 as char).to_string()));
        }
        Obj::Str(match s.as_bytes() {
            [c] => LETTERS.with(|l| l[usize::from(*c)].clone()),
            _ => Rc::from(s),
        })
    }

    /// A `set` of these items, no two of which are equal.
    pub fn set(items: Vec<Obj>) -> Obj {
        Obj::Set(PySet::new(items))
    }

    /// The same for a `frozenset`.
    pub fn frozenset(items: Vec<Obj>) -> Obj {
        Obj::FrozenSet(PySet::new(items))
    }

    pub fn list(v: Vec<Obj>) -> Obj {
        Obj::List(Rc::new(RefCell::new(v)))
    }

    /// A generator of the items of `v`.
    pub fn iter(v: impl Iterator<Item = Obj> + 'static) -> Obj {
        Obj::Iter(Rc::new(PyIter::new(v)))
    }

    pub fn tuple(v: Vec<Obj>) -> Obj {
        Obj::Tuple(Rc::new(v))
    }

    pub fn dict(v: Vec<(Obj, Obj)>) -> Obj {
        Obj::Dict(Rc::new(RefCell::new(v.into())))
    }

    /// The namespace entry's object: a Basic instance rsympy models is
    /// built from its encoding.
    pub fn from_entry(e: &'static NsEntry) -> Obj {
        if let Some(text) = e.target.strip_prefix("basic:") {
            return Obj::Expr(crate::testing::parse(text));
        }
        if let Some(o) = super::routes_polys::entry(e.name, e.target) {
            return o;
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
            Obj::PyRange(a, b, c) => py_range(*a, *b, *c).next().is_some(),
            Obj::Ellipsis | Obj::TextFile(_) => true,
            Obj::Tuple(t) => !t.is_empty(),
            Obj::List(l) => !l.borrow().is_empty(),
            Obj::Dict(d) => !d.borrow().is_empty(),
            Obj::Set(v) | Obj::FrozenSet(v) => !v.is_empty(),
            Obj::Slice(_) => true,
            Obj::Array(a) => !a.borrow().is_empty(),
            Obj::Py(o) => o.truthy(),
            Obj::SubsSet(s) => !s.is_empty(),
            Obj::Expr(e) => match Poly::of(e) {
                Some(p) => !p.rep.is_zero(),
                None => e.truthy(),
            },
            Obj::UndefFunction(_)
            | Obj::Lambda(_)
            | Obj::Run(_)
            | Obj::Method(_)
            | Obj::Kind(_)
            | Obj::Iter(_)
            | Obj::Printer(_)
            | Obj::MadeClass(_) => true,
            Obj::Inst(_)
                if super::numpy::on()
                    && let Some(b) = super::numpy::truthy(self) =>
            {
                b
            }
            Obj::Inst(i) if let Some(b) = super::core::mpnum::truthy(i) => b,
            Obj::Inst(_) => {
                super::pyrun::classes::truthy(self).unwrap_or_else(|| super::objects::truthy(self))
            }
            Obj::Domain(_) | Obj::Ring(_) | Obj::Field(_) | Obj::Order(_) | Obj::Options(_) => true,
            Obj::Elem(e) => !e.0.is_zero(&e.1),
            Obj::Dmp(p) => !p.is_zero(),
            Obj::Matrix(m) => !m.borrow().is_empty(),
            Obj::Entry(e) if super::lambdify::is_module(e.target) => true,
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
            Obj::Run(p) => p.callable(),
            Obj::Domain(_) | Obj::Ring(_) | Obj::Field(_) | Obj::Order(_) => true,
            Obj::Elem(e) => e.0.is_composite(),
            Obj::Inst(i) => {
                crate::plotting::numeric::is_function(i.path())
                    || i.class.lookup("__call__").is_some()
            }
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
            Obj::UndefFunction(_) | Obj::MadeClass(_) => true,
            Obj::Run(p) => p.class().is_some(),
            _ => false,
        }
    }

    pub fn as_inst(&self) -> Option<&Rc<Inst>> {
        match self {
            Obj::Inst(i) => Some(i),
            _ => None,
        }
    }

    pub fn as_expr(&self) -> Option<&Expr> {
        match self {
            Obj::Expr(e) => Some(e),
            _ => None,
        }
    }
}
