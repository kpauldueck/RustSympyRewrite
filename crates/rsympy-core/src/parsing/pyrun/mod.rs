//! Python functions and classes, run by the evaluator.
//!
//! SymPy's API takes functions (`Matrix(2, 2, lambda i, j: i + j)`,
//! `expr.replace(lambda x: x.is_Mul, ...)`) and lets users derive classes
//! from its own. Here Python source becomes such objects: [`function`] and
//! [`classes::class`] make them from a `lambda`, a `def` or a `class`
//! statement and the values of the names it leaves open, and [`call`] runs
//! the body with [`super::eval`]'s operators, attributes and calls.
//!
//! The statements are those of ordinary functions; `async`, `match`,
//! `with` and what else is missing raise `NotPortedYet` when they are
//! reached, as every operation does that has no route.

pub(crate) mod arithmetic;
pub(crate) mod class_nodes;
pub mod classes;
pub(in crate::parsing) mod code;
#[doc(hidden)]
pub use code::{Ready, make_ready};
pub(crate) mod derived;
pub(super) mod format;
mod generators;
pub(crate) mod glue;
mod itertools;
pub(crate) mod library;
pub(super) mod matrices;
pub(in crate::parsing) mod metaclass;
pub(in crate::parsing) mod methods;
pub(in crate::parsing) mod mpmath;
mod multidispatch;
pub(crate) mod nodes;
pub(crate) mod predicates;
pub(crate) mod regex;
pub(in crate::parsing) use regex::Regex;
mod steps;
pub(crate) mod values;
pub(super) mod warns;

pub(crate) use classes::singleton;
pub(in crate::parsing) use methods::{has_number_method, made_from};
pub(crate) use multidispatch::own_case;
pub(super) use multidispatch::{DISPATCH_CLASSES, dispatcher_doc, is_dispatcher_method};
/// The value behind an object whose class derives from one of Python's.
pub use values::value as python_value;

use std::cell::{Cell, OnceCell, RefCell};
use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, SympyError, catch, catch_kind, not_ported, raise, reraise};
use crate::generated::ClassId;
use crate::plotting::numeric;

use super::areas::Area;
use super::ast::{self, Kind, N, V};
use super::eval::{self, Args, Evaluator, Names, type_error, type_name};
use super::instance::Instance;
use super::namespace::{self, Namespace};
use super::pyobj::{Obj, PyIter};
use super::{dispatch, members, modules};

pub use classes::PyClass;
pub(crate) use classes::{is_basic_object, own_attribute};
pub(in crate::parsing) use derived::{doprint, print_object};

/// The interpreter's hooks on the evaluator.
pub(crate) static AREA: Area = Area {
    call: nodes::call,
    method: nodes::method,
    attribute: nodes::attribute,
    sympystr: nodes::sympystr,
    latex: nodes::latex,
    unary: |op, a| nodes::unary(op, a).or_else(|| classes::unary(op, a)),
    eq: nodes::eq,
    subscript: classes::subscript,
    contains: classes::contains,
    iterate: classes::iterate,
    call_object: classes::call_object,
    ..Area::NONE
};

/// Forgets what Python code added to SymPy.
pub(crate) fn reset() {
    classes::reset();
    nodes::forget_postprocessors();
    multidispatch::reset();
    predicates::reset();
    // (what a text outside of a session left, such as the letters of `vring`)
    INJECTED.take();
    regex::forget();
    free_scopes();
}

/// `isinstance(o, class)` where one of the two is Python code's: `None` if
/// neither is.
pub(crate) fn isinstance(o: &Obj, class: &Obj) -> Option<bool> {
    classes::known_instance(nodes::plain(o).as_ref().unwrap_or(o), class)
}

/// Whether both are the same class.
pub(in crate::parsing) fn same_class(a: &Obj, b: &Obj) -> bool {
    classes::same_class(a, b)
}

/// `object.__setattr__(o, name, v)` for an object of Python code's class.
pub(crate) fn set_plain_attribute(o: &Obj, name: &str, v: &Obj) -> bool {
    let ours = classes::class_of(o).is_some();
    if ours {
        classes::set_plain(o, name, v.clone());
    }
    ours
}

pub(in crate::parsing) use classes::{enum_members, unhashable};

/// `issubclass(a, b)` where `a` is a class of Python code.
pub(crate) fn issubclass(a: &Obj, b: &Obj) -> bool {
    classes::issubclass(a, b)
}

/// What the functions that Python code put into
/// `Basic._constructor_postprocessor_mapping` make of `e`.
pub(crate) fn postprocess(e: crate::expr::Expr) -> crate::expr::Expr {
    nodes::postprocess(e)
}

/// `str.maketrans(*args)`.
pub(in crate::parsing) fn make_translation(args: &[Obj]) -> Obj {
    methods::make_translation(args)
}

/// `str(o)` or `repr(o)`, as `name` says.
pub(in crate::parsing) fn text(o: &Obj, name: &str) -> String {
    methods::text(o, name)
}

/// `iterable(o)`; `None` for objects of other classes.
pub(in crate::parsing) fn iterable(o: &Obj) -> Option<bool> {
    classes::iterable(o)
}

/// `o.__index__()`; `None` for objects of other classes and those without.
pub(in crate::parsing) fn index(o: &Obj) -> Option<Obj> {
    classes::index(o)
}

/// Writes to `sys.stdout`: the text of the open `capture`, or the terminal.
pub(crate) fn print(text: &str) {
    if !super::core::stdlib::write_out(text) {
        print_out(text);
    }
}

pub(in crate::parsing) fn print_out(text: &str) {
    if !crate::ctx::write_out(text) {
        print!("{text}");
    }
}

/// `sympy.utilities.iterables.capture(func)`.
pub(in crate::parsing) fn capture(func: &Obj) -> String {
    crate::ctx::capture_output(|| super::eval::call(func, vec![], vec![])).1
}

/// Objects that only running code makes.
pub enum PyObj {
    Class(Rc<PyClass>),
    /// `super()`: where the lookup starts (after this class), and the
    /// object or class it is for.
    Super(Rc<PyClass>, Obj),
    /// `staticmethod(f)`, `classmethod(f)`, `property(f, set)`.
    Static(Obj),
    ClassMethod(Obj),
    /// Its `fget`, and `fset` and `fdel` or None.
    Property(Obj, [Obj; 2]),
    /// A function bound to its first argument.
    Bound(Obj, Obj),
    /// `super().name` of an object of a class derived from one of SymPy's,
    /// where the method is SymPy's.
    Inherited(Obj, String),
    /// A decorator of SymPy, or what it returned.
    Native(Native),
    Closure(Closure),
}

/// A function made in SymPy's own source: a lambda or a local function (the
/// recordings' `Closure_`).
pub struct Closure {
    pub module: String,
    /// `__qualname__`.
    pub name: String,
    /// Which one of this name it is in the module.
    pub index: i64,
    pub captured: RefCell<Vec<(String, Obj)>>,
}

impl Closure {
    /// The name in `captured` that stands for the tuple of default values.
    pub const DEFAULTS: &'static str = "";

    pub fn object(module: &str, name: &str, index: i64, captured: Vec<(String, Obj)>) -> Obj {
        Obj::Run(Rc::new(PyObj::Closure(Closure {
            module: module.to_string(),
            name: name.to_string(),
            index,
            captured: RefCell::new(captured),
        })))
    }
}

/// Names and their values.
pub type Bindings = Vec<(String, Obj)>;

/// A function of SymPy that returns functions of its own, with the arguments
/// that it and they were given so far.
pub struct Native {
    pub target: &'static str,
    pub captured: Vec<Obj>,
}

impl Native {
    pub const PRIORITY: &'static str = "sympy.core.decorators.call_highest_priority";
    pub const ABSTRACT: &'static str = "abc.abstractmethod";
    pub const CACHED: &'static str = "sympy.core.cache.cached_property";
    pub const MEMOIZE: &'static str = "sympy.utilities.decorator.memoize_property";
    /// What it returned is a token transformation of the parser.
    pub const SPLIT: &'static str = "sympy.parsing.sympy_parser.split_symbols_custom";
    /// What it returned is `lambda A, b: Matrix.solve(A, b, method=...)`.
    pub const SOLVER: &'static str = "sympy.physics.mechanics.functions._parse_linear_solver";
    /// It returns, among others, what makes a Poly of a representation. That
    /// has default arguments, which follow what it captured.
    pub const POLY_PER: &'static str = "sympy.polys.polytools.Poly._unify";
    /// What it returned sorts expressions as polynomials in the generators.
    pub const MONOMIAL_KEY: &'static str = "sympy.polys.orderings.monomial_key";
    /// What it returned adds a function to the dispatcher.
    pub const REGISTER: &'static str = "sympy.multipledispatch.dispatcher.Dispatcher.register";
    pub const DISPATCH: &'static str = "sympy.multipledispatch.core.dispatch";
    /// What it made is `lambda x: multiplier * x`.
    pub const MULTIPLY: &'static str =
        "sympy.polys.numberfields.modules.InnerEndomorphism.__init__";
    /// What it returned gives a function the name of another.
    pub const WRAPS: &'static str = "functools.wraps";
    /// What it returned makes these replacements in a string.
    pub const REPLACE: &'static str = "sympy.utilities.misc._replace";
    /// What it returned makes a controlled gate of this gate's class.
    pub const CONTROLLED: &'static str = "sympy.physics.quantum.circuitplot.CreateCGate";
    /// What it gives with other things is `lambda rep: ANP(rep, mod, dom)`.
    pub const UNIFY: &'static str = "sympy.polys.polyclasses.ANP.unify";
    /// The functions whose result holds just their arguments: their module
    /// and qualified name, that result's name, and the arguments'.
    const RETURNED: [(
        &'static str,
        &'static str,
        &'static str,
        &'static [&'static str],
    ); 9] = [
        (
            "sympy.physics.quantum.circuitplot",
            Self::CONTROLLED,
            "ControlledGate",
            &["onequbitgate"],
        ),
        (
            "sympy.polys.numberfields.modules",
            Self::MULTIPLY,
            "<lambda>",
            &["multiplier"],
        ),
        (
            "sympy.polys.polyclasses",
            Self::UNIFY,
            "<lambda>",
            &["dom", "mod"],
        ),
        (
            "sympy.parsing.sympy_parser",
            Self::SPLIT,
            "_split_symbols",
            &["predicate"],
        ),
        (
            "sympy.physics.mechanics.functions",
            Self::SOLVER,
            "<lambda>",
            &["linear_solver"],
        ),
        (
            "sympy.polys.orderings",
            Self::MONOMIAL_KEY,
            "_order",
            &["gens", "order"],
        ),
        ("sympy.polys.polytools", Self::POLY_PER, "per", &["cls"]),
        (
            "sympy.multipledispatch.dispatcher",
            Self::REGISTER,
            "_",
            &["kwargs", "self", "types"],
        ),
        (
            "sympy.multipledispatch.core",
            Self::DISPATCH,
            "_",
            &["namespace", "on_ambiguity", "types"],
        ),
    ];

    /// What the function `target` returned for these arguments.
    pub fn returned(target: &'static str, captured: Vec<Obj>) -> Obj {
        Obj::Run(Rc::new(PyObj::Native(Native { target, captured })))
    }

    /// The same by the module and qualified name of the result, and what it
    /// captured.
    pub fn by_place(module: &str, name: &str, captured: &[(String, Obj)]) -> Option<Obj> {
        let (outer, inner) = name.split_once(".<locals>.")?;
        let found = Self::RETURNED.iter().find(|r| {
            r.0 == module
                && r.1[module.len() + 1..] == *outer
                && r.2 == inner
                && r.3.iter().eq(captured.iter().map(|c| &c.0))
        })?;
        let captured = captured.iter().map(|c| c.1.clone()).collect();
        Some(Self::returned(found.1, captured))
    }

    /// Whether [`Self::by_place`] knows such a function.
    pub fn is_returned(module: &str, name: &str) -> bool {
        name.split_once(".<locals>.").is_some_and(|(outer, inner)| {
            (Self::RETURNED.iter())
                .any(|r| r.0 == module && r.1[module.len() + 1..] == *outer && r.2 == inner)
        })
    }

    /// If it is one of [`Self::returned`]: the module and qualified name, and
    /// what it captured.
    pub fn place(&self) -> Option<(&'static str, String, Bindings)> {
        let (module, target, inner, names) = Self::RETURNED.iter().find(|r| r.1 == self.target)?;
        if names.len() > self.captured.len() {
            return None;
        }
        let names = names.iter().map(|k| k.to_string());
        let outer = &target[module.len() + 1..];
        Some((
            module,
            format!("{outer}.<locals>.{inner}"),
            names.zip(self.captured.iter().cloned()).collect(),
        ))
    }

    /// The default arguments of one of [`Self::returned`].
    pub fn defaults(&self) -> &[Obj] {
        match self.target {
            Self::POLY_PER => &self.captured[1..],
            _ => &[],
        }
    }

    /// The conditions in the `known_functions` of the C and Rust printers,
    /// by their places in the module.
    const LAMBDAS: [&str; 10] = [
        "sympy.printing.c.<lambda>#0",
        "sympy.printing.c.<lambda>#1",
        "sympy.printing.rust.<lambda>#0",
        "sympy.printing.rust.<lambda>#1",
        "sympy.printing.rust.<lambda>#2",
        "sympy.printing.rust.<lambda>#3",
        "sympy.printing.rust.<lambda>#4",
        "sympy.printing.rust.<lambda>#5",
        "sympy.printing.rust.<lambda>#6",
        "sympy.printing.rust.<lambda>#7",
    ];

    /// One of these conditions.
    pub(crate) fn lambda(module: &str, index: impl std::fmt::Display) -> Option<Obj> {
        let name = format!("{module}.<lambda>#{index}");
        let target = Self::LAMBDAS.into_iter().find(|t| **t == *name)?;
        Some(Obj::Run(Rc::new(PyObj::Native(Native {
            target,
            captured: vec![],
        }))))
    }

    /// The function by its module and name.
    pub fn named(module: &str, name: &str) -> Option<Obj> {
        [Self::PRIORITY, Self::CACHED, Self::MEMOIZE, Self::ABSTRACT]
            .into_iter()
            .find(|t| {
                t.len() == module.len() + 1 + name.len()
                    && t.rsplit_once('.') == Some((module, name))
            })
            .map(|target| {
                Obj::Run(Rc::new(PyObj::Native(Native {
                    target,
                    captured: vec![],
                })))
            })
    }
}

impl PyObj {
    pub fn class(&self) -> Option<&Rc<PyClass>> {
        match self {
            PyObj::Class(c) => Some(c),
            _ => None,
        }
    }

    pub(super) fn callable(&self) -> bool {
        !matches!(self, PyObj::Super(..) | PyObj::Property(..))
    }

    pub(super) fn type_name(&self) -> String {
        match self {
            PyObj::Class(_) => "type",
            PyObj::Super(..) => "super",
            PyObj::Static(_) => "staticmethod",
            PyObj::ClassMethod(_) => "classmethod",
            PyObj::Property(..) => "property",
            PyObj::Bound(..) | PyObj::Inherited(..) => "method",
            PyObj::Native(_) | PyObj::Closure(_) => "function",
        }
        .to_string()
    }
}

/// A function's parameters.
struct Params {
    /// The positional ones, the positional-only first.
    names: Vec<String>,
    positional_only: usize,
    vararg: Option<String>,
    keyword: Vec<String>,
    kwarg: Option<String>,
    /// Whether one of them has an annotation, or the result.
    annotated: bool,
}

enum Body {
    Value(N),
    Block(Vec<N>),
}

/// Whose function it is.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Origin {
    /// Python code's own.
    Python,
    /// One that SymPy compiled from its source (`Lambda_` in
    /// oracle/suite/codec.py).
    Compiled,
    /// One in SymPy's own code.
    SymPy(&'static Inner),
}

/// A function that a module of SymPy makes and keeps as a value.
#[derive(PartialEq, Eq, Debug)]
pub struct Inner {
    pub module: &'static str,
    /// The qualified name.
    pub name: &'static str,
    /// Which of the functions of that name in the source it is.
    pub index: i64,
    /// The names it captures, in the order of `co_freevars`.
    captures: &'static [&'static str],
    source: &'static str,
}

const REWRITING: &str = "sympy.codegen.rewriting";

/// Functions of SymPy's code that are values. Those of
/// `sympy.codegen.rewriting` are never run: `codegen::routes` knows what
/// they stand for.
static INNER: [Inner; 15] = [
    Inner {
        module: "sympy.assumptions.sathandlers",
        name: "ClassFactRegistry.register.<locals>._",
        index: 0,
        captures: &["cls", "self"],
        source: "def _(func):\n    self.singlefacts[cls] |= {func}\n    return func",
    },
    Inner {
        module: "sympy.assumptions.sathandlers",
        name: "ClassFactRegistry.multiregister.<locals>._",
        index: 0,
        captures: &["classes", "self"],
        source: "def _(func):\n    for cls in classes:\n        self.multifacts[cls] |= {func}\n    return func",
    },
    Inner {
        module: "sympy.plotting.series",
        name: "SurfaceBaseSeries.__init__.<locals>.<lambda>",
        index: 0,
        captures: &[],
        source: "lambda x, y, z: z",
    },
    Inner {
        module: "sympy.plotting.series",
        name: "ParametricSurfaceSeries.__init__.<locals>.<lambda>",
        index: 0,
        captures: &[],
        source: "lambda x, y, z, u, v: z",
    },
    Inner {
        module: REWRITING,
        name: "<lambda>",
        index: 0,
        captures: &[],
        source: "lambda p: p.is_Pow and p.base == 2",
    },
    Inner {
        module: REWRITING,
        name: "<lambda>",
        index: 1,
        captures: &[],
        source: "lambda p: exp2(p.exp)",
    },
    Inner {
        module: REWRITING,
        name: "<lambda>",
        index: 4,
        captures: &[],
        source: "lambda x: x.is_number",
    },
    Inner {
        module: REWRITING,
        name: "<lambda>",
        index: 5,
        captures: &[],
        source: "lambda expr: expr.count(lambda e: e.is_Pow and e.exp.is_negative or (isinstance(e, (log, log2)) and not e.args[0].is_number))",
    },
    Inner {
        module: REWRITING,
        name: "<lambda>",
        index: 8,
        captures: &[],
        source: "lambda e: isinstance(e, log)",
    },
    Inner {
        module: REWRITING,
        name: "<lambda>",
        index: 9,
        captures: &[],
        source: "lambda l: expand_log(l.replace(log, lambda arg: log(arg.factor()))).replace(log(_u+1), log1p(_u))",
    },
    Inner {
        module: REWRITING,
        name: "<lambda>",
        index: 10,
        captures: &[],
        source: "lambda b: b.is_symbol",
    },
    Inner {
        module: REWRITING,
        name: "FuncMinusOneOptim.__init__.<locals>.<lambda>",
        index: 0,
        captures: &[],
        source: "lambda e: e.is_Add",
    },
    Inner {
        module: REWRITING,
        name: "FuncMinusOneOptim.__init__.<locals>.<lambda>",
        index: 1,
        captures: &["func_m_1", "weight"],
        source: "lambda expr: expr.count_ops() - weight*expr.count(func_m_1)",
    },
    Inner {
        module: REWRITING,
        name: "create_expand_pow_optimization.<locals>.<lambda>",
        index: 0,
        captures: &["base_req", "limit"],
        source: "lambda e: e.is_Pow and base_req(e.base) and e.exp.is_Integer and abs(e.exp) <= limit",
    },
    Inner {
        module: REWRITING,
        name: "create_expand_pow_optimization.<locals>.<lambda>",
        index: 1,
        captures: &[],
        source: "lambda p: UnevaluatedExpr(Mul(*([p.base]*+p.exp), evaluate=False)) if p.exp > 0 else 1/UnevaluatedExpr(Mul(*([p.base]*-p.exp), evaluate=False))",
    },
];

fn inner_at(module: &str, name: &str, index: i64) -> Option<&'static Inner> {
    INNER
        .iter()
        .find(|f| (f.module, f.name, f.index) == (module, name, index))
}

/// Whether [`inner`] knows a function at this place.
pub fn is_inner(module: &str, name: &str, index: i64) -> bool {
    inner_at(module, name, index).is_some()
}

/// The function at this place in SymPy's own code, with what it captured.
pub fn inner(module: &str, name: &str, index: i64, captured: Vec<(String, Obj)>) -> Option<Obj> {
    let f = inner_at(module, name, index)?;
    let names = captured.iter().map(|(k, _)| k.as_str());
    names
        .eq(f.captures.iter().copied())
        .then(|| with_origin(f.source, captured, Origin::SymPy(f)))
}

/// A function object.
pub struct Function {
    pub name: String,
    params: Params,
    body: Body,
    /// Where it was defined.
    outer: Rc<Scope>,
    locals: Rc<Vec<&'static str>>,
    generator: bool,
    /// Whether it has only positional parameters, which its locals begin
    /// with.
    simple: bool,
    /// Whether it is of a module that is a [`Scope::library`].
    library: bool,
    /// The default values: of the last positional parameters, and of
    /// keyword-only ones by name.
    pub defaults: RefCell<Vec<Obj>>,
    pub keyword_defaults: RefCell<Vec<(String, Obj)>>,
    /// The source that [`function`] was given.
    pub source: Option<String>,
    pub origin: Origin,
    /// What stands behind the `:` of the parameters and the `->`.
    annotations: Vec<(String, N)>,
    /// What works it out on numpy's numbers, if that can.
    numeric: OnceCell<Option<Rc<numeric::Function>>>,
    /// `f.name = value`.
    attributes: RefCell<Vec<(String, Obj)>>,
    /// Of a generator: whether a statement of the body has a `yield`, by its
    /// address.
    yielding: RefCell<rsympy_num::HashMap<usize, bool>>,
    /// Its statements, if they are simple enough.
    steps: OnceCell<Option<code::Simple>>,
    made: code::Body,
    /// Whether it may be [`arithmetic`] only.
    plain_numbers: Cell<bool>,
    arithmetic: OnceCell<Option<arithmetic::Arithmetic>>,
}

impl Function {
    /// The values that a function made by [`function`] was given for its
    /// open names.
    pub fn captured(&self) -> Vec<(String, Obj)> {
        self.outer.define_all();
        self.outer.names.borrow().owned()
    }

    /// Lets [`arithmetic`] work the function out, if it can. (The names it
    /// uses stay what they are.)
    pub(in crate::parsing) fn of_numbers(&self) {
        self.plain_numbers.set(self.simple);
    }

    /// The value for these arguments, if it can be had without the
    /// interpreter.
    fn by_arithmetic(&self, args: &[Obj]) -> Option<Obj> {
        let f = self.arithmetic.get_or_init(|| {
            let Body::Block(body) = &self.body else {
                return None;
            };
            let known = |name: &str| self.outer.set_here(name);
            arithmetic::Arithmetic::of(&self.params.names, body, &known)
        });
        arithmetic::call(f.as_ref()?, args)
    }

    /// `f.__code__.co_argcount`.
    pub(crate) fn argument_count(&self) -> usize {
        self.params.names.len()
    }

    /// The names of the positional parameters; None if there are others.
    pub(crate) fn positional(&self) -> Option<&[String]> {
        let p = &self.params;
        let only = p.vararg.is_none() && p.keyword.is_empty() && p.kwarg.is_none();
        only.then_some(&p.names[..])
    }

    /// `(name, kind, (default,) or ())` of each parameter, for
    /// `inspect.signature(f)`.
    pub(crate) fn signature(&self) -> Obj {
        let p = &self.params;
        // (the copies of SymPy's own functions are without theirs)
        let own = |s: &str| s.starts_with("sympy.");
        if p.annotated || matches!(self.outer.lookup("__name__"), Obj::Str(s) if own(&s)) {
            not_ported("inspect.signature of a function with annotations");
        }
        let row = |name: &str, kind: i64, default: Option<Obj>| {
            let default = Obj::tuple(default.into_iter().collect());
            Obj::tuple(vec![Obj::str(name), Obj::Int(kind.into()), default])
        };
        let defaults = self.defaults.borrow();
        let first = p.names.len() - defaults.len();
        let mut rows = Vec::new();
        for (i, name) in p.names.iter().enumerate() {
            let default = i.checked_sub(first).map(|k| defaults[k].clone());
            rows.push(row(name, i64::from(i >= p.positional_only), default));
        }
        rows.extend(p.vararg.iter().map(|name| row(name, 2, None)));
        let by_name = self.keyword_defaults.borrow();
        for name in &p.keyword {
            let default = by_name.iter().find(|(k, _)| k == name);
            rows.push(row(name, 3, default.map(|(_, v)| v.clone())));
        }
        rows.extend(p.kwarg.iter().map(|name| row(name, 4, None)));
        Obj::list(rows)
    }

    /// Whether [`Self::captured`] gives anything.
    pub fn has_captured(&self) -> bool {
        !self.outer.names.borrow().list.is_empty()
    }

    /// `f.name = value`.
    pub fn set_attribute(&self, name: &str, value: Obj) {
        let mut all = self.attributes.borrow_mut();
        match all.iter_mut().find(|(k, _)| k == name) {
            Some(slot) => slot.1 = value,
            None => all.push((name.to_string(), value)),
        }
    }

    /// `f.__qualname__` for a function of a module or a class.
    fn qualified_name(&self) -> String {
        let class = self.outer.class.borrow();
        match &*class {
            Some(c) if self.outer.kind == ScopeKind::Class => format!("{}.{}", c.name, self.name),
            _ => self.name.clone(),
        }
    }

    /// `f.__annotations__`.
    fn annotations(&self) -> Obj {
        const NAME: &str = "__annotations__";
        self.attribute(NAME).unwrap_or_else(|| {
            let mut code = Code(self.outer.clone());
            let all = self.annotations.iter();
            let all = all.map(|(k, n)| (Obj::str(k), code.annotation(n)));
            let all = Obj::dict(all.collect());
            self.set_attribute(NAME, all.clone());
            all
        })
    }

    /// `functools.update_wrapper(f, wrapped)`.
    pub(super) fn wrap(&self, wrapped: &Obj) {
        if let Obj::Lambda(of) = wrapped {
            let kept = of.attributes.borrow().clone();
            self.set_attribute(
                "__name__",
                of.attribute("__name__")
                    .unwrap_or_else(|| Obj::str(&of.name)),
            );
            self.set_attribute(
                "__doc__",
                of.attribute("__doc__")
                    .unwrap_or_else(|| of.docstring().map_or(Obj::None, |s| Obj::str(&s))),
            );
            for (name, value) in kept {
                self.set_attribute(&name, value);
            }
        }
        self.set_attribute("__wrapped__", wrapped.clone());
    }

    /// `f.__globals__`.
    fn globals(self: &Rc<Self>) -> Obj {
        if self.source.is_some() {
            return Obj::Py(Rc::new(Captured(self.clone())));
        }
        globals(&self.outer)
            .unwrap_or_else(|| not_ported("the attribute __globals__ of this function"))
    }

    /// `f.__dict__[name]`, or a `f.__doc__` that was set.
    pub fn attribute(&self, name: &str) -> Option<Obj> {
        let all = self.attributes.borrow();
        let found = all.iter().find(|(k, _)| k == name);
        found.map(|(_, v)| v.clone())
    }

    /// The docstring as the compiler keeps it: without the spaces that all
    /// lines after the first start with.
    pub fn docstring(&self) -> Option<String> {
        let Body::Block(body) = &self.body else {
            return None;
        };
        docstring(body)
    }

    /// How many positional arguments it needs and how many more it takes;
    /// None with `*args`.
    pub fn argument_counts(&self) -> Option<(usize, usize)> {
        let p = &self.params;
        let n = p.names.len() - p.positional_only;
        let optional = self.defaults.borrow().len().min(n);
        p.vararg.is_none().then_some((n - optional, optional))
    }

    /// The number of arguments, if there is just one.
    fn arity(&self) -> Option<usize> {
        let p = &self.params;
        let fixed = p.vararg.is_none() && p.keyword.is_empty() && p.kwarg.is_none();
        (fixed && self.defaults.borrow().is_empty()).then(|| p.names.len().saturating_sub(1))
    }

    /// Whether it has a `*args`.
    fn takes_any(&self) -> bool {
        self.params.vararg.is_some()
    }

    /// SymPy's `arity(f)`: a tuple if parameters have default values.
    pub fn sympy_arity(&self) -> Obj {
        let p = &self.params;
        if p.vararg.is_some() {
            return Obj::None;
        }
        // (only those that can be given by position and by name)
        let all = p.names.len();
        let optional = self.defaults.borrow().len();
        let required = (all - optional).saturating_sub(p.positional_only);
        let optional = optional.min(all - p.positional_only);
        let int = |n: usize| Obj::Int(Int::from(n as i64));
        match optional {
            0 => int(required),
            _ => Obj::tuple((required..=required + optional).map(int).collect()),
        }
    }

    /// The names that the code looks up outside of it, sorted.
    pub fn open_names(&self) -> Vec<String> {
        let mut open = Open {
            bound: vec![self.locals.iter().map(|l| l.to_string()).collect()],
            found: std::collections::BTreeSet::new(),
        };
        match &self.body {
            Body::Value(v) => open.node(v),
            Body::Block(v) => v.iter().for_each(|s| open.node(s)),
        }
        open.found.into_iter().collect()
    }

    /// `inspect.signature(f).parameters`.
    pub fn parameters(&self) -> Vec<String> {
        let p = &self.params;
        let rest = p.vararg.iter().chain(&p.keyword).chain(&p.kwarg);
        p.names.iter().chain(rest).cloned().collect()
    }

    /// The same function for numbers of numpy's, if it is a `lambda` that uses
    /// nothing but its arguments and numpy.
    pub(crate) fn numeric(&self) -> Option<Rc<numeric::Function>> {
        let simple = || {
            let source = self.source.as_deref()?.strip_prefix("lambda")?;
            let p = &self.params;
            let plain = p.vararg.is_none()
                && p.kwarg.is_none()
                && p.keyword.is_empty()
                && p.positional_only == 0
                && self.defaults.borrow().is_empty();
            let numpy = |(k, _): &(String, Obj)| k == "np";
            (plain && self.origin != Origin::Compiled && self.captured().iter().all(numpy))
                .then(|| Rc::new(numeric::Function::of_lambda(source)))
        };
        self.numeric.get_or_init(simple).clone()
    }

    /// Whether the code reads its parameter number `i`.
    pub(in crate::parsing) fn reads(&self, i: usize) -> bool {
        fn reads(n: &N, id: &str) -> bool {
            if let Some((first, rest)) = ast::chain(n) {
                let mut rest = rest.iter();
                return reads(&first, id)
                    || rest.any(|n| reads(n.borrow().node_at(2, "right"), id));
            }
            let b = n.borrow();
            b.kind == Kind::Name && b.get("id").str() == Some(id)
                || b.fields.iter().any(|f| match f {
                    V::Node(c) => reads(c, id),
                    V::List(v) => v.iter().filter_map(V::node).any(|c| reads(c, id)),
                    _ => false,
                })
        }
        let Some(name) = self.params.names.get(i) else {
            return self.takes_any();
        };
        match &self.body {
            Body::Value(v) => reads(v, name),
            Body::Block(v) => v.iter().any(|s| reads(s, name)),
        }
    }

    /// Adds values for the open names (which may hold the function itself).
    pub fn capture(&self, names: Vec<(String, Obj)>) {
        for (k, v) in names {
            self.outer.set(&k, v);
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ScopeKind {
    Module,
    Class,
    Function,
    /// A comprehension's: `:=` binds outside of it.
    Comprehension,
    /// A generator expression's, which is a function of its own.
    Generator,
    /// `eval`'s locals, which its functions do not see.
    Eval,
}

/// Names and their values, in the order in which they were first set.
#[derive(Default)]
struct Variables {
    /// (the names are from [`code::id`], so one text has one address)
    list: Vec<(&'static str, Obj)>,
    /// Where they are, by address, once there are many.
    index: OnceCell<rsympy_num::HashMap<usize, usize>>,
}

impl Variables {
    const MANY: usize = 16;

    fn position(&self, name: &str) -> Option<usize> {
        if self.list.len() < Self::MANY {
            // (most names already differ in length or in the first byte)
            let first = name.as_bytes().first();
            return self.list.iter().position(|(n, _)| {
                n.len() == name.len() && n.as_bytes().first() == first && **n == *name
            });
        }
        self.place(code::id(name))
    }

    /// [`Self::position`] of a name from [`code::id`].
    fn place(&self, id: &'static str) -> Option<usize> {
        if self.list.len() < Self::MANY {
            return self.list.iter().position(|(n, _)| std::ptr::eq(*n, id));
        }
        let index = self.index.get_or_init(|| {
            let names = self.list.iter().enumerate();
            names.map(|(i, (n, _))| (n.as_ptr() as usize, i)).collect()
        });
        index.get(&(id.as_ptr() as usize)).copied()
    }

    /// Adds a name that is not there.
    fn push(&mut self, name: &'static str, value: Obj) {
        if let Some(index) = self.index.get_mut() {
            index.insert(name.as_ptr() as usize, self.list.len());
        }
        self.list.push((name, value));
    }

    /// All of them.
    fn owned(&self) -> Vec<(String, Obj)> {
        let all = self.list.iter();
        all.map(|(n, v)| (n.to_string(), v.clone())).collect()
    }
}

/// Whether these are one element or one expression.
fn same_place(a: &Obj, b: &Obj) -> bool {
    match (a, b) {
        (Obj::Elem(a), Obj::Elem(b)) => Rc::ptr_eq(a, b),
        (Obj::Expr(a), Obj::Expr(b)) => a.ptr_eq(b),
        _ => false,
    }
}

/// The names of a running function, class body or module.
pub struct Scope {
    kind: ScopeKind,
    names: RefCell<Variables>,
    outer: Option<Rc<Scope>>,
    /// The names that code of this scope assigns.
    locals: Rc<Vec<&'static str>>,
    /// In a class body: the class, once it is made.
    class: RefCell<Option<Rc<PyClass>>>,
    /// Where `eval` runs: its scope has the locals, the module's the globals.
    names_of_eval: Option<Rc<Namespace>>,
    /// Of a module: whether it did `from sympy import *`.
    star: Cell<bool>,
    /// Of a module: whether its functions stand for those of Python that are
    /// not Python code.
    library: Cell<bool>,
    /// Of a module: whether its [`Session`] still runs statements.
    in_use: Cell<bool>,
    /// Whether it is in [`CAUGHT`].
    caught: Cell<bool>,
    /// Of a module of the library: see [`Scope::define_later`].
    later: OnceCell<Box<Later>>,
}

/// The functions and classes of a module that nobody asked for yet: their text
/// by the address of their name.
struct Later {
    scope: std::rc::Weak<Scope>,
    texts: RefCell<rsympy_num::HashMap<usize, &'static str>>,
}

impl Later {
    /// Defines the name at this address, if it is one of these.
    fn define(&self, name: usize) -> bool {
        /// Puts the text back if an error stops it (the limit of time, say).
        struct Running<'a>(&'a Later, usize, Option<&'static str>);
        impl Drop for Running<'_> {
            fn drop(&mut self) {
                if let Some(text) = self.2 {
                    self.0.texts.borrow_mut().insert(self.1, text);
                }
            }
        }
        // (no longer there while it runs, for it may use its own name)
        let Some(text) = self.texts.borrow_mut().remove(&name) else {
            return false;
        };
        let mut running = Running(self, name, Some(text));
        let scope = self.scope.upgrade().expect("its module");
        glue::run_definitions(&scope, text);
        running.2 = None;
        true
    }
}

thread_local! {
    /// The scopes that a function, class or generator has. If one of its names
    /// is that function, the two hold each other for ever: Python's garbage
    /// collector finds such circles, a count of references does not.
    static CAUGHT: RefCell<Vec<std::rc::Weak<Scope>>> = const { RefCell::new(Vec::new()) };
}

/// Empties the scopes that nothing but such circles holds, as far as that is
/// known: those whose session has ended. For the start of a new process.
fn free_scopes() {
    let mut caught = CAUGHT.take();
    let mut names = vec![];
    caught.retain(|s| {
        let Some(s) = s.upgrade() else {
            return false;
        };
        let mut module = &s;
        while let Some(outer) = &module.outer {
            module = outer;
        }
        let keep = module.library.get() || module.in_use.get();
        if !keep {
            names.push((s.names.take(), s.class.take()));
            s.caught.set(false);
        }
        keep
    });
    CAUGHT.set(caught);
    drop(names);
}

/// `globals()` of the code of a module.
struct Globals(Rc<Scope>);

/// The globals of a function that was made with only the names it uses, as
/// lambdify makes them.
struct Captured(Rc<Function>);

impl super::ext::PyObject for Captured {
    fn class(&self) -> &'static str {
        "builtins.dict"
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of the globals of this function")
    }

    fn eq(&self, _: &Obj) -> bool {
        not_ported("comparing the globals of this function")
    }

    fn truthy(&self) -> bool {
        true
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        let captured = self.0.captured();
        let found = captured
            .iter()
            .find(|(k, _)| matches!(idx, Obj::Str(name) if **name == **k));
        found.map_or_else(
            || not_ported("a global that this function does not use"),
            |(_, v)| v.clone(),
        )
    }
}

/// `globals()` of code in this scope, if its module is known.
fn globals(mut scope: &Rc<Scope>) -> Option<Obj> {
    while let Some(outer) = &scope.outer {
        scope = outer;
    }
    let known = scope.kind == ScopeKind::Module && scope.names_of_eval.is_none();
    known.then(|| {
        scope.catch();
        Obj::Py(Rc::new(Globals(scope.clone())))
    })
}

impl super::ext::PyObject for Globals {
    fn class(&self) -> &'static str {
        "builtins.dict"
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of globals()")
    }

    fn eq(&self, _: &Obj) -> bool {
        not_ported("comparing globals()")
    }

    fn truthy(&self) -> bool {
        true
    }

    fn contains(&self, item: &Obj) -> Option<bool> {
        Some(matches!(item, Obj::Str(name) if self.0.own(name).is_some()))
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        let own = match idx {
            Obj::Str(name) => self.0.own(name),
            _ => None,
        };
        own.unwrap_or_else(|| raise(ErrorKind::KeyError, methods::text(idx, "repr")))
    }

    fn set_item(&self, idx: &Obj, value: &Obj) {
        match idx {
            Obj::Str(name) => self.0.set(name, value.clone()),
            _ => not_ported("globals() with a key that is no string"),
        }
    }

    fn delete_item(&self, idx: &Obj) {
        if !matches!(idx, Obj::Str(name) if self.0.remove(name)) {
            raise(ErrorKind::KeyError, methods::text(idx, "repr"));
        }
    }
}

impl Scope {
    /// Notes functions and classes that are defined when their name is used.
    fn define_later(self: &Rc<Self>, all: Vec<(&str, &'static str)>) {
        let texts = (all.into_iter())
            .map(|(name, text)| (code::id(name).as_ptr() as usize, text))
            .collect();
        let _ = self.later.set(Box::new(Later {
            scope: Rc::downgrade(self),
            texts: RefCell::new(texts),
        }));
    }

    /// Defines `name` if that had to wait.
    #[inline]
    fn define(&self, name: &str) -> bool {
        let Some(later) = self.later.get() else {
            return false;
        };
        later.define(code::id(name).as_ptr() as usize)
    }

    /// Defines all that waits, in the order of the source.
    fn define_all(&self) {
        let Some(later) = self.later.get() else {
            return;
        };
        let next = || {
            let texts = later.texts.borrow();
            let first = texts.iter().min_by_key(|(_, text)| text.as_ptr() as usize);
            first.map(|(name, _)| *name)
        };
        while let Some(name) = next() {
            later.define(name);
        }
    }

    /// Whether its module is a [`Scope::library`].
    fn of_library(&self) -> bool {
        let mut s = self;
        while let Some(outer) = &s.outer {
            s = outer;
        }
        s.library.get()
    }

    /// The class whose body defines the running function.
    fn enclosing_class(&self) -> Option<Rc<classes::PyClass>> {
        let mut at = self.outer.clone();
        while let Some(s) = at {
            if s.kind == ScopeKind::Class {
                return s.class.borrow().clone();
            }
            at = s.outer.clone();
        }
        None
    }

    fn new(kind: ScopeKind, outer: Option<Rc<Scope>>, locals: Rc<Vec<&'static str>>) -> Rc<Scope> {
        let list = Vec::with_capacity(locals.len());
        Scope::with(kind, outer, locals, list)
    }

    /// One for a call.
    fn unused() -> CallScope {
        let old = UNUSED.with_borrow_mut(Vec::pop);
        CallScope(old.unwrap_or_else(|| Scope::new(ScopeKind::Function, None, Rc::default())))
    }

    /// A scope that has these variables.
    fn with(
        kind: ScopeKind,
        outer: Option<Rc<Scope>>,
        locals: Rc<Vec<&'static str>>,
        list: Vec<(&'static str, Obj)>,
    ) -> Rc<Scope> {
        Rc::new(Scope {
            kind,
            names: RefCell::new(Variables {
                list,
                index: OnceCell::new(),
            }),
            outer,
            locals,
            class: RefCell::default(),
            names_of_eval: None,
            star: Cell::new(false),
            library: Cell::new(false),
            in_use: Cell::new(false),
            caught: Cell::new(false),
            later: OnceCell::new(),
        })
    }

    /// All variables that the code of this scope sees or that another of the
    /// same name hides.
    fn each_name(&self, mut f: impl FnMut(&str, &mut Obj)) {
        let mut at = Some(self);
        while let Some(s) = at {
            for (name, v) in s.names.borrow_mut().list.iter_mut() {
                f(name, v);
            }
            at = s.outer.as_deref();
        }
    }

    /// The scope of code that `eval` runs.
    fn of_eval(names: &Namespace) -> Rc<Scope> {
        let names = Rc::new(names.clone());
        let scope = |kind, outer| Scope {
            kind,
            names: RefCell::default(),
            outer,
            locals: Rc::default(),
            class: RefCell::default(),
            names_of_eval: Some(names.clone()),
            star: Cell::new(false),
            library: Cell::new(false),
            in_use: Cell::new(false),
            caught: Cell::new(false),
            later: OnceCell::new(),
        };
        let module = Rc::new(scope(ScopeKind::Module, None));
        Rc::new(scope(ScopeKind::Eval, Some(module)))
    }

    /// Something that a name of this scope may hold has the scope.
    fn catch(self: &Rc<Self>) {
        const MANY: usize = 1000;
        if self.caught.replace(true) {
            return;
        }
        CAUGHT.with_borrow_mut(|all| {
            if all.len() == all.capacity() && all.len() >= MANY {
                all.retain(|s| s.strong_count() > 0);
            }
            all.push(Rc::downgrade(self));
        });
    }

    fn module(names: Vec<(String, Obj)>) -> Rc<Scope> {
        let s = Scope::new(ScopeKind::Module, None, Rc::default());
        s.names.borrow_mut().list = (names.into_iter())
            .map(|(n, v)| (code::id(&n), v))
            .collect();
        s
    }

    /// `__name__` as code in this scope sees it. (`exec` without that name
    /// among its globals finds the one of `builtins`.)
    fn module_name(&self) -> Option<Rc<str>> {
        let mut scope = self;
        while let Some(outer) = &scope.outer {
            scope = outer;
        }
        if scope.kind != ScopeKind::Module || scope.names_of_eval.is_some() {
            return None;
        }
        match scope.own("__name__") {
            Some(Obj::Str(name)) if name.is_empty() => not_ported("the module of this class"),
            Some(Obj::Str(name)) => Some(name),
            Some(_) => None,
            None => Some("builtins".into()),
        }
    }

    fn own(&self, name: &str) -> Option<Obj> {
        if let Some(names) = &self.names_of_eval {
            return match self.kind {
                // (what an assignment expression set comes first)
                ScopeKind::Eval => self.set_here(name).or_else(|| names.local_get(name)),
                _ => names.global_get(name),
            };
        }
        self.set_here(name)
    }

    fn set_here(&self, name: &str) -> Option<Obj> {
        let mut names = self.names.borrow();
        let mut at = names.position(name);
        if at.is_none() && self.later.get().is_some() {
            drop(names);
            let defined = self.define(name);
            names = self.names.borrow();
            at = defined.then(|| names.position(name)).flatten();
        }
        match at {
            Some(i) => Some(names.list[i].1.clone()),
            // (`parse_expr` puts `Max` and `Min` in the place of these two)
            None if self.star.get() && !matches!(name, "max" | "min") => {
                namespace::default_global_obj(name)
            }
            None => None,
        }
    }

    fn set(&self, name: &str, value: Obj) {
        if let Some(later) = self.later.get() {
            let name = code::id(name).as_ptr() as usize;
            later.texts.borrow_mut().remove(&name);
        }
        let mut names = self.names.borrow_mut();
        let old = match names.position(name) {
            Some(i) => Some(std::mem::replace(&mut names.list[i].1, value)),
            None => {
                names.push(code::id(name), value);
                None
            }
        };
        // (what it held may look at the names when it goes)
        drop(names);
        drop(old);
    }

    fn remove(&self, name: &str) -> bool {
        let mut names = self.names.borrow_mut();
        let at = names.position(name);
        names.index.take();
        at.map(|i| names.list.remove(i)).is_some()
    }

    /// The value of `name` in code of this scope.
    fn lookup(&self, name: &str) -> Obj {
        if let Some(v) = self.own(name) {
            return v;
        }
        let function = |s: &Scope| s.kind == ScopeKind::Function;
        if function(self) && self.locals.iter().any(|l| **l == *name) {
            raise(
                ErrorKind::UnboundLocalError,
                format!(
                    "cannot access local variable '{name}' where it is not associated with a value"
                ),
            );
        }
        let mut at = self.outer.clone();
        let mut inlined = self.kind == ScopeKind::Comprehension;
        while let Some(s) = at {
            // (a class body's names are not seen from its functions)
            if s.kind != ScopeKind::Class && (inlined || s.kind != ScopeKind::Eval) {
                if let Some(v) = s.own(name) {
                    return v;
                }
                if function(&s) && s.locals.iter().any(|l| **l == *name) {
                    // (a list comprehension is a part of its function)
                    if inlined {
                        raise(
                            ErrorKind::UnboundLocalError,
                            format!(
                                "cannot access local variable '{name}' where it is not associated with a value"
                            ),
                        );
                    }
                    raise(
                        ErrorKind::NameError,
                        format!(
                            "cannot access free variable '{name}' where it is not associated with a value in enclosing scope"
                        ),
                    );
                }
            }
            inlined &= s.kind == ScopeKind::Comprehension;
            at = s.outer.clone();
        }
        match namespace::builtin(name) {
            Some(e) => Obj::from_entry(e),
            None if name == "__class__"
                && let Some(c) = self.enclosing_class() =>
            {
                classes::object(&c)
            }
            None => raise(
                ErrorKind::NameError,
                format!("name '{name}' is not defined"),
            ),
        }
    }
}

// ---------------------------------------------------------------------------
// making functions

/// The function that `source` (a `lambda` or one `def` statement) defines,
/// with these values for the names it leaves open.
pub fn function(source: &str, captured: Vec<(String, Obj)>) -> Rc<Function> {
    let scope = Scope::module(captured);
    if source.starts_with("lambda") {
        let tree = super::parser::parse_eval(source).borrow().child("body");
        return make_function(&tree, &scope, Some(source.to_string()));
    }
    let body = super::parser::parse_module(source)
        .borrow()
        .children("body");
    match body.as_slice() {
        [def] if ast::kind(def) == Kind::FunctionDef => {
            make_function(def, &scope, Some(source.to_string()))
        }
        _ => not_ported("a Python function with this source"),
    }
}

/// The docstring of a function or class with this body, as the compiler
/// keeps it: without the spaces that all lines after the first start with.
fn docstring(body: &[N]) -> Option<String> {
    let first = body.first()?.borrow();
    if first.kind != Kind::ExprStmt {
        return None;
    }
    let value = first.child("value");
    let value = value.borrow();
    if value.kind != Kind::Constant {
        return None;
    }
    let ast::V::Const(ast::Const::Str(text)) = value.get("value") else {
        return None;
    };
    let margin = (text.split('\n').skip(1))
        .filter(|l| !l.trim_start_matches(' ').is_empty())
        .map(|l| l.len() - l.trim_start_matches(' ').len())
        .min()
        .unwrap_or(0);
    let mut lines = text.split('\n');
    let mut out = lines.next()?.trim_start_matches(' ').to_string();
    for l in lines {
        out.push('\n');
        out.push_str(l.get(margin..).unwrap_or(""));
    }
    Some(out)
}

/// The function of a `FunctionDef` or `Lambda` node, without its default
/// values.
fn make_function(n: &N, scope: &Rc<Scope>, source: Option<String>) -> Rc<Function> {
    let node = n.borrow();
    let args = node.child("args");
    let args = args.borrow();
    let arg = |a: &N| {
        a.borrow()
            .get("arg")
            .str()
            .expect("a parameter's name")
            .to_string()
    };
    let all = |field: &str| -> Vec<String> { args.children(field).iter().map(arg).collect() };
    let mut names = all("posonlyargs");
    let positional_only = names.len();
    names.extend(all("args"));
    let params = Params {
        names,
        positional_only,
        vararg: args.get("vararg").node().map(arg),
        keyword: all("kwonlyargs"),
        kwarg: args.get("kwarg").node().map(arg),
        annotated: ["posonlyargs", "args", "kwonlyargs"]
            .iter()
            .flat_map(|field| args.children(field))
            .chain(
                ["vararg", "kwarg"]
                    .iter()
                    .filter_map(|f| args.get(f).node().cloned()),
            )
            .any(|a| a.borrow().get("annotation").node().is_some())
            || node.kind != Kind::Lambda && node.get("returns").node().is_some(),
    };
    let all = || {
        (params.names.iter().chain(&params.keyword))
            .chain(params.vararg.iter().chain(&params.kwarg))
    };
    if let Some((_, name)) = all()
        .enumerate()
        .find(|(i, p)| all().take(*i).any(|q| q == *p))
    {
        raise(
            ErrorKind::SyntaxError,
            format!("duplicate argument '{name}' in function definition"),
        );
    }
    let parameters = ["posonlyargs", "args"].map(|f| args.children(f)).concat();
    let parameters = parameters.iter().chain(args.get("vararg").node());
    let keyword = args.children("kwonlyargs");
    let mut annotations: Vec<(String, N)> = parameters
        .chain(&keyword)
        .chain(args.get("kwarg").node())
        .filter_map(|a| Some((arg(a), a.borrow().get("annotation").node()?.clone())))
        .collect();
    if node.kind != Kind::Lambda
        && let Some(n) = node.get("returns").node()
    {
        annotations.push(("return".to_string(), n.clone()));
    }
    let mut found = Found::default();
    let (name, body) = if node.kind == Kind::Lambda {
        let body = node.child("body");
        found.node(&body);
        ("<lambda>".to_string(), Body::Value(body))
    } else {
        let body = node.children("body");
        body.iter().for_each(|s| found.node(s));
        let name = node.get("name").str().expect("a name").to_string();
        (name, Body::Block(body))
    };
    let mut locals: Vec<String> = params.names.clone();
    locals.extend(params.keyword.iter().cloned());
    locals.extend(params.vararg.iter().chain(&params.kwarg).cloned());
    locals.extend(found.assigned);
    locals.retain(|l| !found.outer.contains(l));
    let simple = params.vararg.is_none()
        && params.keyword.is_empty()
        && params.kwarg.is_none()
        && locals.starts_with(&params.names);
    scope.catch();
    Rc::new(Function {
        name,
        params,
        body,
        outer: scope.clone(),
        locals: Rc::new(locals.iter().map(|l| code::id(l)).collect()),
        simple,
        library: scope.of_library(),
        generator: found.yields,
        defaults: RefCell::default(),
        keyword_defaults: RefCell::default(),
        source,
        origin: Origin::Python,
        annotations,
        numeric: OnceCell::new(),
        attributes: RefCell::default(),
        yielding: RefCell::default(),
        steps: OnceCell::new(),
        made: code::Body::default(),
        plain_numbers: Cell::new(false),
        arithmetic: OnceCell::new(),
    })
}

/// The function that SymPy's own code compiles from the text of a `lambda`,
/// with these globals.
pub fn compiled(source: &str, globals: Vec<(String, Obj)>) -> Obj {
    let mut names = crate::py::PyDict::new();
    for (k, v) in globals {
        names.insert(k, v);
    }
    let globals = names.iter().map(|(k, v)| (k.clone(), v.clone()));
    with_origin(source, globals.collect(), Origin::Compiled)
}

fn with_origin(source: &str, globals: Vec<(String, Obj)>, origin: Origin) -> Obj {
    let f = Rc::into_inner(function(source, globals)).expect("a new one");
    Obj::Lambda(Rc::new(Function { origin, ..f }))
}

/// The search for names that no function around them binds.
struct Open {
    bound: Vec<Vec<String>>,
    found: std::collections::BTreeSet<String>,
}

impl Open {
    fn node(&mut self, n: &N) {
        if let Some((first, rest)) = ast::chain(n) {
            self.node(&first);
            rest.iter()
                .for_each(|n| self.node(n.borrow().node_at(2, "right")));
            return;
        }
        let node = n.borrow();
        match node.kind {
            Kind::Name => {
                let name = node.get("id").str().expect("an identifier");
                if !self.bound.iter().flatten().any(|b| b == name) {
                    self.found.insert(name.to_string());
                }
                return;
            }
            Kind::Lambda => {
                let f = make_function(n, &Scope::module(vec![]), None);
                let args = node.child("args");
                let args = args.borrow();
                for d in args.children("defaults") {
                    self.node(&d);
                }
                self.bound
                    .push(f.locals.iter().map(|l| l.to_string()).collect());
                self.node(&node.child("body"));
                self.bound.pop();
                return;
            }
            Kind::ListComp | Kind::SetComp | Kind::DictComp | Kind::GeneratorExp => {
                let mut found = Found::default();
                for g in node.children("generators") {
                    found.node(&g.borrow().child("target"));
                }
                self.bound.push(found.assigned);
            }
            Kind::FunctionDef | Kind::ClassDef => not_ported("a def inside this function"),
            _ => {}
        }
        for f in &node.fields {
            match f {
                V::Node(c) => self.node(c),
                V::List(items) => items.iter().filter_map(V::node).for_each(|c| self.node(c)),
                _ => {}
            }
        }
        if matches!(
            node.kind,
            Kind::ListComp | Kind::SetComp | Kind::DictComp | Kind::GeneratorExp
        ) {
            self.bound.pop();
        }
    }
}

/// What a function's body says about the function.
#[derive(Default)]
struct Found {
    assigned: Vec<String>,
    /// Names declared `global` or `nonlocal`.
    outer: Vec<String>,
    yields: bool,
}

impl Found {
    fn node(&mut self, n: &N) {
        if let Some((first, rest)) = ast::chain(n) {
            self.node(&first);
            rest.iter()
                .for_each(|n| self.node(n.borrow().node_at(2, "right")));
            return;
        }
        let node = n.borrow();
        let own = |name: &V| name.str().expect("an identifier").to_string();
        match node.kind {
            Kind::Yield | Kind::YieldFrom => self.yields = true,
            Kind::MatchMapping => {
                self.assigned
                    .extend(node.get("rest").str().map(String::from));
            }
            Kind::Global | Kind::Nonlocal => {
                self.outer.extend(
                    node.get("names")
                        .list()
                        .iter()
                        .filter_map(V::str)
                        .map(String::from),
                );
            }
            Kind::Name if ast::kind(&node.child("ctx")) != Kind::Load => {
                self.assigned.push(own(node.get("id")));
            }
            Kind::ExceptHandler | Kind::MatchAs | Kind::MatchStar => {
                self.assigned
                    .extend(node.get("name").str().map(String::from));
            }
            Kind::Alias => {
                let name = node.get("name").str().expect("a name");
                let first = name.split('.').next().expect("a name");
                let name = node.get("asname").str().unwrap_or(first);
                self.assigned.push(name.to_string());
            }
            // these have names of their own
            Kind::FunctionDef | Kind::ClassDef => {
                self.assigned.push(own(node.get("name")));
                return;
            }
            Kind::Lambda => return,
            Kind::ListComp | Kind::SetComp | Kind::DictComp | Kind::GeneratorExp => {
                self.walrus(n);
                return;
            }
            _ => {}
        }
        for f in &node.fields {
            match f {
                V::Node(c) => self.node(c),
                V::List(items) => items.iter().filter_map(V::node).for_each(|c| self.node(c)),
                _ => {}
            }
        }
    }

    /// The names that `:=` binds inside a comprehension.
    fn walrus(&mut self, n: &N) {
        if let Some((first, rest)) = ast::chain(n) {
            self.walrus(&first);
            rest.iter()
                .for_each(|n| self.walrus(n.borrow().node_at(2, "right")));
            return;
        }
        let node = n.borrow();
        if node.kind == Kind::NamedExpr {
            let target = node.child("target");
            let target = target.borrow();
            self.assigned
                .extend(target.get("id").str().map(String::from));
        }
        for f in &node.fields {
            match f {
                V::Node(c) => self.walrus(c),
                V::List(items) => items
                    .iter()
                    .filter_map(V::node)
                    .for_each(|c| self.walrus(c)),
                _ => {}
            }
        }
    }
}

// ---------------------------------------------------------------------------
// calls

/// How deep calls may nest where the stack may not be large.
const MAX_CALLS: usize = 200;
/// How deep they surely may in Python, whose limit is 1000 frames, SymPy's own
/// included, which nothing here counts.
const SURELY: usize = 800;
/// Calls this deep surely are too many for Python.
const ENDLESS: usize = 3000;
/// How many calls between the two may be made to see whether they are.
const TRIES: usize = 100_000;

/// On a caught exception whose text is known to be SymPy's, for `str(e)`.
pub(in crate::parsing) const EXACT: &str = "<its text is exact>";

thread_local! {
    /// The text of the last exception that a `raise` of the code made.
    static RAISED_TEXT: RefCell<Option<String>> = const { RefCell::new(None) };
    static CALLS: Cell<usize> = const { Cell::new(0) };
    /// How many calls were deeper than [`SURELY`] since the outermost began.
    static DEEP: Cell<usize> = const { Cell::new(0) };
}

/// A call that runs, or a round of a generator.
struct Frame {
    /// 0 if it runs what is not Python code in Python (`lru_cache`).
    counts: usize,
}

impl Frame {
    #[inline]
    fn enter(library: bool) -> Frame {
        rsympy_num::limit::tick();
        let frame = Frame {
            counts: usize::from(!library),
        };
        let n = CALLS.get() + frame.counts;
        CALLS.set(n);
        if n <= 1 {
            DEEP.set(0);
        } else if n > MAX_CALLS || crate::stack::is_full() {
            Frame::deep(n);
        }
        frame
    }

    #[cold]
    fn deep(n: usize) {
        if !crate::stack::is_limited() {
            Frame::too_deep();
        }
        if n > ENDLESS || crate::stack::is_full() {
            DEEP.set(0);
            crate::stack::too_deep();
        }
        if n > SURELY {
            DEEP.set(DEEP.get() + 1);
            if DEEP.get() > TRIES {
                Frame::too_deep();
            }
        }
    }

    fn too_deep() -> ! {
        not_ported("Python functions that call each other this deep")
    }

    /// Before a value is given back: whether the calls it took came near to
    /// Python's limit, so that there may have been an error instead.
    #[inline]
    fn leave(self) {
        if DEEP.get() > 0 && CALLS.get() <= SURELY {
            Frame::too_deep();
        }
    }
}

impl Drop for Frame {
    fn drop(&mut self) {
        CALLS.set(CALLS.get() - self.counts);
    }
}

thread_local! {
    /// Scopes of calls that ended, for the next ones.
    static UNUSED: RefCell<Vec<Rc<Scope>>> = const { RefCell::new(Vec::new()) };
}

/// The scope of a call. (Nothing else has it before [`Self::begin`].)
struct CallScope(Rc<Scope>);

impl std::ops::Deref for CallScope {
    type Target = Rc<Scope>;

    fn deref(&self) -> &Rc<Scope> {
        &self.0
    }
}

impl CallScope {
    const KEPT: usize = 64;

    fn own(&mut self) -> &mut Scope {
        Rc::get_mut(&mut self.0).expect("nothing else has it yet")
    }

    /// Room for its variables, which there are none of.
    fn variables(&mut self) -> Vec<(&'static str, Obj)> {
        std::mem::take(&mut self.own().names.get_mut().list)
    }

    fn begin(&mut self, f: &Function, list: Vec<(&'static str, Obj)>) {
        let s = self.own();
        s.names.get_mut().list = list;
        s.outer = Some(f.outer.clone());
        s.locals = f.locals.clone();
    }

    /// Keeps it for another call, unless something of this one still has it.
    fn done(mut self) {
        let Some(s) = Rc::get_mut(&mut self.0) else {
            return;
        };
        let names = s.names.get_mut();
        names.index.take();
        names.list.clear();
        s.outer = None;
        UNUSED.with_borrow_mut(|all| {
            if all.len() < Self::KEPT {
                all.push(self.0);
            }
        });
    }
}

/// `f(*pos, **kw)`.
pub fn call(f: &Rc<Function>, pos: Vec<Obj>, kw: Vec<(String, Obj)>) -> Obj {
    if f.plain_numbers.get()
        && kw.is_empty()
        && let Some(v) = f.by_arithmetic(&pos)
    {
        return v;
    }
    let frame = Frame::enter(f.library);
    let mut scope = Scope::unused();
    let mut list = scope.variables();
    list.reserve(f.locals.len());
    if f.simple && kw.is_empty() && pos.len() == f.params.names.len() {
        list.extend(f.locals.iter().copied().zip(pos));
        scope.begin(f, list);
    } else {
        scope.begin(f, list);
        bind(f, &scope, pos, kw);
    }
    if f.generator {
        return steps::generator(f, steps::body(f), scope.0);
    }
    let v = run(f, &scope);
    scope.done();
    frame.leave();
    v
}

fn run(f: &Function, scope: &Rc<Scope>) -> Obj {
    let mut code = Code(scope.clone());
    match &f.body {
        Body::Value(n) => code.eval(n),
        Body::Block(body) => {
            let end = match f.made.get(body) {
                Some(made) => code.all(made),
                None => code.block(body),
            };
            match end.settled() {
                Flow::Return(v) => v,
                _ => Obj::None,
            }
        }
    }
}

fn bind(f: &Function, scope: &Scope, pos: Vec<Obj>, mut kw: Vec<(String, Obj)>) {
    let p = &f.params;
    let given = pos.len();
    let mut pos = pos.into_iter();
    let defaults = f.defaults.borrow();
    let first_default = p.names.len() - defaults.len().min(p.names.len());
    // (what the call lacks, named all at once)
    let lacks = |kind: &str, names: Vec<&String>| -> ! {
        let quoted: Vec<String> = names.iter().map(|n| format!("'{n}'")).collect();
        let text = match quoted.as_slice() {
            [a] => a.clone(),
            [a, b] => format!("{a} and {b}"),
            [all @ .., last] => format!("{}, and {last}", all.join(", ")),
            [] => unreachable!("something is missing"),
        };
        type_error(format!(
            "{}() missing {} required {kind} argument{}: {text}",
            f.qualified_name(),
            quoted.len(),
            if quoted.len() == 1 { "" } else { "s" }
        ))
    };
    let by_place_only: Vec<&str> = (p.names[..p.positional_only].iter())
        .filter(|n| p.kwarg.is_none() && kw.iter().any(|(k, _)| k == *n))
        .map(String::as_str)
        .collect();
    if !by_place_only.is_empty() {
        type_error(format!(
            "{}() got some positional-only arguments passed as keyword arguments: '{}'",
            f.qualified_name(),
            by_place_only.join(", ")
        ));
    }
    for (i, name) in p.names.iter().enumerate() {
        let by_name = (i >= p.positional_only)
            .then(|| kw.iter().position(|(k, _)| k == name))
            .flatten()
            .map(|at| kw.remove(at).1);
        let v = match (pos.next(), by_name) {
            (Some(_), Some(_)) => type_error(format!(
                "{}() got multiple values for argument '{name}'",
                f.qualified_name()
            )),
            (Some(v), None) | (None, Some(v)) => v,
            (None, None) if i >= first_default => defaults[i - first_default].clone(),
            (None, None) => {
                let names = p.names[i..first_default].iter();
                let missing = names.filter(|n| !kw.iter().any(|(k, _)| k == *n));
                lacks("positional", missing.collect())
            }
        };
        // (the locals begin with the parameters)
        let known = scope.locals.get(i).filter(|l| ***l == **name);
        let name = known.map_or_else(|| code::id(name), |l| *l);
        scope.names.borrow_mut().push(name, v);
    }
    let rest: Vec<Obj> = pos.collect();
    match &p.vararg {
        Some(name) => scope.set(name, Obj::tuple(rest)),
        None if !rest.is_empty() => {
            let most = p.names.len();
            let takes = match first_default {
                least if least < most => format!("from {least} to {most}"),
                _ => most.to_string(),
            };
            type_error(format!(
                "{}() takes {takes} positional argument{} but {given} {} given",
                f.qualified_name(),
                if takes == "1" { "" } else { "s" },
                if given == 1 { "was" } else { "were" }
            ))
        }
        None => {}
    }
    let keyword_defaults = f.keyword_defaults.borrow();
    for name in &p.keyword {
        let v = match kw.iter().position(|(k, _)| k == name) {
            Some(at) => kw.remove(at).1,
            None => match keyword_defaults.iter().find(|(k, _)| k == name) {
                Some((_, v)) => v.clone(),
                None => {
                    let has = |all: &[(String, Obj)], n: &str| all.iter().any(|(k, _)| k == n);
                    let missing = (p.keyword.iter())
                        .skip_while(|n| *n != name)
                        .filter(|n| !has(&kw, n) && !has(&keyword_defaults, n));
                    lacks("keyword-only", missing.collect())
                }
            },
        };
        scope.names.borrow_mut().push(code::id(name), v);
    }
    match &p.kwarg {
        Some(name) => {
            let kw = kw.into_iter().map(|(k, v)| (Obj::str(&k), v)).collect();
            scope.set(name, eval::new_dict(kw));
        }
        None => {
            if let Some((k, _)) = kw.first() {
                let known = p.names[p.positional_only..].iter().chain(&p.keyword);
                crate::parsing::signatures::unexpected_keyword(
                    &f.qualified_name(),
                    k,
                    known.map(String::as_str),
                );
            }
        }
    }
}

/// The values that `targets` targets get from `v`, of which the `star`th
/// takes what is left.
fn unpacked(v: &Obj, targets: usize, star: Option<usize>) -> Vec<Obj> {
    if let Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::None = v {
        not_unpacked(v);
    }
    if matches!(v, Obj::Expr(e) if e.is_Symbol() || e.is_Number() || e.is_Add() || e.is_Mul() || e.is_Pow())
    {
        not_unpacked(v);
    }
    let mut values = if matches!(v, Obj::Iter(_)) && star.is_none() {
        // (one more than there are targets shows that there are)
        dispatch::iterate_some(v, targets + 1).0
    } else {
        dispatch::iterate(v)
    };
    let few = values.len() < targets - usize::from(star.is_some());
    if few || star.is_none() && values.len() > targets {
        let wanted = targets - usize::from(star.is_some());
        let least = if star.is_some() { "at least " } else { "" };
        raise(
            ErrorKind::ValueError,
            match few {
                true => format!(
                    "not enough values to unpack (expected {least}{wanted}, got {})",
                    values.len()
                ),
                false => format!("too many values to unpack (expected {wanted})"),
            },
        );
    }
    if let Some(at) = star {
        let n = values.len() + 1 - targets;
        let middle: Vec<Obj> = values.drain(at..at + n).collect();
        values.insert(at, Obj::list(middle));
    }
    values
}

/// `a, b = v` where `v` has no items.
fn not_unpacked(v: &Obj) -> ! {
    type_error(format!(
        "cannot unpack non-iterable {} object",
        type_name(v)
    ))
}

// ---------------------------------------------------------------------------
// running code

/// How a statement ends.
#[must_use]
enum Flow {
    Next,
    Break,
    Continue,
    Return(Obj),
    /// The error of a `raise`, on its way to a `try` around it. (To unwind
    /// for each takes 20 times as long.) It ends as a panic where the
    /// statements do: [`Flow::settled`].
    Raised(Box<SympyError>),
}

impl Flow {
    fn settled(self) -> Flow {
        match self {
            Flow::Raised(e) => reraise(*e),
            flow => flow,
        }
    }

    /// What a part of a `try` led to.
    fn caught(f: impl FnOnce() -> Flow) -> Result<Flow, SympyError> {
        match catch(f) {
            Ok(Flow::Raised(e)) => Err(*e),
            end => end,
        }
    }
}

/// The value of a lambda, comprehension or f-string in the code that `eval`
/// runs.
pub(super) fn in_eval(n: &N, names: &Namespace) -> Obj {
    Code(Scope::of_eval(names)).eval(n)
}

/// The items of a `dict`, which several may hold.
type SharedDict = Rc<RefCell<crate::parsing::pydict::PyDict>>;

thread_local! {
    /// The dicts in which code ran `from sympy import *`.
    static STARRED: RefCell<Vec<SharedDict>> = const { RefCell::new(Vec::new()) };
    /// What `var` bound since a [`Session`] looked.
    static INJECTED: RefCell<Vec<(String, Obj)>> = const { RefCell::new(Vec::new()) };
}

/// `sympy.var`: binds these in the module that calls it.
pub(in crate::parsing) fn inject(symbols: &Obj) {
    let name = match symbols {
        Obj::Expr(e) => e.name().map(str::to_string),
        Obj::UndefFunction(f) => Some(f.name.to_string()),
        many => return items(many).for_each(|o| inject(&o)),
    };
    if let Some(name) = name {
        INJECTED.with_borrow_mut(|v| v.push((name, symbols.clone())));
    }
}

/// The same for one name.
pub(in crate::parsing) fn inject_as(name: &str, o: Obj) {
    INJECTED.with_borrow_mut(|v| v.push((name.to_string(), o)));
}

/// `pollute(names, r.gens)` for the ring, field or group `r`.
pub(in crate::parsing) fn inject_gens(r: &Obj) {
    let names = items(&dispatch::attribute(r, "symbols"));
    for (name, x) in names.zip(items(&dispatch::attribute(r, "gens"))) {
        if let Some(name) = name.as_expr().and_then(|e| e.name()) {
            inject_as(name, x);
        }
    }
}

/// `eval(source, names)`, or `exec` of statements.
fn run_text(source: &str, names: &SharedDict, statements: bool) -> Obj {
    let known = names.borrow().clone().into_iter().map(|(k, v)| match k {
        Obj::Str(k) => (k.to_string(), v),
        _ => type_error("a name is a string"),
    });
    let scope = Scope::module(known.collect());
    let body = super::parser::parse_module(source);
    let body = body.borrow().children("body");
    let started = STARRED.with_borrow(|s| s.iter().any(|d| Rc::ptr_eq(d, names)));
    scope.star.set(started);
    let mut code = Code(scope.clone());
    let before = INJECTED.take();
    let v = match body.as_slice() {
        [s] if !statements && ast::kind(s) == Kind::ExprStmt => {
            code.eval(&s.borrow().child("value"))
        }
        _ if !statements => raise(ErrorKind::SyntaxError, "invalid syntax"),
        body => {
            let _ = code.block(body).settled();
            Obj::None
        }
    };
    for (name, o) in INJECTED.replace(before) {
        scope.set(&name, o);
    }
    let after = scope.names.borrow().owned();
    let pairs = names;
    let mut names = names.borrow_mut();
    if scope.star.get() && !started {
        for name in modules::star("sympy") {
            if !after.iter().any(|(n, _)| n == name)
                && let Ok(o) = catch(|| modules::import_from("sympy", name))
            {
                names.push((Obj::str(name), o));
            }
        }
        // (what is not ported is looked for again)
        STARRED.with_borrow_mut(|s| s.push(pairs.clone()));
    }
    for (at, (k, v)) in after.into_iter().enumerate() {
        // (what was there keeps its place)
        if matches!(names.get(at), Some((Obj::Str(n), _)) if **n == *k) {
            names[at].1 = v;
            continue;
        }
        match names
            .iter_mut()
            .find(|(n, _)| matches!(n, Obj::Str(n) if **n == *k))
        {
            Some(slot) => slot.1 = v,
            None => names.push((Obj::str(&k), v)),
        }
    }
    v
}

/// Statements that run one after the other, as at Python's prompt.
pub struct Session {
    code: Code,
    /// The names that a statement which is not ported would have bound or
    /// changed, and what it said.
    broken: Vec<(String, String)>,
    /// The last statement: programs run the same one again and again.
    last: Option<Statement>,
}

/// A statement that has been read.
struct Statement {
    source: String,
    body: Rc<[N]>,
    /// The names that it binds or changes.
    assigned: Rc<[String]>,
}

impl Statement {
    fn read(source: &str) -> Statement {
        let module = super::parser::parse_module(source);
        let body = module.borrow().children("body");
        let mut found = Found::default();
        body.iter().for_each(|s| found.node(s));
        body.iter().for_each(|s| changed(s, &mut found.assigned));
        Statement {
            source: source.to_string(),
            body: body.into(),
            assigned: found.assigned.into(),
        }
    }
}

impl Drop for Session {
    fn drop(&mut self) {
        self.code.0.in_use.set(false);
    }
}

impl Default for Session {
    fn default() -> Session {
        let scope = Scope::module(vec![("__name__".into(), Obj::str("__main__"))]);
        scope.in_use.set(true);
        Session {
            code: Code(scope),
            broken: vec![],
            last: None,
        }
    }
}

impl Session {
    pub fn bind(&mut self, name: &str, v: Obj) {
        self.broken.retain(|(n, _)| n != name);
        self.code.0.set(name, v);
    }

    /// `name` stands for something that is not ported.
    pub fn missing(&mut self, name: &str, why: String) {
        self.failed(
            SympyError {
                kind: ErrorKind::NotPortedYet,
                message: why,
            },
            vec![name.to_string()],
        );
    }

    /// `from module import there as name`; false if that is not ported.
    pub fn import_from(&mut self, module: &str, there: &str, name: &str) -> bool {
        match catch(|| modules::import_from(module, there)) {
            Ok(o) => self.bind(name, o),
            Err(_) => return false,
        }
        true
    }

    /// `from sympy import *`
    pub fn import_all(&mut self) {
        self.code.0.star.set(true);
    }

    /// Runs one statement: what an expression gives, and what was printed.
    pub fn run(&mut self, source: &str) -> Result<(Option<Obj>, String), SympyError> {
        let (made, printed) = crate::ctx::capture_output(|| self.statement(source));
        Ok((made?, printed))
    }

    fn statement(&mut self, source: &str) -> Result<Option<Obj>, SympyError> {
        // (what other code than this session's made is not for it)
        INJECTED.take();
        let known = self.last.take().filter(|s| s.source == source);
        let statement = match known {
            Some(s) => s,
            None => catch(|| Statement::read(source))?,
        };
        let (body, assigned) = (statement.body.clone(), statement.assigned.clone());
        self.last = Some(statement);
        let made = catch(|| match &body[..] {
            [s] if ast::kind(s) == Kind::ExprStmt => {
                Some(self.code.eval(&s.borrow().child("value")))
            }
            _ => {
                let _ = self.code.block(&body).settled();
                None
            }
        });
        for (name, o) in INJECTED.take() {
            self.bind(&name, o);
        }
        match made {
            Err(e) => Err(self.failed(e, assigned.to_vec())),
            Ok(v) => {
                self.broken.retain(|(n, _)| !assigned.contains(n));
                Ok(v)
            }
        }
    }

    fn failed(&mut self, mut e: SympyError, names: Vec<String>) -> SympyError {
        if e.kind == ErrorKind::NameError
            && let Some(name) = e.message.split('\'').nth(1)
            && let Some((_, why)) = self.broken.iter().find(|(n, _)| n == name)
        {
            e = SympyError {
                kind: ErrorKind::NotPortedYet,
                message: why.clone(),
            };
        }
        if e.kind == ErrorKind::NotPortedYet {
            for n in names {
                self.code.0.remove(&n);
                self.broken.retain(|(b, _)| *b != n);
                self.broken.push((n, e.message.clone()));
            }
        }
        e
    }
}

/// The names whose objects a statement may change: `a` of `a.b = c`,
/// `a[0] = c` and `a.f()`.
fn changed(statement: &N, names: &mut Vec<String>) {
    let node = statement.borrow();
    let targets = match node.kind {
        Kind::Assign => node.children("targets"),
        Kind::AugAssign => vec![node.child("target")],
        Kind::ExprStmt => {
            let value = node.child("value");
            let value = value.borrow();
            match value.kind {
                Kind::Call => vec![value.child("func")],
                _ => return,
            }
        }
        _ => return,
    };
    for mut t in targets {
        let mut inner = false;
        while matches!(ast::kind(&t), Kind::Attribute | Kind::Subscript) {
            let value = t.borrow().child("value");
            t = value;
            inner = true;
        }
        if inner && ast::kind(&t) == Kind::Name {
            names.push(t.borrow().get("id").str().expect("Name.id").to_string());
        }
    }
}

/// Code running in a scope.
struct Code(Rc<Scope>);

impl Names for Code {
    fn name(&mut self, id: &str) -> Obj {
        self.0.lookup(id)
    }

    fn globals(&mut self) -> Option<Obj> {
        globals(&self.0)
    }

    fn run_here(&mut self, text: &str, exec: bool) -> Option<Obj> {
        if exec {
            let body = super::parser::parse_module(text).borrow().children("body");
            let _ = self.block(&body).settled();
            return Some(Obj::None);
        }
        let code = super::parser::parse_eval(text.trim_start_matches([' ', '\t']));
        let body = code.borrow().child("body");
        Some(self.eval(&body))
    }

    fn other(ev: &mut Evaluator<'_, Self>, n: &N) -> Obj {
        ev.names.expression(n)
    }

    fn result(f: &Obj, v: Obj) -> Obj {
        generators::result(f, v)
    }

    fn change(&mut self, id: &str, value: Obj) -> bool {
        let mut at = Some(self.0.clone());
        while let Some(s) = at {
            if s.names.borrow().position(id).is_some() {
                s.set(id, value);
                return true;
            }
            at = s.outer.clone();
        }
        false
    }

    fn held(&self, o: &Obj) -> usize {
        let mut n = 0;
        self.0.each_name(|_, v| n += usize::from(same_place(v, o)));
        n
    }

    fn replace(&mut self, old: &Obj, new: &Obj) -> bool {
        let mut found = false;
        self.0.each_name(|_, v| {
            if same_place(v, old) {
                *v = new.clone();
                found = true;
            }
        });
        found
    }

    /// `super()`: the class whose body defines the running function, and
    /// the function's first argument.
    fn call_super(&mut self) -> Option<Obj> {
        let mut at = Some(self.0.clone());
        let mut first = None;
        while let Some(s) = at {
            if s.kind == ScopeKind::Function && first.is_none() {
                first = Some(s.names.borrow().list.first()?.1.clone());
            }
            if s.kind == ScopeKind::Class {
                let class = s.class.borrow().clone()?;
                return Some(Obj::Run(Rc::new(PyObj::Super(class, first?))));
            }
            at = s.outer.clone();
        }
        raise(ErrorKind::RuntimeError, "super(): __class__ cell not found")
    }

    fn call_eval(&mut self, source: &str) -> Option<Obj> {
        // (leading blanks are dropped)
        let module = super::parser::parse_module(source.trim_start_matches([' ', '\t']));
        let body = module.borrow().children("body");
        match body.as_slice() {
            [s] if ast::kind(s) == Kind::ExprStmt => Some(self.eval(&s.borrow().child("value"))),
            _ => raise(ErrorKind::SyntaxError, "invalid syntax"),
        }
    }
}

impl Code {
    fn eval(&mut self, n: &N) -> Obj {
        let node = n.borrow();
        let is_loop = matches!(
            node.kind,
            Kind::ListComp | Kind::SetComp | Kind::DictComp | Kind::GeneratorExp
        );
        match node.made.expression(n, is_loop) {
            Some(x) => self.value(x),
            None => Evaluator { names: self }.eval(n),
        }
    }

    /// Whether `v` is of this pattern of a `case`; the names it binds go to
    /// `found`.
    fn matches(&mut self, pattern: &N, v: &Obj, found: &mut Vec<(String, Obj)>) -> bool {
        let node = pattern.borrow();
        let bind = |name: &V, v: Obj, found: &mut Vec<(String, Obj)>| {
            found.extend(name.str().map(|name| (name.to_string(), v)));
        };
        // (`Tuple` and matrices are no `collections.abc.Sequence`)
        let plain = || values::value(v).unwrap_or_else(|| v.clone());
        match node.kind {
            Kind::MatchValue => {
                let wanted = self.eval(&node.child("value"));
                eval::py_eq(v, &wanted)
            }
            Kind::MatchSingleton => match (node.get("value"), v) {
                (V::Const(ast::Const::None), Obj::None) => true,
                (V::Const(ast::Const::True), Obj::Bool(b)) => *b,
                (V::Const(ast::Const::False), Obj::Bool(b)) => !b,
                _ => false,
            },
            Kind::MatchAs => {
                if let Some(inner) = node.get("pattern").node()
                    && !self.matches(inner, v, found)
                {
                    return false;
                }
                bind(node.get("name"), v.clone(), found);
                true
            }
            Kind::MatchOr => (node.children("patterns").iter()).any(|p| {
                let mut own = vec![];
                let fits = self.matches(p, v, &mut own);
                if fits {
                    found.append(&mut own);
                }
                fits
            }),
            Kind::MatchSequence => {
                let items = match plain() {
                    Obj::List(l) => l.borrow().clone(),
                    Obj::Tuple(t) => t.to_vec(),
                    v @ Obj::PyRange(..) => dispatch::iterate(&v),
                    _ => return false,
                };
                let patterns = node.children("patterns");
                let star = (patterns.iter()).position(|p| ast::kind(p) == Kind::MatchStar);
                let Some(star) = star else {
                    return items.len() == patterns.len()
                        && (patterns.iter().zip(&items)).all(|(p, v)| self.matches(p, v, found));
                };
                let after = patterns.len() - star - 1;
                if items.len() < star + after {
                    return false;
                }
                let end = items.len() - after;
                let (first, last) = (&patterns[..star], &patterns[star + 1..]);
                if !(first.iter().zip(&items)).all(|(p, v)| self.matches(p, v, found)) {
                    return false;
                }
                let rest = Obj::list(items[star..end].to_vec());
                bind(patterns[star].borrow().get("name"), rest, found);
                (last.iter().zip(&items[end..])).all(|(p, v)| self.matches(p, v, found))
            }
            Kind::MatchMapping => {
                let Obj::Dict(d) = plain() else {
                    return false;
                };
                let mut rest = d.borrow().to_vec();
                for (key, p) in node.children("keys").iter().zip(node.children("patterns")) {
                    let key = self.eval(key);
                    let Some(i) = rest.iter().position(|(k, _)| eval::py_eq(k, &key)) else {
                        return false;
                    };
                    let (_, v) = rest.remove(i);
                    if !self.matches(&p, &v, found) {
                        return false;
                    }
                }
                bind(node.get("rest"), Obj::dict(rest), found);
                true
            }
            Kind::MatchClass => {
                let class = self.eval(&node.child("cls"));
                if !super::routes::isinstance(v, &class) {
                    return false;
                }
                let patterns = node.children("patterns");
                const WHOLE: [&str; 11] = [
                    "bool",
                    "bytearray",
                    "bytes",
                    "dict",
                    "float",
                    "frozenset",
                    "int",
                    "list",
                    "set",
                    "str",
                    "tuple",
                ];
                let whole = matches!(&class, Obj::Entry(e)
                    if e.target.strip_prefix("builtins.").is_some_and(|n| WHOLE.contains(&n)));
                let mut pairs = vec![];
                if whole && patterns.len() == 1 {
                    if !self.matches(&patterns[0], v, found) {
                        return false;
                    }
                } else if !patterns.is_empty() {
                    let names = catch_kind(ErrorKind::AttributeError, || {
                        dispatch::iterate(&members::attribute(&class, "__match_args__"))
                    });
                    let names = names.unwrap_or_default();
                    if names.len() < patterns.len() {
                        let name = eval::call(
                            &dispatch::object("builtins.getattr", false),
                            vec![class.clone(), Obj::str("__name__")],
                            vec![],
                        );
                        type_error(format!(
                            "{}() accepts {} positional sub-pattern{} ({} given)",
                            methods::text(&name, "str"),
                            names.len(),
                            if names.len() == 1 { "" } else { "s" },
                            patterns.len()
                        ));
                    }
                    pairs.extend(names.into_iter().zip(patterns));
                }
                let names = node.get("kwd_attrs").list().iter().filter_map(V::str);
                pairs.extend(names.map(Obj::str).zip(node.children("kwd_patterns")));
                pairs.into_iter().all(|(name, p)| {
                    let name = methods::text(&name, "str");
                    let of = catch_kind(ErrorKind::AttributeError, || members::attribute(v, &name));
                    of.is_some_and(|of| self.matches(&p, &of, found))
                })
            }
            k => not_ported(format!("the pattern {}", k.name())),
        }
    }

    /// `name: annotation` in a class body.
    fn annotate(&mut self, name: &str, annotation: &N) {
        const ALL: &str = "__annotations__";
        let v = self.annotation(annotation);
        let all = self.0.set_here(ALL).unwrap_or_else(|| {
            let all = Obj::dict(vec![]);
            self.assign_name(ALL, all.clone());
            all
        });
        if let Obj::Dict(d) = all {
            d.borrow_mut().put(Obj::str(name), v);
        }
    }

    fn annotation(&mut self, annotation: &N) -> Obj {
        match catch(|| self.eval(annotation)) {
            Ok(v) => v,
            // (`List[int]`, say: an object that nothing can be done with)
            Err(e) if e.kind == ErrorKind::NotPortedYet => {
                super::dispatch::object("typing.an annotation", false)
            }
            Err(e) => reraise(e),
        }
    }

    /// The expressions that only functions have.
    fn expression(&mut self, n: &N) -> Obj {
        let node = n.borrow();
        match node.kind {
            Kind::Lambda => {
                drop(node);
                self.define(n)
            }
            Kind::NamedExpr => {
                let v = self.eval(&node.child("value"));
                let target = node.child("target");
                let target = target.borrow();
                let mut scope = self.0.clone();
                while matches!(scope.kind, ScopeKind::Comprehension | ScopeKind::Generator) {
                    scope = scope.outer.clone().expect("a comprehension is inside code");
                }
                Code(scope).assign_name(target.get("id").str().expect("a name"), v.clone());
                v
            }
            Kind::ListComp => {
                let elt = node.child("elt");
                let comp = self.comprehension(&node.children("generators"));
                Obj::list(comp.map(|mut c| c.eval(&elt)).collect())
            }
            Kind::SetComp => {
                let elt = node.child("elt");
                let comp = self.comprehension(&node.children("generators"));
                eval::new_set(comp.map(|mut c| c.eval(&elt)).collect())
            }
            Kind::DictComp => {
                let (key, value) = (node.child("key"), node.child("value"));
                let comp = self.comprehension(&node.children("generators"));
                eval::new_dict(comp.map(|mut c| (c.eval(&key), c.eval(&value))).collect())
            }
            Kind::GeneratorExp => {
                let elt = node.child("elt");
                let comp = self.comprehend(ScopeKind::Generator, &node.children("generators"));
                let mut comp = comp.map(move |mut c| c.eval(&elt));
                Obj::Iter(Rc::new(PyIter::new(std::iter::from_fn(move || {
                    let _frame = Frame::enter(false);
                    comp.next()
                }))))
            }
            Kind::Yield | Kind::YieldFrom => not_ported("a yield inside of an expression"),
            Kind::JoinedStr => {
                let parts = node.children("values");
                Obj::str(&parts.iter().map(|p| self.text_part(p)).collect::<String>())
            }
            k => not_ported(format!("{} in a Python function", k.name())),
        }
    }

    /// A part of an f-string.
    fn text_part(&mut self, n: &N) -> String {
        let node = n.borrow();
        if node.kind != Kind::FormattedValue {
            return match self.eval(n) {
                Obj::Str(s) => s.to_string(),
                _ => unreachable!("an f-string's constant is text"),
            };
        }
        let v = self.eval(&node.child("value"));
        let spec = match node.get("format_spec").node() {
            Some(s) => match self.eval(s) {
                Obj::Str(s) => s.to_string(),
                _ => unreachable!("an f-string gives text"),
            },
            None => String::new(),
        };
        let conversion = match node.get("conversion") {
            V::Int(i) => u8::try_from(*i).ok().map(char::from),
            _ => None,
        };
        methods::format_value(&v, conversion, &spec)
    }

    /// The scopes in which a comprehension's element is evaluated, one for
    /// each round.
    fn comprehension(&mut self, generators: &[N]) -> Comprehension {
        self.comprehend(ScopeKind::Comprehension, generators)
    }

    fn comprehend(&mut self, kind: ScopeKind, generators: &[N]) -> Comprehension {
        let scope = Scope::new(kind, Some(self.0.clone()), Rc::default());
        // (the first iterable is evaluated at once, outside)
        let first = self.eval(&generators[0].borrow().child("iter"));
        Comprehension {
            scope,
            generators: generators.to_vec(),
            running: vec![items(&first)],
        }
    }

    /// `lambda` and `def`: a function with its default values.
    fn define(&mut self, n: &N) -> Obj {
        let f = make_function(n, &self.0, None);
        let node = n.borrow();
        let args = node.child("args");
        let args = args.borrow();
        let defaults = args.children("defaults");
        *f.defaults.borrow_mut() = defaults.iter().map(|d| self.eval(d)).collect();
        let mut keyword = Vec::new();
        let given = args.get("kw_defaults");
        for (name, d) in f.params.keyword.iter().zip(given.list()) {
            if let Some(d) = d.node() {
                keyword.push((name.clone(), self.eval(d)));
            }
        }
        *f.keyword_defaults.borrow_mut() = keyword;
        Obj::Lambda(f)
    }

    // ------------------------------------------------------------ statements

    fn block(&mut self, body: &[N]) -> Flow {
        for s in body {
            match self.statement(s) {
                Flow::Next => {}
                end => return end,
            }
        }
        Flow::Next
    }

    /// [`Self::block`] for the statements in a field.
    fn block_of(&mut self, body: &V) -> Flow {
        for s in body.list().iter().filter_map(V::node) {
            match self.statement(s) {
                Flow::Next => {}
                end => return end,
            }
        }
        Flow::Next
    }

    fn statement(&mut self, n: &N) -> Flow {
        let node = n.borrow();
        let is_loop = matches!(node.kind, Kind::For | Kind::While);
        if let Some(s) = node.made.statement(n, is_loop) {
            return self.step(s);
        }
        match node.kind {
            Kind::ExprStmt => {
                self.eval(node.node_at(0, "value"));
            }
            Kind::Assign => {
                let v = self.eval(node.node_at(1, "value"));
                match node.at(0, "targets").list() {
                    [V::Node(t)] => self.assign(t, v),
                    all => {
                        for t in all.iter().filter_map(V::node) {
                            self.assign(t, v.clone());
                        }
                    }
                }
            }
            Kind::AnnAssign => {
                if let Some(v) = node.get("value").node() {
                    let v = self.eval(v);
                    self.assign(&node.child("target"), v);
                }
                let target = node.child("target");
                let target = target.borrow();
                if self.0.kind == ScopeKind::Class
                    && let Some(name) = target.get("id").str()
                {
                    self.annotate(name, &node.child("annotation"));
                }
            }
            Kind::AugAssign => self.augmented(n),
            Kind::If => {
                let test = self.eval(node.node_at(0, "test")).truthy();
                return self.block_of(match test {
                    true => node.at(1, "body"),
                    false => node.at(2, "orelse"),
                });
            }
            Kind::While => {
                let (test, body) = (node.child("test"), node.children("body"));
                while self.eval(&test).truthy() {
                    match self.block(&body) {
                        Flow::Break => return Flow::Next,
                        end @ (Flow::Return(_) | Flow::Raised(_)) => return end,
                        Flow::Next | Flow::Continue => {}
                    }
                }
                return self.block(&node.children("orelse"));
            }
            Kind::For => {
                let (target, body) = (node.child("target"), node.children("body"));
                let over = self.eval(&node.child("iter"));
                let mut end = None;
                each(&over, |x| {
                    self.assign(&target, x);
                    match self.block(&body) {
                        Flow::Next | Flow::Continue => true,
                        flow => {
                            end = Some(flow);
                            false
                        }
                    }
                });
                return match end {
                    None => self.block(&node.children("orelse")),
                    Some(Flow::Break) => Flow::Next,
                    Some(flow) => flow,
                };
            }
            Kind::Return => {
                return Flow::Return(match node.get("value").node() {
                    Some(v) => self.eval(v),
                    None => Obj::None,
                });
            }
            Kind::Pass | Kind::Global | Kind::Nonlocal => {}
            Kind::Break => return Flow::Break,
            Kind::Continue => return Flow::Continue,
            Kind::FunctionDef => {
                let f = self.define(n);
                self.decorate(&node, f);
            }
            Kind::ClassDef => {
                let c = classes::define(self, n, None);
                self.decorate(&node, c);
            }
            Kind::Raise => return Flow::Raised(Box::new(self.raise(&node))),
            Kind::Try => return self.try_(&node),
            Kind::With => return self.with(&node.children("items"), &node.children("body")),
            Kind::Assert => {
                if !self.eval(&node.child("test")).truthy() {
                    let message = node.get("msg").node().map(|m| self.eval(m));
                    let args = Obj::tuple(message.into_iter().collect());
                    raise_object(&Instance::new("builtins.AssertionError", args, vec![]));
                }
            }
            Kind::Delete => {
                for t in node.children("targets") {
                    self.delete(&t);
                }
            }
            Kind::Import => {
                for a in node.children("names") {
                    let a = a.borrow();
                    let path = a.get("name").str().expect("a name");
                    crate::ctx::note_import(path);
                    let module = modules::module(path);
                    match a.get("asname").str() {
                        Some(name) => self.assign_name(name, module),
                        // (`import a.b` gives the name `a`)
                        None => {
                            let first = path.split('.').next().expect("a name");
                            self.assign_name(first, modules::module(first));
                        }
                    }
                }
            }
            Kind::ImportFrom => {
                let Some(module) = node.get("module").str() else {
                    not_ported("a relative import");
                };
                crate::ctx::note_import(module);
                for a in node.children("names") {
                    let a = a.borrow();
                    match a.get("name").str().expect("a name") {
                        _ if module == "__future__" => {}
                        "*" if module == "sympy" && self.0.kind == ScopeKind::Module => {
                            self.0.star.set(true);
                            // (it replaces what already has one of the names)
                            // (the list of them is a table to read, for a first
                            // line that has nothing to replace)
                            let mut names = self.0.names.borrow().owned();
                            names.retain(|(n, _)| !n.starts_with('_') || *n == *"__version__");
                            let all = if names.is_empty() {
                                vec![]
                            } else {
                                modules::star(module)
                            };
                            for name in all {
                                if names.iter().any(|(n, _)| n == name) {
                                    let v = namespace::default_global_obj(name);
                                    let import = || modules::import_from(module, name);
                                    self.0.set(name, v.unwrap_or_else(import));
                                }
                            }
                        }
                        "*" => {
                            for name in modules::star(module) {
                                self.0.set(name, modules::star_name(module, name));
                            }
                        }
                        name => {
                            let v = modules::import_from(module, name);
                            self.assign_name(a.get("asname").str().unwrap_or(name), v);
                        }
                    }
                }
            }
            Kind::Match => {
                if let Some(case) = self.matching_case(&node) {
                    return self.block_of(case.borrow().get("body"));
                }
            }
            k => not_ported(format!("{} in a Python function", k.name())),
        }
        Flow::Next
    }

    /// The case of a `match` statement whose body runs.
    fn matching_case(&mut self, node: &ast::Node) -> Option<N> {
        let subject = self.eval(&node.child("subject"));
        for case in node.children("cases") {
            let mut found = vec![];
            let of_case = case.borrow();
            if !self.matches(&of_case.child("pattern"), &subject, &mut found) {
                continue;
            }
            for (name, v) in found {
                self.assign_name(&name, v);
            }
            let guard = of_case.get("guard");
            if (guard.node()).is_none_or(|guard| self.eval(guard).truthy()) {
                return Some(case.clone());
            }
        }
        None
    }

    /// Binds what `def` or `class` made, after its decorators.
    fn decorate(&mut self, node: &ast::Node, mut v: Obj) {
        let decorators = node.children("decorator_list");
        // (they are evaluated from the first, and called from the last)
        let decorators: Vec<Obj> = decorators.iter().map(|d| self.eval(d)).collect();
        let name = node.get("name").str().expect("a name");
        for d in decorators.iter().rev() {
            if self.0.kind == ScopeKind::Class {
                multidispatch::found_in_body(self.0.set_here(name));
            }
            v = eval::call(d, vec![v], vec![]);
        }
        self.assign_name(name, v);
    }

    fn assign_name(&mut self, name: &str, v: Obj) {
        // (a function's scope has no names but its own)
        let known = {
            let mut names = self.0.names.borrow_mut();
            let at = names.position(name);
            at.map(|i| std::mem::replace(&mut names.list[i].1, v.clone()))
        };
        if known.is_some() {
            return;
        }
        if self.0.kind != ScopeKind::Function || self.0.locals.iter().any(|l| **l == *name) {
            self.0.set(name, v);
            return;
        }
        let mut scope = self.0.clone();
        // `nonlocal` or `global`
        {
            loop {
                let Some(outer) = scope.outer.clone() else {
                    break;
                };
                scope = outer;
                if scope.kind != ScopeKind::Class && scope.own(name).is_some() {
                    break;
                }
            }
        }
        scope.set(name, v);
    }

    fn assign(&mut self, target: &N, v: Obj) {
        let node = target.borrow();
        if let Some(t) = node.made.target(target) {
            return self.give(t, v);
        }
        match node.kind {
            Kind::Name => self.assign_name(node.at(0, "id").str().expect("Name.id"), v),
            Kind::Tuple | Kind::List => {
                let targets = node.children("elts");
                let star = targets.iter().position(|t| ast::kind(t) == Kind::Starred);
                let values = unpacked(&v, targets.len(), star);
                for (t, v) in targets.iter().zip(values) {
                    if ast::kind(t) == Kind::Starred {
                        self.assign(&t.borrow().child("value"), v);
                    } else {
                        self.assign(t, v);
                    }
                }
            }
            Kind::Attribute => {
                let o = self.eval(&node.child("value"));
                classes::set_attribute(&o, node.get("attr").str().expect("Attribute.attr"), v);
            }
            Kind::Subscript => {
                let value = node.child("value");
                let (o, row_of) = if ast::kind(&value) == Kind::Subscript {
                    let value = value.borrow();
                    let whole = self.eval(&value.child("value"));
                    let row = self.eval(&value.child("slice"));
                    let o = eval::subscript(&whole, &row);
                    (
                        o,
                        super::domainmatrix::gives_rows(&whole).then_some((whole, row)),
                    )
                } else {
                    (self.eval(&value), None)
                };
                let index = self.eval(&node.child("slice"));
                if matches!(o, Obj::Elem(_)) {
                    return self.set_term(&value, o, &index, Some(&v));
                }
                methods::set_item(&o, &index, v);
                if let Some((whole, row)) = row_of {
                    // (a row of these is made from the matrix when asked for)
                    methods::set_item(&whole, &row, o);
                }
            }
            k => not_ported(format!("assignment to {}", k.name())),
        }
    }

    /// `p[monom] = coeff`, or `del p[monom]`, for an element of a ring that a name holds, or for
    /// the `numer` or `denom` of an element of a field. The elements do not
    /// change here: the name gets a new one, which is the same unless
    /// something else holds the old one too.
    fn set_term(&mut self, node: &N, p: Obj, index: &Obj, v: Option<&Obj>) {
        let target = node.borrow();
        let (name, part) = match target.kind {
            Kind::Name => (None, None),
            Kind::Attribute => (
                Some(target.child("value")),
                target.get("attr").str().map(str::to_string),
            ),
            _ => not_ported("item assignment to a PolyElement that has no name"),
        };
        let Some(new) = dispatch::with_item(&p, index, v) else {
            not_ported(format!("item assignment to a {}", type_name(&p)));
        };
        let place = match &name {
            None => target.get("id").str().expect("Name.id").to_string(),
            Some(n) if ast::kind(n) == Kind::Name => {
                n.borrow().get("id").str().expect("Name.id").to_string()
            }
            _ => not_ported("item assignment to a PolyElement that has no name"),
        };
        drop(p);
        let old = self.name(&place);
        // (the variables and `old` itself)
        if !matches!(old, Obj::Elem(_)) || eval::holders(&old) != self.held(&old) + 1 {
            not_ported("item assignment to a PolyElement that is in another object");
        }
        let new = match part.as_deref() {
            None => new,
            Some(part) => crate::parsing::polyobj::with_part(&old, part, &new)
                .unwrap_or_else(|| not_ported("item assignment to this attribute")),
        };
        self.replace(&old, &new);
    }

    fn augmented(&mut self, n: &N) {
        let node = n.borrow();
        let op = ast::kind(node.node_at(1, "op"));
        let target = node.node_at(0, "target").clone();
        // the object and index of the target are evaluated once
        let place = target.borrow();
        let place = match place.kind {
            Kind::Name => None,
            Kind::Attribute => Some((self.eval(&place.child("value")), None)),
            Kind::Subscript => {
                let o = self.eval(&place.child("value"));
                Some((o, Some(self.eval(&place.child("slice")))))
            }
            k => not_ported(format!("augmented assignment to {}", k.name())),
        };
        let attr = || target.borrow().get("attr").str().expect("attr").to_string();
        let old = match &place {
            None => self.eval_name(&target),
            Some((o, Some(i))) => eval::subscript(o, i),
            Some((o, None)) => eval::getattr(o, &attr()),
        };
        let v = self.eval(&node.child("value"));
        let new = augment(&old, op, v);
        match place {
            None => self.assign(&target, new),
            Some((o, Some(i))) => methods::set_item(&o, &i, new),
            Some((o, None)) => classes::set_attribute(&o, &attr(), new),
        }
    }

    fn eval_name(&mut self, n: &N) -> Obj {
        self.name(n.borrow().at(0, "id").str().expect("Name.id"))
    }

    fn delete(&mut self, target: &N) {
        let node = target.borrow();
        match node.kind {
            Kind::Name => {
                let name = node.get("id").str().expect("Name.id");
                if !self.0.remove(name) {
                    self.0.lookup(name);
                    not_ported("deleting a name of an outer function");
                }
            }
            Kind::Subscript => {
                let value = node.child("value");
                let o = self.eval(&value);
                let index = self.eval(&node.child("slice"));
                if matches!(o, Obj::Elem(_)) {
                    return self.set_term(&value, o, &index, None);
                }
                methods::delete_item(&o, &index);
            }
            Kind::Attribute => {
                let o = self.eval(&node.child("value"));
                let name = node.get("attr").str().expect("Attribute.attr");
                match &o {
                    Obj::Entry(e) if e.target == "object:AssumptionKeys" => {
                        predicates::delete_q_attribute(name);
                    }
                    _ if name == "data" && crate::tensor::data::delete(&o) => {}
                    Obj::UndefFunction(f) if name == "_imp_" && f.imp.is_some() => {
                        f.imp.expect("just seen").delete();
                    }
                    o => classes::delete_attribute(o, name),
                }
            }
            k => not_ported(format!("deleting {}", k.name())),
        }
    }

    // ------------------------------------------------------------ exceptions

    fn raise(&mut self, node: &ast::Node) -> SympyError {
        let plain = |kind, message| SympyError { kind, message };
        let Some(e) = node.get("exc").node() else {
            match self.name("<the exception being handled>") {
                Obj::Inst(i) => return error_of(&i),
                _ => unreachable!("only try_() sets it"),
            }
        };
        // `raise ... from ...`
        if let Some(cause) = node.get("cause").node() {
            let made = |v: Obj| match v {
                v if v.is_type() => eval::call(&v, vec![], vec![]),
                v => v,
            };
            let object = made(self.eval(e));
            let cause = made(self.eval(cause));
            let Obj::Inst(i) = object else {
                type_error("exceptions must derive from BaseException")
            };
            if !matches!(cause, Obj::None | Obj::Inst(_)) {
                type_error("exception causes must derive from BaseException");
            }
            i.set("__cause__", cause);
            return error_of(&i);
        }
        // `raise ValueError(...)`: the arguments may be anything
        if ast::kind(e) == Kind::Call {
            let call = e.borrow();
            let f = self.eval(&call.child("func"));
            if let Some(kind) = exception_class(&f) {
                let args = call.children("args");
                let args: Vec<Obj> = args.iter().map(|a| self.eval(a)).collect();
                // (a KeyError's message is the repr of its key)
                if let [Obj::Str(s)] = args.as_slice()
                    && kind != ErrorKind::KeyError
                    && !s.is_empty()
                {
                    RAISED_TEXT.set(Some(s.to_string()));
                    return plain(kind, s.to_string());
                }
                return match exception(&f, Args::new(args, vec![])) {
                    Ok(Obj::Inst(i)) => error_of(&i),
                    _ => plain(kind, String::new()),
                };
            }
        }
        match self.eval(e) {
            Obj::Inst(i) => error_of(&i),
            v => match exception_class(&v) {
                Some(kind) => match exception(&v, Args::new(vec![], vec![])) {
                    Ok(Obj::Inst(i)) => error_of(&i),
                    _ => plain(kind, String::new()),
                },
                None if v.is_type() => match eval::call(&v, vec![], vec![]) {
                    Obj::Inst(i) => error_of(&i),
                    _ => type_error("exceptions must derive from BaseException"),
                },
                None => type_error("exceptions must derive from BaseException"),
            },
        }
    }

    /// `with`, for the context managers of SymPy.
    fn with(&mut self, managers: &[N], body: &[N]) -> Flow {
        let [first, rest @ ..] = managers else {
            return self.block(body).settled();
        };
        let first = first.borrow();
        let call = first.child("context_expr");
        let call = call.borrow();
        let manager = match call.kind {
            Kind::Call => self.eval(&call.child("func")),
            _ => Obj::None,
        };
        let target = first.get("optional_vars").node();
        let manager = match &manager {
            Obj::Entry(manager) => manager,
            _ => {
                drop(call);
                let manager = self.eval(&first.child("context_expr"));
                return self.with_object(&manager, target, rest, body);
            }
        };
        let mut args = vec![];
        for a in call.children("args") {
            match ast::kind(&a) {
                Kind::Starred => args.extend(items(&self.eval(&a.borrow().child("value")))),
                _ => args.push(self.eval(&a)),
            }
        }
        let kw = call.children("keywords");
        let kw = kw.iter().map(|k| {
            let k = k.borrow();
            let name = k.get("arg").str().map(String::from);
            let name = name.unwrap_or_else(|| not_ported("this with statement"));
            (name, self.eval(&k.child("value")))
        });
        let mut args = Args::new(args, kw.collect());
        if let Some(m) = warns::Manager::new(manager.target, &mut args) {
            if let Some(name) = target {
                self.assign(name, m.entered());
            }
            return m.run(|| self.with(rest, body));
        }
        let Args { pos: args, kw, .. } = args;
        if target.is_some() || !kw.is_empty() && manager.target != "sympy.polys.polyconfig.using" {
            drop(call);
            let manager = self.eval(&first.child("context_expr"));
            return self.with_object(&manager, target, rest, body);
        }
        let flag = || args.first().is_none_or(Obj::truthy);
        let mut run = || self.with(rest, body);
        match manager.target {
            "sympy.assumptions.assume.assuming" => {
                let facts = args.iter().map(eval::sympify_expr).collect();
                let look = crate::parsing::objects::global_context;
                let flow = crate::assumptions::assuming(facts, || {
                    look();
                    run()
                });
                look();
                flow
            }
            "sympy.core.parameters.evaluate" => crate::ctx::with_evaluate(flag(), run),
            "sympy.core.parameters.distribute" => crate::ctx::with_distribute(flag(), run),
            "sympy.core.parameters._exp_is_pow" => crate::ctx::with_exp_is_pow(flag(), run),
            "sympy.matrices.utilities.dotprodsimp" => {
                let state = match args.first() {
                    Some(Obj::None) => None,
                    Some(o) => Some(o.truthy()),
                    None => type_error("dotprodsimp() missing 1 required argument"),
                };
                crate::matrices::simp::with_dotprodsimp(state, run)
            }
            "sympy.polys.polyconfig.using" if args.is_empty() => {
                for (k, v) in &kw {
                    super::routes_polymisc::setup(&Obj::str(k), Some(v.clone()));
                }
                let flow = run();
                // (not after an error)
                for (k, _) in &kw {
                    super::routes_polymisc::setup(&Obj::str(k), None);
                }
                flow
            }
            "sympy.testing.pytest.raises" if args.len() == 1 => match catch(run) {
                Ok(_) => raise(ErrorKind::Failed, "DID NOT RAISE"),
                Err(e) if is_caught(&e, &args[0]) => Flow::Next,
                Err(e) => reraise(e),
            },
            _ => {
                drop(call);
                let manager = self.eval(&first.child("context_expr"));
                self.with_object(&manager, target, rest, body)
            }
        }
    }

    /// `with manager as target:` by the manager's own methods.
    fn with_object(&mut self, manager: &Obj, target: Option<&N>, rest: &[N], body: &[N]) -> Flow {
        if super::stringio::StringIO::of(manager).is_some() {
            if let Some(target) = target {
                self.assign(target, manager.clone());
            }
            let flow = catch(|| self.with(rest, body));
            dispatch::method(manager, "close", vec![], vec![]);
            return flow.unwrap_or_else(|e| reraise(e));
        }
        if !matches!(manager, Obj::Inst(_)) {
            not_ported("this with statement");
        }
        let entered = dispatch::method(manager, "__enter__", vec![], vec![]);
        if let Some(target) = target {
            self.assign(target, entered);
        }
        let exit = |args: Vec<Obj>| dispatch::method(manager, "__exit__", args, vec![]);
        match catch(|| self.with(rest, body)) {
            Ok(flow) => {
                exit(vec![Obj::None, Obj::None, Obj::None]);
                flow
            }
            Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
            Err(e) => {
                let object = error_object(&e);
                if exit(vec![object.class(), Obj::Inst(object), Obj::None]).truthy() {
                    Flow::Next
                } else {
                    reraise(e)
                }
            }
        }
    }

    fn try_(&mut self, node: &ast::Node) -> Flow {
        let body = node.children("body");
        let result = Flow::caught(|| self.block(&body));
        let result = match result {
            Ok(Flow::Next) => Flow::caught(|| self.block(&node.children("orelse"))),
            Ok(flow) => Ok(flow),
            Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
            Err(e) => Flow::caught(|| self.handle(node, e)),
        };
        if let Err(e) = &result
            && e.kind == ErrorKind::NotPortedYet
        {
            reraise(result.err().expect("an error"));
        }
        match self.block(&node.children("finalbody")) {
            Flow::Next => result.unwrap_or_else(|e| Flow::Raised(Box::new(e))),
            flow => flow,
        }
    }

    fn handle(&mut self, node: &ast::Node, e: SympyError) -> Flow {
        for h in node.children("handlers") {
            let h = h.borrow();
            let matched = match h.get("type").node() {
                None => true,
                Some(t) => is_caught(&e, &self.eval(t)),
            };
            if !matched {
                continue;
            }
            let object = exception_object(&e);
            let before = self.0.own(HANDLED);
            self.0.set(HANDLED, Obj::Inst(object.clone()));
            let name = h.get("name").str();
            if let Some(name) = name {
                self.assign_name(name, Obj::Inst(object));
            }
            let flow = self.block(&h.children("body"));
            if let Some(name) = name {
                self.0.remove(name);
            }
            match before {
                Some(b) => self.0.set(HANDLED, b),
                None => {
                    self.0.remove(HANDLED);
                }
            }
            return flow;
        }
        Flow::Raised(Box::new(e))
    }
}

/// What `old op= v` makes of `old`.
fn augment(old: &Obj, op: Kind, v: Obj) -> Obj {
    match (old, op) {
        (Obj::List(l), Kind::Add) => {
            let more = dispatch::iterate(&v);
            l.borrow_mut().extend(more);
            old.clone()
        }
        // (matrices have no operators of this kind)
        (Obj::Inst(_), _) if let Some(c) = classes::class_of(old) => {
            let name = format!("__i{}__", classes::operator_name(op));
            let own = c.own_or_inherited(&name);
            let new = own.map(|_| dispatch::method(old, &name, vec![v.clone()], vec![]));
            match new {
                Some(Obj::Entry(e)) if e.target == "builtins.NotImplemented" => {
                    eval::binop(op, old, &v)
                }
                Some(new) => new,
                None => eval::binop(op, old, &v),
            }
        }
        // (neither matrices nor the words of a free group have
        // operators of this kind)
        (Obj::Inst(_), _) if crate::parsing::objects::is_word(old) || !changes_itself(old, op) => {
            eval::binop(op, old, &v)
        }
        (Obj::Set(_), Kind::BitOr | Kind::BitAnd | Kind::BitXor | Kind::Sub)
            if matches!(v, Obj::Set(_) | Obj::FrozenSet(_)) =>
        {
            let name = match op {
                Kind::BitOr => "update",
                Kind::BitAnd => "intersection_update",
                Kind::BitXor => "symmetric_difference_update",
                _ => "difference_update",
            };
            dispatch::method(old, name, vec![v], vec![]);
            old.clone()
        }
        (Obj::Set(_), _) => eval::binop(op, old, &v),
        (Obj::Inst(i), _)
            if crate::parsing::numpy::class_of(old).is_some()
                || crate::parsing::core::mpnum::is_number(i)
                || i.path() == crate::parsing::objects::MPMATRIX =>
        {
            eval::binop(op, old, &v)
        }
        (Obj::Dict(_), Kind::BitOr) if matches!(v, Obj::Dict(_)) => {
            dispatch::method(old, "update", vec![v], vec![]);
            old.clone()
        }
        (Obj::List(_) | Obj::Dict(_) | Obj::Inst(_), _) => {
            not_ported(format!("an operator that changes a {}", type_name(old)))
        }
        (Obj::Py(_), _) if crate::parsing::numpy::is_array(old) => {
            crate::parsing::numpy::array::in_place(op, old, &v)
        }
        _ => eval::binop(op, old, &v),
    }
}

/// The name for the exception that an `except` handles.
const HANDLED: &str = "<the exception being handled>";
/// Whether the class of `o` may have the method of `o op= x`.
fn changes_itself(o: &Obj, op: Kind) -> bool {
    let name = format!("__i{}__", classes::operator_name(op));
    match o {
        Obj::Inst(i) => {
            let path = i.path();
            !super::members::is_known(path) || super::members::owner(path, &name).is_some()
        }
        _ => true,
    }
}

/// The exceptions of a Python class: its [`ErrorKind`].
fn exception_class(o: &Obj) -> Option<ErrorKind> {
    match o {
        Obj::Entry(e) if e.target == "builtins.Warning" => Some(ErrorKind::OfPython("Warning")),
        Obj::Entry(e) => ErrorKind::from_python_name(e.target.rsplit('.').next()?),
        _ => None,
    }
}

thread_local! {
    /// The object that Python code raised last, with the error made of it.
    static RAISED: RefCell<Option<(SympyError, Rc<Instance>)>> = const { RefCell::new(None) };
    /// The objects that were raised.
    static RAISED_ONCE: RefCell<Vec<std::rc::Weak<Instance>>> = const { RefCell::new(Vec::new()) };
}

/// The object behind this error, if Python code raised one.
fn raised(e: &SympyError) -> Option<Rc<Instance>> {
    let same = |(r, i): &(SympyError, Rc<Instance>)| {
        (r.kind == e.kind && r.message == e.message).then(|| i.clone())
    };
    RAISED.with_borrow(|r| r.as_ref().and_then(same))
}

fn error_object(e: &SympyError) -> Rc<Instance> {
    raised(e).unwrap_or_else(|| {
        let path = match e.kind {
            ErrorKind::PrintMethodNotImplementedError => {
                "sympy.printing.codeprinter.PrintMethodNotImplementedError".to_string()
            }
            ErrorKind::Failed => "sympy.testing.pytest.Failed".to_string(),
            kind => format!("builtins.{}", kind.python_name()),
        };
        let message = (!e.message.is_empty()).then(|| Obj::str(&e.message));
        let object = Instance::new(&path, Obj::tuple(message.into_iter().collect()), vec![]);
        note_raised(&object);
        object
    })
}

/// Whether Python code raised this object, or caught it.
pub(super) fn was_raised(i: &Rc<Instance>) -> bool {
    RAISED_ONCE.with_borrow(|r| r.iter().any(|o| o.ptr_eq(&Rc::downgrade(i))))
}

fn note_raised(i: &Rc<Instance>) {
    RAISED_ONCE.with_borrow_mut(|r| {
        r.retain(|o| o.strong_count() > 0);
        r.push(Rc::downgrade(i));
    });
}

/// Whether this is an exception class of SymPy that has neither an `__init__`
/// nor a `__str__` of its own.
pub(in crate::parsing) fn is_plain_exception(path: &str) -> bool {
    let known = |name: &str| ErrorKind::from_python_name(name).is_some();
    let Some((module, name)) = path.rsplit_once('.') else {
        return false;
    };
    let own = [
        "ArgumentIndexError",
        "ComputationFailed",
        "ExactQuotientFailed",
        "InconsistentAssumptions",
        "IntegralTransformError",
        "NonInvertibleCipherWarning",
        "NotHolonomicError",
        "NotHyperSeriesError",
        "NotPowerSeriesError",
        "OperationNotSupported",
        "PolificationFailed",
        "PolynomialDivisionFailed",
        "PrintMethodNotImplementedError",
        "ReorderError",
        "SingularityError",
        "SymPyDeprecationWarning",
        "SympifyError",
        "VectorTypeError",
    ];
    module.starts_with("sympy.") && known(name) && !own.contains(&name)
}

/// `ValueError(*args)` and the like, for classes without an `__init__` of
/// their own.
pub(in crate::parsing) fn exception(class: &Obj, args: Args) -> Result<Obj, Args> {
    match class {
        Obj::Entry(e)
            if (e.target.starts_with("builtins.")
                || is_plain_exception(e.target)
                || (e.target == warns::CIPHER && args.pos.len() == 1))
                && (is_catch_all(class) || exception_class(class).is_some())
                && args.kw.is_empty() =>
        {
            let made = Instance::new(e.target, Obj::tuple(args.pos), vec![]);
            Ok(Obj::Inst(made))
        }
        _ => Err(args),
    }
}

/// `issubclass(a, b)` where `a` is the class of one of Python's own
/// exceptions; `None` for classes that are not known here.
pub(in crate::parsing) fn exception_subclass(a: &Obj, b: &Obj) -> Option<bool> {
    let (Obj::Entry(a), Obj::Entry(b)) = (a, b) else {
        return None;
    };
    let kind = exception_class(&Obj::Entry(a))?;
    if !a.target.starts_with("builtins.") {
        return None;
    }
    match b.target {
        "builtins.object" => Some(true),
        "builtins.Warning" => Some(warns::is_warning(a.name)),
        "builtins.LookupError" | "builtins.ArithmeticError" => {
            Some(is_caught_kind(kind, &Obj::Entry(b)))
        }
        _ => (exception_class(&Obj::Entry(b)).is_some() || is_catch_all(&Obj::Entry(b)))
            .then(|| is_caught_kind(kind, &Obj::Entry(b))),
    }
}

/// Whether it is an exception of a class of Python's own whose arguments are
/// known: a `KeyError` that rsympy raised has only its text.
pub(crate) fn is_exception_object(i: &Instance) -> bool {
    if is_plain_exception(i.path()) || i.is(warns::CIPHER) {
        return true;
    }
    let name = i.path().strip_prefix("builtins.");
    let kind = name.and_then(ErrorKind::from_python_name);
    kind.is_some_and(|kind| kind != ErrorKind::KeyError || i.find(EXACT).is_none())
}

const GENERATOR_EXIT: ErrorKind = ErrorKind::OfPython("GeneratorExit");

/// What `it.close()` raises where the generator stands.
fn generator_exit() -> SympyError {
    let object = Instance::new("builtins.GeneratorExit", Obj::tuple(vec![]), vec![]);
    note_raised(&object);
    let error = SympyError {
        kind: GENERATOR_EXIT,
        message: String::new(),
    };
    RAISED.set(Some((error.clone(), object)));
    error
}

/// `raise path(message)`, an exception that is Python source here.
pub(super) fn raise_python(path: &str, message: &str) -> ! {
    let made = eval::call(
        &dispatch::object(path, false),
        vec![Obj::str(message)],
        vec![],
    );
    raise_made(&made)
}

/// `raise made`.
pub(crate) fn raise_made(made: &Obj) -> ! {
    match made {
        Obj::Inst(i) => raise_object(i),
        _ => unreachable!("an exception"),
    }
}

fn raise_object(i: &Rc<Instance>) -> ! {
    reraise(error_of(i))
}

/// The error that raising this object is.
fn error_of(i: &Rc<Instance>) -> SympyError {
    note_raised(i);
    let message = match i.args().first() {
        Some(Obj::Str(s)) => s.to_string(),
        _ => String::new(),
    };
    let class = i.class();
    let kind = match &class {
        c if let Some(kind) = exception_class(c) => kind,
        c if is_catch_all(c) => ErrorKind::OfPython("Exception"),
        Obj::Entry(e) if e.target == "builtins.GeneratorExit" => GENERATOR_EXIT,
        Obj::Run(p) if let Some(c) = p.class() => {
            if !is_exception(&class) {
                type_error("exceptions must derive from BaseException");
            }
            ErrorKind::OfPython(crate::py::intern(&c.name))
        }
        _ => not_ported("raising an exception of this class"),
    };
    let error = SympyError { kind, message };
    RAISED.set(Some((error.clone(), i.clone())));
    error
}

pub(in crate::parsing) fn is_exception(class: &Obj) -> bool {
    match class {
        Obj::Entry(e) => {
            matches!(e.target, "builtins.Exception" | "builtins.BaseException")
                || exception_class(class).is_some()
        }
        Obj::Run(p) => (p.class()).is_some_and(|c| c.bases.iter().any(is_exception)),
        _ => false,
    }
}

/// `issubclass(a, b)` where `a` is the class of an exception.
fn derives_from(a: &Obj, b: &Obj) -> bool {
    match a {
        a if classes::same_class(a, b) => true,
        Obj::Run(p) => (p.class()).is_some_and(|c| c.bases.iter().any(|a| derives_from(a, b))),
        a => exception_class(a).is_some_and(|kind| is_caught_kind(kind, b)),
    }
}

/// The key whose `repr` is this text, if it is a plain text or number.
fn plain_key(text: &str) -> Option<Obj> {
    let plain = |s: &&str| !s.contains(['\'', '\\']);
    let key = (text.strip_prefix('\''))
        .and_then(|t| t.strip_suffix('\''))
        .filter(plain);
    match key {
        Some(key) => Some(Obj::str(key)),
        None => text.parse().ok().map(Obj::Int),
    }
}

/// The same for code that handles it, and whether its text is its message as
/// it is.
fn exception_object(e: &SympyError) -> Rc<Instance> {
    if e.kind == ErrorKind::KeyError
        && raised(e).is_none()
        && let Some(key) = plain_key(&e.message)
    {
        return Instance::new("builtins.KeyError", Obj::tuple(vec![key]), vec![]);
    }
    let object = error_object(e);
    let by_code = RAISED_TEXT.take().is_some_and(|s| s == e.message);
    let exact = match e.kind {
        // (the message of one that rsympy raises is the repr already)
        ErrorKind::KeyError => !by_code && raised(e).is_none(),
        kind => by_code || kind == ErrorKind::PrintMethodNotImplementedError,
    };
    if exact {
        object.set(EXACT, Obj::Bool(true));
    }
    object
}

/// `raises(expectedException, code)`.
pub(super) fn raises(expected: &Obj, code: &Obj) -> Obj {
    if matches!(code, Obj::Str(_)) {
        type_error("'raises(xxx, \"code\")' has been phased out");
    }
    if !code.callable() {
        type_error("raises() expects a callable for the 2nd argument.");
    }
    match catch(|| eval::call(code, vec![], vec![])) {
        Ok(_) => raise(ErrorKind::Failed, "DID NOT RAISE"),
        Err(e) if is_caught(&e, expected) => Obj::Inst(Instance::new(
            super::objects::EXCEPTION_INFO,
            Obj::None,
            vec![("value", Obj::Inst(exception_object(&e)))],
        )),
        Err(e) => reraise(e),
    }
}

/// `except class:`.
fn is_caught(e: &SympyError, class: &Obj) -> bool {
    if let Obj::Tuple(t) = class {
        return t.iter().any(|c| is_caught(e, c));
    }
    if matches!(class, Obj::Str(_) | Obj::Int(_)) {
        type_error("catching classes that do not inherit from BaseException is not allowed");
    }
    if let ErrorKind::OfPython(_) = e.kind {
        let class_of_it = raised(e).expect("it is kept").class();
        let all = match class {
            Obj::Entry(c) if e.kind == GENERATOR_EXIT => c.target == "builtins.BaseException",
            _ => is_catch_all(class),
        };
        return all || derives_from(&class_of_it, class);
    }
    is_caught_kind(e.kind, class)
}

fn is_catch_all(class: &Obj) -> bool {
    matches!(class, Obj::Entry(c)
        if matches!(c.target, "builtins.Exception" | "builtins.BaseException"))
}

fn is_caught_kind(raised: ErrorKind, class: &Obj) -> bool {
    if is_catch_all(class) {
        return true;
    }
    if matches!(class, Obj::Entry(c) if c.target == "builtins.Warning") {
        return warns::is_warning(raised.python_name());
    }
    if let Obj::Entry(c) = class
        && matches!(
            c.target,
            "builtins.LookupError" | "builtins.ArithmeticError"
        )
    {
        return match c.name {
            "LookupError" => matches!(raised, ErrorKind::KeyError | ErrorKind::IndexError),
            _ => matches!(
                raised,
                ErrorKind::ZeroDivisionError | ErrorKind::OverflowError
            ),
        };
    }
    match exception_class(class) {
        Some(kind) => raised.is_subclass_of(kind),
        // (no error of SymPy's is of a class that Python code defines)
        None if matches!(class, Obj::Run(p) if p.class().is_some()) => false,
        None if !class.is_type() => {
            type_error("catching classes that do not inherit from BaseException is not allowed")
        }
        None => not_ported("except with this class"),
    }
}

// ---------------------------------------------------------------------------
// iteration

/// The items of an object, taken one by one: a list that the loop's body
/// changes gives what it then holds.
pub(crate) fn items(o: &Obj) -> Box<dyn Iterator<Item = Obj>> {
    match o {
        Obj::List(l) => {
            let (l, mut i) = (l.clone(), 0);
            Box::new(std::iter::from_fn(move || {
                i += 1;
                l.borrow().get(i - 1).cloned()
            }))
        }
        Obj::Iter(it) => {
            let it = it.clone();
            Box::new(std::iter::from_fn(move || it.next()))
        }
        Obj::PyRange(a, b, c) => {
            Box::new(super::pyobj::py_range(*a, *b, *c).map(|i| Obj::Int(Int::from(i))))
        }
        Obj::Expr(e) if super::routes_sets::gives_items(e) => {
            Box::new(super::routes_sets::iterate(e))
        }
        Obj::Expr(e) if e.is_a(crate::generated::Tag::SeriesBase) => {
            Box::new(crate::series::series_class::terms(e).map(Obj::Expr))
        }
        Obj::Expr(e) if e.is_cls(ClassId::RecursiveSeq) => {
            let (e, mut at) = (e.clone(), e.arg(4).clone());
            Box::new(std::iter::from_fn(move || {
                let v = crate::series::sequences::coeff(&e, &at);
                at = crate::ops::add(&at, &crate::numbers::s::one());
                Some(Obj::Expr(v))
            }))
        }
        Obj::Inst(_) if let Some(it) = classes::iterator(o) => {
            Box::new(std::iter::from_fn(move || it.next()))
        }
        o => Box::new(dispatch::iterate(o).into_iter()),
    }
}

/// Calls `f` with the items of `o` for as long as it says so.
fn each(o: &Obj, mut f: impl FnMut(Obj) -> bool) {
    for x in items(o) {
        if !f(x) {
            return;
        }
    }
}

struct Comprehension {
    scope: Rc<Scope>,
    generators: Vec<N>,
    /// What the `for`s go through, down to the innermost that runs.
    running: Vec<Box<dyn Iterator<Item = Obj>>>,
}

impl Iterator for Comprehension {
    type Item = Code;

    fn next(&mut self) -> Option<Code> {
        while let Some(it) = self.running.last_mut() {
            rsympy_num::limit::tick();
            let Some(x) = it.next() else {
                self.running.pop();
                continue;
            };
            let level = self.running.len();
            let g = self.generators[level - 1].borrow();
            // each round has names of its own for the functions made in it?
            // No: Python's comprehension has one scope for all rounds.
            let mut code = Code(self.scope.clone());
            code.assign(g.node_at(0, "target"), x);
            let mut ifs = g.at(2, "ifs").list().iter().filter_map(V::node);
            if !ifs.all(|c| code.eval(c).truthy()) {
                continue;
            }
            match self.generators.get(level) {
                None => return Some(code),
                Some(inner) => {
                    let over = code.eval(&inner.borrow().child("iter"));
                    self.running.push(items(&over));
                }
            }
        }
        None
    }
}

/// Arguments for a function of the namespace.
fn arguments(name: &str, pos: Vec<Obj>) -> Args {
    let mut a = Args::new(pos, vec![]);
    a.name = name.to_string();
    a
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// How many scopes are left of a session that runs this, after the reset.
    fn left(source: &str) -> usize {
        crate::ctx::reset();
        let mut session = Session::default();
        session.run(source).expect("no error");
        let made: Vec<_> = CAUGHT.with_borrow(Clone::clone);
        assert!(!made.is_empty(), "{source}");
        // (while the session runs, a reset takes nothing from it)
        crate::ctx::reset();
        assert!(session.run("f").is_ok(), "{source}");
        drop(session);
        crate::ctx::reset();
        made.iter().filter(|s| s.strong_count() > 0).count()
    }

    pub(crate) fn circles_end_with_their_session() {
        for source in [
            "def f(x):\n    return f(x - 1) if x else 0\nf(3)",
            "f = lambda x: x",
            "class f:\n    def g(self):\n        return f\nf().g()",
            "def h():\n    def g():\n        return g\n    return g\nf = h()",
            "def h():\n    yield 1\n    yield f\nf = h()\nnext(f)",
            "def f():\n    pass\ng = globals()",
        ] {
            assert_eq!(left(source), 0, "{source}");
        }
    }
}
