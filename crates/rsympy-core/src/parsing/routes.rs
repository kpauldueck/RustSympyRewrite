//! SymPy's functions, methods and attributes by name: which rsympy
//! function each one is, and how Python's arguments bind to it.
//!
//! [`super::calls`] and [`super::eval`] hold what `parse_expr`'s own
//! grammar needs; this module adds every other ported function, so that
//! `parse_expr("expand_log(log(x*y))")` and the replay of SymPy's tests
//! ([`super::dispatch`]) reach it. A keyword or an argument type a route
//! does not know raises `NotPortedYet`. To connect a newly ported function,
//! add it to [`call_function`], or to [`METHODS`] and [`call_method`], or
//! to [`attribute`].

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;

use crate::basic::{self, Pattern};
use crate::compare;
use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand;
use crate::expr::Expr;
use crate::exprtools;
use crate::functions;
use crate::generated::{CLASSES, ClassId as C, Flag, Tag};
use crate::logic::boolalg;
use crate::matching::{Repl, ReplaceOptions, ReplaceQuery, ReplaceValue};
use crate::numbers::{self, s};
use crate::printing::latex::{LatexSettings, latex_obj};
use crate::printing::repr::{ReprSettings, srepr_obj};
use crate::printing::str::{FullPrec, StrSettings, sstr_obj, sstrrepr};
use crate::printing::{obj_from_py, precedence};
use crate::py::PyDict;
use crate::relational;
use crate::rounding;
use crate::simplify;
use crate::simptools;
use crate::symbol;
use crate::traversal::{self, Keys};

use super::calls;
use super::dispatch;
use super::eval::{
    self, Args, Num, basic_class, index, is_plain, num, py_eq, sympify, sympify_expr,
    sympify_strict, type_error, type_name,
};
use super::instance::ObjClass;
use super::namespace::{NsEntry, NsKind};
use super::polyobj;
use super::protocol;
use super::pyobj::Obj;
use super::routes_gaps;

/// One area's routes: the methods it has, its functions by module path, and
/// how it answers a method or an attribute.
type Area = (
    &'static [&'static str],
    fn(&str, Args) -> Result<Obj, Args>,
    fn(&Expr, &str, Args) -> Obj,
    fn(&Expr, &str) -> Option<Obj>,
);

macro_rules! areas {
    ($($name:ident)*) => {
        &[$((
            super::$name::METHODS,
            super::$name::call_function,
            super::$name::call_method,
            super::$name::attribute,
        )),*]
    };
}

/// The areas with a route file of that shape, asked in this order.
pub(super) const AREAS: &[Area] = areas! {
    routes_trig
    routes_powrad
    routes_cse
    routes_simp
    routes_series
    routes_limits
    routes_sequences
    routes_calculus
    routes_hooks
    routes_sets
};

pub(crate) fn expr(e: Expr) -> Obj {
    Obj::Expr(e)
}

pub(crate) fn fuzzy(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

pub(crate) fn exprs(v: Vec<Expr>) -> Vec<Obj> {
    v.into_iter().map(Obj::Expr).collect()
}

pub(crate) fn pair(a: Expr, b: Expr) -> Obj {
    Obj::tuple(vec![expr(a), expr(b)])
}

pub(crate) fn dict<K>(d: impl Iterator<Item = (K, Obj)>, key: impl Fn(K) -> Obj) -> Obj {
    Obj::Dict(Rc::new(RefCell::new(d.map(|(k, v)| (key(k), v)).collect())))
}

/// A flag parameter with its default.
pub(crate) fn flag(o: Option<Obj>, default: bool) -> bool {
    o.map_or(default, |v| v.truthy())
}

pub(crate) fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

/// The `ValueError` of `as_int(o)`.
pub(super) fn not_an_integer(o: &Obj) -> ! {
    let text = super::pyrun::text(o, "str");
    raise(ErrorKind::ValueError, format!("{text} is not an integer"))
}

/// `as_int(n)`.
pub(crate) fn as_int(o: &Obj) -> Int {
    let bad = || -> ! { not_an_integer(o) };
    match o {
        Obj::Bool(_) => bad(),
        Obj::Expr(e) if !is_plain(e) => not_ported(format!("as_int of a {}", e.class_name())),
        o => index(o).unwrap_or_else(|| bad()),
    }
}

pub(crate) fn small(o: &Obj, what: &str) -> i64 {
    match index(o).and_then(|i| i.as_i64()) {
        Some(i) if i.unsigned_abs() < 1 << 31 => i,
        _ => not_ported(format!("{what} of this type or size")),
    }
}

pub(crate) fn string(o: &Obj, what: &str) -> String {
    match o {
        Obj::Str(t) => t.to_string(),
        _ => not_ported(format!("{what} that is no string")),
    }
}

/// A SymPy object as it is; a Python number converted. (For the functions
/// that sympify their argument.)
pub(crate) fn sympified(o: Option<Obj>) -> Expr {
    sympify_expr(&o.expect("required"))
}

/// A SymPy object, for a function that calls its methods without
/// sympifying it first.
pub(crate) fn basic(o: Option<Obj>, what: &str) -> Expr {
    match o.expect("required") {
        Obj::Expr(e) => e,
        o => not_ported(format!("{what} of a {}", type_name(&o))),
    }
}

/// The items of a list, tuple or set of SymPy objects.
pub(crate) fn expr_items(o: &Obj, what: &str) -> Vec<Expr> {
    let items: Vec<Obj> = match o {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => return e.args().to_vec(),
        _ => not_ported(format!("{what} with a {}", type_name(o))),
    };
    items.iter().map(sympify_expr).collect()
}

// ---------------------------------------------------------------------------
// classes

static TAGS: [(&str, Tag); 31] = [
    (
        "sympy.matrices.expressions.matexpr.MatrixExpr",
        Tag::MatrixExpr,
    ),
    ("sympy.core.basic.Basic", Tag::Basic),
    ("sympy.core.basic.Atom", Tag::Atom),
    ("sympy.core.expr.Expr", Tag::Expr),
    ("sympy.core.expr.AtomicExpr", Tag::AtomicExpr),
    ("sympy.core.numbers.Number", Tag::Number),
    ("sympy.core.numbers.Rational", Tag::Rational),
    ("sympy.core.numbers.Integer", Tag::Integer),
    ("sympy.core.numbers.NumberSymbol", Tag::NumberSymbol),
    ("sympy.core.symbol.Symbol", Tag::Symbol),
    ("sympy.core.operations.AssocOp", Tag::AssocOp),
    ("sympy.core.function.Application", Tag::Application),
    ("sympy.core.function.Function", Tag::Function),
    ("sympy.core.function.AppliedUndef", Tag::AppliedUndef),
    (
        "sympy.functions.elementary.exponential.ExpBase",
        Tag::ExpBase,
    ),
    (
        "sympy.functions.elementary.trigonometric.TrigonometricFunction",
        Tag::TrigonometricFunction,
    ),
    (
        "sympy.functions.elementary.trigonometric.InverseTrigonometricFunction",
        Tag::InverseTrigonometricFunction,
    ),
    (
        "sympy.functions.elementary.hyperbolic.HyperbolicFunction",
        Tag::HyperbolicFunction,
    ),
    (
        "sympy.functions.elementary.miscellaneous.MinMaxBase",
        Tag::MinMaxBase,
    ),
    ("sympy.core.operations.LatticeOp", Tag::LatticeOp),
    ("sympy.logic.boolalg.Boolean", Tag::Boolean),
    ("sympy.logic.boolalg.BooleanAtom", Tag::BooleanAtom),
    ("sympy.core.relational.Relational", Tag::Relational),
    ("sympy.sets.sets.Set", Tag::Set),
    (
        "sympy.concrete.expr_with_limits.ExprWithLimits",
        Tag::ExprWithLimits,
    ),
    (
        "sympy.functions.elementary.integers.RoundFunction",
        Tag::RoundFunction,
    ),
    (
        "sympy.functions.combinatorial.factorials.CombinatorialFunction",
        Tag::CombinatorialFunction,
    ),
    (
        "sympy.functions.elementary.trigonometric.ReciprocalTrigonometricFunction",
        Tag::ReciprocalTrigonometricFunction,
    ),
    ("sympy.logic.boolalg.BooleanFunction", Tag::BooleanFunction),
    ("sympy.series.sequences.SeqBase", Tag::SeqBase),
    ("sympy.series.series_class.SeriesBase", Tag::SeriesBase),
];

/// The class as `has`, `atoms`, `isinstance` and the like take it.
pub(super) fn class_pattern(e: &NsEntry) -> Pattern {
    if let Some((_, t)) = TAGS.iter().find(|(n, _)| *n == e.target) {
        return Pattern::Tag(*t);
    }
    match basic_class(e) {
        Some(c) => Pattern::Class(c),
        // (nothing in an expression is an object of these)
        None if [
            "builtins.str",
            "builtins.int",
            "builtins.float",
            super::core::mpnum::MPF,
        ]
        .contains(&e.target) =>
        {
            Pattern::Never
        }
        // (the only class that derives from it)
        None if e.target == "sympy.polys.rootoftools.RootOf" => Pattern::Class(C::ComplexRootOf),
        None => not_ported(format!("the class {}", e.target)),
    }
}

/// An argument of `has`, `atoms`, `find`, ...
pub(crate) fn pattern(o: &Obj) -> Pattern {
    match o {
        Obj::Entry(e) if e.kind == NsKind::Type => class_pattern(e),
        Obj::UndefFunction(f) => Pattern::Undef(f.clone()),
        Obj::Run(p) if p.class().is_some() => python_pattern(o),
        o => match sympify(o) {
            Obj::Expr(e) => Pattern::Expr(e),
            o => not_ported(format!("a {} as a pattern", type_name(&o))),
        },
    }
}

thread_local! {
    /// The classes of Python code that were patterns, which their numbers name.
    static PYTHON_CLASSES: std::cell::RefCell<Vec<Obj>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Forgets them, when a session ends.
pub(crate) fn forget_patterns() {
    let classes = PYTHON_CLASSES.take();
    drop(classes);
}

/// A class of Python code as a pattern.
fn python_pattern(class: &Obj) -> Pattern {
    let id = PYTHON_CLASSES.with_borrow_mut(|v| {
        v.iter()
            .position(|c| eval::is_same_object(c, class))
            .unwrap_or_else(|| {
                v.push(class.clone());
                v.len() - 1
            })
    });
    Pattern::Python(crate::basic::PythonClass {
        id: id as u64,
        isinstance: |id, e| {
            let class = PYTHON_CLASSES.with_borrow(|v| v.get(id as usize).cloned());
            class.is_some_and(|c| isinstance(&expr(e.clone()), &c))
        },
    })
}

/// A Python function such as `sqrt`: `_sympify` refuses it, and no expression
/// is equal to it.
pub(crate) fn is_function_object(o: &Obj) -> bool {
    matches!(o, Obj::Entry(e) if e.kind == NsKind::Callable)
}

/// `type(e)`.
pub(crate) fn class_of(e: &Expr) -> Obj {
    if let Some(f) = e.undef_data() {
        return Obj::UndefFunction(f.clone());
    }
    class_named(e.cls())
}

/// The class `cls` as an object.
pub(crate) fn class_named(cls: C) -> Obj {
    let name = CLASSES[cls as usize].name;
    match super::namespace::default_global(name) {
        Some(entry) if basic_class(entry) == Some(cls) => Obj::Entry(entry),
        _ if name == "Permutation" || name == "AppliedPermutation" => {
            let path = format!("sympy.combinatorics.permutations.{name}");
            super::dispatch::object(&path, true)
        }
        _ => dispatch::hidden_class(name).unwrap_or_else(|| match CLASSES[cls as usize].path {
            "" => not_ported(format!("the class {name} as an object")),
            path => dispatch::object(path, true),
        }),
    }
}

/// `isinstance(o, numbers.<name>)`, where SymPy registers its numbers.
fn number_abc(o: &Obj, target: &str) -> Option<bool> {
    // the narrowest of the abstract classes, which contain one another
    let order = ["Integral", "Rational", "Real", "Complex", "Number"];
    let wanted = order
        .iter()
        .position(|n| target.strip_prefix("numbers.") == Some(n))?;
    let of = match o {
        Obj::Int(_) | Obj::Bool(_) => 0,
        Obj::Float(_) => 2,
        Obj::Complex(..) => 3,
        Obj::Expr(e) if e.is_Integer() => 0,
        Obj::Expr(e) if e.is_Rational() => 1,
        Obj::Expr(e) if e.is_cls(C::Float) => 2,
        Obj::Expr(e) if e.is_Number() => 4,
        Obj::Expr(_) | Obj::Str(_) | Obj::None | Obj::Tuple(_) | Obj::List(_) | Obj::Dict(_) => {
            return Some(false);
        }
        _ => return None,
    };
    Some(of <= wanted)
}

/// `isinstance(o, class)`.
pub(crate) fn isinstance(o: &Obj, class: &Obj) -> bool {
    if let Obj::Tuple(classes) = class {
        return classes.iter().any(|c| isinstance(o, c));
    }
    if super::numpy::on()
        && let Obj::Entry(e) = class
        && let Some(v) = super::numpy::isinstance(o, e.target)
    {
        return v;
    }
    if let Some(v) = super::pyrun::isinstance(o, class) {
        return v;
    }
    let e = match class {
        Obj::Entry(e) if e.target == "types.BuiltinFunctionType" => {
            return match o {
                Obj::Entry(f) if f.target.starts_with("builtins.") || f.target == "_io.open" => {
                    f.kind == NsKind::Callable
                }
                Obj::Entry(f) if matches!(f.kind, NsKind::Other | NsKind::Type) => false,
                Obj::Entry(f) if f.target.starts_with("object:") => false,
                Obj::Int(_) | Obj::Str(_) | Obj::Bool(_) | Obj::None | Obj::Expr(_) => false,
                Obj::Lambda(_) | Obj::Ellipsis => false,
                o => not_ported(format!(
                    "isinstance of {o:?} with types.BuiltinFunctionType"
                )),
            };
        }
        Obj::UndefFunction(f) => {
            return matches!(o, Obj::Expr(e) if Pattern::Undef(f.clone()).isinstance(e));
        }
        Obj::Entry(e) if e.kind == NsKind::Type => e,
        Obj::Entry(e) if e.target == "mpmath.matrix" => {
            return matches!(o, Obj::Inst(i) if i.path() == super::objects::MPMATRIX);
        }
        Obj::Entry(_) => not_ported("isinstance with a class of this kind"),
        _ => type_error("isinstance() arg 2 must be a type, a tuple of types, or a union"),
    };
    if let Some(v) = number_abc(o, e.target)
        .or_else(|| super::matobj::isinstance(o, e))
        .or_else(|| super::routes_puiseux::isinstance(o, e.target))
        .or_else(|| super::domainmatrix::isinstance(o, e.target))
        .or_else(|| super::numberfields::isinstance(o, e.target))
        .or_else(|| super::routes_matrices::kind_isinstance(o, e.target))
    {
        return v;
    }
    if let Obj::Inst(i) = o
        && super::pyrun::is_plain_exception(i.path())
    {
        return error_derives(i.path(), e.target).unwrap_or(false);
    }
    if let Some(name) = e.target.strip_prefix("builtins.") {
        return match (name, o) {
            ("object", _) => true,
            ("int", Obj::Int(_) | Obj::Bool(_)) => true,
            ("type", o) => o.is_type(),
            (_, Obj::Entry(e)) if e.kind == NsKind::Other => {
                not_ported(format!("isinstance of {}", e.target))
            }
            (_, Obj::Expr(_)) => false,
            (_, Obj::Inst(i)) => {
                let error = super::pyrun::exception_subclass(&i.class(), class);
                error.unwrap_or_else(|| i.is_instance(e.target))
            }
            (name, o) => type_name(o) == name,
        };
    }
    if e.target == "collections.abc.Iterable" {
        return match o {
            Obj::Str(_)
            | Obj::List(_)
            | Obj::Tuple(_)
            | Obj::Dict(_)
            | Obj::Set(_)
            | Obj::FrozenSet(_)
            | Obj::PyRange(..) => true,
            Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) | Obj::Bool(_) | Obj::None => false,
            // (they have no __iter__)
            Obj::Matrix(_) => false,
            o => super::members::hasattr(o, "__iter__")
                .unwrap_or_else(|| not_ported("isinstance with collections.abc.Iterable")),
        };
    }
    match o {
        Obj::Expr(x) if e.target == "sympy.core.relational._Inequality" => {
            super::routes_misc::is_inequality(x)
        }
        Obj::Expr(x) if polyobj::is_poly(x) && e.target.starts_with("sympy.polys.") => {
            super::routes_polys::isinstance(o, e.target).expect("known for a Poly")
        }
        Obj::Expr(x) if e.target.starts_with("sympy.") => x.is_instance(e.target),
        Obj::Inst(i) if !matches!(i.class, ObjClass::Named(_)) => i.is_instance(e.target),
        Obj::Expr(_) if super::instance::class_row(e.target).is_some() => false,
        Obj::Expr(x) => class_pattern(e).isinstance(x),
        Obj::Inst(i) if i.is(e.target) => true,
        Obj::Entry(_) | Obj::UndefFunction(_) => {
            // (a class is an instance of its metaclass)
            let function = matches!(o, Obj::UndefFunction(_))
                || matches!(o, Obj::Entry(f) if class_mro(f.target)
                    .is_some_and(|m| m.contains("sympy.core.function.Application")));
            if e.target == "sympy.core.function.FunctionClass" {
                function
            } else if e.target == "sympy.core.function.UndefinedFunction" {
                matches!(o, Obj::UndefFunction(_))
            } else if let Some(base) = match e.target {
                "sympy.core.kind.KindMeta" => Some("sympy.core.kind.Kind"),
                "sympy.polys.polyoptions.OptionType" => Some("sympy.polys.polyoptions.Option"),
                "sympy.assumptions.assume.PredicateMeta" => {
                    Some("sympy.assumptions.assume.Predicate")
                }
                // (with_metaclass(ExpMeta) of exp alone)
                "sympy.functions.elementary.exponential.ExpMeta" => {
                    Some("sympy.functions.elementary.exponential.exp")
                }
                _ => None,
            } {
                let Obj::Entry(f) = o else { return false };
                f.target == base
                    || class_mro(f.target).is_some_and(|m| m.contains(base))
                    || super::members::inherits(f.target, base)
            } else if TAGS.iter().any(|(n, _)| *n == e.target) || basic_class(e).is_some() {
                false
            } else if let Obj::Entry(f) = o
                && let Some(v) = super::members::made_by(f.target, e.target)
            {
                v
            } else {
                not_ported(format!("isinstance of a class and {}", e.target))
            }
        }
        Obj::Inst(i) if let Some(v) = error_derives(i.path(), e.target) => v,
        // (mpmath's numbers are none of SymPy's)
        Obj::Inst(i) if e.target.starts_with("sympy.") && super::core::mpnum::is_number(i) => false,
        Obj::Inst(i) if e.target.starts_with("sympy.") => {
            let basic = e.target == "sympy.core.basic.Basic";
            if !(i.is(e.target) || basic) {
                not_ported(format!(
                    "isinstance of a {} and {}",
                    i.class_name(),
                    e.target
                ));
            }
            !basic || super::instance::is_basic(i)
        }
        Obj::Elem(x) if e.target == "sympy.external.pythonmpq.PythonMPQ" => x.0.is_qq(),
        o if e.target == super::core::mpnum::MPF => {
            // (those of `RR` are of a class of their own)
            !matches!(o, Obj::Elem(_)) && type_name(o) == "mpf"
        }
        o if polyobj::is_ours(o) => super::routes_polys::isinstance(o, e.target)
            // (none is Basic)
            .or_else(|| crate::testing::class_by_path(e.target).map(|_| false))
            .unwrap_or_else(|| not_ported(format!("isinstance with {}", e.target))),
        o if e.target == super::core::mpiv::CLASS => super::core::mpiv::text(o).is_some(),
        Obj::Py(p) if let Some(v) = super::members::derives(p.class(), e.target) => v,
        // A Python value is no instance of a SymPy class.
        _ if e.target.starts_with("sympy.") => false,
        o if e.target == "collections.abc.Callable" => o.callable(),
        _ => not_ported(format!("isinstance with {}", e.target)),
    }
}

/// `cls.__mro__` without `object`, for a class of either class table.
pub(super) fn class_mro(path: &str) -> Option<crate::names::Names> {
    if let Some(row) = super::instance::class_row(path) {
        return Some(crate::names::Names::Plain(row.mro));
    }
    crate::testing::class_by_path(path).map(|c| CLASSES[c as usize].mro())
}

/// `issubclass(a, b)` for two exceptions of Python's or SymPy's.
fn error_derives(a: &str, b: &str) -> Option<bool> {
    let kind = |path: &str| ErrorKind::from_python_name(path.rsplit('.').next()?);
    let raised = kind(a)?;
    Some(match b {
        "builtins.object" | "builtins.BaseException" | "builtins.Exception" => true,
        "builtins.Warning" => a.ends_with("Warning"),
        b => raised.is_subclass_of(kind(b)?),
    })
}

/// `issubclass(cls, class)`.
pub(super) fn issubclass(cls: &Obj, class: &Obj) -> bool {
    if let Obj::Tuple(classes) = class {
        return classes.iter().any(|c| issubclass(cls, c));
    }
    match (cls, class) {
        (Obj::Entry(a), Obj::Entry(b)) if a.kind == NsKind::Type && b.kind == NsKind::Type => {
            match class_mro(a.target) {
                Some(mro) => b.target == "builtins.object" || mro.contains(b.target),
                None => match a.target {
                    "sympy.core.function.BadSignatureError"
                    | "sympy.core.function.BadArgumentsError" => {
                        [a.target, "builtins.TypeError", "builtins.Exception"].contains(&b.target)
                    }
                    "sympy.tensor.tensor.TensorType" => {
                        [
                            "sympy.core.basic.Basic",
                            "sympy.printing.defaults.Printable",
                        ]
                        .contains(&b.target)
                            || [a.target, "builtins.object"].contains(&b.target)
                    }
                    // (exceptions and warnings)
                    a if let Some(answer) = error_derives(a, b.target) => answer,
                    a if a.starts_with("builtins.") && b.target.starts_with("numpy.") => false,
                    _ if let Some(v) = super::pyrun::exception_subclass(cls, class) => v,
                    _ => super::members::derives(a.target, b.target)
                        .unwrap_or_else(|| not_ported(format!("issubclass of {}", a.target))),
                },
            }
        }
        // (a class that runs from SymPy's source)
        (_, Obj::Run(_)) | (Obj::Run(_), _) => super::pyrun::issubclass(cls, class),
        _ => not_ported("issubclass with these arguments"),
    }
}

// ---------------------------------------------------------------------------
// functions

/// The settings of `sstr` and `sstrrepr`.
pub(crate) fn str_settings(args: &mut Args) -> StrSettings {
    let mut st = StrSettings::default();
    for (k, v) in std::mem::take(&mut args.kw) {
        match (k.as_str(), &v) {
            ("order", Obj::None) => st.order = None,
            ("order", Obj::Str(t)) => st.order = Some(t.to_string()),
            ("full_prec", Obj::Bool(b)) => {
                st.full_prec = if *b { FullPrec::True } else { FullPrec::False }
            }
            ("full_prec", Obj::Str(t)) if &**t == "auto" => st.full_prec = FullPrec::Auto,
            ("sympy_integers", v) => st.sympy_integers = v.truthy(),
            ("abbrev", v) => st.abbrev = v.truthy(),
            ("perm_cyclic", v) => st.perm_cyclic = v.truthy(),
            ("min", v) => st.min = fixed(v, "min"),
            ("max", v) => st.max = fixed(v, "max"),
            ("dps", v) => st.dps = fixed(v, "dps"),
            ("order" | "full_prec" | "symbols", _) => not_ported(format!("sstr with this {k}")),
            _ => type_error(format!("Unknown setting '{k}'.")),
        }
    }
    st
}

/// The `min` and `max` settings.
fn fixed(v: &Obj, what: &str) -> Option<i64> {
    match v {
        Obj::None => None,
        v => match index(v).and_then(|i| i.as_i64()) {
            Some(i) => Some(i),
            None => not_ported(format!("printing with this {what}")),
        },
    }
}

/// `LatexPrinter(settings)`.
pub fn latex_printer(options: Vec<(String, Obj)>) -> crate::printing::latex::LatexPrinter {
    let mut args = Args::new(vec![], options);
    super::printers::add_globals("LatexPrinter", &mut args);
    crate::printing::latex::LatexPrinter::new(latex_settings(&mut args))
}

pub(crate) fn latex_settings(args: &mut Args) -> LatexSettings {
    let mut st = LatexSettings::default();
    let text = |k: &str, v: &Obj| string(v, &format!("latex with a {k}"));
    let opt = |k: &str, v: &Obj| (!matches!(v, Obj::None)).then(|| text(k, v));
    for (k, v) in std::mem::take(&mut args.kw) {
        let k = k.as_str();
        match k {
            "fold_frac_powers" => st.fold_frac_powers = v.truthy(),
            "fold_func_brackets" => st.fold_func_brackets = v.truthy(),
            "fold_short_frac" => {
                st.fold_short_frac = (!matches!(v, Obj::None)).then(|| v.truthy());
            }
            "itex" => st.itex = v.truthy(),
            "ln_notation" => st.ln_notation = v.truthy(),
            "root_notation" => st.root_notation = v.truthy(),
            "gothic_re_im" => st.gothic_re_im = v.truthy(),
            "parenthesize_super" => st.parenthesize_super = v.truthy(),
            "perm_cyclic" => st.perm_cyclic = v.truthy(),
            "disable_split_super_sub" => st.disable_split_super_sub = v.truthy(),
            "mul_symbol" => st.mul_symbol = opt(k, &v),
            "inv_trig_style" => st.inv_trig_style = text(k, &v),
            "mode" => st.mode = text(k, &v),
            "order" => st.order = opt(k, &v),
            "imaginary_unit" => st.imaginary_unit = opt(k, &v),
            "decimal_separator" => st.decimal_separator = text(k, &v),
            "diff_operator" => st.diff_operator = opt(k, &v),
            "adjoint_style" => st.adjoint_style = text(k, &v),
            "mat_symbol_style" => st.mat_symbol_style = text(k, &v),
            "long_frac_ratio" if matches!(v, Obj::None) => st.long_frac_ratio = None,
            "long_frac_ratio" => match num(&v) {
                Some(Num::I(i)) => st.long_frac_ratio = i.to_f64(),
                Some(Num::F(x)) => st.long_frac_ratio = Some(x),
                None if let Obj::Expr(e) = &v
                    && e.is_Integer() =>
                {
                    st.long_frac_ratio = e.p().to_f64();
                }
                _ => not_ported("latex with this long_frac_ratio"),
            },
            "symbol_names" => {
                let Obj::Dict(d) = &v else {
                    not_ported("latex with these symbol_names")
                };
                st.symbol_names = PyDict::new();
                for (e, name) in d.borrow().iter() {
                    let Obj::Expr(e) = e else {
                        not_ported("latex with these symbol_names")
                    };
                    st.symbol_names.insert(e.clone(), text(k, name));
                }
            }
            "full_prec" => {
                st.full_prec = match &v {
                    Obj::Str(t) if &**t == "auto" => FullPrec::Auto,
                    v if v.truthy() => FullPrec::True,
                    _ => FullPrec::False,
                }
            }
            "min" => st.min = fixed(&v, k),
            "max" => st.max = fixed(&v, k),
            "mat_delim" if !v.truthy() => st.mat_delim = String::new(),
            "mat_delim" => st.mat_delim = text(k, &v),
            "mat_str" => st.mat_str = opt(k, &v),
            _ => type_error(format!("Unknown setting '{k}'.")),
        }
    }
    st
}

/// The one positional argument of a printing function.
pub(crate) fn printed(args: &Args) -> crate::printing::Obj {
    match args.pos.as_slice() {
        [o] => obj_from_py(o),
        _ => type_error(format!("{}() takes one argument", args.name)),
    }
}

/// `powsimp`, `expand_mul` and the like for one expression, or for the
/// containers SymPy maps them over.
pub(super) fn relation(name: &str, mut args: Args) -> Obj {
    let [a, b, assumptions] = args.bind(["lhs", "rhs", "assumptions"], 2);
    let assumptions = given(assumptions).map(|a| sympified(Some(a)));
    let assumptions = assumptions.as_ref();
    let (a, b) = (basic(a, "a comparison"), basic(b, "a comparison"));
    let ge = |a: &Expr, b: &Expr| relational::is_ge_with(a, b, assumptions);
    // (`n2 >= 0` is no bool)
    let answer = |f: relational::Fuzzy| match f {
        relational::Fuzzy::Sym(e) => expr(e),
        relational::Fuzzy::Py(b) => fuzzy(b),
    };
    fuzzy(match name {
        "is_ge" => return answer(ge(&a, &b)),
        "is_le" => return answer(ge(&b, &a)),
        "is_lt" => ge(&a, &b).fuzzy_not(),
        "is_gt" => ge(&b, &a).fuzzy_not(),
        "is_eq" => relational::is_eq_with(&a, &b, assumptions).known(),
        _ => relational::is_eq_with(&a, &b, assumptions).fuzzy_not(),
    })
}

/// `Basic.is_same(a, b, approx)`: the first pair of numbers decides.
fn is_same_approx(a: &Expr, b: &Expr, approx: &Obj) -> Obj {
    let (pa, pb) = (
        traversal::postorder_traversal(a, Keys::None),
        traversal::postorder_traversal(b, Keys::None),
    );
    for (x, y) in pa.iter().zip(&pb) {
        if x.is_a(Tag::Number) && y.is_a(Tag::Number) {
            let pair = vec![expr(x.clone()), expr(y.clone())];
            return super::eval::call(approx, pair, vec![]);
        }
        if !(x == y && x.cls() == y.cls()) {
            return Obj::Bool(false);
        }
    }
    Obj::Bool(pa.len() == pb.len())
}

/// [`no_expression`] for the `lark.Tree` that `parse_latex` gives for an
/// ambiguous text; most functions raise the SympifyError.
fn no_tree(target: &str, repr: String) -> Option<(ErrorKind, String)> {
    let name = match target {
        "sympy.solvers.inequalities.solve_univariate_inequality" => "xreplace",
        "sympy.calculus.singularities.singularities" => "rewrite",
        "sympy.calculus.util.stationary_points" => "atoms",
        "sympy.calculus.util.maximum"
        | "sympy.calculus.util.minimum"
        | "sympy.calculus.util.periodicity" => "subs",
        "sympy.simplify.radsimp.radsimp" => "func",
        "sympy.solvers.solvers.nsolve" => "is_Relational",
        "sympy.core.evalf.N" | "sympy.solvers.inequalities.reduce_inequalities" => {
            let what = "SympifyError: \"cannot sympify object of type <class 'lark.tree.Tree'>\"";
            return Some((ErrorKind::SympifyError, what.to_string()));
        }
        "sympy.core.numbers.Rational" => {
            return Some((ErrorKind::TypeError, format!("invalid input: {repr}")));
        }
        "sympy.core.numbers.Float" => {
            return Some((
                ErrorKind::TypeError,
                format!("cannot create mpf from {repr}"),
            ));
        }
        _ => return None,
    };
    let what = format!("'Tree' object has no attribute '{name}'");
    Some((ErrorKind::AttributeError, what))
}

/// The error of `sin(cos)`: a function of the elementary ones with a function
/// of SymPy itself as its argument.
fn no_function(target: &str, argument: &NsEntry) -> Option<(ErrorKind, String)> {
    let class = basic_class(argument)?;
    let name = target.strip_prefix("sympy.functions.elementary.")?;
    let name = name.rsplit('.').next()?;
    let function = CLASSES[class as usize].tags >> Tag::Application as u8 & 1 == 1;
    let raises = match name {
        "log" => class != C::Abs,
        "Abs" | "acos" | "acot" | "acoth" | "asin" | "atan" | "atanh" | "ceiling" | "cos"
        | "cosh" | "cot" | "coth" | "csc" | "csch" | "floor" | "sec" | "sech" | "sin" | "sinh"
        | "tan" | "tanh" => true,
        _ => false,
    };
    let what = "bad operand type for unary -: 'FunctionClass'";
    (function && raises).then(|| (ErrorKind::TypeError, what.to_string()))
}

/// The error of a function that asks its first argument for an attribute of
/// expressions, before it is sympified or without that, where this is a
/// Python object that has no such attribute.
fn no_expression(target: &str, args: &Args) -> Option<(ErrorKind, String)> {
    let first = args.pos.first()?;
    if let Obj::Py(o) = first
        && o.class() == super::frontends::lark::TREE
    {
        return no_tree(target, o.repr()?);
    }
    if let Obj::Entry(f) = first {
        return no_function(target, f);
    }
    if !matches!(
        first,
        Obj::Str(_) | Obj::List(_) | Obj::Tuple(_) | Obj::None | Obj::Bool(_)
    ) {
        return None;
    }
    let list = matches!(first, Obj::List(_));
    let text = matches!(first, Obj::Str(_));
    let truthy = |k: &str| args.kw.iter().any(|(n, v)| n == k && v.truthy());
    let name = match target {
        "sympy.simplify.gammasimp.gammasimp" | "sympy.simplify.combsimp.combsimp" => "rewrite",
        "sympy.simplify.radsimp.radsimp" => "func",
        "sympy.calculus.util.periodicity" => "subs",
        // (str has a method of that name, for texts)
        "sympy.core.function.expand_log"
            if args.pos.len() < 4 && !args.kw.iter().any(|(n, _)| n == "factor") =>
        {
            "replace"
        }
        "sympy.simplify.simplify.besselsimp" => "replace",
        "sympy.simplify.powsimp.powdenest" if truthy("force") => "atoms",
        "sympy.simplify.powsimp.powdenest" if list || matches!(first, Obj::None) => "xreplace",
        "sympy.simplify.simplify.nsimplify" if list => "xreplace",
        "sympy.simplify.simplify.separatevars" if list => "free_symbols",
        "sympy.simplify.sqrtdenest.sqrtdenest" if list => "expand",
        "sympy.core.function.expand_func"
        | "sympy.core.function.expand_trig"
        | "sympy.core.function.expand_mul"
        | "sympy.core.function.expand_complex"
        | "sympy.core.function.expand"
            if list =>
        {
            "expand"
        }
        "sympy.functions.elementary.complexes.polarify" if list => "is_polar",
        "sympy.functions.elementary.complexes.unpolarify" if list => "subs",
        "sympy.simplify.radsimp.collect" if list => "is_Add",
        "sympy.simplify.simplify.simplify" if list => "replace",
        "sympy.simplify.ratsimp.ratsimp" if list => "is_Number",
        "sympy.core.evalf.N" if list || matches!(first, Obj::None) => "evalf",
        _ => return None,
    };
    if text && name == "replace" {
        let what = "replace() argument 1 must be str, not function";
        return Some((ErrorKind::TypeError, what.to_string()));
    }
    let class = type_name(first);
    let what = format!("'{class}' object has no attribute '{name}'");
    Some((ErrorKind::AttributeError, what))
}

/// Calls the SymPy function (or class) called `target`; gives the arguments
/// back if there is no route for it.
pub(crate) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("builtins.") {
        return match routes_gaps::function(target, args) {
            Ok(v) => Ok(v),
            Err(args) => call_builtin(name, args),
        };
    }
    args = match super::routes_poly_helpers::call(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    args = match super::routes_helpers::call_function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    if let Some(k) = super::routes_matrices::kind_call(target, &args) {
        return Ok(k);
    }
    if let Some((kind, what)) = no_expression(target, &args) {
        raise(kind, what);
    }
    if target.starts_with("sympy.matrices.") {
        return super::matobj::call_function(target, args)
            .or_else(|args| super::routes_matrices::call_function(target, args))
            .or_else(|args| super::matrix_tools::call_function(target, args));
    }
    let args = match super::routes_array::call_function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    let mut args = match super::matrix_tools::call_function(target, args) {
        Ok(v) => return Ok(v),
        Err(args) => args,
    };
    // f(expr, deep=True)
    let deep = |f: fn(&Expr, bool) -> Expr, mut args: Args| {
        let [e, deep] = args.bind(["expr", "deep"], 1);
        expr(f(&sympified(e), flag(deep, true)))
    };
    // f(expr) for a Boolean
    let form = |f: fn(&Expr) -> bool, mut args: Args| {
        let [e] = args.bind(["expr"], 1);
        Obj::Bool(f(&sympified(e)))
    };
    Ok(match target {
        "sympy.core.numbers.comp" => crate::comp::comp(args),
        "sympy.core.numbers.all_close" => crate::comp::all_close(args),
        // ---------------------------------------------- sympy.core.symbol
        "sympy.core.symbol.symbols" => symbols(args),
        "sympy.core.symbol.var" => {
            let o = symbols(args);
            super::pyrun::inject(&o);
            o
        }
        "sympy.core.function.WildFunction"
            if matches!(
                (args.pos.as_slice(), args.kw.is_empty()),
                ([Obj::Str(_)], true)
            ) =>
        {
            let name = string(&args.pos[0], "a name");
            expr(crate::functions::application::wild_function(&name, None))
        }
        "sympy.core.symbol.Dummy" => {
            let [name, index] = {
                let kw: Vec<_> = args
                    .kw
                    .extract_if(.., |(k, _)| k != "name" && k != "dummy_index")
                    .collect();
                let bound = args.bind(["name", "dummy_index"], 0);
                args.kw = kw;
                bound
            };
            let facts = eval::assumptions(&args.kw);
            let name = match given(name) {
                None => None,
                Some(Obj::Str(n)) => Some(n.to_string()),
                Some(_) => not_ported("a Dummy whose name is no string"),
            };
            expr(match (given(index), name) {
                (None, name) => symbol::dummy_keys(name.as_deref(), None, &facts),
                (Some(i), Some(n)) => {
                    let i = small(&i, "a dummy_index") as u64;
                    symbol::dummy_keys(Some(&n), Some(i), &facts)
                }
                (Some(_), None) => raise(
                    ErrorKind::AssertionError,
                    "If you specify a dummy_index, you must also provide a name",
                ),
            })
        }
        "sympy.core.symbol.Wild" => {
            let mut exclude = args.take("exclude");
            let mut properties = args.take("properties");
            if let [_, given @ ..] = args.pos.as_slice()
                && given.len() <= 2
            {
                let mut given = given.iter().cloned();
                exclude = exclude.or_else(|| given.next());
                properties = properties.or_else(|| given.next());
                args.pos.truncate(1);
            }
            let [Obj::Str(name)] = args.pos.as_slice() else {
                not_ported("Wild with other than a name and keywords");
            };
            let properties = given(properties).map_or_else(Vec::new, |p| {
                dispatch::iterate(&p)
                    .iter()
                    .map(super::pyrun::nodes::property)
                    .collect()
            });
            let exclude = match &exclude {
                None => vec![],
                Some(Obj::List(l)) => l.borrow().iter().map(pattern).collect(),
                Some(Obj::Tuple(t)) => t.iter().map(pattern).collect(),
                Some(_) => not_ported("a Wild with this exclude"),
            };
            let facts = eval::assumptions(&args.kw);
            expr(symbol::wild_keys(name, exclude, properties, &facts))
        }
        "sympy.core.sympify._sympify" => {
            let [a] = args.bind(["a"], 1);
            expr(sympify_strict(&a.expect("required")))
        }
        "sympy.core.expr.unchanged" => {
            let Some((f, rest)) = args.pos.split_first() else {
                type_error("unchanged() missing 1 required positional argument: 'func'");
            };
            args.no_more_keywords();
            let Obj::Expr(made) = dispatch::call(f, rest.to_vec(), vec![]) else {
                not_ported("unchanged with a function that makes no expression");
            };
            let same_class = match f {
                Obj::UndefFunction(u) => made.undef_data() == Some(u),
                Obj::Entry(e) if e.kind == NsKind::Type => match basic_class(e) {
                    Some(c) => made.cls() == c,
                    None => not_ported("unchanged with this class"),
                },
                // made.func is a class, which no function is
                _ => false,
            };
            let made: Vec<Obj> = made.args().iter().cloned().map(Obj::Expr).collect();
            Obj::Bool(
                same_class
                    && made.len() == rest.len()
                    && made.iter().zip(rest).all(|(a, b)| py_eq(a, b)),
            )
        }
        "sympy.core.basic.Basic.is_same" => {
            let [a, b, approx] = args.bind(["a", "b", "approx"], 2);
            let (a, b) = (a.expect("required"), b.expect("required"));
            match (given(approx), a, b) {
                (Some(approx), a, b) => {
                    let (a, b) = (basic(Some(a), "is_same"), basic(Some(b), "is_same"));
                    is_same_approx(&a, &b, &approx)
                }
                (None, Obj::Expr(a), Obj::Expr(b)) => Obj::Bool(basic::is_same(&a, &b)),
                (None, a, b) => Obj::Bool(super::routes_core::is_same(&a, &b)),
            }
        }
        // -------------------------------------------- sympy.core.function
        "sympy.core.function.WildFunction"
            // (rebuilt from its args, it is a class like the others)
            if matches!(args.pos.first(), Some(Obj::Str(_))) =>
        {
            let nargs = args.take("nargs").map(|n| eval::nargs_of(&n));
            let [name] = args.bind(["name"], 1);
            let name = string(&name.expect("required"), "WildFunction");
            expr(functions::application::wild_function(&name, nargs))
        }
        "sympy.core.function.diff" => {
            if let Some(o) = args.pos.first()
                && super::matobj::is_matrix(o)
            {
                let o = args.pos.remove(0);
                return Ok(super::matobj::method(&o, "diff", args.pos, args.kw));
            }
            if let Some(Obj::Expr(f)) = args.pos.first()
                && f.is_cls(C::Poly)
            {
                let f = f.clone();
                args.pos.remove(0);
                return Ok(super::routes_poly::method(&f, "diff", args));
            }
            let options = super::calls::derivative_options(&mut args);
            let a = args.sympify();
            let Some((f, symbols)) = a.split_first() else {
                type_error("diff() missing 1 required positional argument: 'f'");
            };
            if !super::areas::in_core(f)
                && f.info().area
                && f.info().own().has("diff")
            {
                not_ported(format!("{}.diff", f.class_name()));
            }
            expr(crate::derivative::diff_function(f, symbols, options))
        }
        "sympy.core.function.expand" => {
            let e = match args.pos.as_slice() {
                [e] => e.clone(),
                _ => not_ported("expand with these arguments"),
            };
            args.pos.clear();
            calls::call_method(&expr(sympify_expr(&e)), "expand", args)
        }
        "sympy.core.function.expand_mul" => deep(expand::expand_mul, args),
        "sympy.core.function._mexpand" => {
            let [e, recursive] = args.bind(["expr", "recursive"], 1);
            match e.expect("required") {
                Obj::None => Obj::None,
                e => expr(expand::mexpand_with(
                    &sympify_expr(&e),
                    flag(recursive, false),
                )),
            }
        }
        "sympy.core.function.expand_multinomial" => deep(expand::expand_multinomial, args),
        "sympy.core.function.expand_func" => deep(expand::expand_func, args),
        "sympy.core.function.expand_trig" => deep(expand::expand_trig, args),
        "sympy.core.function.expand_complex" => deep(expand::expand_complex, args),
        "sympy.core.function.expand_power_exp" => deep(expand::expand_power_exp, args),
        "sympy.core.function.expand_power_base" => {
            let [e, deep, force] = args.bind(["expr", "deep", "force"], 1);
            expr(expand::expand_power_base(
                &sympified(e),
                flag(deep, true),
                flag(force, false),
            ))
        }
        "sympy.core.function.expand_log" => {
            let [e, deep, force, factor] = args.bind(["expr", "deep", "force", "factor"], 1);
            let factor = match factor {
                None => false,
                Some(Obj::Bool(b)) => b,
                Some(_) => not_ported("expand_log with this factor"),
            };
            expr(expand::expand_log(
                &sympified(e),
                flag(deep, true),
                flag(force, false),
                factor,
            ))
        }
        "sympy.core.function.arity" => {
            let [cls] = args.bind(["cls"], 1);
            match cls.expect("required") {
                Obj::Lambda(f) => f.sympy_arity(),
                // (for a class without nargs of its own they are the arity)
                Obj::Entry(e) if e.target == "sympy.functions.elementary.exponential.log" => {
                    let n = functions::head(C::Log).class_nargs().expect("one or two");
                    Obj::tuple(n.into_iter().map(|n| Obj::Int(n.into())).collect())
                }
                _ => not_ported("the arity of a class"),
            }
        }
        "sympy.core.function.count_ops" => {
            let [e, visual] = args.bind(["expr", "visual"], 1);
            count_ops(&e.expect("required"), flag(visual, false))
        }
        // ------------------------------------ core.add, mul, exprtools, ...
        "sympy.core.mul._unevaluated_Mul" => expr(crate::mul::unevaluated_mul(plain(&args))),
        "sympy.core.add._unevaluated_Add" => expr(crate::add::unevaluated_add(plain(&args))),
        "sympy.core.mul.prod" => {
            let [a, start] = args.bind(["a", "start"], 1);
            let start = start.unwrap_or_else(|| Obj::Int(Int::ONE));
            let a = dispatch::iterate(&a.expect("required"));
            a.iter()
                .fold(start, |p, x| eval::binop(super::ast::Kind::Mult, &p, x))
        }
        "sympy.core.mul._keep_coeff" => {
            let [c, f, clear, sign] = args.bind(["coeff", "factors", "clear", "sign"], 2);
            expr(crate::mul::keep_coeff(
                &basic(c, "_keep_coeff"),
                &basic(f, "_keep_coeff"),
                flag(clear, true),
                flag(sign, false),
            ))
        }
        "sympy.core.exprtools.decompose_power" => {
            let [e] = args.bind(["expr"], 1);
            let (b, x) = exprtools::decompose_power_int(&basic(e, "decompose_power"));
            Obj::tuple(vec![expr(b), Obj::Int(x)])
        }
        "sympy.core.exprtools.gcd_terms" => {
            let [t, prim, clear, fraction] =
                args.bind(["terms", "isprimitive", "clear", "fraction"], 1);
            let (prim, clear, fraction) =
                (flag(prim, false), flag(clear, true), flag(fraction, true));
            expr(match t.expect("required") {
                Obj::Expr(e) => exprtools::gcd_terms(&e, prim, clear, fraction),
                o @ (Obj::List(_) | Obj::Tuple(_) | Obj::Set(_)) => {
                    let v: Vec<Expr> = dispatch::iterate(&o).iter().map(sympify_expr).collect();
                    exprtools::gcd_terms_seq(&v, prim, clear, fraction)
                }
                o @ (Obj::Int(_) | Obj::Float(_) | Obj::Complex(..) | Obj::None | Obj::Bool(_)) => {
                    return Ok(o);
                }
                o => not_ported(format!("gcd_terms of a {}", type_name(&o))),
            })
        }
        "sympy.core.exprtools.factor_terms" => {
            let [e, radical, clear, fraction, sign] =
                args.bind(["expr", "radical", "clear", "fraction", "sign"], 1);
            let (radical, clear) = (flag(radical, false), flag(clear, false));
            let (fraction, sign) = (flag(fraction, false), flag(sign, true));
            let one = |e: &Expr| expr(exprtools::factor_terms(e, radical, clear, fraction, sign));
            match e {
                Some(Obj::List(l)) if l.borrow().iter().all(|o| o.as_expr().is_some()) => {
                    Obj::list(l.borrow().iter().map(|o| one(&sympify_expr(o))).collect())
                }
                e => one(&sympified(e)),
            }
        }
        "sympy.core.exprtools.factor_nc" => {
            let [e] = args.bind(["expr"], 1);
            expr(exprtools::factor_nc(&sympified(e)))
        }
        "sympy.core.exprtools._monotonic_sign" => {
            let [e] = args.bind(["self"], 1);
            exprtools::monotonic_sign(&basic(e, "_monotonic_sign")).map_or(Obj::None, expr)
        }
        // --------------------------------------------- sympy.core.numbers
        "sympy.core.intfunc.igcd" | "sympy.core.intfunc.ilcm" => {
            args.no_more_keywords();
            if args.pos.len() < 2 {
                type_error("it takes at least 2 arguments");
            }
            let v: Vec<Int> = args.pos.iter().map(as_int).collect();
            let gcd = target.ends_with("igcd");
            let f = |a: Int, b: &Int| {
                if gcd {
                    Int::gcd(&a, b)
                } else {
                    Int::lcm(&a, b)
                }
            };
            Obj::Int(v[1..].iter().fold(v[0].clone(), f))
        }
        "sympy.core.intfunc.trailing" => {
            let [n] = args.bind(["n"], 1);
            let n = index(&n.expect("required"));
            let n = n.unwrap_or_else(|| not_ported("trailing of this object"));
            Obj::Int(Int::from(n.trailing_zeros().unwrap_or(0)))
        }
        "sympy.core.intfunc.igcdex" => {
            let [a, b] = args.bind(["a", "b"], 2).map(|o| as_int_plain(&o));
            let (g, x, y) = rsympy_ntheory::gcdext(&a, &b);
            Obj::tuple(vec![Obj::Int(x), Obj::Int(y), Obj::Int(g)])
        }
        "sympy.core.intfunc.num_digits" => {
            let [n, base] = args.bind(["n", "base"], 1);
            let base = given(base).map_or(Int::from(10), |b| as_int_plain(&Some(b)));
            let n = as_int_plain(&n).abs();
            if base.is_negative() {
                raise(ErrorKind::ValueError, "base must be int greater than 1");
            }
            if base < Int::from(2) && !n.is_zero() {
                not_ported("integer_log to base 0 or 1");
            }
            let (mut digits, mut power) = (1, base.clone());
            while power <= n {
                digits += 1;
                power = &power * &base;
            }
            Obj::Int(Int::from(digits))
        }
        "sympy.core.intfunc.integer_nthroot" => {
            let [y, n] = args
                .bind(["y", "n"], 2)
                .map(|o| as_int(&o.expect("required")));
            if y.is_negative() {
                raise(ErrorKind::ValueError, "y must be nonnegative");
            }
            if !n.is_positive() {
                raise(ErrorKind::ValueError, "n must be positive");
            }
            if n > y.bit_length() as i64 && y > Int::ONE {
                // iroot: n > y.bit_length()
                return Ok(Obj::tuple(vec![Obj::Int(Int::ONE), Obj::Bool(false)]));
            }
            let Some(n) = n.as_u64() else {
                not_ported("integer_nthroot with a huge n")
            };
            match rsympy_ntheory::integer_nthroot(&y, n) {
                Ok((r, exact)) => Obj::tuple(vec![Obj::Int(r), Obj::Bool(exact)]),
                Err(_) => not_ported("integer_nthroot of these numbers"),
            }
        }
        "sympy.core.numbers.int_valued" => {
            let [x] = args.bind(["x"], 1);
            Obj::Bool(numbers::int_valued(&basic(x, "int_valued")))
        }
        "sympy.core.numbers.equal_valued" => {
            let [x, y] = args.bind(["x", "y"], 2);
            Obj::Bool(numbers::equal_valued(&sympified(x), &sympified(y)))
        }
        // ------------------------------------------ sympy.external.ntheory
        t if t.starts_with("sympy.external.ntheory.") => {
            return external_ntheory(&t["sympy.external.ntheory.".len()..], args);
        }
        // ------------------------------------------------- sympy.ntheory
        "sympy.ntheory.primetest.isprime" => {
            let [n] = args.bind(["n"], 1);
            Obj::Bool(rsympy_ntheory::isprime(&as_int(&n.expect("required"))))
        }
        "sympy.ntheory.primetest.is_square" => {
            // (prep=False only leaves out the quick answers)
            let [n, prep] = args.bind(["n", "prep"], 1);
            if !flag(prep, true) {
                not_ported("is_square(prep=False)");
            }
            Obj::Bool(rsympy_ntheory::is_square(&as_int(&n.expect("required"))))
        }
        t @ ("sympy.ntheory.primetest.is_lucas_prp"
        | "sympy.ntheory.primetest.is_strong_lucas_prp") => {
            let [n] = args.bind(["n"], 1);
            let n = as_int(&n.expect("required"));
            if n < Int::from(2) {
                return Ok(Obj::Bool(false));
            }
            let answer = if t.ends_with("is_lucas_prp") {
                rsympy_ntheory::is_selfridge_prp(&n)
            } else {
                rsympy_ntheory::is_strong_selfridge_prp(&n)
            };
            match answer {
                Ok(v) => Obj::Bool(v),
                Err(_) => raise(ErrorKind::ValueError, "no value for D"),
            }
        }
        "sympy.ntheory.primetest.mr" => {
            let [n, bases] = args.bind(["n", "bases"], 2);
            let bases = match bases.expect("required") {
                Obj::List(l) => l.borrow().iter().map(as_int).collect::<Vec<_>>(),
                _ => not_ported("mr with these bases"),
            };
            let n = as_int(&n.expect("required"));
            if n < Int::from(2) {
                return Ok(Obj::Bool(false));
            }
            Obj::Bool(rsympy_ntheory::mr(&n, &bases))
        }
        "sympy.ntheory.generate.nextprime" => {
            let [n, ith] = args.bind(["n", "ith"], 1);
            // n = int(n); i = as_int(ith)
            let n = match n {
                Some(n @ (Obj::Float(_) | Obj::Expr(_))) => {
                    as_int_plain(&Some(eval::call_global("int", vec![n], vec![])))
                }
                n => as_int_plain(&n),
            };
            match given(ith) {
                None => Obj::Int(rsympy_ntheory::nextprime(&n)),
                Some(i) => match as_int(&i).as_u64() {
                    Some(i) if i > 0 => match rsympy_ntheory::nextprime_ith(&n, i) {
                        Ok(p) => Obj::Int(p),
                        Err(_) => not_ported("nextprime with this ith"),
                    },
                    _ => raise(ErrorKind::ValueError, "ith should be positive"),
                },
            }
        }
        "sympy.ntheory.factor_.primefactors" => {
            let [n, limit, verbose] = args.bind(["n", "limit", "verbose"], 1);
            if flag(verbose, false) {
                not_ported("primefactors(verbose=True)");
            }
            let n = as_int_plain(&n);
            let limit = given(limit).map(|l| as_int(&l));
            let v = ctx::with_nt(|nt| rsympy_ntheory::primefactors(nt, &n, limit));
            Obj::list(v.into_iter().map(Obj::Int).collect())
        }
        // -------------------------------------------- sympy.core.relational
        t @ ("sympy.core.relational.is_ge"
        | "sympy.core.relational.is_gt"
        | "sympy.core.relational.is_le"
        | "sympy.core.relational.is_lt"
        | "sympy.core.relational.is_eq"
        | "sympy.core.relational.is_neq") => relation(&t["sympy.core.relational.".len()..], args),
        "sympy.core.relational.Relational" => {
            let evaluate = args.take("evaluate");
            let [lhs, rhs, rop] = args.bind(["lhs", "rhs", "rop"], 2);
            let rop = given(rop).map(|o| string(&o, "a relation"));
            let (l, r) = (lhs.expect("required"), rhs.expect("required"));
            expr(relational::rel(
                &sympify_strict(&l),
                &sympify_strict(&r),
                rop.as_deref(),
                evaluate.map(|v| v.truthy()),
            ))
        }
        // --------------------------------------- traversal and sorting
        "sympy.core.traversal.preorder_traversal"
        | "sympy.core.traversal.postorder_traversal"
        | "sympy.utilities.iterables.postorder_traversal" => {
            if target.starts_with("sympy.utilities.") {
                crate::ctx::warn_deprecated();
            }
            let [node, keys] = args.bind(["node", "keys"], 1);
            let by_sort_key: [&dyn Fn(&Expr) -> compare::SortKey; 1] =
                [&|e| compare::default_sort_key(e, None)];
            let keys = match given(keys) {
                None => Keys::None,
                Some(Obj::Bool(true)) => Keys::Default,
                Some(Obj::Entry(f)) if f.target == "sympy.core.sorting.default_sort_key" => {
                    Keys::With(&by_sort_key)
                }
                Some(_) => not_ported("a traversal with keys"),
            };
            let pre = target.ends_with("preorder_traversal");
            let mut nodes = Vec::new();
            super::routes_core::traverse(&node.expect("required"), &mut nodes, pre, &|e| {
                if pre {
                    traversal::preorder_traversal(e, keys).collect()
                } else {
                    traversal::postorder_traversal(e, keys)
                }
            });
            Obj::list(nodes)
        }
        "sympy.core.sorting.ordered" => {
            let [seq, keys, default, warn] = args.bind(["seq", "keys", "default", "warn"], 1);
            // (what an iterator has left is looked at more than once here)
            let seq = match seq.expect("required") {
                Obj::Iter(i) => Obj::list(dispatch::iterate(&Obj::Iter(i))),
                o => o,
            };
            let warn = flag(warn, false);
            let default = flag(default, true);
            if given(keys.clone()).is_some() || !default || warn {
                let keys = keys.unwrap_or(Obj::None);
                return Ok(super::utilities::ordered_with(seq, keys, default, warn));
            }
            if dispatch::iterate(&seq)
                .iter()
                .any(|o| o.as_expr().is_none())
            {
                return Ok(super::routes_core::ordered(&seq));
            }
            let items = match &seq {
                Obj::List(l) => l.borrow().clone(),
                Obj::Tuple(t) => t.to_vec(),
                Obj::Set(v) => v.to_vec(),
                Obj::Expr(e) if e.is_a(Tag::Set) => dispatch::iterate(&seq),
                Obj::Dict(_) => dispatch::iterate(&seq),
                o if super::core::views::is_view(o) => dispatch::iterate(o),
                _ => not_ported(format!("ordered of a {}", type_name(&seq))),
            };
            let items = items
                .iter()
                .map(|o| match o {
                    Obj::Expr(e) => e.clone(),
                    o => not_ported(format!("ordered with a {}", type_name(o))),
                })
                .collect();
            Obj::list(exprs(compare::ordered(items)))
        }
        // --------------------------------------------- sympy.simplify
        "sympy.simplify.simplify.signsimp" => {
            let [e, evaluate] = args.bind(["expr", "evaluate"], 1);
            let evaluate = given(evaluate).map(|v| v.truthy());
            expr(simplify::signsimp(&sympified(e), evaluate))
        }
        "sympy.simplify.simplify.logcombine" => {
            let [e, force] = args.bind(["expr", "force"], 1);
            match e.expect("required") {
                Obj::Expr(e) => expr(simplify::logcombine(&e, flag(force, false))),
                Obj::Entry(e) if e.kind == NsKind::Type => {
                    type_error("'property' object is not iterable")
                }
                // (what has no args is given back)
                e => e,
            }
        }
        "sympy.simplify.simplify.clear_coefficients" => {
            let [e, rhs] = args.bind(["expr", "rhs"], 1);
            let rhs = rhs.map_or_else(s::zero, |r| basic(Some(r), "clear_coefficients"));
            let (a, b) = simplify::clear_coefficients(&basic(e, "clear_coefficients"), &rhs);
            pair(a, b)
        }
        // ---------------------------------------------- sympy.core.evalf
        "sympy.core.evalf.N" => {
            // sympify(x, rational=True).evalf(n, **options)
            let x = match args.pos.first() {
                Some(Obj::Expr(e)) => e.clone(),
                // (rational=True only matters for a str)
                Some(o @ (Obj::Int(_) | Obj::Bool(_) | Obj::Complex(..) | Obj::Float(_))) => {
                    sympify_expr(o)
                }
                Some(o @ Obj::Str(_)) => {
                    let rational = vec![("rational".to_string(), Obj::Bool(true))];
                    let sympify = super::dispatch::object("sympy.core.sympify.sympify", false);
                    sympify_expr(&super::dispatch::call(&sympify, vec![o.clone()], rational))
                }
                _ => not_ported("N of a Python object"),
            };
            args.pos.remove(0);
            calls::call_method(&expr(x), "evalf", args)
        }
        "sympy.core.evalf.pure_complex" => {
            let [v, or_real] = args.bind(["v", "or_real"], 1);
            match crate::evalf::pure_complex(&basic(v, "pure_complex"), flag(or_real, false)) {
                Some((a, b)) => pair(a, b),
                None => Obj::None,
            }
        }
        // ------------------------------------------------ sympy.logic
        "sympy.logic.boolalg.is_literal" => form(boolalg::is_literal, args),
        "sympy.logic.boolalg.is_cnf" => form(boolalg::is_cnf, args),
        "sympy.logic.boolalg.is_dnf" => form(boolalg::is_dnf, args),
        "sympy.logic.boolalg.is_anf" => form(boolalg::is_anf, args),
        "sympy.logic.boolalg.is_nnf" => {
            let [e, simplified] = args.bind(["expr", "simplified"], 1);
            Obj::Bool(boolalg::is_nnf(&sympified(e), flag(simplified, true)))
        }
        "sympy.logic.boolalg.to_nnf" => {
            let [e, simplify] = args.bind(["expr", "simplify"], 1);
            expr(boolalg::to_nnf(&basic(e, "to_nnf"), flag(simplify, true)))
        }
        "sympy.logic.boolalg.to_cnf" | "sympy.logic.boolalg.to_dnf" => {
            let [e, simplify, force] = args.bind(["expr", "simplify", "force"], 1);
            let f = if target.ends_with("to_cnf") {
                boolalg::to_cnf
            } else {
                boolalg::to_dnf
            };
            expr(f(&sympified(e), flag(simplify, false), flag(force, false)))
        }
        "sympy.logic.boolalg.to_anf" => {
            let [e, deep] = args.bind(["expr", "deep"], 1);
            expr(boolalg::to_anf(&sympified(e), flag(deep, true)))
        }
        "sympy.logic.boolalg.eliminate_implications" => {
            let [e] = args.bind(["expr"], 1);
            expr(boolalg::eliminate_implications(&basic(
                e,
                "eliminate_implications",
            )))
        }
        "sympy.logic.boolalg.distribute_and_over_or" => {
            let [e] = args.bind(["expr"], 1);
            expr(boolalg::distribute_and_over_or(&basic(e, "distributing")))
        }
        "sympy.logic.boolalg.distribute_or_over_and" => {
            let [e] = args.bind(["expr"], 1);
            expr(boolalg::distribute_or_over_and(&basic(e, "distributing")))
        }
        "sympy.logic.boolalg.distribute_xor_over_and" => {
            let [e] = args.bind(["expr"], 1);
            expr(boolalg::distribute_xor_over_and(&basic(e, "distributing")))
        }
        "sympy.logic.boolalg.simplify_logic" => {
            let [e, form, deep, force, dontcare] =
                args.bind(["expr", "form", "deep", "force", "dontcare"], 1);
            let dontcare = given(dontcare).map(|d| sympified(Some(d)));
            let form = given(form).map(|f| string(&f, "a form"));
            expr(boolalg::simplify_logic_dontcare(
                &sympified(e),
                form.as_deref(),
                flag(deep, true),
                flag(force, false),
                dontcare.as_ref(),
            ))
        }
        "sympy.logic.boolalg.conjuncts" | "sympy.logic.boolalg.disjuncts" => {
            // cls.make_args(expr): `expr.args` as they are, or `expr` in a set
            let [e] = args.bind(["expr"], 1);
            let e = sympify_expr(&e.expect("required"));
            let v = if target.ends_with("conjuncts") {
                boolalg::conjuncts(&e)
            } else {
                boolalg::disjuncts(&e)
            };
            Obj::frozenset(exprs(v))
        }
        path if path.starts_with("sympy.logic.boolalg._simplify_patterns_") => {
            let name = &path["sympy.logic.boolalg._simplify_patterns_".len()..];
            let Some(v) = crate::logic::simplify::patterns(name) else {
                return Err(args);
            };
            args.bind::<0>([], 0);
            let pair = |(a, b): &(Expr, Expr)| Obj::tuple(vec![expr(a.clone()), expr(b.clone())]);
            Obj::tuple(v.iter().map(pair).collect())
        }
        "sympy.logic.boolalg.gateinputcount" => {
            let [e] = args.bind(["expr"], 1);
            let n = boolalg::gateinputcount(&basic(e, "gateinputcount"));
            Obj::Int(Int::from(n as i64))
        }
        "sympy.logic.boolalg.SOPform" | "sympy.logic.boolalg.POSform" => {
            let [vars, minterms, dontcares] = args.bind(["variables", "minterms", "dontcares"], 2);
            let vars = expr_items(&vars.expect("required"), "a normal form");
            let min = term_specs(&minterms.expect("required"));
            let dont = given(dontcares).map_or_else(Vec::new, |d| term_specs(&d));
            let f = if target.ends_with("SOPform") {
                boolalg::sop_form
            } else {
                boolalg::pos_form
            };
            expr(f(&vars, &min, &dont))
        }
        "sympy.logic.boolalg.ANFform" => {
            let [vars, values] = args.bind(["variables", "truthvalues"], 2);
            let vars = expr_items(&vars.expect("required"), "ANFform");
            expr(boolalg::anf_form(&vars, &bits(&values.expect("required"))))
        }
        "sympy.logic.boolalg.bool_minterm"
        | "sympy.logic.boolalg.bool_maxterm"
        | "sympy.logic.boolalg.bool_monomial" => {
            let [k, vars] = args.bind(["k", "variables"], 2);
            let k = match k.expect("required") {
                Obj::Int(i) => boolalg::TermIndex::Int(i),
                o @ Obj::List(_) => boolalg::TermIndex::Bits(bits(&o)),
                _ => not_ported("a term with this index"),
            };
            let vars = expr_items(&vars.expect("required"), "a term");
            expr(match target.rsplit('_').next() {
                Some("minterm") => boolalg::bool_minterm(&k, &vars),
                Some("maxterm") => boolalg::bool_maxterm(&k, &vars),
                _ => boolalg::bool_monomial(&k, &vars),
            })
        }
        // ------------------------------------------------ sympy.printing
        "sympy.sstr" | "sympy.printing.str.sstr" => {
            let st = str_settings(&mut args);
            Obj::str(&sstr_obj(&printed(&args), st))
        }
        "sympy.sstrrepr" | "sympy.printing.str.sstrrepr" => {
            let st = str_settings(&mut args);
            Obj::str(&sstrrepr(&printed(&args), st))
        }
        "sympy.latex" | "sympy.printing.latex.latex" => {
            super::printers::add_globals("LatexPrinter", &mut args);
            let st = latex_settings(&mut args);
            Obj::str(&latex_obj(&printed(&args), st))
        }
        "sympy.srepr" | "sympy.printing.repr.srepr" => {
            let mut st = ReprSettings::default();
            for (k, v) in std::mem::take(&mut args.kw) {
                match (k.as_str(), &v) {
                    ("order", Obj::None) => st.order = None,
                    ("order", Obj::Str(t)) => st.order = Some(t.to_string()),
                    ("perm_cyclic", v) => st.perm_cyclic = v.truthy(),
                    ("order", _) => not_ported("srepr with this order"),
                    _ => type_error(format!("Unknown setting '{k}'.")),
                }
            }
            Obj::str(&srepr_obj(&printed(&args), st))
        }
        "sympy.printing.precedence.precedence" => {
            let [e] = args.bind(["item"], 1);
            if let Some(
                Obj::Int(_)
                | Obj::Bool(_)
                | Obj::Float(_)
                | Obj::Str(_)
                | Obj::None
                | Obj::List(_)
                | Obj::Tuple(_)
                | Obj::Dict(_)
                | Obj::Set(_)
                | Obj::Domain(_),
            ) = e
            {
                // no class of its MRO is in a table: PRECEDENCE["Atom"]
                return Ok(Obj::Int(Int::from(1000)));
            }
            super::objects::printing_helpers::number(precedence::prec(&basic(e, "precedence")))
        }
        "sympy.printing.conventions.split_super_sub" => {
            let [t] = args.bind(["text"], 1);
            let t = string(&t.expect("required"), "a symbol name");
            let (name, sup, sub) = crate::printing::conventions::split_super_sub(&t);
            let list = |v: Vec<String>| Obj::list(v.iter().map(|t| Obj::str(t)).collect());
            Obj::tuple(vec![Obj::str(&name), list(sup), list(sub)])
        }
        _ => {
            let mut args = args;
            for area in AREAS {
                args = match (area.1)(target, args) {
                    Ok(v) => return Ok(v),
                    Err(args) => args,
                };
            }
            let args = match super::objects::call_function(target, args) {
                Ok(v) => return Ok(v),
                Err(args) => args,
            };
            let args = match super::routes_util::call_function(target, args) {
                Ok(v) => return Ok(v),
                Err(args) => args,
            };
            let args = match super::routes_special::call_function(target, args) {
                Ok(v) => return Ok(v),
                Err(args) => args,
            };
            return routes_gaps::function(target, args);
        }
    })
}

/// `count_ops(expr, visual)`: for a container, the sum over its items.
fn count_ops(o: &Obj, visual: bool) -> Obj {
    let items = match o {
        Obj::Dict(d) => {
            let pairs = d.borrow();
            pairs
                .iter()
                .flat_map(|(k, v)| [k.clone(), v.clone()])
                .collect()
        }
        Obj::Set(v) => v.to_vec(),
        Obj::List(_) | Obj::Tuple(_) => dispatch::iterate(o),
        // not isinstance(expr, Basic)
        Obj::None if visual => return expr(s::zero()),
        Obj::None => return Obj::Int(Int::from(0)),
        o => {
            let e = sympify_expr(o);
            return if visual {
                expr(simptools::count_ops_visual(&e))
            } else {
                Obj::Int(Int::from(simptools::count_ops(&e)))
            };
        }
    };
    let counts = items.iter().map(|i| count_ops(i, visual));
    if visual {
        expr(crate::add::add(counts.map(|c| sympify_expr(&c)).collect()))
    } else {
        counts.fold(Obj::Int(Int::from(0)), |a, b| dispatch::binary("+", &a, &b))
    }
}

/// `int(n)` for what is an integer already.
pub(super) fn as_int_plain(o: &Option<Obj>) -> Int {
    let o = o.as_ref().expect("required");
    match o {
        Obj::Int(i) => i.clone(),
        Obj::Expr(e) if e.is_Integer() => e.as_int().expect("an Integer").clone(),
        _ => not_ported(format!("an integer function of a {}", type_name(o))),
    }
}

/// The functions of `sympy.external.ntheory`, on Python ints.
pub(super) fn external_ntheory(name: &str, args: Args) -> Result<Obj, Args> {
    use rsympy_ntheory as nt;
    args.no_more_keywords();
    let Some(v) = args
        .pos
        .iter()
        .map(|o| match o {
            Obj::Int(i) => Some(i.clone()),
            _ => None,
        })
        .collect::<Option<Vec<Int>>>()
    else {
        return Err(args);
    };
    let int = |i: Int| Obj::Int(i);
    let small = |i: u64| Obj::Int(Int::from(i));
    let ok = |r: nt::NtResult<Obj>| {
        r.unwrap_or_else(|e| {
            let kind = match e {
                nt::NtError::Value(_) => ErrorKind::ValueError,
                nt::NtError::ZeroDivision(_) => ErrorKind::ZeroDivisionError,
            };
            raise(kind, e.to_string())
        })
    };
    let bool = |r: nt::NtResult<bool>| ok(r.map(Obj::Bool));
    let symbol = |r: nt::NtResult<i32>| ok(r.map(|i| Obj::Int(Int::from(i64::from(i)))));
    // bit_scan1(x, n=0): abs(x >> n)
    let scan = |x: &Int, n: u64| nt::bit_scan1(&(x >> n)).map(|i| i + n);
    Ok(match (name, v.as_slice()) {
        ("factorial", [x]) if x.as_u64().is_some_and(|n| n < 100_000) => {
            let n = x.as_u64().expect("checked") as usize;
            int(crate::combinatorics::perm::factorial(n))
        }
        ("bit_scan1" | "bit_scan0", [x, rest @ ..]) if rest.len() < 2 => {
            let n = match rest.first().map_or(Some(0), Int::as_u64) {
                Some(n) if n < 1 << 20 => n,
                _ => return Err(args),
            };
            let x = if name == "bit_scan0" {
                x + &(&Int::ONE << n)
            } else {
                x.clone()
            };
            if x.is_zero() {
                return Ok(Obj::None);
            }
            match scan(&x, n) {
                Some(i) => small(i),
                None => return Err(args), // (it never returns)
            }
        }
        ("remove", [x, f]) => ok(nt::remove(x, f).map(|(y, m)| Obj::tuple(vec![int(y), small(m)]))),
        ("sqrt", [x]) if !x.is_negative() => int(nt::sqrtrem(x).0),
        ("sqrtrem", [x]) if !x.is_negative() => {
            let (s, r) = nt::sqrtrem(x);
            Obj::tuple(vec![int(s), int(r)])
        }
        ("gcdext", [a, b]) => {
            let (g, x, y) = nt::gcdext(a, b);
            Obj::tuple(vec![int(g), int(x), int(y)])
        }
        ("is_square", [x]) => Obj::Bool(nt::is_square(x)),
        ("invert", [x, m]) => ok(nt::invert(x, m).map(int)),
        ("legendre", [x, y]) => symbol(nt::legendre(x, y)),
        ("jacobi", [x, y]) => symbol(nt::jacobi(x, y)),
        ("kronecker", [x, y]) => symbol(nt::kronecker(x, y)),
        ("iroot", [y, n]) => {
            if y.is_negative() || *n < 1 {
                raise(ErrorKind::ValueError, "y must be nonnegative, n positive");
            }
            // (any n beyond the number's length gives 1)
            let n = n.as_u64().unwrap_or(u64::MAX);
            ok(nt::iroot(y, n).map(|(r, exact)| Obj::tuple(vec![int(r), Obj::Bool(exact)])))
        }
        ("is_fermat_prp", [n, a]) => bool(nt::is_fermat_prp(n, a)),
        ("is_euler_prp", [n, a]) => bool(nt::is_euler_prp(n, a)),
        ("is_strong_prp", [n, a]) => bool(nt::is_strong_prp(n, a)),
        ("_lucas_sequence", [n, p, q, k]) if n.is_positive() && !k.is_negative() => {
            let (u, v, qk) = nt::lucas_sequence(n, p, q, k);
            Obj::tuple(vec![int(u), int(v), int(qk)])
        }
        ("is_fibonacci_prp", [n, p, q]) => bool(nt::is_fibonacci_prp(n, p, q)),
        ("is_lucas_prp", [n, p, q]) => bool(nt::is_lucas_prp(n, p, q)),
        ("is_strong_lucas_prp", [n, p, q]) => bool(nt::is_strong_lucas_prp(n, p, q)),
        ("is_selfridge_prp", [n]) => bool(nt::is_selfridge_prp(n)),
        ("is_strong_selfridge_prp", [n]) => bool(nt::is_strong_selfridge_prp(n)),
        ("is_bpsw_prp", [n]) => bool(nt::is_bpsw_prp(n)),
        ("is_strong_bpsw_prp", [n]) => bool(nt::is_strong_bpsw_prp(n)),
        _ => return Err(args),
    })
}

/// Positional arguments that are used as they are.
pub(super) fn plain(args: &Args) -> Vec<Expr> {
    args.no_more_keywords();
    args.pos
        .iter()
        .map(|o| basic(Some(o.clone()), "this function"))
        .collect()
}

/// A list of 0 and 1 (also written `true`/`false` in Python).
fn bits(o: &Obj) -> Vec<i64> {
    match o {
        Obj::List(l) => l.borrow().iter().map(|x| small(x, "a bit")).collect(),
        Obj::Tuple(t) => t.iter().map(|x| small(x, "a bit")).collect(),
        _ => not_ported("bits that are no list"),
    }
}

fn term_specs(o: &Obj) -> Vec<boolalg::TermSpec> {
    use boolalg::TermSpec;
    let items = match o {
        Obj::List(l) => l.borrow().clone(),
        _ => not_ported("minterms that are no list"),
    };
    items
        .iter()
        .map(|t| match t {
            Obj::Int(i) => TermSpec::Int(i.clone()),
            Obj::List(_) | Obj::Tuple(_) => TermSpec::Bits(bits(t)),
            Obj::Dict(d) => TermSpec::Dict(
                d.borrow()
                    .iter()
                    .map(|(k, v)| (sympify_expr(k), small(v, "a bit")))
                    .collect(),
            ),
            // _input_to_binlist
            _ => type_error("A term list can only contain lists, ints or dicts."),
        })
        .collect()
}

/// Python's own functions on SymPy objects.
fn call_builtin(name: &str, mut args: Args) -> Result<Obj, Args> {
    if let [Obj::Inst(i)] = args.pos.as_slice()
        && args.kw.is_empty()
        && protocol::handles(&args.pos[0]).is_some()
    {
        let special = |method: &str| protocol::special(i, method, vec![]);
        let v = match name {
            "str" => Some(protocol::text(i, "__str__")),
            "repr" => Some(protocol::text(i, "__repr__")),
            "type" => Some(protocol::class_of(i)),
            "abs" => Some(protocol::unary("__abs__", i)),
            "bool" => Some(Obj::Bool(protocol::truthy(i))),
            "len" => special("__len__").or_else(|| match i.base() {
                Obj::None => type_error(format!(
                    "object of type '{}' has no len()",
                    type_name(&args.pos[0])
                )),
                base => Some(dispatch::call(
                    &dispatch::object("builtins.len", false),
                    vec![base],
                    vec![],
                )),
            }),
            "list" => Some(Obj::list(protocol::iterate(i))),
            "tuple" => Some(Obj::tuple(protocol::iterate(i))),
            _ => None,
        };
        if let Some(v) = v {
            return Ok(v);
        }
    }
    if let ("hasattr", [Obj::Inst(i), Obj::Str(attribute)]) = (name, args.pos.as_slice())
        && protocol::handles(&args.pos[0]).is_some()
    {
        // (what every object has, such as `__reduce__`)
        if attribute.starts_with("__")
            && super::members::hasattr(&args.pos[0], attribute) == Some(true)
        {
            return Ok(Obj::Bool(true));
        }
        return Ok(Obj::Bool(
            match crate::error::catch(|| protocol::getattr(i, attribute)) {
                Ok(_) => true,
                Err(e) if e.kind == ErrorKind::AttributeError => false,
                Err(e) => super::members::hasattr(&args.pos[0], attribute)
                    .unwrap_or_else(|| crate::error::reraise(e)),
            },
        ));
    }
    let one = |args: &Args| -> Obj {
        match args.pos.as_slice() {
            [o] if args.kw.is_empty() => o.clone(),
            _ => not_ported(format!("{name}() with these arguments")),
        }
    };
    Ok(match name {
        "isinstance" => match args.pos.as_slice() {
            [o, class] => Obj::Bool(isinstance(o, class)),
            _ => type_error("isinstance expected 2 arguments"),
        },
        "issubclass" => match args.pos.as_slice() {
            [cls, class] => Obj::Bool(issubclass(cls, class)),
            _ => type_error("issubclass expected 2 arguments"),
        },
        "str" | "repr" => {
            // Basic.__str__ and __repr__ are both sstr(self, order=None);
            // containers show their items' repr
            let o = one(&args);
            if let Obj::Expr(e) = &o
                && name == "repr"
                && e.is_a(Tag::Token)
            {
                // Token.__repr__
                return Ok(Obj::str(&srepr_obj(
                    &obj_from_py(&o),
                    ReprSettings::default(),
                )));
            }
            if let Obj::Expr(e) = &o
                && let Some(text) = super::areas::text(e, &format!("__{name}__"))
            {
                return Ok(Obj::str(&text));
            }
            if let Some(m) = super::matobj::matrix(&o)
                && name == "str"
            {
                return Ok(Obj::str(&crate::printing::matrix_str(&m)));
            }
            if let Some(text) = super::routes_puiseux::text(&o)
                .or_else(|| super::routes_agca::text(&o))
                .or_else(|| super::routes_roots::text(&o))
            {
                return Ok(Obj::str(&text));
            }
            if super::objects::involved(&o) || super::objects::holds(&o) {
                return Ok(Obj::str(&super::objects::py_str(&o, name == "repr")));
            }
            if let Some(text) = super::domainmatrix::py_str(&o, name == "repr")
                .or_else(|| super::numberfields::py_str(&o, name == "repr"))
            {
                return Ok(Obj::str(&text));
            }
            if let Obj::Expr(e) = &o
                && e.is_cls(C::DeferredVector)
                && name == "repr"
            {
                let name = e.name().expect("a Symbol has a name");
                return Ok(Obj::str(&format!("DeferredVector('{name}')")));
            }
            if matches!(&o, Obj::Expr(_) | Obj::Matrix(_)) {
                return Ok(Obj::str(&sstr_obj(
                    &obj_from_py(&o),
                    StrSettings::default(),
                )));
            }
            if matches!(&o, Obj::Entry(e) if e.target == "object:SingletonRegistry") {
                return Ok(Obj::str("S"));
            }
            if name == "str"
                && let Some(text) = super::core::mpiv::text(&o)
            {
                return Ok(Obj::str(&text));
            }
            if let Obj::Py(p) = &o
                && let Some(text) = p.repr()
            {
                return Ok(Obj::str(&text));
            }
            let same = matches!(
                o,
                Obj::None
                    | Obj::Bool(_)
                    | Obj::Int(_)
                    | Obj::Float(_)
                    | Obj::List(_)
                    | Obj::Tuple(_)
                    | Obj::Dict(_)
                    | Obj::Kind(_)
            ) || matches!(&o, Obj::Entry(e) if e.kind == NsKind::Type
                || super::protocol::is_not_implemented(&o)
                || e.target.starts_with("math.")
                || e.target.starts_with("cmath."));
            // `super().__repr__() + ', ' + self.rewrites.__repr__()`
            if let Obj::SubsSet(s) = &o {
                let texts = s.dicts().each_ref().map(|d| obj_from_py(d).py_str());
                return Ok(Obj::str(&texts.join(", ")));
            }
            if let Obj::Complex(re, im) = &o {
                return Ok(Obj::str(&super::pyrepr::complex_repr(*re, *im)));
            }
            if let Obj::Str(s) = &o {
                return Ok(match name {
                    "repr" => Obj::str(&super::pyrepr::str_repr(s)),
                    _ => o,
                });
            }
            if let Obj::Run(c) = &o
                && let Some(text) = c.class().and_then(super::pyrun::classes::class_text)
            {
                return Ok(Obj::str(&text));
            }
            if super::routes_domain_methods::ff_class_name(&o).is_some() {
                return Ok(Obj::str(super::routes_domain_methods::FF_CLASS_TEXT));
            }
            if name == "repr" && !same || matches!(o, Obj::Set(_) | Obj::Run(_)) {
                // (a set's order is Python's)
                not_ported(format!("{name}() of a {}", type_name(&o)));
            }
            Obj::str(&obj_from_py(&o).py_str())
        }
        "slice" if args.kw.is_empty() && (1..=3).contains(&args.pos.len()) => {
            let (start, stop, step) = match args.pos.as_slice() {
                [stop] => (Obj::None, stop.clone(), Obj::None),
                [start, stop] => (start.clone(), stop.clone(), Obj::None),
                [start, stop, step] => (start.clone(), stop.clone(), step.clone()),
                _ => unreachable!("checked above"),
            };
            Obj::Slice(Rc::new((start, stop, step)))
        }
        "type" => match one(&args) {
            o if super::matobj::is_matrix(&o) => super::matobj::attribute(&o, "__class__"),
            Obj::Expr(e) => class_of(&e),
            Obj::Inst(i) => i.class(),
            Obj::UndefFunction(_) => {
                super::dispatch::object("sympy.core.function.UndefinedFunction", true)
            }
            Obj::Py(p)
                if ["sympy.", super::core::mpiv::CLASS]
                    .iter()
                    .any(|m| p.class().starts_with(m)) =>
            {
                super::dispatch::object(p.class(), true)
            }
            Obj::Entry(e) if e.target.ends_with("._lark_latex_parser") => super::dispatch::object(
                "sympy.parsing.latex.lark.latex_parser.LarkLaTeXParser",
                true,
            ),
            Obj::Entry(e) if e.kind == NsKind::Callable && e.target.starts_with("sympy.") => {
                super::dispatch::object("builtins.function", true)
            }
            o @ (Obj::Int(_)
            | Obj::Bool(_)
            | Obj::Str(_)
            | Obj::Float(_)
            | Obj::List(_)
            | Obj::Tuple(_)
            | Obj::Dict(_)
            | Obj::Set(_)
            | Obj::FrozenSet(_)
            | Obj::PyRange(..)
            | Obj::Bytes(_)
            | Obj::Complex(..)) => {
                super::dispatch::object(&format!("builtins.{}", type_name(&o)), true)
            }
            Obj::Py(p) if p.class() == super::frontends::lark::TREE => {
                super::dispatch::object(p.class(), true)
            }
            Obj::Lambda(_) => super::dispatch::object("builtins.function", true),
            Obj::None => super::dispatch::object("builtins.NoneType", true),
            Obj::Iter(it) if !it.builtin => super::dispatch::object("builtins.generator", true),
            Obj::Printer(p) => super::printers::class_of(&p),
            // (a class of its own for each modulus)
            Obj::Elem(x) if !matches!(x.0, rsympy_poly::Dom::FF(_)) => {
                super::dispatch::object(crate::testing::element_type(&x.0), true)
            }
            Obj::Domain(k) => super::dispatch::object(crate::testing::domain_type(&k), true),
            Obj::Dmp(_) => super::dispatch::object("sympy.polys.polyclasses.DMP_Python", true),
            Obj::Ring(_) => super::dispatch::object("sympy.polys.rings.PolyRing", true),
            Obj::Field(_) => super::dispatch::object("sympy.polys.fields.FracField", true),
            Obj::Entry(e)
                if e.kind == NsKind::Type
                    && (!e.target.contains("sympy.")
                        || super::matobj::matrix_class(e.target).is_some()) =>
            {
                super::dispatch::object("builtins.type", true)
            }
            o if type_name(&o) == "function" => super::dispatch::object("builtins.function", true),
            o if super::protocol::is_not_implemented(&o) => {
                super::dispatch::object("builtins.NotImplementedType", true)
            }
            o => not_ported(format!("type() of a {}", type_name(&o))),
        },
        "bool" => Obj::Bool(one(&args).truthy()),
        "dict" if args.kw.is_empty() => match args.pos.as_slice() {
            [] => Obj::Dict(Rc::default()),
            [Obj::Expr(_) | Obj::Inst(_)] => not_ported("dict() of this object"),
            [o] => {
                if let Some(d) = super::domainmatrix::entries(o) {
                    return Ok(d);
                }
                let mut d: Vec<(Obj, Obj)> = vec![];
                for pair in dispatch::iterate(o) {
                    let Ok([k, v]) = <[Obj; 2]>::try_from(dispatch::iterate(&pair)) else {
                        raise(
                            ErrorKind::ValueError,
                            "dictionary update sequence element has the wrong length",
                        );
                    };
                    eval::check_hashable(&k);
                    match d.iter_mut().find(|(l, _)| eval::py_eq(l, &k)) {
                        Some((_, old)) => *old = v,
                        None => d.push((k, v)),
                    }
                }
                Obj::Dict(Rc::new(RefCell::new(d.into())))
            }
            _ => type_error("dict expected at most 1 argument"),
        },
        "list" | "tuple" | "set" | "frozenset" => {
            args.no_more_keywords();
            let v = match args.pos.as_slice() {
                [] => vec![],
                [o] => dispatch::iterate(o),
                _ => type_error(format!("{name} expected at most 1 argument")),
            };
            match name {
                "list" => Obj::list(v),
                "tuple" => Obj::tuple(v),
                "set" => eval::new_set(v),
                _ => match eval::new_set(v) {
                    Obj::Set(v) => Obj::FrozenSet(v.copy()),
                    _ => unreachable!("new_set gives a set"),
                },
            }
        }
        "iter" => {
            let v = dispatch::iterate(&one(&args));
            Obj::Iter(Rc::new(super::pyobj::PyIter::builtin(v.into_iter())))
        }
        "len" => match one(&args) {
            o if let Some(all) = super::pyrun::enum_members(&o) => {
                Obj::Int(Int::from(all.len() as i64))
            }
            o if let Some(n) = super::areas::len(&o) => Obj::Int(Int::from(n as i64)),
            o if super::matobj::is_matrix(&o) => {
                let m = super::matobj::matrix(&o).expect("a matrix");
                Obj::Int(Int::from(m.len() as i64))
            }
            Obj::Inst(i)
                if matches!(&*i.class_name(), "dict_keys" | "dict_values" | "dict_items") =>
            {
                Obj::Int(Int::from(super::core::views::len(&i) as i64))
            }
            o if super::objects::involved(&o) => super::objects::len(&o),
            Obj::Py(o) => Obj::Int(Int::from(o.length() as i64)),
            Obj::Expr(e) if e.is_cls(C::Dict) => {
                Obj::Int(Int::from(crate::containers::dict_items(&e).len() as i64))
            }
            Obj::Expr(e) if e.is_a(Tag::Set) => Obj::Int(crate::sets::iter::len(&e)),
            Obj::Expr(e) if matches!(e.cls(), C::Tuple | C::Dict) => {
                Obj::Int(Int::from(dispatch::iterate(&expr(e)).len() as i64))
            }
            // (a Point: `__len__`)
            Obj::Expr(e) if e.info().area && e.info().own().has("__len__") => {
                Obj::Int(Int::from(dispatch::iterate(&expr(e)).len() as i64))
            }
            Obj::Expr(e) => type_error(format!("object of type '{}' has no len()", e.class_name())),
            o @ Obj::PyRange(..) => Obj::Int(Int::from(super::eval::py_range_len(&o) as i64)),
            o @ (Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Set(_)) => {
                Obj::Int(Int::from(dispatch::iterate(&o).len() as i64))
            }
            Obj::Str(t) => Obj::Int(Int::from(t.chars().count() as i64)),
            Obj::Bytes(b) => Obj::Int(Int::from(b.len() as i64)),
            Obj::SubsSet(s) => Obj::Int(s.vars.len().into()),
            o @ (Obj::None | Obj::Bool(_) | Obj::Int(_) | Obj::Float(_) | Obj::Iter(_)) => {
                type_error(format!("object of type '{}' has no len()", type_name(&o)))
            }
            // (an element of a ring is a dict of its terms)
            Obj::Elem(e) if e.0.is_poly() => Obj::Int(Int::from(e.1.as_poly().d.len() as i64)),
            o => not_ported(format!("len() of a {}", type_name(&o))),
        },
        "divmod" => match args.pos.as_slice() {
            [a, b] if let Some(v) = super::domainmatrix::divmod(a, b) => v,
            // (each `__divmod__` gives NotImplemented)
            [Obj::Expr(_), Obj::Inst(o)] | [Obj::Inst(o), Obj::Expr(_)]
                if o.is("builtins.object") =>
            {
                type_error("unsupported operand type(s) for divmod()")
            }
            [Obj::Expr(a), b] => divmod(a, &sympify_strict(b)),
            [a, Obj::Expr(b)] => divmod(&sympify_strict(a), b),
            [a, b] => match super::objects::divmod(a, b) {
                Some(v) => v,
                None => return Err(args),
            },
            _ => return Err(args),
        },
        "int" => match one(&args) {
            Obj::Expr(e) if is_plain(&e) => {
                if e.is_a(Tag::Expr) && !e.is_number() && !e.is_Number() {
                    raise(ErrorKind::TypeError, "Cannot convert symbols to int");
                }
                Obj::Int(eval::new_integer(&expr(e)).as_int().expect("one").clone())
            }
            o @ Obj::Int(_) => o,
            Obj::Bool(b) => Obj::Int(Int::from(i64::from(b))),
            Obj::Float(x) => match Int::from_f64_trunc(x) {
                Some(n) => Obj::Int(n),
                None if x.is_nan() => {
                    raise(ErrorKind::ValueError, "cannot convert float NaN to integer")
                }
                None => raise(
                    ErrorKind::OverflowError,
                    "cannot convert float infinity to integer",
                ),
            },
            Obj::Complex(..) => type_error("int() argument must not be 'complex'"),
            Obj::None => type_error("int() argument must not be 'NoneType'"),
            Obj::Str(t) => {
                let digits = t.trim();
                let plain = digits.strip_prefix(['+', '-']).unwrap_or(digits);
                if plain.is_empty() || !plain.bytes().all(|b| b.is_ascii_digit()) {
                    not_ported("int() of a str that is no plain decimal number");
                }
                super::pyrun::methods::too_many_digits(plain);
                Obj::Int(digits.parse().expect("digits"))
            }
            o @ Obj::Elem(_) if type_name(&o) == "ModularInteger" => {
                super::dispatch::attribute(&o, "val")
            }
            // (toward zero)
            o if let Some(q) = super::polyobj::rational(&o) => {
                Obj::Int(q.numer().div_rem_trunc(q.denom()).expect("not zero").0)
            }
            Obj::Elem(e) if let rsympy_poly::El::Ff(n) = e.1.clone() => Obj::Int(n),
            o => match index(&o) {
                Some(i) => Obj::Int(i),
                None if let Obj::Inst(i) = &o
                    && let Some(v) = super::core::mpnum::whole(i) =>
                {
                    Obj::Int(v)
                }
                None => not_ported(format!("int() of a {}", type_name(&o))),
            },
        },
        "complex" if args.kw.is_empty() && args.pos.len() == 2 => {
            let part = |o: &Obj| match call_function(
                "builtins.complex",
                Args::new(vec![o.clone()], vec![]),
            ) {
                Ok(Obj::Complex(re, im)) => (re, im),
                _ => not_ported("complex() of these"),
            };
            let ((a, b), (c, d)) = (part(&args.pos[0]), part(&args.pos[1]));
            Obj::Complex(a - d, b + c)
        }
        "float" | "complex" => match one(&args) {
            Obj::Str(t) if name == "float" => {
                let word = t.trim().to_ascii_lowercase();
                let (sign, digits) = match word.strip_prefix('-') {
                    Some(rest) => (-1.0, rest),
                    None => (1.0, word.strip_prefix('+').unwrap_or(&word)),
                };
                match digits {
                    "inf" | "infinity" => Obj::Float(sign * f64::INFINITY),
                    "nan" => Obj::Float(f64::NAN),
                    _ => not_ported("float() of a str"),
                }
            }
            Obj::Expr(e) if e.is_a(Tag::Expr) && is_plain(&e) => {
                if name == "float" {
                    Obj::Float(rounding::py_float(&e))
                } else {
                    let (re, im) = rounding::py_complex(&e);
                    Obj::Complex(re, im)
                }
            }
            Obj::Expr(e) if is_plain(&e) => type_error(format!("{name}() of a Boolean")),
            o @ (Obj::Int(_) | Obj::Bool(_) | Obj::Float(_)) => {
                let x = match &o {
                    Obj::Float(x) => *x,
                    Obj::Bool(b) => f64::from(*b),
                    Obj::Int(n) => n.to_f64().filter(|x| x.is_finite()).unwrap_or_else(|| {
                        raise(
                            ErrorKind::OverflowError,
                            "int too large to convert to float",
                        )
                    }),
                    _ => unreachable!("one of the three"),
                };
                if name == "float" {
                    Obj::Float(x)
                } else {
                    Obj::Complex(x, 0.0)
                }
            }
            o @ Obj::Complex(..) if name == "complex" => o,
            Obj::Complex(..) => type_error("float() argument must not be 'complex'"),
            Obj::None => type_error(format!("{name}() argument must not be 'NoneType'")),
            o if name == "complex"
                && let Some(rsympy_mpf::ctx::Value::Mpf(_)) = super::core::mpnum::value(&o) =>
            {
                let x = super::core::mpnum::py_float(&o).expect("an mpf");
                Obj::Complex(x, 0.0)
            }
            o if name == "float"
                && let Some(x) = super::core::mpnum::py_float(&o) =>
            {
                Obj::Float(x)
            }
            Obj::Elem(e) if name == "float" && matches!(e.1, rsympy_poly::El::Real(_)) => {
                let x = super::eval::getattr(&Obj::Elem(e), "real");
                Obj::Float(super::core::mpnum::py_float(&x).expect("an mpf"))
            }
            Obj::Str(s) if name == "float" => Obj::Float(super::lambdify::float_of_str(&s)),
            o if name == "float"
                && let Some(q) = super::polyobj::rational(&o) =>
            {
                let x = rounding::py_float(&Expr::rational(q.numer().clone(), q.denom().clone()));
                if !x.is_finite() {
                    not_ported("float() of a large PythonMPQ");
                }
                Obj::Float(x)
            }
            // (a figure, a set, ...: `Basic` has no `__float__`)
            Obj::Expr(e) if !e.is_a(Tag::Expr) => type_error(format!(
                "{name}() argument must be a string or a real number, not '{}'",
                type_name(&Obj::Expr(e))
            )),
            o => not_ported(format!("{name}() of a {}", type_name(&o))),
        },
        "round" => {
            let [o, n] = args.bind(["number", "ndigits"], 1);
            match o.expect("required") {
                Obj::Expr(e) if e.is_a(Tag::Expr) && is_plain(&e) => {
                    let n = given(n).map(|n| small(&n, "ndigits"));
                    expr(rounding::round(&e, n))
                }
                Obj::Int(i) => {
                    // to the nearest multiple of 10**-n, to the even one from the middle
                    let places = given(n).map_or(0, |n| small(&n, "ndigits"));
                    if places < -(1 << 16) {
                        not_ported("round() to so many places");
                    }
                    let places = places.min(0);
                    let unit = Int::from(10).pow(places.unsigned_abs());
                    let below = i.floor_div(&unit).expect("not zero");
                    let twice = &(&i - &(&below * &unit)) * &Int::from(2);
                    let up = twice > unit || twice == unit && !below.is_even();
                    let n = if up { &below + &Int::from(1) } else { below };
                    Obj::Int(&n * &unit)
                }
                Obj::Float(x) if x.is_finite() => match given(n).map(|n| small(&n, "ndigits")) {
                    None => Obj::Int(Int::from_f64_trunc(x.round_ties_even()).expect("finite")),
                    Some(n) if n >= 0 => {
                        // (both round the exact value, and to even from the middle)
                        let text = format!("{x:.*}", n.min(400) as usize);
                        Obj::Float(text.parse().expect("a number"))
                    }
                    Some(n) => {
                        // (the exact value, and to even from the middle)
                        let q = numbers::float_to_rational(&numbers::float_from_f64(x));
                        let unit = Int::from(10).pow(n.unsigned_abs().min(400));
                        let (p, q) = (q.p(), &q.q() * &unit);
                        let below = p.floor_div(&q).expect("not zero");
                        let twice = &(&p - &(&below * &q)) * &Int::from(2);
                        let up = twice > q || twice == q && !below.is_even();
                        let n = &(if up { &below + &Int::from(1) } else { below }) * &unit;
                        let r = n.to_f64().expect("not larger than a float");
                        Obj::Float(if x < 0.0 { -r.abs() } else { r })
                    }
                },
                o => not_ported(format!("round() of a {}", type_name(&o))),
            }
        }
        "callable" => Obj::Bool(one(&args).callable()),
        "chr" => {
            let n = index(&one(&args)).unwrap_or_else(|| type_error("an integer is required"));
            if n.is_negative() || n > Int::from(0x10_ffff) {
                raise(ErrorKind::ValueError, "chr() arg not in range(0x110000)");
            }
            let c = n.as_i64().and_then(|n| char::from_u32(n as u32));
            Obj::str(
                &c.unwrap_or_else(|| not_ported("chr() of a surrogate"))
                    .to_string(),
            )
        }
        "hasattr" => match args.pos.as_slice() {
            [o @ Obj::Expr(e), Obj::Str(name)] if e.info().area && !super::areas::in_core(e) => {
                Obj::Bool(
                    super::members::hasattr(o, name)
                        .unwrap_or_else(|| not_ported(format!("hasattr of a {}", e.class_name()))),
                )
            }
            // (what `sympy.utilities.decorator.deprecated` sets on functions)
            [Obj::Entry(e), Obj::Str(name)]
                if basic_class(e).is_some() && &**name == "_sympy_deprecated_func" =>
            {
                Obj::Bool(false)
            }
            // (dir() does not list what a metaclass has)
            [Obj::Entry(e), Obj::Str(name)]
                if !name.starts_with("__")
                    && basic_class(e).is_some_and(|c| calls::class_has(c, name)) =>
            {
                Obj::Bool(true)
            }
            [o, Obj::Str(name)] if let Some(v) = super::domainmatrix::hasattr(o, name) => {
                Obj::Bool(v)
            }
            [o, Obj::Str(name)] if let Some(v) = super::members::hasattr(o, name) => Obj::Bool(v),
            [Obj::UndefFunction(f), Obj::Str(name)] if &**name == "_imp_" => {
                Obj::Bool(f.imp.is_some())
            }
            // (set on the functions that `deprecated` makes, never on a class)
            [Obj::Entry(c), Obj::Str(name)]
                if c.kind == NsKind::Type && &**name == "_sympy_deprecated_func" =>
            {
                Obj::Bool(false)
            }
            [o @ Obj::Printer(_), Obj::Str(name)] => {
                let get = || super::dispatch::attribute(o, name);
                Obj::Bool(crate::error::catch_kind(ErrorKind::AttributeError, get).is_some())
            }
            [Obj::Lambda(_), Obj::Str(name)] if &**name == "__mro__" => Obj::Bool(false),
            [Obj::Kind(_), Obj::Str(name)] if &**name == "__call__" => Obj::Bool(false),
            [Obj::Inst(i), Obj::Str(name)]
                if &**name == "__call__"
                    && (super::core::mpnum::is_number(i) || i.is(super::objects::ARRAY)) =>
            {
                Obj::Bool(false)
            }
            [o, Obj::Str(name)] if let Some(v) = super::core::mpnum::hasattr(o, name) => {
                Obj::Bool(v)
            }
            [
                o @ (Obj::Entry(_) | Obj::Method(_) | Obj::Run(_)),
                Obj::Str(name),
            ] if &**name == "__call__" => Obj::Bool(o.callable()),
            [o, Obj::Str(name)] if &**name == "__call__" && super::members::is_held(o) => {
                Obj::Bool(false)
            }
            [o, Obj::Str(name)]
                if let Some(module) = super::objects::module_name(o)
                    && super::numpy::is_module(&module) =>
            {
                Obj::Bool(super::numpy::member(&module, name).is_some())
            }
            // (a generator)
            [Obj::Iter(_), Obj::Str(name)] => Obj::Bool(matches!(
                &**name,
                "__iter__" | "__next__" | "send" | "throw" | "close" | "gi_frame" | "gi_running"
            )),
            [Obj::Py(p), Obj::Str(name)]
                if &**name == "signature" && p.text() == "Module_('inspect')" =>
            {
                Obj::Bool(true)
            }
            // (what `deprecated` puts on functions)
            [o, Obj::Str(name)]
                if &**name == "_sympy_deprecated_func"
                    && (matches!(o, Obj::Expr(_) | Obj::Kind(_)) || o.is_type()) =>
            {
                Obj::Bool(false)
            }
            [o, Obj::Str(name)] => not_ported(format!("hasattr({}, {name})", type_name(o))),
            _ => not_ported("hasattr of this object"),
        },
        "dir" if args.pos.len() == 1 => {
            let o = one(&args);
            let names = super::members::dir(&o).or_else(|| super::modules::dir(&o));
            let names =
                names.unwrap_or_else(|| not_ported(format!("dir() of a {}", type_name(&o))));
            Obj::list(names.iter().map(|n| Obj::str(n)).collect())
        }
        "sum" => {
            let [items, start] = args.bind(["iterable", "start"], 1);
            let items = dispatch::iterate(&items.expect("required"));
            let start = start.unwrap_or_else(|| Obj::Int(Int::from(0)));
            dispatch::sum(items, start)
        }
        "max" | "min" if args.kw.is_empty() => {
            let items = match args.pos.as_slice() {
                [one] => dispatch::iterate(one),
                many => many.to_vec(),
            };
            let sign = if name == "max" { ">" } else { "<" };
            let mut items = items.into_iter();
            let Some(mut best) = items.next() else {
                raise(ErrorKind::ValueError, "the iterable argument is empty");
            };
            for o in items {
                if dispatch::binary(sign, &o, &best).truthy() {
                    best = o;
                }
            }
            best
        }
        "print" => {
            let mut word = |key, default: &str| match given(args.take(key)) {
                None => default.to_string(),
                Some(Obj::Str(s)) => s.to_string(),
                Some(o) => type_error(format!(
                    "{key} must be None or a string, not {}",
                    type_name(&o)
                )),
            };
            let (sep, end) = (word("sep", " "), word("end", "\n"));
            args.take("flush");
            let file = given(args.take("file"));
            args.no_more_keywords();
            let items: Vec<String> = (args.pos.iter())
                .map(|o| super::pyrun::text(o, "str"))
                .collect();
            let text = items.join(&sep) + &end;
            match &file {
                None => super::pyrun::print(&text),
                Some(f) => {
                    dispatch::method(f, "write", vec![Obj::str(&text)], vec![]);
                }
            }
            Obj::None
        }
        "sorted" => {
            let key = given(args.take("key"));
            let reverse = args.take("reverse").is_some_and(|v| v.truthy());
            args.no_more_keywords();
            let items = match args.pos.as_slice() {
                [o] => dispatch::iterate(o),
                _ => type_error("sorted expected 1 argument"),
            };
            match key {
                None => {
                    let mut v = items;
                    let lt = |a: &Obj, b: &Obj| dispatch::binary("<", a, b).truthy();
                    if reverse {
                        compare::py_sort_by_reverse(&mut v, lt);
                    } else {
                        compare::py_sort_by(&mut v, lt);
                    }
                    Obj::list(v)
                }
                Some(Obj::Entry(e))
                    if e.target == "sympy.core.sorting.default_sort_key" && !reverse =>
                {
                    let all: Option<Vec<Expr>> = (items.iter())
                        .map(|o| match o {
                            Obj::Expr(e) => Some(e.clone()),
                            _ => None,
                        })
                        .collect();
                    if let Some(mut v) = all {
                        compare::sorted_default(&mut v);
                        return Ok(Obj::list(exprs(v)));
                    }
                    let mut v = items
                        .into_iter()
                        .map(|o| (super::objects::default_sort_key(&o, None), o))
                        .collect::<Vec<_>>();
                    let lt =
                        |a: &(Obj, Obj), b: &(Obj, Obj)| dispatch::binary("<", &a.0, &b.0).truthy();
                    compare::py_sort_by(&mut v, lt);
                    Obj::list(v.into_iter().map(|p| p.1).collect())
                }
                Some(key) => {
                    let mut v: Vec<(Obj, Obj)> = items
                        .into_iter()
                        .map(|o| (eval::call(&key, vec![o.clone()], vec![]), o))
                        .collect();
                    let lt =
                        |a: &(Obj, Obj), b: &(Obj, Obj)| dispatch::binary("<", &a.0, &b.0).truthy();
                    if reverse {
                        compare::py_sort_by_reverse(&mut v, lt);
                    } else {
                        compare::py_sort_by(&mut v, lt);
                    }
                    Obj::list(v.into_iter().map(|p| p.1).collect())
                }
            }
        }
        _ => return Err(args),
    })
}

/// `divmod(a, b)` of two SymPy objects.
fn divmod(a: &Expr, b: &Expr) -> Obj {
    if a.is_Number() && b.is_Number() {
        if a.is_infinite() == Some(true) || a.is_cls(C::NaN) || b.is_cls(C::NaN) {
            return pair(s::nan(), s::nan());
        }
        return expr(crate::number_methods::number_divmod(a, b));
    }
    // Expr.__divmod__: floor(self / other), Mod(self, other)
    let q = functions::call(C::Floor, vec![crate::ops::div(a, b)]);
    pair(q, functions::mod_(a, b))
}

/// `symbols(names, cls=Symbol, **args)`.
fn symbols(mut args: Args) -> Obj {
    let cls = args
        .take("cls")
        .unwrap_or_else(|| dispatch::object("sympy.core.symbol.Symbol", true));
    let [names] = {
        let kw = std::mem::take(&mut args.kw);
        let bound = args.bind(["names"], 1);
        args.kw = kw;
        bound
    };
    let make =
        |name: &str, kw: &[(String, Obj)]| dispatch::call(&cls, vec![Obj::str(name)], kw.to_vec());
    let text = match names.expect("required") {
        Obj::Str(t) => t.to_string(),
        o @ (Obj::List(_) | Obj::Tuple(_)) => {
            let mut kw = args.kw.clone();
            kw.push(("cls".to_string(), cls.clone()));
            let f = dispatch::object("sympy.core.symbol.symbols", false);
            let items = dispatch::iterate(&o)
                .into_iter()
                .map(|n| dispatch::call(&f, vec![n], kw.clone()))
                .collect();
            return if matches!(o, Obj::List(_)) {
                Obj::list(items)
            } else {
                Obj::tuple(items)
            };
        }
        Obj::Set(v) => {
            let mut kw = args.kw.clone();
            kw.push(("cls".to_string(), cls.clone()));
            let f = dispatch::object("sympy.core.symbol.symbols", false);
            let mut items: Vec<Obj> = Vec::new();
            for n in v.iter() {
                let made = dispatch::call(&f, vec![n.clone()], kw.clone());
                if !items.iter().any(|o| eval::py_eq(o, &made)) {
                    items.push(made);
                }
            }
            return Obj::set(items);
        }
        o => not_ported(format!("symbols() of a {}", type_name(&o))),
    };

    // The escaped characters `\,`, `\:` and `\ ` become control characters
    // that the text does not have.
    let mut names = text;
    let mut literals: Vec<(char, &str)> = Vec::new();
    let mut marker = 0u8;
    for splitter in ["\\,", "\\:", "\\ "] {
        if names.contains(splitter) {
            while names.contains(marker as char) {
                marker += 1;
            }
            names = names.replace(splitter, &(marker as char).to_string());
            literals.push((marker as char, &splitter[1..]));
            marker += 1;
        }
    }
    let literal = |t: &str| {
        literals
            .iter()
            .fold(t.to_string(), |t, (c, l)| t.replace(*c, l))
    };
    let strip = super::pyrepr::strip;

    let mut names = strip(&names).to_string();
    let as_seq = names.ends_with(',');
    if as_seq {
        names.pop();
        names = names.trim_end_matches(super::pyrepr::isspace).to_string();
    }
    if names.is_empty() {
        raise(ErrorKind::ValueError, "no symbols given");
    }
    let parts: Vec<&str> = names.split(',').map(strip).collect();
    if parts.iter().any(|n| n.is_empty()) {
        raise(ErrorKind::ValueError, "missing symbol between commas");
    }
    let names: Vec<String> = parts
        .iter()
        .flat_map(|n| n.split(super::pyrepr::isspace))
        .filter(|n| !n.is_empty())
        .map(str::to_string)
        .collect();
    let mut seq = args.take("seq").map_or(as_seq, |v| v.truthy());

    let mut result = Vec::new();
    for name in &names {
        if !name.contains(':') {
            result.push(make(&literal(name), &args.kw));
            continue;
        }
        let mut split = split_ranges(name);
        // remove 1 layer of bounding parentheses around ranges
        for i in 1..split.len().saturating_sub(1) {
            if split[i].contains(':')
                && split[i] != ":"
                && split[i - 1].ends_with('(')
                && split[i + 1].starts_with(')')
            {
                split[i - 1].pop();
                split[i + 1].remove(0);
            }
        }
        let mut lists: Vec<Vec<String>> = Vec::new();
        let mut complete = true;
        for t in &split {
            if !t.contains(':') {
                lists.push(vec![t.clone()]);
                continue;
            }
            if t.ends_with(':') {
                raise(ErrorKind::ValueError, "missing end range");
            }
            let (a, b) = match t.split(':').collect::<Vec<_>>()[..] {
                [a, b] => (a, b),
                _ => raise(ErrorKind::ValueError, "too many values to unpack"),
            };
            let range: Vec<String> = if b.ends_with(|c: char| c.is_ascii_digit()) {
                let int = |t: &str| calls::int_of_str(t).as_i64();
                let a = if a.is_empty() { Some(0) } else { int(a) };
                match (a, int(b)) {
                    (Some(a), Some(b)) if b - a < 1 << 20 => {
                        (a..b).map(|c| c.to_string()).collect()
                    }
                    _ => not_ported("symbols() with a very long range"),
                }
            } else {
                const LETTERS: &str = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
                let at = |t: &str| {
                    LETTERS
                        .find(t)
                        .unwrap_or_else(|| raise(ErrorKind::ValueError, "substring not found"))
                };
                let (a, b) = (at(if a.is_empty() { "a" } else { a }), at(b));
                LETTERS
                    .char_indices()
                    .filter(|(i, _)| (a..=b).contains(i))
                    .map(|(_, c)| c.to_string())
                    .collect()
            };
            if range.is_empty() {
                complete = false;
                break;
            }
            lists.push(range);
        }
        if !complete {
            continue;
        }
        seq = true;
        // itertools.product: the last list varies fastest
        let mut all = vec![String::new()];
        for list in &lists {
            // (a symbol takes a few hundred bytes)
            rsympy_num::limit::room_of::<[Obj; 4]>(all.len().saturating_mul(list.len()));
            all = all
                .iter()
                .flat_map(|head| list.iter().map(move |t| format!("{head}{t}")))
                .collect();
        }
        for n in &all {
            rsympy_num::limit::tick();
            result.push(make(&literal(n), &args.kw));
        }
    }
    if !seq && result.len() <= 1 {
        return result.pop().unwrap_or_else(|| Obj::tuple(vec![]));
    }
    Obj::tuple(result)
}

/// `_range.split(name)` with
/// `_range = re.compile('([0-9]*:[0-9]+|[a-zA-Z]?:[a-zA-Z])')`: the text
/// between the ranges and the ranges, alternating.
fn split_ranges(name: &str) -> Vec<String> {
    let c: Vec<char> = name.chars().collect();
    let digits = |from: usize| c[from..].iter().take_while(|x| x.is_ascii_digit()).count();
    let range_at = |i: usize| -> Option<usize> {
        let n = digits(i);
        if c.get(i + n) == Some(&':') {
            let m = digits(i + n + 1);
            if m > 0 {
                return Some(n + 1 + m);
            }
        }
        // [a-zA-Z]?:[a-zA-Z]
        let n = usize::from(c[i].is_ascii_alphabetic());
        let end = c.get(i + n + 1).is_some_and(char::is_ascii_alphabetic);
        (c.get(i + n) == Some(&':') && end).then_some(n + 2)
    };
    let mut out = vec![String::new()];
    let mut i = 0;
    while i < c.len() {
        if let Some(n) = range_at(i) {
            out.push(c[i..i + n].iter().collect());
            out.push(String::new());
            i += n;
        } else {
            out.last_mut().expect("one").push(c[i]);
            i += 1;
        }
    }
    out
}

// ---------------------------------------------------------------------------
// methods

/// The methods of [`call_method`]. Sorted by what they do, not by name.
pub(crate) const METHODS: &[&str] = &[
    "_eval_subs",
    "sort_key",
    "adjoint",
    "apart",
    "args_cnc",
    "as_base_exp",
    "as_coeff_Add",
    "as_coeff_Mul",
    "as_coeff_add",
    "as_coeff_exponent",
    "as_coeff_mul",
    "as_coefficient",
    "as_coefficients_dict",
    "as_content_primitive",
    "as_independent",
    "as_ordered_factors",
    "as_ordered_terms",
    "as_poly",
    "atoms",
    "cancel",
    "coeff",
    "compare",
    "could_extract_minus_sign",
    "count",
    "count_ops",
    "dummy_eq",
    "extract_additively",
    "extract_branch_factor",
    "extract_multiplicatively",
    "factor",
    "fdiff",
    "find",
    "has_free",
    "has_xfree",
    "is_hypergeometric",
    "is_rational_function",
    "match",
    "matches",
    "primitive",
    "ratsimp",
    "replace",
    "round",
    "together",
    "transpose",
    "xreplace",
];

/// The [`METHODS`] that are Basic's, so that Booleans have them too.
const OF_BASIC: [&str; 14] = [
    "as_set",
    "atoms",
    "compare",
    "count",
    "count_ops",
    "doit",
    "dummy_eq",
    "find",
    "has_free",
    "has_xfree",
    "match",
    "replace",
    "rewrite",
    "xreplace",
];

/// Whether `e.name` can be handed out as a bound method.
pub(crate) fn is_method_of(e: &Expr, name: &str) -> bool {
    let of_class = if e.is_a(Tag::Set) {
        super::routes_sets::METHODS.contains(&name)
    } else {
        e.is_a(Tag::Expr)
    };
    (METHODS.contains(&name) || AREAS.iter().any(|a| a.0.contains(&name)))
        && (of_class || OF_BASIC.contains(&name))
        || super::routes_array::is_method_of(e, name)
        || super::routes_special::is_method_of(e, name)
}

/// `{key: value}` of a Python dict of expressions.
pub(crate) fn rule(o: &Obj, what: &str) -> Repl {
    let Obj::Dict(d) = o else {
        not_ported(format!("{what} with a {}", type_name(o)));
    };
    let mut out = PyDict::new();
    for (k, v) in d.borrow().iter() {
        let v = match v {
            Obj::Expr(v) => v.clone(),
            Obj::Int(_) | Obj::Float(_) => sympify_expr(v),
            _ => not_ported(format!("{what} with Python objects in its dict")),
        };
        // (a Python number as the key equals the SymPy one)
        out.insert(sympify_expr(k), v);
    }
    out
}

pub(super) fn repl(r: Option<Repl>) -> Obj {
    match r {
        None => Obj::None,
        Some(d) => dict(
            d.iter().map(|(k, v)| (k.clone(), expr(v.clone()))),
            Obj::Expr,
        ),
    }
}

/// `query` of `replace`, `find` and `count`; `filter` is `|e| query(e)`.
fn query<'a>(o: &Obj, filter: &'a dyn Fn(&Expr) -> bool) -> ReplaceQuery<'a> {
    match o {
        Obj::Lambda(_) | Obj::Method(_) => ReplaceQuery::Callable(filter),
        Obj::Run(p) if p.class().is_none() && o.callable() => ReplaceQuery::Callable(filter),
        Obj::Entry(e) if e.kind == NsKind::Callable => ReplaceQuery::Callable(filter),
        o => match pattern(o) {
            Pattern::Expr(e) => ReplaceQuery::Expr(e),
            class => ReplaceQuery::Type(class),
        },
    }
}

/// `e.name(*args, **kwargs)` for [`METHODS`].
pub(crate) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if e.is_a(Tag::Set) && super::routes_sets::METHODS.contains(&name) {
        return super::routes_sets::call_method(e, name, args);
    }
    // (a FormalPowerSeries has an `inverse` too)
    if name == "inverse" && e.is_a(Tag::Application) {
        return super::routes_hooks::call_method(e, name, args);
    }
    let none = |args: &mut Args| {
        args.bind::<0>([], 0);
    };
    let int = |i: i64| Obj::Int(Int::from(i));
    let coeffs = |(c, v): (Expr, Vec<Expr>)| Obj::tuple(vec![expr(c), Obj::tuple(exprs(v))]);
    if super::routes_array::METHODS.contains(&name) {
        return super::routes_array::call_method(e, name, args);
    }
    match name {
        "cancel" | "factor" | "together" | "ratsimp" | "apart" | "as_poly" => {
            super::routes_polys::expr_method(e, name, args)
        }
        "adjoint" => {
            none(&mut args);
            expr(e.adjoint())
        }
        "sort_key" => {
            let [order] = args.bind(["order"], 0);
            let order = match given(order) {
                None => None,
                Some(Obj::Str(t)) => Some(t.to_string()),
                Some(_) => not_ported("sort_key with this order"),
            };
            super::objects::default_sort_key(&expr(e.clone()), order.as_deref())
        }
        "dummy_eq" => {
            let [other, symbol] = args.bind(["other", "symbol"], 1);
            let symbol = given(symbol).map(|s| sympify_expr(&s));
            let other = super::eval::sympify_strict(&other.expect("required"));
            Obj::Bool(crate::binding::dummy_eq(e, &other, symbol.as_ref()))
        }
        "transpose" => {
            none(&mut args);
            expr(e.transpose())
        }
        "args_cnc" => {
            let [cset, warn, split_1] = args.bind(["cset", "warn", "split_1"], 0);
            let (c, nc) = e.args_cnc(flag(split_1, true));
            if flag(cset, false) {
                let mut unique: Vec<Expr> = Vec::new();
                let mut repeated: Vec<Expr> = Vec::new();
                for x in &c {
                    if !unique.contains(x) {
                        unique.push(x.clone());
                    } else if !repeated.contains(x) {
                        repeated.push(x.clone());
                    }
                }
                if !repeated.is_empty() && flag(warn, true) {
                    raise(
                        ErrorKind::ValueError,
                        format!("repeated commutative arguments: {repeated:?}"),
                    );
                }
                return Obj::list(vec![Obj::set(exprs(unique)), Obj::list(exprs(nc))]);
            }
            Obj::list(vec![Obj::list(exprs(c)), Obj::list(exprs(nc))])
        }
        "as_base_exp" => {
            none(&mut args);
            let (b, x) = e.as_base_exp();
            pair(b, x)
        }
        "as_coeff_Add" | "as_coeff_Mul" => {
            let [rational] = args.bind(["rational"], 0);
            let rational = flag(rational, false);
            let (a, b) = if name == "as_coeff_Add" {
                e.as_coeff_Add(rational)
            } else {
                e.as_coeff_Mul(rational)
            };
            pair(a, b)
        }
        "as_coeff_add" | "as_coeff_mul" => {
            // as_coeff_mul(*deps, rational=True): only Mul's and Number's
            // look at it
            let rational = name == "as_coeff_add" || flag(args.take("rational"), true);
            args.no_more_keywords();
            if !rational && args.pos.is_empty() {
                if e.is_Mul() && e.arg(0).is_Number() {
                    return coeffs((e.arg(0).clone(), e.args()[1..].to_vec()));
                } else if e.is_Number() {
                    return coeffs((e.clone(), vec![]));
                }
            }
            let deps: Vec<Pattern> = args.pos.iter().map(pattern).collect();
            coeffs(if name == "as_coeff_add" {
                e.as_coeff_add_deps(&deps)
            } else {
                e.as_coeff_mul_deps(&deps)
            })
        }
        "as_coeff_exponent" => {
            let [x] = args.bind(["x"], 1);
            let (c, p) = e.as_coeff_exponent(&basic(x, name));
            pair(c, p)
        }
        "as_coefficient" => {
            let [x] = args.bind(["expr"], 1);
            e.as_coefficient(&basic(x, name)).map_or(Obj::None, expr)
        }
        "as_content_primitive" => {
            let [radical, clear] = args.bind(["radical", "clear"], 0);
            let (c, p) = e.as_content_primitive(flag(radical, false), flag(clear, true));
            pair(c, p)
        }
        "as_coefficients_dict" => {
            args.no_more_keywords();
            let syms: Vec<Pattern> = args.pos.iter().map(pattern).collect();
            let items = e.as_coefficients_dict(&syms);
            let items = items.into_iter().map(|(k, v)| (expr(k), expr(v)));
            Obj::Py(Rc::new(super::ext::DefaultDict::new(items.collect())))
        }
        "as_independent" => {
            let as_add = args.take("as_Add");
            args.take("strict"); // (a hint nothing reads)
            args.no_more_keywords();
            if args.pos.iter().any(|d| matches!(d, Obj::Str(_))) {
                not_ported("as_independent of a str (SymPy takes it for no symbol)");
            }
            let deps: Vec<Pattern> = args.pos.iter().map(pattern).collect();
            let (i, d) = e.as_independent(&deps, as_add.map(|v| v.truthy()));
            pair(i, d)
        }
        "as_ordered_factors" | "as_ordered_terms" => {
            let [order, data] = args.bind(["order", "data"], 0);
            let order = given(order).map(|o| string(&o, "an order"));
            if flag(data, false) {
                not_ported(format!("{name} with data of this expression"));
            }
            Obj::list(exprs(if name == "as_ordered_factors" {
                compare::as_ordered_factors(e, order.as_deref())
            } else {
                compare::as_ordered_terms(e, order.as_deref())
            }))
        }
        "atoms" => {
            args.no_more_keywords();
            // types = tuple([t if isinstance(t, type) else type(t) ...])
            // (the type of a Python value is the type of no part)
            let foreign = |o: &&Obj| {
                index(o).is_some() && o.as_expr().is_none()
                    || is_function_object(o)
                    || matches!(
                        o,
                        Obj::Bool(_) | Obj::Float(_) | Obj::Str(_) | Obj::Matrix(_)
                    )
            };
            if !args.pos.is_empty() && args.pos.iter().all(|o| foreign(&o)) {
                return Obj::set(vec![]);
            }
            let types: Vec<Pattern> = args
                .pos
                .iter()
                .filter(|o| !foreign(o))
                .map(|o| match pattern(o) {
                    Pattern::Expr(x) => Pattern::type_of(&x),
                    p => p,
                })
                .collect();
            Obj::set(exprs(basic::atoms(e, &types)))
        }
        "coeff" => {
            let [x, n, right, first] = args.bind(["x", "n", "right", "_first"], 1);
            if first.is_some() {
                not_ported("coeff with _first");
            }
            let n = match n {
                None => 1,
                Some(n) => small(&n, "coeff with an n"),
            };
            expr(e.coeff(&sympified(x), n, flag(right, false)))
        }
        "compare" => {
            let [other] = args.bind(["other"], 1);
            int(compare::compare_method(e, &basic(other, name)) as i64)
        }
        "could_extract_minus_sign" => {
            none(&mut args);
            Obj::Bool(e.could_extract_minus_sign())
        }
        "count" => {
            let [q] = args.bind(["query"], 1);
            let q = q.expect("required");
            let filter = |x: &Expr| eval::call(&q, vec![expr(x.clone())], vec![]).truthy();
            int(e.count(&query(&q, &filter)) as i64)
        }
        "count_ops" => {
            let [visual] = args.bind(["visual"], 0);
            if flag(visual, false) {
                expr(simptools::count_ops_visual(e))
            } else {
                int(simptools::count_ops(e))
            }
        }
        "extract_additively" | "extract_multiplicatively" => {
            let [c] = args.bind(["c"], 1);
            let c = sympified(c);
            let r = if name == "extract_additively" {
                e.extract_additively(&c)
            } else {
                e.extract_multiplicatively(&c)
            };
            r.map_or(Obj::None, expr)
        }
        "extract_branch_factor" => {
            let [half] = args.bind(["allow_half"], 0);
            let (p, n) = e.extract_branch_factor_with(flag(half, false));
            pair(p, n)
        }
        "fdiff" => {
            let [i] = args.bind(["argindex"], 0);
            let default = crate::generated_function::FUNCTION_INFO[e.cls() as usize].fdiff_index;
            if i.is_none() && default == 0 {
                type_error("fdiff() missing 1 required positional argument: 'argindex'");
            }
            let i = i.map_or(default as i64, |i| small(&i, "fdiff with an argindex"));
            // (no argument has such a number, as none has 0)
            let i = if i < 0 && !e.is_cls(C::Hyper) && !e.is_cls(C::Meijerg) {
                0
            } else {
                i
            };
            if !e.is_a(Tag::Application) || i < 0 {
                not_ported("fdiff with these arguments");
            }
            expr(functions::head_of(e).fdiff(e, i as usize))
        }
        "find" => {
            let [q, group] = args.bind(["query", "group"], 1);
            let q = q.expect("required");
            let filter = |x: &Expr| eval::call(&q, vec![expr(x.clone())], vec![]).truthy();
            if flag(group, false) {
                let found = crate::matching::find_group(e, &query(&q, &filter));
                let found = found.into_iter().map(|(e, n)| (expr(e), int(n as i64)));
                return super::routes_gaps::dict(found.collect());
            }
            Obj::set(exprs(e.find(&query(&q, &filter))))
        }
        "has_free" => {
            args.no_more_keywords();
            if let [Obj::Set(_) | Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_)] = args.pos.as_slice()
            {
                type_error("Expecting 1 or more Basic args, not a single iterable");
            }
            // set(patterns)
            if (args.pos.iter()).any(|o| matches!(o, Obj::Set(_) | Obj::List(_) | Obj::Dict(_))) {
                type_error("unhashable type");
            }
            let p = args.pos.iter().filter(|o| !is_function_object(o));
            let p: Vec<Pattern> = p.map(pattern).collect();
            Obj::Bool(basic::has_free(e, &p))
        }
        "has_xfree" => {
            let [s] = args.bind(["s"], 1);
            match s.expect("required") {
                Obj::Set(v) => {
                    // (no expression is equal to a class)
                    let v = v.iter().filter(|o| !matches!(o, Obj::UndefFunction(_)));
                    let v: Vec<Expr> = v.map(|o| basic(Some(o.clone()), name)).collect();
                    Obj::Bool(basic::has_xfree(e, &v))
                }
                _ => type_error("expecting a set argument"),
            }
        }
        "is_hypergeometric" => {
            let [k] = args.bind(["k"], 1);
            let k = sympify_expr(&k.expect("required"));
            fuzzy(crate::concrete::hooks::is_hypergeometric(e, &k))
        }
        "is_rational_function" => {
            args.no_more_keywords();
            fuzzy(e.is_rational_function(&args.sympify()))
        }
        "match" => {
            let [p, old] = args.bind(["pattern", "old"], 1);
            repl(e.match_with(&sympified(p), flag(old, false)))
        }
        "matches" => {
            let [x, d, old] = args.bind(["expr", "repl_dict", "old"], 1);
            let d = given(d).map(|d| rule(&d, name));
            let x = basic(x, name);
            repl(crate::matching::matches(
                e,
                &x,
                d.as_ref(),
                flag(old, false),
            ))
        }
        "primitive" => {
            none(&mut args);
            let (c, p) = e.primitive();
            pair(c, p)
        }
        "replace" => {
            let [q, v, map, simultaneous, exact] =
                args.bind(["query", "value", "map", "simultaneous", "exact"], 2);
            let options = ReplaceOptions {
                simultaneous: flag(simultaneous, true),
                exact: given(exact).map(|v| v.truthy()),
            };
            let (q, v) = (q.expect("required"), v.expect("required"));
            if [&q, &v].iter().any(|o| matches!(o, Obj::None)) {
                type_error("an argument to replace() must be a type, an expression or a callable");
            }
            // What a Python function returns. (`last` tells whether the last
            // value, that of the whole expression, is a SymPy object: only
            // for an arg does `func(*args)` sympify it.)
            let last = std::cell::Cell::new(true);
            let returned = |r: Obj| {
                // (an object of Python code can be a node too)
                let node = |r: &Obj| super::pyrun::nodes::node(r).is_some();
                last.set(matches!(r, Obj::Expr(_) | Obj::None) || node(&r));
                match r {
                    Obj::None => None,
                    r => Some(sympify_expr(&r)),
                }
            };
            let filter = |e: &Expr| {
                last.set(true);
                eval::call(&q, vec![expr(e.clone())], vec![]).truthy()
            };
            let of_expr = |e: &Expr| returned(eval::call(&v, vec![expr(e.clone())], vec![]));
            let of_args = |a: &[Expr]| returned(eval::call(&v, exprs(a.to_vec()), vec![]));
            let of_match = |m: &crate::matching::Kwargs| {
                let kw = m.iter().map(|(k, x)| (k.to_string(), expr(x.clone())));
                returned(eval::call(&v, vec![], kw.collect()))
            };
            let query = query(&q, &filter);
            let value = match &v {
                Obj::UndefFunction(f) => {
                    ReplaceValue::Type(functions::application::FunctionClass::Undefined(f.clone()))
                }
                Obj::Entry(en)
                    if matches!(query, ReplaceQuery::Type(_))
                        && basic_class(en).is_some_and(|c| {
                            CLASSES[c as usize].tags >> Tag::Application as u8 & 1 == 1
                        }) =>
                {
                    let c = basic_class(en).expect("checked");
                    ReplaceValue::Type(functions::application::FunctionClass::Defined(c))
                }
                v if v.callable()
                    && match v.as_expr() {
                        None => true,
                        Some(f) => f.is_cls(C::Lambda) && !matches!(query, ReplaceQuery::Expr(_)),
                    } =>
                {
                    match query {
                        ReplaceQuery::Type(_) => ReplaceValue::Args(&of_args),
                        ReplaceQuery::Expr(_) => ReplaceValue::Keywords(&of_match),
                        ReplaceQuery::Callable(_) => ReplaceValue::Callable(&of_expr),
                    }
                }
                v => ReplaceValue::Expr(sympify_expr(v)),
            };
            let (new, changes) = crate::matching::replace(e, &query, &value, options);
            if !last.get() {
                not_ported("replace() that gives a Python object");
            }
            if flag(map, false) {
                return Obj::tuple(vec![expr(new), repl(Some(changes))]);
            }
            expr(new)
        }
        "round" => {
            let [n] = args.bind(["n"], 0);
            let n = given(n).map(|n| small(&n, "round with an n"));
            expr(rounding::round(e, n))
        }
        "xreplace" => {
            let [r] = args.bind(["rule"], 1);
            let mut r = r.expect("required");
            if let Obj::List(_) | Obj::Tuple(_) = &r {
                // `if self in rule: return rule[self]`
                let items = dispatch::iterate(&r);
                fn within(e: &Expr, items: &[Obj]) -> bool {
                    items.iter().any(|i| py_eq(i, &expr(e.clone())))
                        || e.args().iter().any(|a| within(a, items))
                }
                if within(e, &items) {
                    type_error("list indices must be integers or slices");
                }
                return Obj::Expr(e.clone());
            }
            if let Obj::Dict(d) = &mut r {
                // (a mutable matrix in the place of an arg: the class
                // sympifies it)
                let item = |(k, v): &(Obj, Obj)| match v {
                    Obj::Matrix(m) if k.as_expr().is_some_and(|k| k != e) => {
                        (k.clone(), expr(m.borrow().to_expr()))
                    }
                    _ => (k.clone(), v.clone()),
                };
                let items = d.borrow().iter().map(item).collect();
                *d = Rc::new(std::cell::RefCell::new(items));
            }
            // (a value for the whole of `e` comes back as it is; elsewhere
            // `e.func` sympifies it)
            let whole = match &r {
                Obj::Dict(d) => d
                    .borrow()
                    .iter()
                    .find(|(k, _)| matches!(k, Obj::Expr(k) if k == e))
                    .map(|(_, v)| v.clone()),
                _ => None,
            };
            whole.unwrap_or_else(|| expr(e.xreplace(&rule(&r, name))))
        }
        "_eval_subs" if args.kw.is_empty() && e.python().is_none() => {
            let [old, new] = args.bind(["old", "new"], 2).map(|o| o.expect("required"));
            crate::basic::eval_subs(e, &sympify_expr(&old), &sympify_expr(&new))
                .map_or(Obj::None, expr)
        }
        _ if super::routes_special::is_method_of(e, name) => {
            super::routes_special::call_method(e, name, &mut args)
        }
        _ => {
            if let Some(area) = AREAS.iter().find(|a| a.0.contains(&name)) {
                return (area.2)(e, name, args);
            }
            not_ported(format!("the method {name}"))
        }
    }
}

// ---------------------------------------------------------------------------
// attributes

/// `e.name` for the attributes [`super::calls`] does not have.
pub(crate) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if name == "func" || name == "__class__" {
        return Some(class_of(e));
    }
    if let Some(v) = super::routes_array::attribute(e, name) {
        return Some(v);
    }
    if let Some(f) = name.strip_prefix("is_").and_then(class_flag) {
        return Some(Obj::Bool(e.flag(f)));
    }
    if name == "_prec"
        && let Some((_, prec)) = e.as_float()
    {
        return Some(Obj::Int(Int::from(prec)));
    }
    if name == "_prec" && e.is_Number() {
        return Some(Obj::Int(Int::from(-1)));
    }
    if e.is_cls(C::Pow) {
        match name {
            "base" => return Some(expr(e.arg(0).clone())),
            "exp" => return Some(expr(e.arg(1).clone())),
            _ => {}
        }
    }
    if e.is_cls(C::KroneckerDelta) {
        use crate::functions::tensor::{above, below, delta};
        let v = match name {
            "is_above_fermi" => Some(Obj::Bool(delta::is_above_fermi(e))),
            "is_below_fermi" => Some(Obj::Bool(delta::is_below_fermi(e))),
            "is_only_above_fermi" => Some(Obj::Bool(delta::is_only(e, above))),
            "is_only_below_fermi" => Some(Obj::Bool(delta::is_only(e, below))),
            "indices_contain_equal_information" => {
                Some(Obj::Bool(delta::indices_contain_equal_information(e)))
            }
            "preferred_index" => Some(expr(delta::preferred_index(e).clone())),
            "killable_index" => Some(expr(delta::killable_index(e).clone())),
            "indices" => Some(Obj::tuple(
                e.args()[..2].iter().cloned().map(expr).collect(),
            )),
            _ => None,
        };
        if v.is_some() {
            return v;
        }
    }
    if e.is_a(Tag::Relational) {
        let f: fn(&Expr) -> Expr = match name {
            "gts" => relational::gts,
            "lts" => relational::lts,
            "reversed" => relational::reversed,
            "reversedsign" => relational::reversedsign,
            "negated" => relational::negated,
            "weak" => relational::weak,
            "strict" => relational::strict,
            "canonical" => relational::canonical,
            "rel_op" => return Some(Obj::str(relational::rel_op(e))),
            _ => return None,
        };
        return Some(expr(f(e)));
    }
    AREAS
        .iter()
        .find_map(|area| (area.3)(e, name))
        .or_else(|| super::routes_special::attribute(e, name))
}

/// The class attributes `is_Add`, `is_Symbol`, ...
pub(super) fn class_flag(name: &str) -> Option<Flag> {
    Some(match name {
        "Add" => Flag::Add,
        "AlgebraicNumber" => Flag::AlgebraicNumber,
        "Atom" => Flag::Atom,
        "Boolean" => Flag::Boolean,
        "Derivative" => Flag::Derivative,
        "Dummy" => Flag::Dummy,
        "Equality" => Flag::Equality,
        "Float" => Flag::Float,
        "Function" => Flag::Function,
        "Indexed" => Flag::Indexed,
        "Integer" => Flag::Integer,
        "MatAdd" => Flag::MatAdd,
        "MatMul" => Flag::MatMul,
        "Matrix" => Flag::Matrix,
        "Mul" => Flag::Mul,
        "Not" => Flag::Not,
        "Number" => Flag::Number,
        "NumberSymbol" => Flag::NumberSymbol,
        "Order" => Flag::Order,
        "Piecewise" => Flag::Piecewise,
        "Point" => Flag::Point,
        "Poly" => Flag::Poly,
        "Pow" => Flag::Pow,
        "Rational" => Flag::Rational,
        "Relational" => Flag::Relational,
        "Symbol" => Flag::Symbol,
        "Vector" => Flag::Vector,
        "Wild" => Flag::Wild,
        _ => return None,
    })
}
