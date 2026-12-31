//! `hasattr(o, name)`: what the classes of SymPy and of Python define
//! ([`MEMBERS`]), and what an object has of its own.

use rsympy_num::InOrder;
use std::any::Any;
use std::collections::BTreeSet;
use std::rc::Rc;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicU32, Ordering};

use crate::error::{ErrorKind, catch, catch_kind, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{CLASSES, Tag};
use crate::kind::Kind;
use crate::testing;

use super::dispatch;
use super::eval::{getattr, new_set, py_eq, type_name};
use super::ext::PyObject;
use super::generated_members::MEMBERS;
use super::namespace::NsKind;
use super::printers;
use super::pyobj::Obj;
use super::shortcuts;
use crate::expr::NameMap;
use crate::places::{Places, places};

type Row = &'static (&'static str, usize, &'static [usize], &'static str);

fn row(path: &str) -> Option<Row> {
    static PLACES: Places<4096> = places!(4096; i < MEMBERS.len() => MEMBERS[i].0);
    let place = PLACES.find(path, |i| MEMBERS[i].0)?;
    Some(&MEMBERS[place])
}

/// The names that a class has or inherits, each with the class that defines
/// it and its mark.
type Names = NameMap<&'static str, (Row, &'static str)>;

struct Known {
    names: OnceLock<Names>,
    /// How often a name was looked for in the text.
    looks: AtomicU32,
}

fn known(class: Row) -> &'static Known {
    static KNOWN: [Known; MEMBERS.len()] = [const {
        Known {
            names: OnceLock::new(),
            looks: AtomicU32::new(0),
        }
    }; MEMBERS.len()];
    let place = std::ptr::from_ref(class).addr() - MEMBERS.as_ptr().addr();
    &KNOWN[place / size_of_val(class)]
}

fn names(class: Row) -> &'static Names {
    known(class).names.get_or_init(|| {
        let mut all = Names::default();
        for r in mro(class) {
            for n in r.3.split(' ') {
                let name = n.trim_end_matches(MARKS);
                all.entry(name).or_insert((r, &n[name.len()..]));
            }
        }
        all
    })
}

/// `names(class).get(name)`. The map costs a process more than its first
/// looks at the text.
fn find_name(class: Row, name: &str) -> Option<(Row, &'static str)> {
    const LOOKS: u32 = 12;
    let known = known(class);
    let plain = !name.is_empty() && name.bytes().all(|b| b == b'_' || b.is_ascii_alphanumeric());
    if !plain || known.names.get().is_some() || known.looks.fetch_add(1, Ordering::Relaxed) >= LOOKS
    {
        return names(class).get(name).copied();
    }
    find_in_text(class, name)
}

fn find_in_text(class: Row, name: &str) -> Option<(Row, &'static str)> {
    mro(class).find_map(|r| {
        r.3.match_indices(name).find_map(|(at, _)| {
            let rest = &r.3[at + name.len()..];
            let mark = &rest[..rest.find(' ').unwrap_or(rest.len())];
            let whole = at == 0 || r.3.as_bytes()[at - 1] == b' ';
            (whole && mark.trim_end_matches(MARKS).is_empty()).then_some((r, mark))
        })
    })
}

/// The class and those that it inherits from.
fn mro(class: Row) -> impl Iterator<Item = Row> {
    std::iter::once(class).chain(class.2.iter().map(|i| &MEMBERS[*i]))
}

const MARKS: [char; 4] = ['*', '+', '=', '('];

/// How a class defines a name.
#[derive(Clone, Copy, PartialEq)]
enum Found {
    /// A value that can be called: reading it cannot fail.
    Plain,
    /// A method.
    Method,
    /// A value that cannot be called.
    Data,
    /// A property.
    Code,
    /// A `__slots__` attribute, which may not be set.
    Slot,
}

/// `name` in the `__dict__` of the class or of one that it inherits from.
fn lookup(class: Row, name: &str) -> Option<Found> {
    find_name(class, name).map(|(_, mark)| match mark {
        "*" => Found::Code,
        "+" => Found::Slot,
        "=" => Found::Data,
        "(" => Found::Method,
        _ => Found::Plain,
    })
}

/// Whether `name` is a public method of this class of matrices. (Of what is
/// none, the names are these.)
pub(super) fn is_matrix_method(path: &str, name: &str) -> bool {
    path.starts_with("sympy.matrices.")
        && path.ends_with("Matrix")
        && !name.starts_with('_')
        && !name.starts_with("is_")
        && !matches!(name, "one" | "zero" | "default_assumptions")
        && row(path).is_some_and(|r| matches!(lookup(r, name), Some(Found::Plain | Found::Method)))
}

/// `cls.__mro__`, `cls.mro()`, `cls.__bases__` and `cls.__base__` of a class
/// in the table.
pub(super) fn line_of(path: &str, name: &str) -> Option<Obj> {
    let class = row(path)?;
    let object = |r: Row| dispatch::object(r.0, true);
    let bases = || {
        // (the classes of the MRO that no other one before them has)
        let known = |r: &Row| {
            let others = mro(class).skip(1).filter(|o| o.0 != r.0);
            !others.into_iter().any(|o| mro(o).any(|b| b.0 == r.0))
        };
        mro(class).skip(1).filter(known).map(object)
    };
    Some(match name {
        "__mro__" => Obj::tuple(mro(class).map(object).collect()),
        "mro" => Obj::list(mro(class).map(object).collect()),
        "__bases__" => Obj::tuple(bases().collect()),
        _ => bases().next().unwrap_or(Obj::None),
    })
}

/// Whether the class of the object, if it is known, has a `__hash__`.
pub(super) fn hashable(o: &Obj) -> bool {
    let class = match o {
        Obj::Py(p) => Some(p.class().to_string()),
        o => path_of(o),
    };
    let class = class.as_deref().filter(|c| is_known(c));
    class.is_none_or(|c| is_function(c, "__hash__"))
}

/// Whether the table has the class.
pub(super) fn is_known(path: &str) -> bool {
    row(path).is_some()
}

/// How many classes are in the MRO of a class of SymPy, itself and `object`
/// included.
pub(super) fn mro_length(path: &str) -> Option<usize> {
    row(path).map(|r| r.2.len() + 1)
}

/// The class in the MRO of `path` that defines `name`.
pub(super) fn owner(path: &str, name: &str) -> Option<&'static str> {
    find_name(row(path)?, name).map(|(r, _)| r.0)
}

/// Whether `name` is a function in the class of this path, or in the first of
/// its MRO that has the name.
pub(super) fn is_function(path: &str, name: &str) -> bool {
    let found = row(path).and_then(|r| find_name(r, name));
    found.is_some_and(|(_, mark)| matches!(mark, "" | "("))
}

/// Whether `name` is a property of the class of this path.
pub(super) fn is_property(path: &str, name: &str) -> bool {
    !name.starts_with("__") && row(path).is_some_and(|r| lookup(r, name) == Some(Found::Code))
}

/// A method that `oracle/gen_tables_sources.py` copies, as a function, and
/// whether it is a property.
pub(crate) fn embedded(o: &Obj, name: &str) -> Option<(Obj, bool)> {
    if !super::pyrun::library::is_method_name(name) || matches!(o, Obj::Entry(_) | Obj::Run(_)) {
        return None;
    }
    let class = owner(&path_of(o)?, name)?;
    let f = super::pyrun::library::python_object(&format!("{class}__{name}"))?;
    Some((f, is_property(class, name)))
}

/// The function of the class `path` for an object whose class has its own
/// `name`, if it is one that `oracle/gen_tables_sources.py` copies.
pub(super) fn overridden(path: &str, name: &str, o: &Obj) -> Option<Obj> {
    let of = path_of(o).and_then(|p| owner(&p, name));
    let old = path.starts_with("sympy.matrices.common.");
    if !old && of == owner(path, name) {
        return None;
    }
    super::pyrun::library::python_object(&format!("{path}__{name}"))
}

/// The class that defines the method, its name and its object, for a method
/// of an object.
pub(crate) fn bound_method(o: &Obj) -> Option<(String, String, Obj)> {
    let (me, name) = match o {
        Obj::Method(m) if !matches!(m.0, Obj::Entry(_)) => (m.0.clone(), m.1.clone()),
        Obj::Run(p) => match &**p {
            super::pyrun::PyObj::Bound(Obj::Lambda(f), me) => {
                (me.clone(), f.name.rsplit_once("__")?.1.to_string())
            }
            _ => return None,
        },
        _ => return None,
    };
    let class = owner(&path_of(&me)?, &name)?;
    Some((class.to_string(), name, me))
}

/// The method that `path.name` is, if `oracle/gen_tables_sources.py` copies
/// it.
pub(super) fn part(path: &str, name: &str) -> Option<Obj> {
    let class = owner(path, name)?;
    super::pyrun::library::python_object(&format!("{class}__{name}"))
}

/// The same for a static or a class method, and whether it takes the class.
pub(super) fn without_self(path: &str, name: &str) -> Option<(Obj, bool)> {
    let class = owner(path, name)?;
    [("static", false), ("cls", true)]
        .into_iter()
        .find_map(|(kind, of_class)| {
            let f = format!("{class}__{kind}__{name}");
            Some((super::pyrun::library::python_object(&f)?, of_class))
        })
}

/// `class.name.fget(o)`, where `o` may be of a class with its own `name`.
pub(super) fn get_property(path: &str, name: &str, o: &Obj) -> Obj {
    let of = path_of(o).and_then(|p| owner(&p, name));
    // (the old parts of a matrix do what `MatrixBase` does)
    let part = path.starts_with("sympy.matrices.") && super::matobj::is_matrix(o);
    if let Some(f) = overridden(path, name, o) {
        return super::dispatch::call(&f, vec![o.clone()], vec![]);
    }
    // (an array knows no path)
    let same = path.rsplit('.').next() == Some(&*type_name(o));
    if !part && !same && (of.is_none() || of != owner(path, name)) {
        not_ported(format!("{path}.{name}.fget of a {}", type_name(o)));
    }
    getattr(o, name)
}

/// Whether the class `a` derives from `b`, for classes of the table. (Others
/// than SymPy's and Python's own can have classes registered.)
pub(super) fn derives(a: &str, b: &str) -> Option<bool> {
    let (x, y) = (row(a)?, row(b)?);
    let plain = |p: &str| p.starts_with("sympy.") || p.starts_with("builtins.");
    let mut mro = x.2.iter().map(|i| MEMBERS[*i].0);
    (plain(a) && plain(b)).then(|| a == b || mro.any(|m| m == y.0))
}

/// Whether the class `path` has `base` in its MRO.
pub(super) fn inherits(path: &str, base: &str) -> bool {
    row(path).is_some_and(|r| r.0 == base || r.2.iter().any(|i| MEMBERS[*i].0 == base))
}

/// The path of the object's class.
pub(super) fn path_of(o: &Obj) -> Option<String> {
    Some(match o {
        Obj::Expr(e) => CLASSES[e.cls() as usize].path.to_string(),
        Obj::Inst(i) => i.path().to_string(),
        Obj::Printer(p) => p.class.to_string(),
        Obj::Matrix(m) => {
            let cls = m.borrow().cls;
            let module = if cls.is_sparse() { "sparse" } else { "dense" };
            let module = if cls.is_mutable() || !cls.is_sparse() {
                module
            } else {
                "immutable"
            };
            format!("sympy.matrices.{module}.{}", cls.name())
        }
        Obj::Domain(k) => testing::domain_type(k).to_string(),
        Obj::Elem(e) if !e.0.is_ff() && !e.0.is_ex() => testing::element_type(&e.0).to_string(),
        Obj::Ring(_) => "sympy.polys.rings.PolyRing".to_string(),
        Obj::Field(_) => "sympy.polys.fields.FracField".to_string(),
        Obj::Dmp(_) => "sympy.polys.polyclasses.DMP_Python".to_string(),
        Obj::Py(p) if !is_held(o) => p.class().to_string(),
        Obj::Order(o) => order_path(o)?,
        Obj::Kind(k) => match &**k {
            Kind::Undefined => "sympy.core.kind._UndefinedKind",
            Kind::Number => "sympy.core.kind._NumberKind",
            Kind::Boolean => "sympy.core.kind._BooleanKind",
            Kind::Matrix(_) => "sympy.matrices.kind.MatrixKind",
            Kind::Array(_) => "sympy.tensor.array.ndim_array.ArrayKind",
            Kind::Vector(_) => "sympy.vector.kind.VectorKind",
            Kind::Tuple(_) => "sympy.core.containers.TupleKind",
            Kind::Set(_) => "sympy.sets.sets.SetKind",
            Kind::Ket => "sympy.physics.quantum.kind._KetKind",
            Kind::Bra => "sympy.physics.quantum.kind._BraKind",
            Kind::Operator => "sympy.physics.quantum.kind._OperatorKind",
        }
        .to_string(),
        Obj::Entry(e) if e.target == "object:SingletonRegistry" => {
            "sympy.core.singleton.SingletonRegistry".to_string()
        }
        Obj::Entry(e) if e.target == "object:AssumptionKeys" => {
            "sympy.assumptions.ask.AssumptionKeys".to_string()
        }
        Obj::None
        | Obj::Bool(_)
        | Obj::Int(_)
        | Obj::Float(_)
        | Obj::Complex(..)
        | Obj::Str(_)
        | Obj::Bytes(_)
        | Obj::PyRange(..)
        | Obj::Tuple(_)
        | Obj::List(_)
        | Obj::Dict(_)
        | Obj::Set(_)
        | Obj::FrozenSet(_)
        | Obj::Slice(_) => format!("builtins.{}", type_name(o)),
        _ => return None,
    })
}

/// Whether reading the attribute raises no `AttributeError`.
fn readable(o: &Obj, name: &str) -> bool {
    catch_kind(ErrorKind::AttributeError, || attribute(o, name)).is_some()
}

/// `Basic.__new__` sets its slots.
fn is_basic_slot(e: &Expr, name: &str) -> bool {
    e.is_a(Tag::Basic) && matches!(name, "_args" | "_mhash" | "_assumptions")
}

/// `hasattr(o, name)`; `None` for an object of an unknown class.
pub(super) fn hasattr(o: &Obj, name: &str) -> Option<bool> {
    if matches!(o, Obj::Expr(e) if shortcuts::lacks(e, name)) {
        return Some(false);
    }
    // (an `AttributeError` of these properties is SymPy's own mistake)
    let safe =
        matches!(o, Obj::Expr(_)) && ["_eval_", "is_", "__"].iter().any(|p| name.starts_with(p));
    if name == "__abstractmethods__"
        && let Some(row) = class_of(o)
    {
        return Some(own_names(row).any(|n| n == name));
    }
    let class = match o {
        Obj::Entry(e) if e.kind == NsKind::Type => Some(row(e.target)?),
        Obj::UndefFunction(_) => Some(row("sympy.core.function.AppliedUndef")?),
        _ => None,
    };
    if let Some(class) = class {
        if lookup(class, name).is_some() {
            return Some(true);
        }
        let meta = match o {
            Obj::UndefFunction(_) => row("sympy.core.function.UndefinedFunction")?,
            _ => &MEMBERS[class.1],
        };
        return Some(match lookup(meta, name) {
            Some(Found::Plain | Found::Method | Found::Data) => true,
            Some(_) => readable(o, name),
            None if matches!(o, Obj::UndefFunction(_)) => readable(o, name),
            None => false,
        });
    }
    let class = row(&path_of(o)?)?;
    let set = || match o {
        Obj::Inst(i) => i.find(name).is_some(),
        Obj::Expr(e) => is_basic_slot(e, name),
        _ => false,
    };
    Some(match lookup(class, name) {
        Some(Found::Plain | Found::Method | Found::Data) => true,
        Some(_) if safe => true,
        Some(Found::Slot) if set() => true,
        Some(_) => readable(o, name),
        None if set() => true,
        None if lookup(class, "__getattr__").is_some() => readable(o, name),
        // (a name of this kind is a class's, not an object's)
        None if lookup(class, "__dict__").is_some() && !name.starts_with("__") => readable(o, name),
        None => false,
    })
}

/// Whether the class of this path, or one it inherits from, defines `name`;
/// `None` for a class that is not in the tables.
pub(super) fn class_has(path: &str, name: &str) -> Option<bool> {
    Some(lookup(row(path)?, name).is_some())
}

/// Whether the class `path` is an object of the metaclass `meta`; `None` when
/// one of them is not in the tables, or `meta` is no metaclass.
pub(super) fn made_by(path: &str, meta: &str) -> Option<bool> {
    let (class, meta) = (row(path)?, row(meta)?);
    let of = |r: Row, p: &str| mro(r).any(|b| b.0 == p);
    of(meta, "builtins.type").then(|| of(&MEMBERS[class.1], meta.0))
}

/// Whether a class of this path is in the tables.
pub(super) fn is_class(path: &str) -> bool {
    row(path).is_some()
}

/// What a class holds under a name, where nothing is known but that it
/// cannot be called.
struct Held {
    class: Obj,
    name: String,
}

impl PyObject for Held {
    fn class(&self) -> &'static str {
        not_ported(format!("the attribute {} of a class", self.name))
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        not_ported(format!("the attribute {} of a class", self.name))
    }

    fn eq(&self, other: &Obj) -> bool {
        let same = matches!(other, Obj::Py(p) if p.as_any().downcast_ref::<Held>()
            .is_some_and(|h| h.name == self.name && py_eq(&h.class, &self.class)));
        same || not_ported(format!("comparing the attribute {} of a class", self.name))
    }

    fn iterate(&self) -> Vec<Obj> {
        let Some(row) = class_of(&self.class).filter(|_| self.name == "__dict__") else {
            not_ported(format!("iterating the attribute {} of a class", self.name));
        };
        // (Python has them in the order of the definitions)
        crate::error::needs_set_order("the order of a class's __dict__");
        own_names(row).map(Obj::str).collect()
    }
}

fn held(class: Obj, name: &str) -> Obj {
    let name = name.to_string();
    Obj::Py(Rc::new(Held { class, name }))
}

/// A value of which only this is known: it is no function.
pub(super) fn unknown(what: &str) -> Obj {
    held(Obj::None, what)
}

/// Whether nothing is known of the object but that it cannot be called.
pub(super) fn is_held(o: &Obj) -> bool {
    matches!(o, Obj::Py(p) if p.as_any().is::<Held>())
}

/// The row of a class.
fn class_of(o: &Obj) -> Option<Row> {
    match o {
        Obj::Entry(e) if e.kind == NsKind::Type => row(e.target),
        Obj::UndefFunction(_) => row("sympy.core.function.AppliedUndef"),
        _ => None,
    }
}

/// Whether the class of `o`, or the class `o`, has something under the name
/// that is no method.
fn is_value(o: &Obj, name: &str) -> bool {
    let class = class_of(o);
    let row = class.or_else(|| row(&path_of(o)?));
    matches!(
        row.and_then(|row| lookup(row, name)),
        Some(Found::Data | Found::Code | Found::Slot)
    )
}

/// Whether the class of the object `o` is in the tables, without this name.
fn lacks(o: &Obj, name: &str) -> bool {
    if class_of(o).is_some() || matches!(o, Obj::Entry(_)) {
        return false;
    }
    let row = path_of(o).and_then(|path| row(&path));
    row.is_some_and(|r| lookup(r, name).is_none() && lookup(r, "__getattr__").is_none())
}

/// `Expr.expr_free_symbols` and those of the classes below it.
fn expr_free_symbols(e: &Expr, found: &mut Vec<Expr>) {
    match owner(e.info().path, "expr_free_symbols") {
        Some("sympy.core.expr.AtomicExpr") => found.push(e.clone()),
        Some("sympy.core.expr.Expr") => {
            e.args().iter().for_each(|a| expr_free_symbols(a, found));
        }
        _ => {}
    }
}

/// Properties of `Basic` and `Expr` that code rarely reads.
fn property(o: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = o else { return None };
    let own = owner(e.info().path, name)?;
    // (a Poly says nothing of these but that it commutes)
    if e.info().path.starts_with("sympy.polys.polytools.P")
        && let Some(fact) = name.strip_prefix("is_").and_then(Fact::from_name)
        && own.starts_with("sympy.core.")
        && fact != Fact::Commutative
    {
        return Some(Obj::None);
    }
    let class = |path| Some(dispatch::object(path, true));
    match (own, name) {
        ("sympy.core.basic.Basic", "__sympy__") => Some(Obj::Bool(true)),
        ("sympy.core.basic.Basic", "is_comparable") => {
            Some(Obj::Bool(e.is_a(Tag::Expr) && e.is_comparable()))
        }
        ("sympy.core.basic.Basic", "canonical_variables")
            if owner(e.info().path, "bound_symbols").is_none() =>
        {
            Some(Obj::dict(vec![]))
        }
        ("sympy.core.basic.Basic", "assumptions0") => Some(Obj::dict(vec![])),
        ("sympy.core.symbol.Symbol", "_assumptions0") => {
            let facts = getattr(o, "assumptions0");
            let Obj::Dict(facts) = facts else { return None };
            let facts = facts.borrow();
            let mut facts: Vec<_> = facts.iter().collect();
            facts.in_order_by_key(|(k, _)| match k {
                Obj::Str(s) => s.to_string(),
                _ => String::new(),
            });
            let pair = |(k, v): &(Obj, Obj)| Obj::tuple(vec![k.clone(), v.clone()]);
            Some(Obj::tuple(facts.into_iter().map(pair).collect()))
        }
        ("sympy.core.symbol.Symbol", "_diff_wrt") => Some(Obj::Bool(true)),
        ("sympy.core.symbol.Symbol", "binary_symbols" | "free_symbols") => {
            Some(new_set(vec![o.clone()]))
        }
        ("sympy.core.symbol.Symbol", "kind") if e.is_commutative() == Some(false) => {
            Some(Obj::Kind(Rc::new(crate::kind::Kind::Undefined)))
        }
        ("sympy.core.basic.Basic", "_sorted_args") => Some(getattr(o, "args")),
        (
            "sympy.core.basic.Basic" | "sympy.core.expr.Expr" | "sympy.core.expr.AtomicExpr",
            "expr_free_symbols",
        ) => {
            crate::ctx::warn_deprecated();
            let mut found = vec![];
            expr_free_symbols(e, &mut found);
            Some(new_set(found.into_iter().map(Obj::Expr).collect()))
        }
        ("sympy.core.expr.Expr", "_add_handler") => class("sympy.core.add.Add"),
        ("sympy.core.expr.Expr", "_mul_handler") => class("sympy.core.mul.Mul"),
        ("sympy.sets.sets.Interval", "_boundary" | "_measure") => Some(getattr(o, &name[1..])),
        ("sympy.core.symbol.Str", "name") => Some(Obj::str(e.name()?)),
        ("sympy.core.symbol.Wild", "exclude" | "properties") => {
            let Some(wild) = e.symbol_data()?.wild.as_ref() else {
                return Some(Obj::tuple(vec![]));
            };
            let all: Option<Vec<Obj>> = if name == "exclude" {
                let given = |p: &crate::basic::Pattern| match p {
                    crate::basic::Pattern::Expr(e) => Some(Obj::Expr(e.clone())),
                    _ => None,
                };
                wild.exclude.iter().map(given).collect()
            } else {
                let given = super::pyrun::nodes::property_function;
                wild.properties.iter().map(given).collect()
            };
            all.map(Obj::tuple)
        }
        ("sympy.core.add.Add" | "sympy.core.mul.Mul", "_mpc_") => {
            let split =
                |o: &Obj, by: &str| dispatch::iterate(&dispatch::method(o, by, vec![], vec![]));
            let (re, rest) = if own.ends_with("Add") {
                let parts = split(o, "as_coeff_Add");
                (parts[0].clone(), parts[1].clone())
            } else {
                (Obj::Int(0.into()), o.clone())
            };
            let parts = split(&rest, "as_coeff_Mul");
            if !matches!(&parts[1], Obj::Expr(i) if *i == crate::numbers::s::imaginary_unit()) {
                raise(
                    ErrorKind::AttributeError,
                    format!("Cannot convert {} to mpc.", e.class_name()),
                );
            }
            let float = dispatch::object("sympy.core.numbers.Float", true);
            let mpf = |x: &Obj| getattr(&dispatch::call(&float, vec![x.clone()], vec![]), "_mpf_");
            Some(Obj::tuple(vec![mpf(&re), mpf(&parts[0])]))
        }
        _ => None,
    }
}

/// The names in the `__dict__` of the class itself.
fn own_names(row: Row) -> impl Iterator<Item = &'static str> {
    row.3.split(' ').map(|n| n.trim_end_matches(MARKS))
}

/// Attributes that only the code of SymPy itself reads.
pub(super) fn private(o: &Obj, name: &str) -> Option<Obj> {
    // (a class of finite spaces can have a property of its own for it)
    if name == "_density" && path_of(o).is_some_and(|p| owner(&p, name).is_some()) {
        return None;
    }
    if !matches!(
        name,
        "_reciprocal_of"
            | "_density"
            | "_free_indices"
            | "_rot_order"
            | "from_iterable"
            | "_op_priority"
    ) {
        return None;
    }
    let class = class_of(o);
    match name {
        "_reciprocal_of" => {
            let of = match (class, o) {
                (Some(row), _) => MEMBERS[row.1].0.to_string(),
                _ => path_of(o)?,
            };
            let (module, name) = of.rsplit_once('.')?;
            let module = module.strip_prefix("sympy.functions.elementary.")?;
            let reciprocal = match (module, name) {
                ("trigonometric", "sec") => "cos",
                ("trigonometric", "csc") => "sin",
                ("trigonometric", "cot") => "tan",
                ("hyperbolic", "sech") => "cosh",
                ("hyperbolic", "csch") => "sinh",
                ("hyperbolic", "coth") => "tanh",
                _ => return None,
            };
            crate::parsing::namespace::default_global_obj(reciprocal)
        }
        // (`FinitePSpace.__new__` keeps the dict that it is given)
        "_density" if path_of(o).is_some_and(|p| inherits(&p, "sympy.stats.frv.FinitePSpace")) => {
            let density = getattr(o, "density");
            Some(dispatch::call(
                &dispatch::object("builtins.dict", true),
                vec![density],
                vec![],
            ))
        }
        "_op_priority" if matches!(o, Obj::Expr(_)) => {
            let value = match owner(&path_of(o)?, name)? {
                "sympy.logic.boolalg.Boolean" => return Some(Obj::Int(11.into())),
                "sympy.series.sequences.SeqBase" => return Some(Obj::Int(15.into())),
                "sympy.core.expr.Expr" => 10.0,
                "sympy.polys.polytools.Poly" => 10.001,
                "sympy.matrices.expressions.matexpr.MatrixExpr"
                | "sympy.sets.setexpr.SetExpr"
                | "sympy.calculus.accumulationbounds.AccumulationBounds"
                | "sympy.tensor.array.ndim_array.ImmutableNDimArray"
                | "sympy.algebras.quaternion.Quaternion" => 11.0,
                "sympy.vector.vector.Vector" | "sympy.tensor.tensor.TensExpr" => 12.0,
                "sympy.vector.vector.VectorZero" => 12.1,
                "sympy.vector.dyadic.DyadicZero" => 13.1,
                "sympy.physics.units.dimensions.Dimension"
                | "sympy.physics.units.prefixes.Prefix"
                | "sympy.vector.dyadic.Dyadic" => 13.0,
                _ => return None,
            };
            Some(Obj::Float(value))
        }
        "_rot_order" => match o {
            Obj::Expr(e) if e.info().path.starts_with("sympy.vector.orienters.") => {
                Some(Obj::str(e.args().get(3)?.name()?))
            }
            _ => None,
        },
        // (`ArrayContraction` does not set it)
        "_free_indices"
            if path_of(o).is_some_and(|p| p.ends_with(".array_expressions.ArrayContraction")) =>
        {
            raise(
                ErrorKind::AttributeError,
                "'ArrayContraction' object has no attribute '_free_indices'",
            )
        }
        "from_iterable" if matches!(o, Obj::Entry(e) if e.target == "itertools.chain") => {
            Some(dispatch::object("itertools.chain.from_iterable", false))
        }
        _ => None,
    }
}

/// What every object has.
fn own(o: &Obj, name: &str) -> Option<Obj> {
    let class = class_of(o);
    match name {
        "__class__" => Some(match (class, o) {
            (_, Obj::UndefFunction(_)) => {
                dispatch::object("sympy.core.function.UndefinedFunction", true)
            }
            (Some(row), _) => dispatch::object(MEMBERS[row.1].0, true),
            (_, Obj::Inst(i)) => i.class(),
            (_, Obj::Expr(e)) if let Some(f) = e.undef_data() => Obj::UndefFunction(f.clone()),
            (_, Obj::Printer(p)) if p.python.is_some() => return None,
            _ => dispatch::object(&path_of(o)?, true),
        }),
        "__module__" => {
            let mut module = match (class, o) {
                (Some(row), _) => row.0.to_string(),
                _ => path_of(o)?,
            };
            row(&module)?;
            while is_class(&module) {
                module.truncate(module.rfind('.')?);
            }
            Some(Obj::str(&module))
        }
        "_kwargs" if let Obj::UndefFunction(f) = o => {
            let facts = f.kwargs.items(false).into_iter();
            let mut kw: Vec<_> = facts
                .map(|(k, v)| (k.name().to_string(), v == Some(true)))
                .collect();
            if f.nargs.is_some() || f.imp.is_some() || f.args.is_some() || !f.methods.is_empty() {
                return None;
            }
            kw.extend(f.attributes.iter().map(|(k, v)| (k.to_string(), *v)));
            let item = |(k, v): (String, bool)| (Obj::str(&k), Obj::Bool(v));
            Some(Obj::dict(kw.into_iter().map(item).collect()))
        }
        "__dict__" if class.is_none() => {
            lookup(row(&path_of(o)?)?, name)?;
            instance_dict(o)
        }
        _ if let Some(v) = private(o, name) => Some(v),
        // (nothing here makes a weak reference to an object)
        "__weakref__" if class.is_none() => lookup(row(&path_of(o)?)?, name).map(|_| Obj::None),
        _ => None,
    }
}

/// `o.__dict__`, where it is known.
fn instance_dict(o: &Obj) -> Option<Obj> {
    let held = match o {
        Obj::Inst(i) => i.attributes(),
        Obj::Matrix(_) => ["rows", "cols", "_rep"]
            .map(|n| (n.to_string(), getattr(o, n)))
            .to_vec(),
        Obj::Expr(e) if e.is_a(Tag::Application) => {
            vec![("nargs".to_string(), getattr(o, "nargs"))]
        }
        Obj::Printer(p) if p.python.is_none() && printers::is_plain(p.class) => {
            let mut names = vec!["_str", "_settings", "_context", "_print_level"];
            names.extend((p.class == printers::LATEX).then_some("_delim_dict"));
            let set = p.attributes.borrow().clone();
            let held = names.into_iter().map(|n| (n.to_string(), getattr(o, n)));
            held.chain(set).collect()
        }
        Obj::Expr(e) if e.info().path == "sympy.physics.units.quantities.Quantity" => [
            "_name",
            "_abbrev",
            "_latex_repr",
            "_unicode_repr",
            "_ascii_repr",
            "_mathml_repr",
            "_is_prefixed",
        ]
        .map(|n| (n.to_string(), getattr(o, n)))
        .to_vec(),
        Obj::Expr(e) if PLAIN.iter().any(|p| inherits(e.info().path, p)) => vec![],
        _ => return None,
    };
    Some(Obj::dict(
        held.iter().map(|(k, v)| (Obj::str(k), v.clone())).collect(),
    ))
}

/// Classes whose objects have a `__dict__` that stays empty.
const PLAIN: [&str; 6] = [
    "sympy.core.function.Derivative",
    "sympy.geometry.entity.GeometryEntity",
    "sympy.polys.polytools.PurePoly",
    "sympy.series.limits.Limit",
    "sympy.sets.sets.Interval",
    "sympy.functions.elementary.piecewise.Piecewise",
];

fn order_path(o: &rsympy_poly::Order) -> Option<String> {
    let class = match &*o.name() {
        "lex" => "LexOrder",
        "grlex" => "GradedLexOrder",
        "grevlex" => "ReversedGradedLexOrder",
        _ => return None,
    };
    Some(format!("sympy.polys.orderings.{class}"))
}

/// `getattr(o, name)`. Of an attribute that is not ported it says at least
/// whose it is and whether it can be called.
pub(super) fn attribute(o: &Obj, name: &str) -> Obj {
    if let Some(v) =
        shortcuts::attribute(o, name).or_else(|| super::pyrun::classes::plain_attribute(o, name))
    {
        return v;
    }
    if matches!(o, Obj::Kind(_))
        && !name.starts_with('_')
        && !matches!(name, "element_kind" | "commutative")
    {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", type_name(o)),
        );
    }
    if let Obj::Expr(e) = o
        && shortcuts::lacks(e, name)
    {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", e.class_name()),
        );
    }
    if let Some(v) = own(o, name).or_else(|| property(o, name)) {
        return v;
    }
    let e = match catch(|| getattr(o, name)) {
        // (a method is what an object may seem to have under any name)
        // (that of a class can be the property itself)
        Ok(Obj::Method(m)) if is_value(o, name) && m.1 == name => None,
        Ok(Obj::Method(_)) if name.starts_with("__") && lacks(o, name) => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", type_name(o)),
        ),
        Ok(v) => return v,
        Err(e) => Some(e),
    };
    let fail = || -> ! {
        match e.clone() {
            Some(e) => reraise(e),
            None => not_ported(format!("the attribute {name} of a {}", type_name(o))),
        }
    };
    if e.as_ref()
        .is_some_and(|e| e.kind != ErrorKind::NotPortedYet)
    {
        fail()
    }
    let class = class_of(o);
    let Some(row) = class.or_else(|| row(&path_of(o)?)) else {
        fail()
    };
    // (a property of the metaclass goes first)
    if class.is_some()
        && matches!(
            lookup(&MEMBERS[row.1], name),
            Some(Found::Code | Found::Slot)
        )
    {
        return match name {
            "__base__" => match row.2 {
                // (one base, which has all the others)
                [base, rest @ ..] if MEMBERS[*base].2 == rest => {
                    dispatch::object(MEMBERS[*base].0, true)
                }
                _ => fail(),
            },
            "__abstractmethods__" if !own_names(row).any(|n| n == name) => {
                raise(ErrorKind::AttributeError, "__abstractmethods__".to_string())
            }
            _ => held(o.clone(), name),
        };
    }
    match (lookup(row, name), owner(row.0, name)) {
        (Some(Found::Plain | Found::Method), Some(_)) if class.is_none() => {
            Obj::Method(Rc::new((o.clone(), name.to_string())))
        }
        (Some(Found::Plain | Found::Method), Some(c)) => {
            dispatch::object(&format!("{c}.{name}"), false)
        }
        // (`GeometryEntity.bounds`, for its `fget`)
        (Some(Found::Code), Some(_)) if class.is_some() => {
            let property = format!("{name}{}", super::eval::PROPERTY);
            Obj::Method(Rc::new((o.clone(), property)))
        }
        (Some(Found::Data), Some(c)) => held(dispatch::object(c, true), name),
        // (an object may have another value than its class)
        (Some(_), Some(c)) if class.is_some() => held(dispatch::object(c, true), name),
        _ => fail(),
    }
}

/// `dir(o)`; `None` for an object of an unknown class.
pub(super) fn dir(o: &Obj) -> Option<Vec<String>> {
    let class = class_of(o);
    let row = class.or_else(|| row(&path_of(o)?))?;
    let mut names = BTreeSet::new();
    for r in std::iter::once(row).chain(row.2.iter().map(|i| &MEMBERS[*i])) {
        names.extend(own_names(r));
    }
    let mut names: BTreeSet<String> = names.into_iter().map(str::to_string).collect();
    match o {
        Obj::Printer(p) if p.python.is_some() || !printers::is_plain(p.class) => return None,
        // (`UndefinedFunction.__new__` gives the class these)
        Obj::UndefFunction(f) => {
            names.extend(["_kwargs", "name", "nargs"].map(str::to_string));
            let facts = f.kwargs.items(false).into_iter();
            names.extend(facts.map(|(k, _)| format!("is_{}", k.name())));
            names.extend(f.attributes.iter().map(|(n, _)| n.to_string()));
            names.extend(f.methods.iter().map(|(n, _)| n.to_string()));
        }
        _ if class.is_none()
            && let Some(Obj::Dict(d)) = instance_dict(o) =>
        {
            for (k, _) in d.borrow().iter() {
                if let Obj::Str(k) = k {
                    names.insert(k.to_string());
                }
            }
        }
        _ => (),
    }
    Some(names.into_iter().collect())
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// A name is found in the text as it is in the map.
    pub(crate) fn names_in_the_text() {
        let same = |a: Option<(Row, &str)>, b: Option<(Row, &str)>| match (a, b) {
            (Some((r, m)), Some((s, n))) => std::ptr::eq(r, s) && m == n,
            (a, b) => a.is_none() && b.is_none(),
        };
        for class in MEMBERS.iter().step_by(7) {
            let all = names(class);
            let shorter = all.keys().map(|n| n.get(1..).unwrap_or(""));
            for name in all.keys().copied().chain(shorter).step_by(3) {
                assert!(
                    same(find_in_text(class, name), all.get(name).copied()),
                    "{} {name}",
                    class.0
                );
            }
        }
    }
}
