//! `hasattr(o, name)`: what the classes of SymPy and of Python define
//! ([`MEMBERS`]), and what an object has of its own.

use std::rc::Rc;

use crate::error::{ErrorKind, catch, catch_kind, not_ported, reraise};
use crate::expr::Expr;
use crate::generated::{CLASSES, Tag};
use crate::testing;

use super::eval::{getattr, type_name};
use super::generated_members::MEMBERS;
use super::namespace::NsKind;
use super::pyobj::Obj;

type Row = &'static (&'static str, usize, &'static [usize], &'static str);

fn row(path: &str) -> Option<Row> {
    let i = MEMBERS.binary_search_by_key(&path, |r| r.0).ok()?;
    Some(&MEMBERS[i])
}

/// How a class defines a name.
#[derive(Clone, Copy, PartialEq)]
enum Found {
    /// A value: reading it cannot fail.
    Plain,
    /// A method.
    Method,
    /// A property.
    Code,
    /// A `__slots__` attribute, which may not be set.
    Slot,
}

/// `name` in the `__dict__` of the class or of one that it inherits from.
fn lookup(class: Row, name: &str) -> Option<Found> {
    let own = |r: Row| {
        r.3.split(' ').find_map(|n| {
            let rest = n.strip_prefix(name)?;
            match rest {
                "" | "=" => Some(Found::Plain),
                "*" => Some(Found::Code),
                "+" => Some(Found::Slot),
                "(" => Some(Found::Method),
                _ => None,
            }
        })
    };
    own(class).or_else(|| class.2.iter().find_map(|i| own(&MEMBERS[*i])))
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

/// `getattr(o, name)` as [`getattr`], and `o.name` for a method that is only
/// known as `o.name(...)`.
pub(super) fn read(o: &Obj, name: &str) -> Obj {
    match catch(|| getattr(o, name)) {
        Ok(v) => v,
        Err(e) if e.kind == ErrorKind::NotPortedYet && is_method(o, name) => {
            Obj::Method(Rc::new((o.clone(), name.to_string())))
        }
        Err(e) => reraise(e),
    }
}

/// Whether the object's class has a method of this name.
fn is_method(o: &Obj, name: &str) -> bool {
    let class = path_of(o);
    (class.as_deref().and_then(row)).and_then(|c| lookup(c, name)) == Some(Found::Method)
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
    let class = row(path)?;
    let mro = std::iter::once(class).chain(class.2.iter().map(|i| &MEMBERS[*i]));
    (mro.filter(|r| {
        r.3.split(' ')
            .any(|n| n.trim_end_matches(['*', '+', '=', '(']) == name)
    }))
    .map(|r| r.0)
    .next()
}

/// Whether `name` is a function in the class of this path, or in the first of
/// its MRO that has the name.
pub(super) fn is_function(path: &str, name: &str) -> bool {
    let owner = owner(path, name).and_then(row);
    owner.is_some_and(|r| r.3.split(' ').any(|n| n.trim_end_matches('(') == name))
}

/// Whether the class `a` derives from `b`, for classes of the table. (Others
/// than SymPy's and Python's own can have classes registered.)
pub(super) fn derives(a: &str, b: &str) -> Option<bool> {
    let (x, y) = (row(a)?, row(b)?);
    let plain = |p: &str| p.starts_with("sympy.") || p.starts_with("builtins.");
    let mut mro = x.2.iter().map(|i| MEMBERS[*i].0);
    (plain(a) && plain(b)).then(|| a == b || mro.any(|m| m == y.0))
}

/// The path of the object's class.
fn path_of(o: &Obj) -> Option<String> {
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
    catch_kind(ErrorKind::AttributeError, || getattr(o, name)).is_some()
}

/// `Basic.__new__` sets its slots.
fn is_basic_slot(e: &Expr, name: &str) -> bool {
    e.is_a(Tag::Basic) && matches!(name, "_args" | "_mhash" | "_assumptions")
}

/// `hasattr(o, name)`; `None` for an object of an unknown class.
pub(super) fn hasattr(o: &Obj, name: &str) -> Option<bool> {
    // (an `AttributeError` of these properties is SymPy's own mistake)
    let safe =
        matches!(o, Obj::Expr(_)) && ["_eval_", "is_", "__"].iter().any(|p| name.starts_with(p));
    if name == "__abstractmethods__" {
        not_ported("hasattr of __abstractmethods__");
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
            Some(Found::Plain | Found::Method) => true,
            Some(_) => readable(o, name),
            None if matches!(o, Obj::UndefFunction(_)) => readable(o, name),
            None => false,
        });
    }
    let class = row(&path_of(o)?)?;
    let set = match o {
        Obj::Inst(i) => i.find(name).is_some(),
        Obj::Expr(e) => is_basic_slot(e, name),
        _ => false,
    };
    Some(match lookup(class, name) {
        Some(Found::Plain | Found::Method) => true,
        Some(_) if safe => true,
        Some(Found::Slot) if set => true,
        Some(_) => readable(o, name),
        None if set => true,
        None if lookup(class, "__getattr__").is_some() || lookup(class, "__dict__").is_some() => {
            readable(o, name)
        }
        None => false,
    })
}

/// Whether a class of this path is in the tables.
pub(super) fn is_class(path: &str) -> bool {
    row(path).is_some()
}
