//! Classes whose class is not `type` itself but one that Python code derives
//! from it.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, type_error, type_name};
use crate::parsing::pyobj::Obj;

use super::classes::{self, Found, PyClass};
use super::{PyObj, Scope};

const TYPE: &str = "builtins.type";
const ABC_META: &str = "abc.ABCMeta";
const MANAGED: &str = "sympy.core.assumptions.ManagedProperties";

thread_local! {
    /// The scope around the `class` statement that runs.
    static OUTER: RefCell<Option<Rc<Scope>>> = const { RefCell::new(None) };
}

/// Whether `target` is `type` or one of the classes derived from it that are
/// known here.
pub(super) fn is_type(target: &str) -> bool {
    matches!(target, TYPE | ABC_META | MANAGED)
}

/// What a class derived from `type` inherits, but for what every object has.
pub(super) fn type_has(name: &str) -> bool {
    matches!(
        name,
        "__call__"
            | "__prepare__"
            | "__instancecheck__"
            | "__subclasscheck__"
            | "__subclasses__"
            | "__bases__"
            | "__base__"
            | "__mro__"
            | "mro"
            | "__name__"
            | "__qualname__"
            | "__or__"
            | "__ror__"
    )
}

/// The class that a `class` statement names as its metaclass, and whether it
/// is `ABCMeta` or derives from it.
pub(super) fn named(o: &Obj) -> (Option<Rc<PyClass>>, bool) {
    let of =
        |target: &str| classes_of(o).any(|b| matches!(&b, Obj::Entry(e) if e.target == target));
    match o {
        Obj::Entry(e) if e.target == TYPE => (None, false),
        Obj::Entry(e) if e.target == ABC_META => (None, true),
        Obj::Run(p) if let Some(c) = p.class().filter(|c| is_metaclass(c)) => {
            (Some(c.clone()), of(ABC_META))
        }
        _ => not_ported("a class with this metaclass"),
    }
}

fn classes_of(o: &Obj) -> impl Iterator<Item = Obj> {
    let c = match o {
        Obj::Run(p) => p.class().map(classes::mro),
        _ => None,
    };
    c.unwrap_or_default().into_iter()
}

/// Whether the class derives from `type`.
pub(super) fn is_metaclass(c: &Rc<PyClass>) -> bool {
    (classes::mro(c).iter()).any(|b| matches!(b, Obj::Entry(e) if is_type(e.target)))
}

/// The most derived one of the metaclass that is given and those of the
/// bases.
pub(super) fn winner(given: Option<Rc<PyClass>>, bases: &[Obj]) -> Option<Rc<PyClass>> {
    let mut best = given;
    for b in bases {
        let Obj::Run(p) = b else { continue };
        let Some(m) = p.class().and_then(|c| c.meta.clone()) else {
            continue;
        };
        best = match best {
            Some(w) if classes::issubclass(&classes::object(&w), &classes::object(&m)) => Some(w),
            Some(w) if !classes::issubclass(&classes::object(&m), &classes::object(&w)) => {
                type_error(
                    "metaclass conflict: the metaclass of a derived class must be a (non-strict) subclass of the metaclasses of all its bases",
                )
            }
            _ => Some(m),
        };
    }
    best
}

/// `meta(name, bases, attributes, **keywords)` for a `class` statement in
/// the scope `outer`; `defined` gets the class before its `__init__` runs.
pub(super) fn define(
    meta: &Rc<PyClass>,
    name: &str,
    bases: Vec<Obj>,
    attributes: Vec<(String, Obj)>,
    keywords: Vec<(String, Obj)>,
    outer: &Rc<Scope>,
    defined: impl FnOnce(&Rc<PyClass>),
) -> Obj {
    if !matches!(classes::find(meta, "__prepare__", None), Found::Outside(_)) {
        not_ported("a metaclass with its own __prepare__");
    }
    let mut names = vec![
        (Obj::str("__module__"), Obj::str("__main__")),
        (Obj::str("__qualname__"), Obj::str(name)),
    ];
    names.extend(attributes.into_iter().map(|(k, v)| (Obj::str(&k), v)));
    let args = vec![Obj::str(name), Obj::tuple(bases), Obj::dict(names)];
    let before = OUTER.replace(Some(outer.clone()));
    let result = crate::error::catch(|| {
        let made = make(meta, args.clone(), keywords.clone());
        if let Obj::Run(p) = &made
            && let Some(c) = p.class()
        {
            defined(c);
        }
        initialise(meta, &made, args, keywords);
        made
    });
    OUTER.set(before);
    result.unwrap_or_else(|e| crate::error::reraise(e))
}

/// `meta(*args, **kw)`
pub(super) fn call(meta: &Rc<PyClass>, args: Args) -> Obj {
    let made = make(meta, args.pos.clone(), args.kw.clone());
    initialise(meta, &made, args.pos, args.kw);
    made
}

fn make(meta: &Rc<PyClass>, args: Vec<Obj>, kw: Vec<(String, Obj)>) -> Obj {
    let class = classes::object(meta);
    match classes::find(meta, "__new__", None) {
        Found::Own(f) => {
            let mut pos = vec![class.clone()];
            pos.extend(args);
            eval::call(&classes::unbound(f, &class), pos, kw)
        }
        _ => new_class(&class, args, kw),
    }
}

fn initialise(meta: &Rc<PyClass>, made: &Obj, args: Vec<Obj>, kw: Vec<(String, Obj)>) {
    if !classes::is_instance(made, &classes::object(meta)) {
        return;
    }
    match classes::find(meta, "__init__", None) {
        Found::Own(f) => drop(classes::with_self(&f, made, Args::new(args, kw))),
        Found::Outside(b) => type_init(&b),
        Found::Nothing => {}
    }
}

/// `type.__init__`, or that of a class of SymPy derived from it.
pub(super) fn type_init(base: &Obj) {
    if matches!(base, Obj::Entry(e) if e.target == MANAGED) {
        crate::ctx::warn_deprecated();
    }
}

/// `type.__new__(meta, name, bases, attributes, **kw)`
pub(super) fn new_class(meta: &Obj, args: Vec<Obj>, kw: Vec<(String, Obj)>) -> Obj {
    let (meta, abstract_) = named(meta);
    let [Obj::Str(name), Obj::Tuple(bases), Obj::Dict(names)] = args.as_slice() else {
        let given: Vec<String> = args.iter().map(type_name).map(|t| t.to_string()).collect();
        type_error(format!(
            "type.__new__() takes a str, a tuple and a dict, not {}",
            given.join(", ")
        ));
    };
    let mut attributes = Vec::new();
    for (k, v) in names.borrow().iter() {
        let Obj::Str(k) = k else {
            not_ported("a class with attributes whose names are no text");
        };
        // (what `define` has added)
        let added = match &**k {
            "__module__" => matches!(v, Obj::Str(v) if **v == *"__main__"),
            "__qualname__" => matches!(v, Obj::Str(v) if v == name),
            _ => false,
        };
        if !added {
            attributes.push((k.to_string(), v.clone()));
        }
    }
    let meta = winner(meta, bases);
    let outer = OUTER.with_borrow(Clone::clone);
    let made = PyClass::new(name, bases.to_vec(), attributes, outer, meta, abstract_);
    classes::finish(&Rc::new(made), kw)
}

/// `cls.name` of an attribute that only the metaclass has (or, if `first`,
/// that goes before those of the class).
pub(super) fn attribute(c: &Rc<PyClass>, name: &str, first: bool) -> Option<Obj> {
    let meta = c.meta.as_ref()?;
    let me = classes::object(c);
    let class = classes::object(meta);
    match classes::find(meta, name, None) {
        Found::Own(v) => {
            let property = matches!(&v, Obj::Run(p) if matches!(&**p, PyObj::Property(..)));
            (property || !first).then(|| classes::bound(v, &me, &class))
        }
        _ if first => None,
        _ => match classes::find(meta, "__getattr__", None) {
            Found::Own(f) => Some(classes::with_self(
                &f,
                &me,
                Args::new(vec![Obj::str(name)], vec![]),
            )),
            _ => None,
        },
    }
}

/// `type(cls)`
pub(in crate::parsing) fn class_of_class(c: &Rc<PyClass>) -> Obj {
    if let Some(m) = &c.meta {
        return classes::object(m);
    }
    let is_abstract = |b: &Obj| match b {
        Obj::Entry(e) => e.target == "abc.ABC",
        Obj::Run(p) => p.class().is_some_and(|c| c.abstract_),
        _ => false,
    };
    let target = match classes::mro(c).iter().any(is_abstract) {
        true => ABC_META,
        false => TYPE,
    };
    dispatch::object(target, true)
}

/// The class and the metaclass of `super()` in a method of a metaclass,
/// whose first argument is the class `c` and which `after` defines.
pub(super) fn of_super(c: &Rc<PyClass>, after: &Rc<PyClass>) -> Option<Rc<PyClass>> {
    let meta = c.meta.as_ref()?;
    let after = classes::object(after);
    let has = |c: &Rc<PyClass>| (classes::mro(c).iter()).any(|b| classes::same_class(b, &after));
    (!has(c) && has(meta)).then(|| meta.clone())
}

/// `type.name(cls, *args)`, for what `super().name` finds.
pub(super) fn method(base: &Obj, name: &str, me: &Obj, args: Args) -> Obj {
    let class = |o: &Obj| match o {
        Obj::Run(p) => p.class().cloned(),
        _ => None,
    };
    match (name, class(me)) {
        ("__init__", _) => {
            type_init(base);
            Obj::None
        }
        ("__call__", Some(c)) => classes::new(&c, args),
        ("mro", Some(c)) => Obj::list(classes::mro(&c)),
        ("__instancecheck__", _) => Obj::Bool(classes::is_instance(&args.pos[0], me)),
        ("__subclasscheck__", _) => Obj::Bool(classes::issubclass(&args.pos[0], me)),
        ("__setattr__", Some(_)) => {
            let [Obj::Str(n), v] = args.pos.as_slice() else {
                type_error("expected 2 arguments")
            };
            classes::set_attribute(me, n, v.clone());
            Obj::None
        }
        ("__repr__" | "__str__", Some(c)) => match classes::class_text(&c) {
            Some(t) => Obj::str(&t),
            None => not_ported("the repr() of this class"),
        },
        ("__getattr__", Some(c)) => raise(
            ErrorKind::AttributeError,
            format!("type object '{}' has no such attribute", c.name),
        ),
        _ => not_ported(format!("type.{name} for a class with a metaclass")),
    }
}
