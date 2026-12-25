//! What crates built on this one add to the names of [`super::routes`]:
//! functions by module path, and objects of Python classes that are no
//! `Basic` (such as `DiophantineSolutionSet`).
//!
//! A domain crate calls [`register`] once, from its `install()`; the facade
//! crate's `rsympy::install()` calls them all.
//!
//! [`obj_text`] and [`parse_text`] are the text form of such objects and of
//! what they hold, and [`DefaultDict`] is `collections.defaultdict(int)`.

use std::cell::RefCell;
use std::rc::Rc;
use std::sync::RwLock;

use rsympy_num::Int;

use crate::error::not_ported;
use crate::testing;

use super::areas::Area;
use super::dispatch;
use super::eval::{self, Args};
use super::pyobj::Obj;
use super::routes;
use super::stringio::{STRING_IO, StringIO};
use crate::basic::Pattern;

/// An argument of `atoms`, `replace` or `count` that is a class or an
/// object of a class; nothing in an expression is an object of the class of a
/// function such as `sqrt`.
pub fn pattern(o: &Obj) -> Pattern {
    if routes::is_function_object(o) {
        Pattern::Never
    } else {
        routes::pattern(o)
    }
}

/// `f(target, args)` calls the function or class whose `module.qualname` is
/// `target`, or hands the arguments back when it does not know it.
pub type FunctionRoute = fn(&str, Args) -> Result<Obj, Args>;

static ROUTES: RwLock<Vec<FunctionRoute>> = RwLock::new(Vec::new());

/// Adds a crate's functions. Adding the same route again does nothing.
pub fn register(route: FunctionRoute) {
    let mut routes = ROUTES.write().expect("no panic while it is held");
    if !routes.iter().any(|r| std::ptr::fn_addr_eq(*r, route)) {
        routes.push(route);
    }
}

/// Calls the function a crate registered as `target`, or hands the
/// arguments back.
pub fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    // (a route may call other routes, so the lock is not held meanwhile)
    let routes = ROUTES.read().expect("no panic while it is held").clone();
    for route in routes {
        args = match route(target, args) {
            Ok(v) => return Ok(v),
            Err(args) => args,
        };
    }
    Err(args)
}

/// Reads an object back from `(class, text)`, the form in which
/// `oracle/suite/codec.py` writes it (`{"obj": [class, text]}`); None for
/// a class the crate does not have.
pub type ObjectReader = fn(&str, &str) -> Option<Obj>;

static READERS: RwLock<Vec<ObjectReader>> = RwLock::new(Vec::new());

/// Adds a crate's classes.
pub fn register_reader(reader: ObjectReader) {
    let mut readers = READERS.write().expect("no panic while it is held");
    if !readers.iter().any(|r| std::ptr::fn_addr_eq(*r, reader)) {
        readers.push(reader);
    }
}

/// The object that `text` describes, if a crate has its class.
pub fn read_object(class: &str, text: &str) -> Option<Obj> {
    if class == DEFAULTDICT {
        return DefaultDict::read(text);
    }
    if class == STRING_IO {
        return StringIO::read(text);
    }
    if class == super::core::mpnum::CONSTANT {
        return super::core::mpnum::read_constant(text);
    }
    let readers = READERS.read().expect("no panic while it is held").clone();
    readers.iter().find_map(|r| r(class, text))
}

/// An object of a Python class that is no `Basic`.
pub trait PyObject {
    /// `module.qualname` of its class.
    fn class(&self) -> &'static str;

    fn as_any(&self) -> &dyn std::any::Any;

    /// The text that `oracle/suite/codec.py` writes for it; the first
    /// `New_` in it has the number 1.
    fn text(&self) -> String;

    /// The value of the builtin base (`set`, ...) that the printers print,
    /// for a class they have no method for.
    fn builtin(&self) -> Option<Obj> {
        None
    }

    /// `repr(obj)`, and `str(obj)` of a class without a `__str__`.
    fn repr(&self) -> Option<String> {
        None
    }

    /// `a == b` in Python.
    fn eq(&self, other: &Obj) -> bool;

    /// `a is b` of two equal objects, where that can be told.
    fn same(&self, other: &Obj) -> Option<bool> {
        let _ = other;
        None
    }

    /// `bool(obj)`.
    fn truthy(&self) -> bool {
        not_ported(format!("bool() of a {}", self.class()))
    }

    /// `obj.name`, if that is a value; a method gives None.
    fn attribute(&self, name: &str) -> Option<Obj> {
        let _ = name;
        None
    }

    /// `obj.name(*args, **kwargs)`.
    fn method(&self, name: &str, args: Args) -> Obj {
        let _ = args;
        not_ported(format!("the method {name} of a {}", self.class()))
    }

    /// `obj[idx]`.
    fn subscript(&self, idx: &Obj) -> Obj {
        let _ = idx;
        not_ported(format!("indexing a {}", self.class()))
    }

    /// `item in obj`; None where the class does not say.
    fn contains(&self, item: &Obj) -> Option<bool> {
        let _ = item;
        None
    }

    /// `obj[idx] = value`.
    fn set_item(&self, idx: &Obj, value: &Obj) {
        let _ = (idx, value);
        not_ported(format!("item assignment to a {}", self.class()))
    }

    /// `del obj[idx]`.
    fn delete_item(&self, idx: &Obj) {
        let _ = idx;
        not_ported(format!("deleting an item of a {}", self.class()))
    }

    /// `len(obj)`.
    fn length(&self) -> usize {
        not_ported(format!("len() of a {}", self.class()))
    }

    /// `obj(*args, **kwargs)`.
    fn call(&self, args: Args) -> Obj {
        let _ = args;
        not_ported(format!("calling a {}", self.class()))
    }

    /// `list(obj)`.
    fn iterate(&self) -> Vec<Obj> {
        not_ported(format!("iterating a {}", self.class()))
    }
}

// ---------------------------------------------------------------------------
// the text form (`oracle/suite/codec.py`)

/// The text of a Python value inside an object. `next` is the number of the
/// next `New_`.
pub fn obj_text(o: &Obj, next: &mut u64) -> String {
    let mut all = |v: &[Obj]| v.iter().map(|x| obj_text(x, next)).collect::<Vec<_>>();
    match o {
        Obj::None => "None".into(),
        Obj::Bool(b) => if *b { "True" } else { "False" }.into(),
        Obj::Int(i) => i.to_string(),
        Obj::Str(s) => super::pyrepr::str_repr(s),
        Obj::Expr(e) => testing::encode(e),
        Obj::Tuple(v) if v.is_empty() => "()".into(),
        Obj::Tuple(v) => format!("({}, )", all(v).join(", ")),
        Obj::List(v) => format!("[{}]", all(&v.borrow()).join(", ")),
        Obj::Set(v) => {
            let mut items = all(&v.to_vec());
            items.sort();
            format!("Set_([{}])", items.join(", "))
        }
        Obj::Dict(d) => {
            let items: Vec<String> = d
                .borrow()
                .iter()
                .map(|(k, v)| {
                    let k = obj_text(k, next);
                    format!("{k}: {}", obj_text(v, next))
                })
                .collect();
            format!("{{{}}}", items.join(", "))
        }
        Obj::Py(o) => match o.as_any().downcast_ref::<DefaultDict>() {
            Some(d) => d.text_from(next),
            None => not_ported(format!("a {} inside another object", o.class())),
        },
        o => not_ported(format!("the text of a {}", eval::type_name(o))),
    }
}

/// `New_(n, class, base, attributes)`.
pub fn new_text(class: &str, base: &Obj, attributes: Vec<(&str, Obj)>, next: &mut u64) -> String {
    if class == "sympy.polys.rings.PolyElement" {
        // (see routes_ring_series.rs)
        not_ported("an element of a ring with the order of a set of symbols");
    }
    let n = *next;
    *next += 1;
    let base = obj_text(base, next);
    let attributes = attributes
        .into_iter()
        .map(|(k, v)| (Obj::str(k), v))
        .collect();
    let attributes = obj_text(&Obj::Dict(Rc::new(RefCell::new(attributes))), next);
    format!("New_({n}, '{class}', {base}, {attributes})")
}

/// The items of `text` between its commas, and for a dict its colons; what
/// is inside brackets or quotes stays together.
fn split_text(text: &str, sep: char) -> Option<Vec<&str>> {
    let (mut out, mut start, mut depth) = (vec![], 0, 0usize);
    let mut quote = None;
    let mut chars = text.char_indices();
    while let Some((i, c)) = chars.next() {
        match (quote, c) {
            (Some(_), '\\') => {
                chars.next();
            }
            (Some(q), c) if c == q => quote = None,
            (Some(_), _) => {}
            (None, '\'' | '"') => quote = Some(c),
            (None, '(' | '[' | '{') => depth += 1,
            (None, ')' | ']' | '}') => depth = depth.checked_sub(1)?,
            (None, c) if c == sep && depth == 0 => {
                out.push(text[start..i].trim());
                start = i + c.len_utf8();
            }
            _ => {}
        }
    }
    let last = text[start..].trim();
    if !last.is_empty() {
        out.push(last);
    }
    Some(out)
}

/// The value that [`obj_text`] wrote; None for a form it does not write.
pub fn parse_text(text: &str) -> Option<Obj> {
    let inside = |open: &str, close: &str| text.strip_prefix(open)?.strip_suffix(close);
    let items =
        |t: &str| -> Option<Vec<Obj>> { split_text(t, ',')?.into_iter().map(parse_text).collect() };
    Some(match text {
        "None" => Obj::None,
        "True" => Obj::Bool(true),
        "False" => Obj::Bool(false),
        "builtins.int" => dispatch::object(text, true),
        _ => {
            if let Ok(i) = text.parse::<Int>() {
                Obj::Int(i)
            } else if let Some(t) = inside("(", ")") {
                Obj::tuple(items(t)?)
            } else if let Some(t) = inside("[", "]") {
                Obj::list(items(t)?)
            } else if let Some(t) = inside("Set_([", "])") {
                Obj::set(items(t)?)
            } else if let Some(t) = inside("{", "}") {
                let pairs = split_text(t, ',')?
                    .into_iter()
                    .map(|kv| match split_text(kv, ':')?[..] {
                        [k, v] => Some((parse_text(k)?, parse_text(v)?)),
                        _ => None,
                    })
                    .collect::<Option<Vec<_>>>()?;
                Obj::Dict(Rc::new(RefCell::new(pairs.into())))
            } else if text.starts_with("New_(") {
                let (class, ..) = parse_new(text)?;
                read_object(&class, text)?
            } else if let Some(t) = inside("'", "'") {
                if t.contains(['\\', '\'']) {
                    return None;
                }
                Obj::str(t)
            } else if ["Ref_(", "Shared_(", "Method_(", "FrozenSet_("]
                .iter()
                .any(|p| text.starts_with(p))
                || !text.contains(|c: char| c.is_ascii_alphabetic())
            {
                return None;
            } else {
                Obj::Expr(testing::parse(text))
            }
        }
    })
}

/// The class, base and attributes of a `New_(...)`.
pub type NewParts = (String, Obj, Vec<(String, Obj)>);

/// Reads a `New_(...)`.
pub fn parse_new(text: &str) -> Option<NewParts> {
    let parts = split_text(text.strip_prefix("New_(")?.strip_suffix(')')?, ',')?;
    let [_, class, base, attributes] = parts[..] else {
        return None;
    };
    let class = class.strip_prefix('\'')?.strip_suffix('\'')?.to_string();
    let Obj::Dict(attributes) = parse_text(attributes)? else {
        return None;
    };
    let attributes = attributes
        .borrow()
        .iter()
        .map(|(k, v)| match k {
            Obj::Str(k) => Some((k.to_string(), v.clone())),
            _ => None,
        })
        .collect::<Option<Vec<_>>>()?;
    Some((class, parse_text(base)?, attributes))
}

/// The pairs of a dict, `defaultdict`, `OrderedDict` or `ChainMap`.
pub fn pairs_of(o: &Obj) -> Option<Vec<(Obj, Obj)>> {
    crate::parsing::objects::facts::pairs_of(o)
}

const DEFAULTDICT: &str = "collections.defaultdict";

/// A `defaultdict(int)`, in insertion order.
#[derive(Default)]
pub struct DefaultDict(pub RefCell<crate::parsing::pydict::PyDict>);

impl DefaultDict {
    pub fn new(items: Vec<(Obj, Obj)>) -> DefaultDict {
        DefaultDict(RefCell::new(items.into()))
    }

    fn read(text: &str) -> Option<Obj> {
        // (others are read as an [`super::instance::Instance`])
        if !text.ends_with("{'default_factory': builtins.int})") || text.contains("float(") {
            return None;
        }
        let (_, base, attributes) = parse_new(text)?;
        let Obj::Dict(d) = base else { return None };
        match &attributes[..] {
            [(k, Obj::Entry(e))] if k == "default_factory" && e.target == "builtins.int" => {}
            _ => return None,
        }
        let items = d.borrow().to_vec();
        Some(Obj::Py(Rc::new(DefaultDict::new(items))))
    }

    /// `d[key]`, which adds a missing key.
    pub fn get(&self, key: &Obj) -> Obj {
        if let Some((_, v)) = self.0.borrow().iter().find(|(k, _)| eval::py_eq(k, key)) {
            return v.clone();
        }
        let zero = Obj::Int(Int::ZERO);
        self.0.borrow_mut().push((key.clone(), zero.clone()));
        zero
    }

    fn text_from(&self, next: &mut u64) -> String {
        let base = Obj::Dict(Rc::new(RefCell::new(self.0.borrow().clone())));
        let n = *next;
        *next += 1;
        let base = obj_text(&base, next);
        format!("New_({n}, '{DEFAULTDICT}', {base}, {{'default_factory': builtins.int}})")
    }
}

impl PyObject for DefaultDict {
    fn class(&self) -> &'static str {
        DEFAULTDICT
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        self.text_from(&mut 1)
    }

    fn eq(&self, other: &Obj) -> bool {
        let dict = |d: &RefCell<crate::parsing::pydict::PyDict>| {
            Obj::Dict(Rc::new(RefCell::new(d.borrow().clone())))
        };
        let other = match other {
            Obj::Dict(_) => other.clone(),
            Obj::Py(o) => match o.as_any().downcast_ref::<DefaultDict>() {
                Some(d) => dict(&d.0),
                None => return false,
            },
            _ => return false,
        };
        eval::py_eq(&dict(&self.0), &other)
    }

    fn truthy(&self) -> bool {
        !self.0.borrow().is_empty()
    }

    fn length(&self) -> usize {
        self.0.borrow().len()
    }

    fn subscript(&self, idx: &Obj) -> Obj {
        eval::check_hashable(idx);
        self.get(idx)
    }

    fn iterate(&self) -> Vec<Obj> {
        self.0.borrow().iter().map(|(k, _)| k.clone()).collect()
    }
}

/// How the evaluator reaches the above.
pub(super) const AREA: Area = Area {
    call,
    method: |o, name, args| match o {
        Obj::Py(o) => Ok(o.method(name, args)),
        _ => Err(args),
    },
    attribute: |o, name| match o {
        Obj::Py(p) => Some(
            p.attribute(name)
                .unwrap_or_else(|| Obj::Method(Rc::new((o.clone(), name.to_string())))),
        ),
        _ => None,
    },
    eq: |a, b| match (a, b) {
        (Obj::Elem(e), Obj::Py(_)) if let Some(v) = super::routes_puiseux::element_eq(e, b) => {
            Some(v)
        }
        (Obj::Py(x), o) | (o, Obj::Py(x)) => Some(x.eq(o)),
        _ => None,
    },
    subscript: |o, i| match o {
        Obj::Py(o) => Some(o.subscript(i)),
        _ => None,
    },
    iterate: |o| match o {
        Obj::Py(o) => Some(o.iterate()),
        _ => None,
    },
    call_object: |o, args| match o {
        Obj::Py(o) => Ok(o.call(args)),
        _ => Err(args),
    },
    ..Area::NONE
};
