//! NumPy for the Python code that rsympy runs: the names of the module, on
//! the arrays of `rsympy_numpy`.
//!
//! SymPy works without NumPy, and says so in several places
//! (`import_module('numpy')` gives None). So the package is absent, as in the
//! recordings of SymPy's tests, until [`install`] is called.
//!
//! What has numbers to work out is in [`functions`]; what only puts other
//! functions together is Python source, `source.py`.

pub(super) mod array;
mod dtype;
pub(super) mod functions;
mod item;
mod random;

use std::cell::{Cell, RefCell};
use std::rc::Rc;
use std::sync::OnceLock;

use rsympy_num::{HashMap, HashSet};
use rsympy_numpy as np;

use super::areas::Area;
use super::ast::Kind;
use super::eval::{Args, type_name};
use super::pyobj::Obj;
use super::{dispatch, eval, matplotlib, objects, pyrun, scipy};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use array::Array;
pub(crate) use array::given;
pub(super) use array::{asarray, flat, object, to_obj};
pub(crate) use item::{Item, item_of, printed_as_python};
pub(super) use item::{float64, new_float64};

pub(super) type Nd = np::NdArray<Item>;

/// The version that is copied.
const VERSION: &str = "2.5.5";

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
}

/// Whether the package can be imported.
#[inline(always)]
pub(crate) fn on() -> bool {
    ON.get()
}

/// Makes `import numpy` work in this thread (`true`), or fail as it does
/// where NumPy is not installed.
pub fn install(there: bool) {
    if ON.replace(there) != there {
        pyrun::glue::forget();
    }
    random::forget();
}

fn type_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::TypeError, m)
}

/// The value, or the exception raised.
pub(super) fn got<T>(r: np::Result<T>) -> T {
    r.unwrap_or_else(|e| {
        if e.kind == np::ErrorKind::LinAlg {
            let class = member("numpy.linalg", "LinAlgError").expect("it is in the source");
            pyrun::raise_made(&dispatch::call(&class, vec![Obj::str(&e.message)], vec![]));
        }
        let kind = match e.kind {
            np::ErrorKind::Type => ErrorKind::TypeError,
            // (AxisError is a ValueError)
            np::ErrorKind::Value | np::ErrorKind::LinAlg | np::ErrorKind::Axis => {
                ErrorKind::ValueError
            }
            np::ErrorKind::Index => ErrorKind::IndexError,
            np::ErrorKind::Overflow => ErrorKind::OverflowError,
            np::ErrorKind::NotPorted => not_ported(e.message),
        };
        raise(kind, e.message)
    })
}

/// Whether the object has a method or attribute of this name.
fn has(o: &Obj, name: &str) -> bool {
    let f = dispatch::object("builtins.hasattr", false);
    dispatch::call(&f, vec![o.clone(), Obj::str(name)], vec![]).truthy()
}

/// Whether the module at this path is one of numpy's that can be imported.
pub(super) fn is_module(path: &str) -> bool {
    on() && matches!(
        path,
        "numpy"
            | "numpy._native"
            | "numpy._written"
            | "numpy.exceptions"
            | "numpy.linalg"
            | "numpy.ma"
            | "numpy.random"
            | "numpy.testing"
            | "importlib.metadata"
    ) || scipy::is_module(path)
        || matplotlib::is_module(path)
}

static SOURCE: &str = include_str!("source.py");

/// `LinAlgError` and others.
static ERRORS: &str = include_str!("errors.py");

/// Functions of numpy that are Python there: polynomials, slopes.
static COPIED: &str = include_str!("generated_copied.py");

/// The functions, classes and values that a source defines.
struct Defined {
    source: &'static str,
    names: OnceLock<HashSet<&'static str>>,
}

static IN_SOURCE: Defined = Defined::new(SOURCE);
static IN_COPIED: Defined = Defined::new(COPIED);

impl Defined {
    const fn new(source: &'static str) -> Defined {
        Defined {
            source,
            names: OnceLock::new(),
        }
    }

    fn has(&self, name: &str) -> bool {
        let names = self.names.get_or_init(|| {
            let name = |line: &'static str| {
                let end = |line: &'static str, ends: &[char]| line.find(ends).map(|i| &line[..i]);
                if let Some(rest) = line.strip_prefix("def ") {
                    return end(rest, &['(']);
                }
                if let Some(rest) = line.strip_prefix("class ") {
                    return end(rest, &['(', ':']);
                }
                let (name, _) = line.split_once(" =")?;
                name.chars()
                    .all(|c| c.is_alphanumeric() || c == '_')
                    .then_some(name)
            };
            self.source.lines().filter_map(name).collect()
        });
        names.contains(name)
    }
}

thread_local! {
    /// What [`member`] gave for the functions and classes of numpy, which are
    /// entries of a table.
    static FOUND: RefCell<HashMap<Box<str>, Obj>> = RefCell::default();
}

/// The little of `numpy.ma` that SymPy uses: arrays without masked items.
const MASKED: &str = include_str!("masked.py");

/// `module.name`.
pub(super) fn member(module: &str, name: &str) -> Option<Obj> {
    if module.starts_with("scipy") {
        return scipy::member(module, name);
    }
    if module.starts_with("matplotlib") || module.starts_with("mpl_toolkits") {
        return matplotlib::member(module, name);
    }
    if module == "numpy"
        && let Some(o) = found(name)
    {
        return Some(o);
    }
    let o = new_member(module, name);
    if module == "numpy"
        && let Some(o @ Obj::Entry(_)) = &o
        && on()
    {
        FOUND.with(|f| f.borrow_mut().insert(name.into(), o.clone()));
    }
    o
}

/// The function `name` of the module `numpy`, if it was asked for before.
#[inline]
pub(super) fn of_module(module: &Obj, name: &str) -> Option<Obj> {
    if !on() || objects::module_name(module).as_deref() != Some("numpy") {
        return None;
    }
    found(name)
}

/// A function or class of `numpy` that was asked for before.
#[inline]
fn found(name: &str) -> Option<Obj> {
    if !on() {
        return None;
    }
    FOUND.with(|f| f.borrow().get(name).cloned())
}

fn new_member(module: &str, name: &str) -> Option<Obj> {
    let path = format!("{module}.{name}");
    if is_module(&path) {
        return Some(objects::module(&path));
    }
    if path == "importlib.metadata.version" {
        return Some(pyrun::glue::defined_in(module, SOURCE, "metadata_version"));
    }
    if module == "numpy.ma" && matches!(name, "array" | "concatenate" | "MaskedArray") {
        return Some(pyrun::glue::defined_in(module, MASKED, name));
    }
    if module == "numpy._native" {
        return Some(dispatch::object(&path, false));
    }
    if matches!(
        &*path,
        "numpy.linalg.LinAlgError"
            | "numpy.exceptions.RankWarning"
            | "numpy._written.UFuncTypeError"
    ) {
        return Some(pyrun::glue::defined_in(module, ERRORS, name));
    }
    if matches!(module, "numpy._written" | "numpy.exceptions") {
        let name = source_name(module, name);
        return IN_SOURCE
            .has(&name)
            .then(|| pyrun::glue::defined_in(module, SOURCE, &name));
    }
    let known = names().get(module)?;
    if !name.starts_with("__") && !known.iter().any(|v| v.contains(&name)) {
        return None;
    }
    if module == "numpy" {
        let float = |x: f64| Some(Obj::Float(x));
        match name {
            "pi" => return float(std::f64::consts::PI),
            "e" => return float(std::f64::consts::E),
            "euler_gamma" => return float(0.577_215_664_901_532_9),
            "inf" => return float(f64::INFINITY),
            "nan" => return float(f64::NAN),
            "newaxis" => return Some(Obj::None),
            "True_" | "False_" => {
                let truth = np::Scalar::Bool(name == "True_");
                return Some(item::scalar(np::DType::Bool, truth));
            }
            "__version__" => return Some(Obj::str(VERSION)),
            "float128" => return member(module, "longdouble"),
            "complex256" => return member(module, "clongdouble"),
            "bool_" => return Some(dispatch::object("numpy.bool", true)),
            _ => {}
        }
        if let Some(t) = np::DType::from_name(name)
            && name.len() > 1
        {
            return Some(dispatch::object(item::path_of(t), true));
        }
        if dtype::is_class(name) && name != "vectorize" {
            return Some(dispatch::object(&path, true));
        }
    }
    if name.starts_with("__") {
        return None;
    }
    let own = source_name(module, name);
    if IN_SOURCE.has(&own) {
        return Some(pyrun::glue::defined_in(module, SOURCE, &own));
    }
    if module == "numpy" && IN_COPIED.has(name) {
        return Some(pyrun::glue::defined_in(module, COPIED, name));
    }
    Some(dispatch::object(&path, false))
}

/// The classes in `sympy.physics.quantum.matrixutils`.
pub(super) fn quantum_class(name: &str) -> Option<Obj> {
    let there = on() && name == "numpy_ndarray";
    there
        .then(|| dispatch::object("numpy.ndarray", true))
        .or_else(|| scipy::quantum_class(name))
}

/// The name in `source.py`: `testing_assert_allclose`.
fn source_name(module: &str, name: &str) -> String {
    match module.strip_prefix("numpy.") {
        Some(part) => format!("{part}_{name}"),
        None => name.to_string(),
    }
}

/// `numpy.name(*args)` from inside.
fn call_named(name: &str, args: Args) -> Obj {
    functions::call(name, args).unwrap_or_else(|_| not_ported(format!("numpy.{name}")))
}

fn array_of(o: &Obj) -> Option<&Array> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref(),
        _ => None,
    }
}

/// The number of Python that one of numpy's is.
pub(super) fn python_value(o: &Obj) -> Option<Obj> {
    item::numpy_number(o).map(|(_, x)| item::python(x))
}

/// `operator.index(o)` of one of numpy's whole numbers.
pub(super) fn whole_number(o: &Obj) -> Option<rsympy_num::Int> {
    match item::numpy_number(o)? {
        (t, np::Scalar::Int(n)) if t != np::DType::Bool => Some(n.into()),
        _ => None,
    }
}

fn is_ours(o: &Obj) -> bool {
    array::is_array(o) || item::numpy_number(o).is_some()
}

/// `numpy.array(o)`.
pub(crate) fn array(o: &Obj) -> Obj {
    object(asarray(o, None))
}

/// Whether the object is an array, or a sparse matrix of scipy's.
pub(crate) fn is_foreign(o: &Obj) -> bool {
    on() && array::is_array(o) || scipy::is_sparse(o)
}

/// Whether objects of the class at this path are numbers of numpy's.
pub(crate) fn is_number(path: &str) -> bool {
    on() && item::dtype_of_path(path).is_some()
}

/// The path of the class of a value of numpy's.
pub(super) fn class_of(o: &Obj) -> Option<&'static str> {
    if !on() {
        return None;
    }
    match o {
        Obj::Py(p) if p.class().starts_with("numpy.") || matplotlib::owns(p.class()) => {
            Some(p.class())
        }
        Obj::Inst(i) if i.path().starts_with("numpy.") => Some(i.path()),
        _ => None,
    }
}

/// `isinstance(o, class)` where one of them is numpy's.
pub(super) fn isinstance(o: &Obj, class: &str) -> Option<bool> {
    match class_of(o) {
        Some(path) if matplotlib::owns(path) => Some(matplotlib::derives(path, class)),
        Some(path) => Some(dtype::derives(path, class)),
        None if on() && (class.starts_with("numpy.") || matplotlib::owns(class)) => Some(false),
        None => None,
    }
}

/// `str(o)` or `repr(o)` of an array, a number or a class of numpy's.
pub(super) fn text(o: &Obj, repr: bool) -> Option<String> {
    if !on() {
        return None;
    }
    if let Obj::Entry(e) = o
        && let Some(name) = e.target.strip_prefix("numpy.")
    {
        return Some(if np::is_ufunc(name) {
            format!("<ufunc '{name}'>")
        } else if e.kind == super::namespace::NsKind::Type {
            format!("<class '{}'>", e.target)
        } else {
            not_ported(format!("the text of the function {}", e.target))
        });
    }
    if let Some((t, x)) = item::numpy_number(o) {
        let text = t.text(x);
        return Some(match (repr, t) {
            (false, _) => text,
            (true, np::DType::Bool) => format!("np.{text}_"),
            // (a complex number has brackets of its own)
            (true, np::DType::Complex(_)) => {
                format!("np.{}({})", t.name(), text.trim_matches(['(', ')']))
            }
            (true, _) => format!("np.{}({text})", t.name()),
        });
    }
    if let Obj::Py(p) = o
        && (p.class() == "numpy.dtype" || p.class().starts_with("numpy.random."))
        && !repr
    {
        return Some(p.text());
    }
    match array_of(o) {
        Some(a) if repr => Some(super::ext::PyObject::text(a)),
        Some(a) => Some(a.str()),
        None => {
            let nd = given(o)?;
            Some(if repr { nd.repr("array") } else { nd.str() })
        }
    }
}

/// `bool(o)` of one of numpy's numbers or a recorded array.
pub(super) fn truthy(o: &Obj) -> Option<bool> {
    if !on() {
        return None;
    }
    match item::numpy_number(o) {
        Some((_, x)) => Some(x.truthy()),
        None => Some(got(given(o)?.truthy())),
    }
}

/// `len(a)` of an array that has one.
#[inline]
pub(super) fn len(o: &Obj) -> Option<usize> {
    array_of(o)?.first_length()
}

/// An array of `float64` (no `matrix`).
pub(super) fn array_of_floats(o: &Obj) -> Option<Nd> {
    let a = array_of(o).filter(|a| !a.matrix)?.nd();
    (a.dtype() == np::FLOAT64 && a.ndim() > 0).then_some(a)
}

/// The number in an array of no dimension.
pub(super) fn without_dimension(o: &Obj) -> Option<Obj> {
    let a = array_of(o).filter(|a| !a.matrix)?.nd();
    (a.ndim() == 0).then(|| array::first(&a))
}

/// The real number of Python that one of numpy's is, or the one in an array of
/// no dimension.
pub(super) fn as_python(o: &Obj) -> Option<Obj> {
    let item = without_dimension(o);
    let real = |o: &Obj| python_value(o).filter(|o| !matches!(o, Obj::Complex(..)));
    real(item.as_ref().unwrap_or(o)).or(item)
}

/// The items of an array of `float64` with one dimension.
pub(super) fn floats_of(o: &Obj) -> Option<Vec<f64>> {
    let a = array_of_floats(o).filter(|a| a.ndim() == 1)?;
    Some(a.items().floats().to_vec())
}

/// `-x` of a `float64`.
#[inline]
pub(super) fn negative(o: &Obj) -> Option<Obj> {
    Some(item::new_float64(-item::float64(o)?))
}

/// `name` for [`functions::call`], if this is a function of the module
/// `numpy` itself.
#[inline]
pub(super) fn function_at(e: &super::namespace::NsEntry) -> Option<&'static str> {
    let name = e.target.strip_prefix("numpy.")?;
    let here = e.kind != super::namespace::NsKind::Type && !name.contains('.');
    (here && on()).then_some(name)
}

/// Whether `o.name(...)` is a method of an array, which nothing else has a
/// say in.
#[inline]
pub(super) fn is_method(o: &Obj, name: &str) -> bool {
    array_of(o).is_some() && array::is_method(name)
}

/// `float(x)` and `abs(x)` of a `float64`.
#[inline]
pub(super) fn builtin_on_float(name: &str, o: &Obj) -> Option<Obj> {
    let x = item::float64(o)?;
    Some(match name {
        "float" => Obj::Float(x),
        "abs" => item::new_float64(x.abs()),
        _ => return None,
    })
}

/// The function on Python's floats that the function of numpy's at this path
/// is for a `float64`.
#[inline]
pub(super) fn on_floats(target: &str) -> Option<np::OnFloats> {
    np::on_floats(target.strip_prefix("numpy.")?)
}

/// `f(*args)` if each argument is a float of Python's or numpy's.
pub(super) fn call_on_floats(f: np::OnFloats, args: &[Obj]) -> Option<Obj> {
    let x = match (f, args) {
        (np::OnFloats::One(f), [x]) => f(item::any_float(x)?),
        (np::OnFloats::Two(f), [x, y]) => f(item::any_float(x)?, item::any_float(y)?),
        _ => return None,
    };
    Some(item::new_float64(x))
}

/// `a op b`, `a` or `b` a `float64` and the other one of Python's numbers or
/// a `float64` too.
#[inline]
pub(super) fn quick_binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if !matches!(a, Obj::Inst(_)) && !matches!(b, Obj::Inst(_)) || !on() {
        return None;
    }
    let (x, y) = item::two_floats(a, b)?;
    let r = match op {
        Kind::Add => x + y,
        Kind::Sub => x - y,
        Kind::Mult => x * y,
        Kind::Div => x / y,
        Kind::Pow if y == 2.0 => x * x,
        Kind::Pow => x.powf(y),
        _ => {
            let r = match op {
                Kind::Eq => x == y,
                Kind::NotEq => x != y,
                Kind::Lt => x < y,
                Kind::LtE => x <= y,
                Kind::Gt => x > y,
                Kind::GtE => x >= y,
                _ => return None,
            };
            return Some(item::scalar(np::DType::Bool, np::Scalar::Bool(r)));
        }
    };
    Some(item::new_float64(r))
}

/// `a[i]` of an array of `float64` with one dimension.
#[inline]
pub(super) fn quick_item(a: &Obj, i: i64) -> Option<Obj> {
    Some(item::new_float64(array_of(a)?.float_at(i)?))
}

/// Functions of Python's own on arrays and numbers of numpy's.
fn builtin(name: &str, args: &Args) -> Option<Obj> {
    if name == "issubclass" {
        if let [a @ Obj::Entry(e), Obj::Tuple(all)] = &args.pos[..]
            && e.target.starts_with("numpy.")
        {
            let one = |b: &Obj| {
                let f = dispatch::object("builtins.issubclass", false);
                dispatch::call(&f, vec![a.clone(), b.clone()], vec![]).truthy()
            };
            return Some(Obj::Bool(all.iter().any(one)));
        }
        let [Obj::Entry(a), Obj::Entry(b)] = &args.pos[..] else {
            return None;
        };
        return a
            .target
            .starts_with("numpy.")
            .then(|| Obj::Bool(dtype::derives(a.target, b.target)));
    }
    let o = args.pos.first()?;
    if name == "type" && args.pos.len() == 1 {
        return Some(dispatch::object(class_of(o)?, true));
    }
    // (nothing else here is about other objects)
    if !matches!(o, Obj::Py(_) | Obj::Inst(_) | Obj::Entry(_)) {
        return None;
    }
    if args.pos.len() == 1
        && let Some(v) = builtin_on_float(name, o)
    {
        return Some(v);
    }
    if name == "len"
        && let Some(n) = len(o)
    {
        return Some(Obj::Int(n.into()));
    }
    if name == "hasattr" {
        class_of(o)?;
        let Some(Obj::Str(attr)) = args.pos.get(1) else {
            return None;
        };
        let found = crate::error::catch(|| dispatch::attribute(o, attr));
        return Some(Obj::Bool(match (found, &**attr) {
            (_, "__iter__" | "__len__" | "__getitem__") => array::is_array(o),
            (Err(e), _) if e.kind == ErrorKind::NotPortedYet => crate::error::reraise(e),
            (r, _) => r.is_ok(),
        }));
    }
    if let ("str" | "repr", Some(t)) = (name, text(o, name == "repr")) {
        return Some(Obj::str(&t));
    }
    if !is_ours(o) {
        return None;
    }
    let nd = || array::asarray(o, None);
    Some(match name {
        "len" => Obj::Int(match nd().shape().first() {
            Some(n) => (*n).into(),
            None => type_error(format!("object of type '{}' has no len()", type_name(o))),
        }),
        "abs" => call_named("absolute", Args::new(vec![o.clone()], vec![])),
        "divmod" if args.pos.len() == 2 => Obj::tuple(
            (["floor_divide", "remainder"].iter())
                .map(|f| call_named(f, Args::new(args.pos.clone(), vec![])))
                .collect(),
        ),
        "float" => item::python(array::to_python(&nd(), np::FLOAT64)),
        "complex" if args.pos.len() == 1 => item::python(array::to_python(&nd(), np::COMPLEX128)),
        "int" if args.pos.len() == 1 => {
            // (an int of any size)
            let x = array::to_python(&nd(), np::DType::Object);
            dispatch::call(
                &dispatch::object("builtins.int", true),
                vec![item::python(x)],
                vec![],
            )
        }
        "round" => {
            let args = Args::new(args.pos.clone(), args.kw.clone());
            let whole = args.pos.len() == 1 && !array::is_array(o);
            let r = call_named("round", args);
            if whole {
                dispatch::call(&dispatch::object("builtins.int", true), vec![r], vec![])
            } else {
                r
            }
        }
        _ => return None,
    })
}

pub(crate) static AREA: Area = Area {
    call: |target, args| {
        if !on() {
            return Err(args);
        }
        if let Some(name) = target.strip_prefix("builtins.") {
            return builtin(name, &args).ok_or(args);
        }
        let Some(name) = target.strip_prefix("numpy.") else {
            return Err(args);
        };
        if let Some(t) = item::dtype_of_path(target) {
            return Ok(dtype::call(t, args));
        }
        match name.strip_prefix("random.") {
            Some(name) => Ok(random::call(name, args)),
            None => functions::call(name, args).map_err(|_| not_ported(target)),
        }
    },
    method: |o, name, args| {
        if !on() {
            return Err(args);
        }
        match o {
            Obj::Inst(_) if is_ours(o) => {
                Ok(array::method(&array::asarray(o, None), false, name, args))
            }
            Obj::Entry(e) if e.target.starts_with("numpy.") => {
                functions::ufunc_method(&e.target["numpy.".len()..], name, args)
            }
            _ => Err(args),
        }
    },
    attribute: |o, name| {
        if !on() {
            return None;
        }
        match o {
            Obj::Inst(_) if is_ours(o) => {
                let nd = array::asarray(o, None);
                if name == "__class__" {
                    return Some(dispatch::object(class_of(o)?, true));
                }
                array::attribute(&nd, false, name).or_else(|| {
                    let there = array::has(name, false)
                        || matches!(name, "is_integer" | "as_integer_ratio" | "__index__");
                    if !there {
                        raise(
                            ErrorKind::AttributeError,
                            format!("'{}' object has no attribute '{name}'", class_of(o)?),
                        );
                    }
                    Some(Obj::Method(Rc::new((o.clone(), name.to_string()))))
                })
            }
            Obj::Entry(e) if e.target.starts_with("numpy.") => match name {
                "__name__" | "__qualname__" => Some(Obj::str(e.name)),
                "__module__" => Some(Obj::str(e.target.rsplit_once('.')?.0)),
                "outer" | "reduce" | "accumulate" | "at" => {
                    Some(Obj::Method(Rc::new((o.clone(), name.to_string()))))
                }
                _ => None,
            },
            _ => None,
        }
    },
    binop: |op, a, b| if on() { array::binop(op, a, b) } else { None },
    unary: |op, a| if on() { array::unary(op, a) } else { None },
    subscript: |o, idx| match o {
        Obj::Inst(_) if on() && array::is_array(o) => {
            Some(dispatch::subscript(&array::object(given(o)?), idx))
        }
        _ => None,
    },
    iterate: |o| match o {
        Obj::Inst(_) if on() && array::is_array(o) => {
            Some(dispatch::iterate(&array::object(given(o)?)))
        }
        _ => None,
    },
    len: |o| match o {
        Obj::Inst(_) if on() => given(o).and_then(|a| a.shape().first().copied()),
        _ => None,
    },
    ..Area::NONE
};

/// `a op b` for a comparison that numpy works out.
pub(super) fn compare(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let ordinary = matches!(
        op,
        Kind::Eq | Kind::NotEq | Kind::Lt | Kind::LtE | Kind::Gt | Kind::GtE
    );
    if !ordinary || !on() {
        return None;
    }
    let simple = |o: &Obj| matches!(o, Obj::Int(_) | Obj::Str(_) | Obj::Float(_) | Obj::Expr(_));
    if simple(a) && simple(b) {
        return None;
    }
    array::binop(op, a, b)
}

/// Whether this is an `ndarray`.
pub(crate) fn is_array(o: &Obj) -> bool {
    on() && array::is_array(o)
}

/// `sympify` of a number of numpy's that is none of Python's as well, or of
/// an array of no dimension.
pub(super) fn converted(o: &Obj) -> Option<Expr> {
    if !on() {
        return None;
    }
    if let Some((t, x)) = item::numpy_number(o) {
        let precision = match t {
            np::DType::Float(16) => 11,
            np::DType::Float(32) => 24,
            _ => return eval::convert(&item::python(x)),
        };
        // _convert_numpy_types: Float(a, precision=np.finfo(a).nmant + 1)
        let v = Obj::Float(x.float());
        if !x.float().is_finite() {
            return eval::convert(&v);
        }
        let precision = Some(Obj::Int(precision.into()));
        return Some(super::calls::new_float(&v, None, precision));
    }
    if pyrun::classes::class_of(o).is_some_and(|c| c.name.ends_with("longdouble")) {
        return Some(eval::sympify_expr(&dispatch::method(
            o,
            "_sympy_",
            vec![],
            vec![],
        )));
    }
    let nd = given(o).filter(|a| a.ndim() == 0)?;
    eval::convert(&array::flat(&nd, true).remove(0))
}

/// `float(o)` of one of numpy's numbers.
pub(super) fn real(o: &Obj) -> Option<f64> {
    match item::numpy_number(o).filter(|_| on())? {
        (np::DType::Complex(_), _) => None,
        (_, x) => Some(x.float()),
    }
}

/// What `sympify` that is not strict gives for an array.
pub(super) fn sympified(o: &Obj) -> Option<Obj> {
    let (shape, flat) = entries(o)?;
    let class = dispatch::object(
        "sympy.tensor.array.dense_ndim_array.ImmutableDenseNDimArray",
        true,
    );
    let args = vec![Obj::list(flat), array::shape_obj(&shape)];
    Some(dispatch::call(&class, args, vec![]))
}

/// The shape of an array and its items in order.
pub(super) fn entries(o: &Obj) -> Option<(Vec<usize>, Vec<Obj>)> {
    if !on() {
        return None;
    }
    let nd = given(o)?;
    Some((nd.shape().to_vec(), array::flat(&nd, false)))
}

/// An array for `plotting`, whose arrays are simpler ones.
pub(crate) fn recorded(o: &Obj) -> Option<crate::plotting::array::NdArray> {
    use crate::plotting::array::{Data, NdArray};
    let nd = given(o)?;
    let data = match nd.dtype() {
        np::DType::Bool => Data::B(nd.to_bools()),
        np::DType::Int(_) | np::DType::UInt(_) => {
            let ints = (0..nd.size()).map(|i| match nd.number(i) {
                Some(np::Scalar::Int(n)) => n as i64,
                _ => unreachable!("integers"),
            });
            Data::I(ints.collect())
        }
        np::DType::Float(_) => Data::F(got(nd.to_floats())),
        np::DType::Complex(_) => Data::C(got(nd.to_complexes())),
        np::DType::Object => return None,
    };
    Some(NdArray::new(nd.shape().to_vec(), data))
}

/// The array that one of `plotting` is.
pub(crate) fn from_recorded(a: crate::plotting::array::NdArray) -> Obj {
    array::object(array::of_recorded(a))
}

/// The nested lists of numpy's numbers that an array is.
pub(crate) fn as_lists(o: &Obj) -> Option<Obj> {
    fn lists(o: Obj) -> Obj {
        if array::is_array(&o) {
            return Obj::list(dispatch::iterate(&o).into_iter().map(lists).collect());
        }
        o
    }
    (on() && array::is_array(o)).then(|| lists(o.clone()))
}

/// `import_module(name)` for a package that is there.
pub(super) fn import_module(name: &str) -> Option<Obj> {
    is_module(name).then(|| objects::module(name))
}

/// The names of each module: those of its `__all__`, and the others.
pub(super) type Names = HashMap<&'static str, [Vec<&'static str>; 2]>;

pub(super) fn names() -> &'static Names {
    static NAMES: OnceLock<Names> = OnceLock::new();
    NAMES.get_or_init(|| {
        let mut all = Names::default();
        let mut module = "";
        for line in include_str!("generated_names.txt").lines().skip(1) {
            let (kind, rest) = line.split_at(1);
            if kind == "[" {
                module = rest.trim_end_matches(']');
                continue;
            }
            let of = all.entry(module).or_default();
            of[usize::from(kind == "+")] = rest.split_ascii_whitespace().collect();
        }
        all
    })
}

/// Whether the real module, whose names are all known, has no such name.
pub(super) fn lacks(module: &str, name: &str) -> bool {
    if !on() {
        return false;
    }
    let known = names().get(module);
    !name.starts_with("__") && known.is_some_and(|k| !k.iter().any(|v| v.contains(&name)))
}

/// `name` after `import numpy; from numpy import *; from numpy.linalg import
/// *` (and `sympy.utilities.lambdify.NUMPY` around them).
pub(super) fn lambdify_name(name: &str) -> Option<Obj> {
    match name {
        "numpy" => return Some(objects::module("numpy")),
        "I" => return Some(Obj::Complex(0.0, 1.0)),
        "Heaviside" => return member("numpy", "heaviside"),
        "Abs" => return Some(dispatch::object("builtins.abs", false)),
        _ => {}
    }
    static PUBLIC: OnceLock<[HashSet<&'static str>; 2]> = OnceLock::new();
    let [linalg, numpy] = PUBLIC.get_or_init(|| {
        ["numpy.linalg", "numpy"].map(|module| names()[module][0].iter().copied().collect())
    });
    let from = |module: &str, names: &HashSet<&str>| {
        let there = names.contains(name);
        there.then(|| member(module, name)).flatten()
    };
    from("numpy.linalg", linalg).or_else(|| from("numpy", numpy))
}
