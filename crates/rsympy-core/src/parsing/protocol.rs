//! What Python does with an [`Inst`]: attribute lookup, calls, operators
//! and the other protocols, looked up along the class's `__mro__` as
//! CPython does, ending in the Rust functions of the ported classes.
//!
//! A package that ports such classes provides an [`ObjectArea`]: functions that
//! run a member given the class that defines it (`"sympy...Point"`) and its
//! name (`"set_pos"`). They return `None` for what is not ported, which
//! then raises `NotPortedYet`. Everything Python itself does is here:
//! `Class(...)` calls `__new__` and `__init__`, properties win over
//! attributes, `a * b` tries `a.__mul__`, then `b.__rmul__` when the first
//! returns `NotImplemented`, `==` falls back to identity.

use std::cell::Cell;
use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::printing::pretty::PrettyPrinter;
use crate::printing::stringpict::Pict;

use super::eval::{Args, py_eq, type_error, type_name};
use super::instance::{Inst, Member, class_row, int, keep};
use super::pyobj::Obj;

/// The ported members of one package's classes.
pub(crate) struct ObjectArea {
    /// The dotted path the package's classes and functions start with.
    pub prefix: &'static str,
    /// `owner.name(obj, *args, **kwargs)`: a method (`__init__`,
    /// `__add__`, ... too).
    pub method: fn(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj>,
    /// `obj.name` for a property of `owner`.
    pub property: fn(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj>,
    /// `obj.name = value` for a property of `owner`.
    pub set_property: fn(owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()>,
    /// `cls.name(*args)` for a static method, a class method or `__new__`
    /// of `owner`; `cls` is the class it was looked up on.
    pub class_method: fn(owner: &str, name: &str, cls: &str, args: &mut Args) -> Option<Obj>,
    /// A class attribute that the table does not spell out.
    pub class_value: fn(owner: &str, name: &str) -> Option<Obj>,
    /// A module's function, by its dotted path.
    pub function: fn(path: &str, args: &mut Args) -> Option<Obj>,
    /// `obj._sympystr(printer)` or `obj._latex(printer)` of `owner` (the
    /// method's name is given), `print` being `printer._print`.
    pub print: fn(owner: &str, name: &str, obj: &Obj, print: &Print) -> Option<String>,
    /// `obj._pretty(printer)` of `owner`.
    pub pretty: fn(owner: &str, obj: &Obj, printer: &PrettyPrinter) -> Option<Pict>,
}

/// The `_print` of a printer that gives text.
pub(crate) type Print<'a> = dyn Fn(&Obj) -> String + 'a;

impl ObjectArea {
    /// Knows nothing.
    pub const NONE: ObjectArea = ObjectArea {
        prefix: "",
        method: |_, _, _, _| None,
        property: |_, _, _| None,
        set_property: |_, _, _, _| None,
        class_method: |_, _, _, _| None,
        class_value: |_, _| None,
        function: |_, _| None,
        print: |_, _, _, _| None,
        pretty: |_, _, _| None,
    };
}

/// The areas; the first whose `prefix` fits is asked.
static AREAS: &[&ObjectArea] = &[
    &crate::pyclasses::ELLIPTIC_CURVE,
    &crate::physics::biomechanics::OBJECTS,
    &crate::physics::continuum_mechanics::OBJECTS,
    &crate::physics::control::OBJECTS,
    &crate::physics::hep::OBJECTS,
    &crate::physics::mechanics::OBJECTS,
    &crate::physics::optics::OBJECTS,
    &crate::physics::paulialgebra::OBJECTS,
    &crate::physics::quantum::matrixcache::OBJECTS,
    &crate::physics::quantum::OBJECTS,
    &crate::physics::secondquant::OBJECTS,
    &crate::physics::units::OBJECTS,
    &crate::physics::vector::OBJECTS,
    &crate::physics::wigner::OBJECTS,
    &crate::physics::single::OBJECTS,
    &super::polymatrix::OBJECTS,
    &super::pyrun::glue::IMPORTTOOLS,
    &super::pyrun::glue::METHODS,
    &super::pyrun::glue::PYTEST,
    &super::pyrun::glue::TUPLES,
    &super::pyrun::glue::VECTORIZE,
    &super::frontends::ast_parser::OBJECTS,
    &super::frontends::mathematica::OBJECTS,
    &super::frontends::maxima::OBJECTS,
    &super::frontends::sym_expr::OBJECTS,
    &crate::plotting::experimental_lambdify::OBJECTS,
    &crate::plotting::intervalmath::OBJECTS,
    &crate::plotting::plot::OBJECTS,
    &crate::plotting::plot::BACKENDS,
    &crate::plotting::plot::GRIDS,
    &crate::plotting::plot::PYGLET,
    &crate::plotting::textplot::OBJECTS,
    &crate::plotting::utils::OBJECTS,
    &crate::plotting::series::OBJECTS,
    &crate::plotting::plot_implicit::OBJECTS,
    &super::objects::stringpict::OBJECTS,
    &super::objects::tableform::OBJECTS,
    &super::objects::printing_helpers::DOT,
    &super::objects::printing_helpers::SYMBOLOGY,
    &super::objects::printing_helpers::PRECEDENCE,
    &super::objects::printing_helpers::CONVENTIONS,
    &super::objects::printing_helpers::GTK,
    &super::utilities::counting::OBJECTS,
    &super::utilities::partition_objects::OBJECTS,
    &super::mixins::PRINTABLE,
    &super::mixins::EVALF,
    &crate::printing::MATHML_OBJECTS,
    &crate::printing::PRINTER_OBJECTS,
    &crate::printing::smtlib::OBJECTS,
    &crate::printing::python_printer::OBJECTS,
    &crate::utilities::autowrap::OBJECTS,
    &crate::utilities::codegen::OBJECTS,
    &super::utilities::OBJECTS,
];

fn area(path: &'static str) -> Option<&'static ObjectArea> {
    let place = (path.as_ptr().addr() + path.len()) % KNOWN;
    KNOWN_AREAS.with(|all| {
        if let Some((p, area)) = all[place].get()
            && std::ptr::eq(p, path)
        {
            return area;
        }
        let area = find_area(path);
        all[place].set(Some((path, area)));
        area
    })
}

/// How many answers of [`area`] are kept.
const KNOWN: usize = 128;

type KnownArea = Cell<Option<(&'static str, Option<&'static ObjectArea>)>>;

thread_local! {
    /// Answers of [`area`], each at the place that the path's address gives.
    static KNOWN_AREAS: [KnownArea; KNOWN] = const { [const { Cell::new(None) }; KNOWN] };
}

fn find_area(path: &str) -> Option<&'static ObjectArea> {
    // ([`super::printers`] has all of these)
    if super::printers::is_printer(path) {
        return None;
    }
    AREAS.iter().find(|a| path.starts_with(a.prefix)).copied()
}

/// [`area`] for the class that defines a member: a class of a package can
/// have a matrix class as its base.
fn owner_area(path: &'static str) -> Option<&'static ObjectArea> {
    if path.starts_with("sympy.matrices.") {
        return Some(&super::matobj::SUBCLASSES);
    }
    if path == "sympy.printing.printer.Printer" {
        return Some(&crate::printing::PRINTER_OBJECTS); // (of MathML's printers)
    }
    area(path)
}

/// Whether this is an object of a class that an area ports. ([`super::objects`]
/// has the others.)
pub(crate) fn handles(o: &Obj) -> Option<&Rc<Inst>> {
    match o {
        Obj::Inst(i) if area(i.path()).is_some() => Some(i),
        _ => None,
    }
}

/// The dotted path, if this is such a class itself.
pub(super) fn handled_class(o: &Obj) -> Option<&'static str> {
    match o {
        Obj::Entry(e) if area(e.target).is_some() && class_row(e.target).is_some() => {
            Some(e.target)
        }
        _ => None,
    }
}

fn short(path: &str) -> &str {
    path.rsplit('.').next().expect("a name")
}

fn missing(owner: &str, name: &str) -> ! {
    not_ported(format!("{}.{name}", short(owner)))
}

fn arguments(name: &str, pos: Vec<Obj>) -> Args {
    Args {
        name: name.to_string(),
        pos,
        kw: vec![],
    }
}

/// `NotImplemented`.
pub fn not_implemented() -> Obj {
    super::dispatch::object("builtins.NotImplemented", false)
}

pub fn is_not_implemented(o: &Obj) -> bool {
    matches!(o, Obj::Entry(e) if e.target == "object:NotImplementedType")
}

// ---------------------------------------------------------------------------
// calls

/// `cls(*args, **kwargs)` for a class of the table; `None` if it has none
/// of the kind.
pub(super) fn call_class(path: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(row) = class_row(path).filter(|r| area(r.path).is_some()) else {
        return Err(args);
    };
    let class = super::instance::ObjClass::Known(row);
    if row.is_abstract {
        type_error(format!("Can't instantiate abstract class {}", short(path)));
    }
    let obj = match class.lookup("__new__") {
        Some((owner, _)) => {
            let mut copy = Args {
                name: args.name.clone(),
                pos: args.pos.clone(),
                kw: args.kw.clone(),
            };
            area(owner)
                .and_then(|a| (a.class_method)(owner, "__new__", path, &mut copy))
                .unwrap_or_else(|| not_ported(format!("calling {path}")))
        }
        // (what `__init__` takes is not for dict's)
        None if row.mro.contains(&"builtins.dict") && class.lookup("__init__").is_some() => {
            Obj::Inst(Inst::with_base(path, Obj::Dict(Rc::default())))
        }
        None if row
            .mro
            .iter()
            .any(|p| class_row(p).is_none() && *p != "abc.ABC") =>
        {
            not_ported(format!("calling {path}"))
        }
        None => Obj::Inst(Inst::bare(path)),
    };
    let Obj::Inst(inst) = &obj else {
        return Ok(obj);
    };
    match class.lookup("__init__") {
        Some((owner, _)) if inst.is_instance(path) => {
            area(owner)
                .and_then(|a| (a.method)(owner, "__init__", inst, &mut args))
                .unwrap_or_else(|| not_ported(format!("calling {path}")));
        }
        Some(_) => {}
        None => {
            if class.lookup("__new__").is_none() && !(args.pos.is_empty() && args.kw.is_empty()) {
                type_error(format!("{}() takes no arguments", short(path)));
            }
        }
    }
    Ok(obj)
}

/// A function of an area's modules.
pub(super) fn call_function(path: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(a) = find_area(path) else {
        return Err(args);
    };
    if let Some((class, name)) = path.rsplit_once('.')
        && class_row(class).is_some()
    {
        // `Class.method`, a static method, say
        return Ok(call_on_class(class, name, args));
    }
    let (pos, kw) = (args.pos.clone(), args.kw.clone());
    match (a.function)(path, &mut args) {
        Some(v) => Ok(v),
        None => Err(Args {
            name: args.name,
            pos,
            kw,
        }),
    }
}

/// `obj.name(*args)` where `name` is a method in its class.
pub(super) fn call_method(obj: &Rc<Inst>, name: &str, mut args: Args) -> Obj {
    if let super::instance::ObjClass::Python(_) = &obj.class {
        return super::dispatch::method(&Obj::Inst(obj.clone()), name, args.pos, args.kw);
    }
    if name == "__setattr__"
        && let [Obj::Str(attribute), v] = args.pos.as_slice()
    {
        setattr(obj, attribute, v.clone());
        return Obj::None;
    }
    args.name = name.to_string();
    let Some((owner, member)) = obj.class.lookup(name) else {
        // an attribute that holds a function
        let f = obj.attr(name);
        return super::eval::call(&f, args.pos, args.kw);
    };
    match member {
        Member::Method => owner_area(owner)
            .and_then(|a| (a.method)(owner, name, obj, &mut args))
            // (a printer that is an object has methods of `Printer`)
            .or_else(|| (area(obj.path())?.method)(owner, name, obj, &mut args))
            .unwrap_or_else(|| missing(owner, name)),
        Member::Static | Member::Class => owner_area(owner)
            .and_then(|a| (a.class_method)(owner, name, obj.path(), &mut args))
            .unwrap_or_else(|| missing(owner, name)),
        _ => {
            let f = getattr(obj, name);
            super::eval::call(&f, args.pos, args.kw)
        }
    }
}

/// `cls.name(*args)` for a class of the table.
pub(super) fn call_on_class(path: &str, name: &str, mut args: Args) -> Obj {
    let row = class_row(path).unwrap_or_else(|| not_ported(format!("{path}.{name}")));
    let class = super::instance::ObjClass::Known(row);
    args.name = name.to_string();
    match class.lookup(name) {
        Some((owner, Member::Static | Member::Class)) => owner_area(owner)
            .and_then(|a| (a.class_method)(owner, name, path, &mut args))
            .unwrap_or_else(|| missing(owner, name)),
        Some((owner, Member::Method)) => {
            // Class.method(obj, ...)
            if args.pos.is_empty() {
                type_error(format!("{name}() missing 1 required positional argument"));
            }
            match args.pos.remove(0) {
                Obj::Inst(i) => owner_area(owner)
                    .and_then(|a| (a.method)(owner, name, &i, &mut args))
                    .unwrap_or_else(|| missing(owner, name)),
                _ => missing(owner, name),
            }
        }
        _ => not_ported(format!("{path}.{name}")),
    }
}

/// `obj.name(*args)` if the class has the special method `name`.
pub(crate) fn special(obj: &Rc<Inst>, name: &str, args: Vec<Obj>) -> Option<Obj> {
    let (owner, _) = obj.class.lookup(name)?;
    if owner.starts_with("builtins.") {
        return None;
    }
    if name == "__str__"
        && owner == "sympy.matrices.matrixbase.MatrixBase"
        && let Some(m) = matrix_of(obj)
    {
        return Some(Obj::str(&crate::physics::pyval::V(m).str()));
    }
    let mut args = arguments(name, args);
    Some(
        owner_area(owner)
            .and_then(|a| (a.method)(owner, name, obj, &mut args))
            .unwrap_or_else(|| missing(owner, name)),
    )
}

// ---------------------------------------------------------------------------
// attributes

/// `obj.name`.
pub(crate) fn getattr(obj: &Rc<Inst>, name: &str) -> Obj {
    if let super::instance::ObjClass::Python(_) = &obj.class {
        return super::eval::getattr(&Obj::Inst(obj.clone()), name);
    }
    let found = obj.class.lookup(name);
    if let Some((owner, member)) = found {
        match member {
            Member::Property => {
                return owner_area(owner)
                    .and_then(|a| (a.property)(owner, name, obj))
                    .unwrap_or_else(|| missing(owner, name));
            }
            Member::Field(i) => match obj.base() {
                Obj::Tuple(t) => return t[i].clone(),
                _ => unreachable!("a named tuple holds a tuple"),
            },
            Member::Slot => return obj.attr(name),
            _ => {}
        }
    }
    if let Some(v) = obj.find(name) {
        return v;
    }
    if let super::instance::ObjClass::Made(c) = &obj.class
        && let Some((_, v)) = c.attributes.borrow().iter().find(|(k, _)| k == name)
    {
        return v.clone();
    }
    if name == "__class__" {
        return class_of(obj);
    }
    match found {
        Some((_, Member::Method | Member::Static | Member::Class)) => {
            Obj::Method(Rc::new((Obj::Inst(obj.clone()), name.to_string())))
        }
        Some((owner, m)) => value(owner, name, m),
        None => {
            if name.starts_with("__") && name.ends_with("__")
                || obj
                    .class
                    .mro()
                    .any(|p| class_row(p).is_none() && p != "abc.ABC")
            {
                not_ported(format!("the attribute {name} of a {}", obj.class.name()));
            }
            obj.no_attribute(name)
        }
    }
}

fn value(owner: &'static str, name: &str, m: Member) -> Obj {
    match m {
        Member::None => Obj::None,
        Member::Bool(b) => Obj::Bool(b),
        Member::Int(i) => int(i),
        Member::Str(s) => Obj::str(s),
        _ => owner_area(owner)
            .and_then(|a| (a.class_value)(owner, name))
            .unwrap_or_else(|| missing(owner, name)),
    }
}

/// `cls.name` for a class of the table.
pub(super) fn class_attribute(class: &Obj, path: &str, name: &str) -> Option<Obj> {
    let row = class_row(path)?;
    let (owner, m) = super::instance::ObjClass::Known(row).lookup(name)?;
    Some(match m {
        Member::Method | Member::Static | Member::Class => {
            Obj::Method(Rc::new((class.clone(), name.to_string())))
        }
        Member::Property | Member::Slot | Member::Field(_) => return None,
        m => value(owner, name, m),
    })
}

/// `obj.name = value`.
pub fn setattr(obj: &Rc<Inst>, name: &str, value: Obj) {
    if let super::instance::ObjClass::Python(_) = &obj.class {
        return super::pyrun::classes::set_attribute(&Obj::Inst(obj.clone()), name, value);
    }
    if obj.is(crate::physics::biomechanics::COLLECTION) {
        // (a frozen dataclass)
        super::pyrun::raise_python(
            "dataclasses.FrozenInstanceError",
            &format!("cannot assign to field '{name}'"),
        );
    }
    if let Some((owner, Member::Property)) = obj.class.lookup(name) {
        owner_area(owner)
            .and_then(|a| (a.set_property)(owner, name, obj, &value))
            .unwrap_or_else(|| missing(owner, &format!("{name} = ...")));
        return;
    }
    obj.set(name, value);
}

// ---------------------------------------------------------------------------
// what a class of Python code inherits from a class of the table

/// The class of the table as the base of a class of Python code.
pub(super) fn base_class(o: &Obj) -> Option<super::instance::ObjClass> {
    let row = class_row(handled_class(o)?)?;
    Some(super::instance::ObjClass::Known(row))
}

/// `super().name` for a member `name` of `base` and what is no method.
pub(super) fn inherited(base: &super::instance::ObjClass, obj: &Rc<Inst>, name: &str) -> Obj {
    let Some((owner, member)) = base.lookup(name) else {
        not_ported(format!("the attribute {name} of a {}", base.name()))
    };
    match member {
        Member::Property => owner_area(owner)
            .and_then(|a| (a.property)(owner, name, obj))
            .unwrap_or_else(|| missing(owner, name)),
        Member::Slot => obj.attr(name),
        Member::Field(_) => not_ported("a class derived from a named tuple"),
        m => value(owner, name, m),
    }
}

/// `super().name(*args)`.
pub(super) fn call_inherited(
    base: &super::instance::ObjClass,
    obj: &Rc<Inst>,
    name: &str,
    mut args: Args,
) -> Obj {
    args.name = name.to_string();
    match base.lookup(name) {
        Some((owner, Member::Method)) => owner_area(owner)
            .and_then(|a| (a.method)(owner, name, obj, &mut args))
            .unwrap_or_else(|| missing(owner, name)),
        Some((owner, _)) => missing(owner, name),
        None => missing(base.name(), name),
    }
}

/// `obj.name = value`, if `name` is a property of `base`.
pub(super) fn set_inherited(
    base: &super::instance::ObjClass,
    obj: &Rc<Inst>,
    name: &str,
    value: &Obj,
) -> bool {
    let Some((owner, Member::Property)) = base.lookup(name) else {
        return false;
    };
    owner_area(owner)
        .and_then(|a| (a.set_property)(owner, name, obj, value))
        .unwrap_or_else(|| missing(owner, &format!("{name} = ...")));
    true
}

/// `type(obj)`.
pub(super) fn class_of(obj: &Rc<Inst>) -> Obj {
    obj.class()
}

/// `isinstance(o, cls)` for the dotted path of a class.
pub fn isinstance(o: &Obj, path: &str) -> bool {
    matches!(o, Obj::Inst(i) if i.is_instance(path))
}

// ---------------------------------------------------------------------------
// protocols

/// `bool(obj)`.
pub(super) fn truthy(obj: &Rc<Inst>) -> bool {
    if let Some(v) = special(obj, "__bool__", vec![]).or_else(|| special(obj, "__len__", vec![])) {
        return v.truthy();
    }
    match obj.base() {
        Obj::None => true,
        base => base.truthy(),
    }
}

/// The special methods of a binary operator.
fn operator_names(sign: &str) -> (&'static str, &'static str) {
    match sign {
        "+" => ("__add__", "__radd__"),
        "-" => ("__sub__", "__rsub__"),
        "*" => ("__mul__", "__rmul__"),
        "/" => ("__truediv__", "__rtruediv__"),
        "%" => ("__mod__", "__rmod__"),
        "**" => ("__pow__", "__rpow__"),
        "//" => ("__floordiv__", "__rfloordiv__"),
        "@" => ("__matmul__", "__rmatmul__"),
        "<<" => ("__lshift__", "__rlshift__"),
        ">>" => ("__rshift__", "__rrshift__"),
        "|" => ("__or__", "__ror__"),
        "^" => ("__xor__", "__rxor__"),
        "&" => ("__and__", "__rand__"),
        _ => not_ported(format!("the operator {sign} on objects")),
    }
}

/// `a <sign> b` where at least one is an [`Inst`]. SymPy's expressions and
/// Python's values answer `NotImplemented` to an object they cannot
/// sympify, so then only the object's own method counts.
pub(super) fn binop(sign: &str, a: &Obj, b: &Obj) -> Obj {
    let (name, reflected) = operator_names(sign);
    let mut order = vec![(a, name, b), (b, reflected, a)];
    if let (Obj::Inst(x), Obj::Inst(y)) = (a, b) {
        if super::instance::same_class(x, y) {
            order.pop(); // the reflected method is not tried
        } else if y.is_instance(x.path())
            && y.class.lookup(reflected).map(|m| m.0) != x.class.lookup(reflected).map(|m| m.0)
        {
            order.reverse(); // a subclass that overrides it goes first
        }
    }
    for (o, name, other) in order {
        if let Obj::Inst(i) = o
            && let Some(v) = special(i, name, vec![other.clone()])
            && !is_not_implemented(&v)
        {
            return v;
        }
    }
    type_error(format!(
        "unsupported operand type(s) for {sign}: '{}' and '{}'",
        type_name(a),
        type_name(b)
    ))
}

/// `-a`, `+a`, `~a` or `abs(a)`, by the special method's name.
pub(super) fn unary(name: &str, a: &Rc<Inst>) -> Obj {
    special(a, name, vec![]).unwrap_or_else(|| {
        type_error(format!(
            "bad operand type for unary {name}: '{}'",
            a.class.name()
        ))
    })
}

/// `a.name(b)`, or `b.name(a)` if that gives `NotImplemented`: `__eq__` or
/// `__ne__`, which need not give a `bool` (an `interval` answers with an
/// `intervalMembership`).
fn rich(name: &str, a: &Obj, b: &Obj) -> Option<Obj> {
    [(a, b), (b, a)].into_iter().find_map(|(o, other)| match o {
        Obj::Inst(i) => special(i, name, vec![other.clone()]).filter(|v| !is_not_implemented(v)),
        _ => None,
    })
}

/// The matrix that an object of a subclass of `MutableDenseMatrix` is.
pub(crate) fn matrix_of(i: &Inst) -> Option<Obj> {
    if !i.is_instance("sympy.matrices.dense.MutableDenseMatrix") {
        return None;
    }
    let rep = super::domainmatrix::domain_matrix(&i.find("_rep")?)?;
    Some(super::matobj::wrap(crate::matrices::Mat::of_dm(&rep)))
}

/// What `a == b` or `a != b` gives where at least one is an [`Inst`] of a
/// class that defines it: not always a `bool`.
pub(super) fn equality(name: &str, a: &Obj, b: &Obj) -> Option<Obj> {
    [(a, b), (b, a)].into_iter().find_map(|(o, other)| {
        // (a matrix is compared as one)
        let i = handles(o).filter(|i| matrix_of(i).is_none())?;
        special(i, name, vec![other.clone()]).filter(|v| !is_not_implemented(v))
    })
}

/// `a == b` where at least one is an [`Inst`].
pub(super) fn eq(a: &Obj, b: &Obj) -> bool {
    eq_value(a, b).truthy()
}

/// `x == y` where both are frames, points or the like of mechanics and no
/// class says what equal means: whether they are one object.
pub(super) fn same_object(x: &Rc<Inst>, y: &Rc<Inst>) -> Option<bool> {
    let bare = |i: &Inst| {
        i.class.is_mechanics()
            && i.class.lookup("__eq__").is_none()
            && matches!(i.base(), Obj::None)
    };
    (bare(x) && (Rc::ptr_eq(x, y) || bare(y))).then(|| Rc::ptr_eq(x, y))
}

/// What `a == b` gives.
pub(super) fn eq_value(a: &Obj, b: &Obj) -> Obj {
    if let (Obj::Inst(x), Obj::Inst(y)) = (a, b)
        && Rc::ptr_eq(x, y)
        && x.class.lookup("__eq__").is_none()
    {
        return Obj::Bool(true);
    }
    for (o, other) in [(a, b), (b, a)] {
        if let Obj::Inst(i) = o {
            if let Some(v) = special(i, "__eq__", vec![other.clone()]) {
                if !is_not_implemented(&v) {
                    return v;
                }
                continue;
            }
            // a tuple's or a list's own comparison
            let plain = |o: &Obj| match o {
                Obj::Inst(i) => matrix_of(i).unwrap_or_else(|| i.base()),
                o => o.clone(),
            };
            let base = plain(o);
            if !matches!(base, Obj::None) {
                return Obj::Bool(py_eq(&base, &plain(other)));
            }
        }
    }
    // identity
    Obj::Bool(matches!((a, b), (Obj::Inst(x), Obj::Inst(y)) if Rc::ptr_eq(x, y)))
}

/// `a != b` where at least one is an [`Inst`].
pub(super) fn ne(a: &Obj, b: &Obj) -> Obj {
    rich("__ne__", a, b).unwrap_or_else(|| Obj::Bool(!eq(a, b)))
}

/// `a <sign> b` for an ordering, or `None` if neither side has one.
pub(super) fn order(sign: &str, a: &Obj, b: &Obj) -> Option<Obj> {
    let (name, reflected) = match sign {
        "<" => ("__lt__", "__gt__"),
        "<=" => ("__le__", "__ge__"),
        ">" => ("__gt__", "__lt__"),
        _ => ("__ge__", "__le__"),
    };
    for (o, name, other) in [(a, name, b), (b, reflected, a)] {
        if let Obj::Inst(i) = o {
            if let Some(v) = special(i, name, vec![other.clone()])
                && !is_not_implemented(&v)
            {
                return Some(v);
            }
            if !matches!(i.base(), Obj::None) {
                not_ported(format!("ordering a {}", i.class.name()));
            }
        }
    }
    None
}

/// `obj[index]`.
pub(super) fn subscript(obj: &Rc<Inst>, index: &Obj) -> Obj {
    special(obj, "__getitem__", vec![index.clone()]).unwrap_or_else(|| match obj.base() {
        Obj::None => type_error(format!(
            "'{}' object is not subscriptable",
            obj.class.name()
        )),
        base => super::eval::subscript(&base, index),
    })
}

/// `obj[index] = value`, for lists, dicts and objects.
pub fn setitem(obj: &Obj, index: &Obj, value: Obj) {
    match obj {
        Obj::Inst(i) => {
            if special(i, "__setitem__", vec![index.clone(), value.clone()]).is_none() {
                match i.base() {
                    Obj::None => type_error("object does not support item assignment"),
                    base => setitem(&base, index, value),
                }
            }
        }
        Obj::Dict(d) => {
            super::eval::check_hashable(index);
            dict_set(d, index, value);
        }
        Obj::List(l) => {
            let len = l.borrow().len() as i64;
            let i = super::eval::index(index).and_then(|i| i.as_i64());
            match i.map(|i| if i < 0 { i + len } else { i }) {
                Some(i) if (0..len).contains(&i) => l.borrow_mut()[i as usize] = value,
                Some(_) => raise(ErrorKind::IndexError, "list assignment index out of range"),
                None => not_ported("list assignment with this index"),
            }
        }
        o => {
            super::dispatch::set_subscript(o, index, &value);
        }
    }
}

/// `iter(obj)`.
pub(super) fn iterate(obj: &Rc<Inst>) -> Vec<Obj> {
    if let Some(v) = special(obj, "__iter__", vec![]) {
        return super::dispatch::iterate(&v);
    }
    if obj.class.lookup("__getitem__").is_some() {
        let mut out = Vec::new();
        loop {
            match crate::error::catch(|| subscript(obj, &int(out.len() as i64))) {
                Ok(v) => out.push(v),
                Err(e) if e.kind.is_subclass_of(ErrorKind::IndexError) => return out,
                Err(e) => crate::error::reraise(e),
            }
        }
    }
    match obj.base() {
        Obj::None => type_error(format!("'{}' object is not iterable", obj.class.name())),
        base => super::dispatch::iterate(&base),
    }
}

/// `item in obj`.
pub(super) fn contains(obj: &Rc<Inst>, item: &Obj) -> bool {
    if let Some(v) = special(obj, "__contains__", vec![item.clone()]) {
        return v.truthy();
    }
    iterate(obj).iter().any(|x| py_eq(x, item))
}

/// `str(obj)` or `repr(obj)`.
pub(super) fn text(obj: &Rc<Inst>, name: &str) -> Obj {
    let own = special(obj, name, vec![]);
    let own = own.or_else(|| {
        (name == "__str__")
            .then(|| special(obj, "__repr__", vec![]))
            .flatten()
    });
    let error = || {
        let name = obj.path().rsplit('.').next()?.to_string();
        ErrorKind::from_python_name(&name)?;
        // BaseException.__repr__
        let args: Vec<String> = (obj.args().iter())
            .map(|a| super::pyrun::text(a, "repr"))
            .collect();
        Some(Obj::str(&format!("{name}({})", args.join(", "))))
    };
    let own = own.or_else(|| (name == "__repr__").then(error).flatten());
    own.unwrap_or_else(|| not_ported(format!("{name} of a {}", obj.class.name())))
}

/// `obj.name(printer)` for the printing method `name` (`_sympystr`,
/// `_latex`), if the class has one.
pub(crate) fn print(obj: &Rc<Inst>, name: &str, print: &Print) -> Option<String> {
    let (owner, _) = obj.class.lookup(name)?;
    let o = &Obj::Inst(obj.clone());
    Some(
        area(owner)
            .and_then(|a| (a.print)(owner, name, o, print))
            .unwrap_or_else(|| missing(owner, name)),
    )
}

/// `obj._pretty(printer)`, if the class has it.
pub(crate) fn pretty(obj: &Rc<Inst>, printer: &PrettyPrinter) -> Option<Pict> {
    let (owner, _) = obj.class.lookup("_pretty")?;
    let o = &Obj::Inst(obj.clone());
    Some(
        area(owner)
            .and_then(|a| (a.pretty)(owner, o, printer))
            .unwrap_or_else(|| missing(owner, "_pretty")),
    )
}

// ---------------------------------------------------------------------------
// dicts and lists, for the ported classes

type Pairs = Rc<RefCell<crate::parsing::pydict::PyDict>>;

/// `d[key] = value`.
pub fn dict_set(d: &Pairs, key: &Obj, value: Obj) {
    let at = d.borrow().position(key);
    match at {
        Some(i) => d.borrow_mut().set_value(i, value),
        None => d.borrow_mut().push_new(key.clone(), value),
    }
}

/// `d.get(key)`.
pub fn dict_get(d: &Pairs, key: &Obj) -> Option<Obj> {
    d.borrow().get_key(key).cloned()
}

/// `d.pop(key, None)`.
pub fn dict_remove(d: &Pairs, key: &Obj) -> Option<Obj> {
    let at = d.borrow().position(key)?;
    Some(d.borrow_mut().remove(at).1)
}

impl Obj {
    /// The list's items, shared with it.
    pub fn as_list(&self) -> &Rc<RefCell<Vec<Obj>>> {
        match self {
            Obj::List(l) => l,
            o => not_ported(format!("a {} where a list is expected", type_name(o))),
        }
    }

    /// The dict's pairs, shared with it.
    pub fn as_dict(&self) -> &Pairs {
        match self {
            Obj::Dict(d) => d,
            o => not_ported(format!("a {} where a dict is expected", type_name(o))),
        }
    }

    /// `obj.name`.
    pub fn attr(&self, name: &str) -> Obj {
        super::eval::getattr(self, name)
    }

    /// `obj.name(*args)`.
    pub fn call_method(&self, name: &str, args: Vec<Obj>) -> Obj {
        super::dispatch::method(self, name, args, vec![])
    }
}

/// Marks that an expression will refer to `obj` by its number.
pub fn referred(obj: &Rc<Inst>) -> u64 {
    keep(obj);
    obj.id
}
