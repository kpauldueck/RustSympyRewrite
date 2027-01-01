//! The packages of SymPy that hang their names, methods and operators on
//! the evaluator themselves (`sympy.geometry`, `sympy.stats`, ...).
//!
//! Each has an [`Area`]: functions that are asked before the evaluator's own
//! tables. Every one answers "not mine" (`None`, or the arguments back) for
//! what it does not know, and the evaluator goes on: with the core's own
//! code, or with `NotPortedYet` if the object's class overrides what is asked
//! for (`ClassInfo::own`). So a port of a package
//! adds its routes in its own `routes` module, not in [`super::routes`].

use super::ast::Kind;
use super::eval::Args;
use super::pyobj::Obj;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::{Head, Hints};
use crate::generated::ClassId;
use crate::printing::latex::LatexPrinter;
use crate::printing::pretty::PrettyPrinter;
use crate::printing::repr::ReprPrinter;
use crate::printing::str::StrPrinter;
use crate::printing::stringpict::Pict;

/// The hooks of one package. The defaults ([`Area::NONE`]) know nothing.
pub(crate) struct Area {
    /// `target(*args, **kwargs)`, `target` a class or function by its
    /// `module.qualname`.
    pub call: fn(&str, Args) -> Result<Obj, Args>,
    /// The head of a class that is a `Function`.
    pub head: fn(ClassId) -> Option<&'static dyn Head>,
    /// `obj.name(*args, **kwargs)`.
    pub method: fn(&Obj, &str, Args) -> Result<Obj, Args>,
    /// `obj.name`, for what is no method.
    pub attribute: fn(&Obj, &str) -> Option<Obj>,
    /// `a <op> b` for the arithmetic and bitwise operators.
    pub binop: fn(Kind, &Obj, &Obj) -> Option<Obj>,
    /// `<op>a`.
    pub unary: fn(Kind, &Obj) -> Option<Obj>,
    /// `a == b`.
    pub eq: fn(&Obj, &Obj) -> Option<bool>,
    /// `obj[index]`.
    pub subscript: fn(&Obj, &Obj) -> Option<Obj>,
    /// `obj[index] = value`: whether it is done.
    pub set_subscript: fn(&Obj, &Obj, &Obj) -> bool,
    /// `item in obj`: (obj, item).
    pub contains: fn(&Obj, &Obj) -> Option<bool>,
    /// `list(obj)`.
    pub iterate: fn(&Obj) -> Option<Vec<Obj>>,
    /// `obj(*args, **kwargs)` for an object that is no class or function.
    pub call_object: fn(&Obj, Args) -> Result<Obj, Args>,
    /// `len(obj)`.
    pub len: fn(&Obj) -> Option<usize>,
    /// `str(obj)` and `repr(obj)`, for a class with its own `__str__` or
    /// `__repr__` (the name given).
    pub text: fn(&Expr, &str) -> Option<String>,
    /// `obj._sympystr(printer)`, or `printer._print_<Class>(obj)`.
    pub sympystr: fn(&StrPrinter, &Expr) -> Option<String>,
    /// `obj._sympyrepr(printer)`, or `printer._print_<Class>(obj)`.
    pub sympyrepr: fn(&ReprPrinter, &Expr) -> Option<String>,
    /// `obj._latex(printer, exp=exp)`, or `printer._print_<Class>(obj)`.
    pub latex: fn(&LatexPrinter, &Expr, Option<&str>) -> Option<String>,
    /// `obj._pretty(printer)`, or `printer._print_<Class>(obj)`.
    pub pretty: fn(&PrettyPrinter, &Expr) -> Option<Pict>,
}

impl Area {
    pub const NONE: Area = Area {
        call: |_, args| Err(args),
        head: |_| None,
        method: |_, _, args| Err(args),
        attribute: |_, _| None,
        binop: |_, _, _| None,
        unary: |_, _| None,
        eq: |_, _| None,
        subscript: |_, _| None,
        set_subscript: |_, _, _| false,
        contains: |_, _| None,
        iterate: |_| None,
        call_object: |_, args| Err(args),
        len: |_| None,
        text: |_, _| None,
        sympystr: |_, _| None,
        sympyrepr: |_, _| None,
        latex: |_, _, _| None,
        pretty: |_, _| None,
    };
}

static AREAS: &[&Area] = &[
    // (before `ext`, for `len(a)` and `type(a)` of an array)
    &super::numpy::AREA,
    &super::scipy::AREA,
    &super::matplotlib::AREA,
    &super::ext::AREA,
    &super::routes_core::AREA,
    &crate::printing::rust::AREA,
    &super::routes_puiseux::AREA,
    &super::minidom::AREA,
    &super::routes_groebner::AREA,
    &super::routes_roots::AREA,
    &super::routes_monomials::AREA,
    &super::domainmatrix::AREA,
    // (before `core`, for `rcall` of what holds its objects)
    &crate::diffgeom::routes::AREA,
    &super::core::AREA,
    &super::lambdify::AREA,
    &super::numberfields::AREA,
    &super::routes_galois::AREA,
    &super::routes_algnum::AREA,
    &super::routes_sdm::AREA,
    &super::routes_polyoptions::AREA,
    &super::routes_resultants::AREA,
    &super::routes_polymisc::AREA,
    &super::routes_modules::AREA,
    &super::routes_agca::AREA,
    &super::routes_polyrings::AREA,
    &super::routes_poly_methods::AREA,
    &super::routes_ring_series::AREA,
    &super::routes_subresultants::AREA,
    &super::pyrun::AREA,
    &crate::geometry::routes::AREA,
    &crate::physics::biomechanics::AREA,
    &crate::physics::continuum_mechanics::AREA,
    &crate::physics::control::AREA,
    &crate::physics::hep::AREA,
    &crate::physics::mechanics::AREA,
    &crate::physics::optics::AREA,
    &crate::physics::paulialgebra::AREA,
    &crate::physics::quantum::AREA,
    &crate::physics::secondquant::AREA,
    &crate::physics::single::AREA,
    &crate::physics::units::AREA,
    &crate::physics::vector::AREA,
    &crate::physics::wigner::AREA,
    &crate::algebras::routes::AREA,
    &crate::categories::routes::AREA,
    &crate::codegen::routes::AREA,
    &crate::stats::routes::AREA,
    &crate::strategies::routes::AREA,
    &crate::tensor::array::routes::AREA,
    &crate::tensor::routes::AREA,
    &crate::vector::routes::AREA,
    &super::routes_integrals::indexed::AREA,
    &super::routes_integrals::AREA,
];

/// The areas that have methods of the core's own classes, for arguments that
/// are the core's or Python's too.
static PLAIN: [&Area; 6] = [
    &crate::diffgeom::routes::AREA,
    &super::core::AREA,
    &super::routes_algnum::AREA,
    &super::pyrun::AREA,
    &super::routes_integrals::indexed::AREA,
    &super::routes_integrals::AREA,
];

/// The areas that know functions and classes of the module of `target`; `None`
/// for a module that many do.
fn callable(target: &str) -> Option<&'static [&'static Area]> {
    static CORE: [&Area; 6] = [
        &super::routes_core::AREA,
        &super::core::AREA,
        &super::routes_algnum::AREA,
        &super::pyrun::AREA,
        &crate::strategies::routes::AREA,
        &super::routes_integrals::AREA,
    ];
    static SIMPLIFY: [&Area; 5] = [
        &super::routes_roots::AREA,
        &super::core::AREA,
        &super::pyrun::AREA,
        &crate::vector::routes::AREA,
        &super::routes_integrals::AREA,
    ];
    // (the last has polarify)
    static FUNCTIONS: [&Area; 3] = [
        &super::core::AREA,
        &super::pyrun::AREA,
        &super::routes_integrals::AREA,
    ];
    static OTHERS: [&Area; 2] = [&super::core::AREA, &super::pyrun::AREA];
    let module = target.strip_prefix("sympy.")?.split('.').next()?;
    match module {
        "core" => Some(&CORE),
        "simplify" => Some(&SIMPLIFY),
        "functions" => Some(&FUNCTIONS),
        "matrices" | "ntheory" => Some(&OTHERS),
        _ => None,
    }
}

/// Methods of the packages' classes that take no `self`: a first argument of
/// the class is not the object they belong to.
const STATIC: [&str; 20] = [
    "_is_clockwise",
    "_generic_mul",
    "affine_rank",
    "are_collinear",
    "are_concurrent",
    "are_coplanar",
    "check",
    "deduced",
    "from_FunctionDefinition",
    "from_FunctionPrototype",
    "from_expr",
    "is_collinear",
    "is_concyclic",
    "from_args",
    "locate_new",
    "project",
    "sample",
    "topological_sort",
    "vector_coplanar",
    "with_defaults",
];

pub(crate) fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let mut args = args;
    let simple = || {
        (args.pos.iter())
            .chain(args.kw.iter().map(|(_, v)| v))
            .all(super::shortcuts::is_simple)
    };
    let known = callable(target).filter(|_| simple());
    // (the functions of Python, for its own values)
    if target.starts_with("builtins.") && simple() {
        for a in [&super::pyrun::AREA, &super::core::AREA] {
            args = match (a.call)(target, args) {
                Ok(v) => return Ok(v),
                Err(args) => args,
            };
        }
        return Err(args);
    }
    (known.unwrap_or(AREAS).iter())
        .try_fold(args, |args, a| match (a.call)(target, args) {
            Ok(v) => Err(v),
            Err(args) => Ok(args),
        })
        .map_or_else(Ok, Err)
}

/// `cls(*args)` for the class of an object of an area, if its area makes
/// them (`obj.func(*args)`).
pub(crate) fn construct(path: &str, args: Vec<Expr>) -> Option<Expr> {
    let args = Args {
        name: path.to_string(),
        pos: args.into_iter().map(Obj::Expr).collect(),
        kw: vec![],
    };
    match call(path, args) {
        Ok(Obj::Expr(e)) => Some(e),
        Ok(o) => not_ported(format!(
            "{path} that makes a {}",
            super::eval::type_name(&o)
        )),
        Err(_) => None,
    }
}

/// The ported head of a `Function` class.
pub(crate) fn head(cls: ClassId) -> Option<&'static dyn Head> {
    AREAS.iter().find_map(|a| (a.head)(cls))
}

pub(crate) fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    // Class.method(obj, ...) is obj.method(...)
    if let Obj::Entry(class) = obj
        && let Some(Obj::Expr(e)) = args.pos.first()
        && crate::testing::class_by_path(class.target) == Some(e.cls())
        && e.has_own(name)
        && !name.starts_with("__")
        && !STATIC.contains(&name)
    {
        let slf = args.pos.remove(0);
        return match method(&slf, name, args) {
            Err(mut args) => {
                args.pos.insert(0, slf);
                Err(args)
            }
            v => v,
        };
    }
    let core = super::shortcuts::is_plain(obj)
        && (args.pos.iter())
            .chain(args.kw.iter().map(|(_, v)| v))
            .all(super::shortcuts::is_simple);
    let some = core.then_some(PLAIN.as_slice()).into_iter().flatten();
    let all = (!core).then(|| areas(obj)).into_iter().flatten();
    let args =
        some.copied()
            .chain(all)
            .try_fold(args, |args, a| match (a.method)(obj, name, args) {
                Ok(v) => Err(v),
                Err(args) => Ok(args),
            });
    if args.is_ok() {
        check(obj, name);
    }
    args.map_or_else(Ok, Err)
}

/// The core's answer for `name` would be wrong for a class that has its own:
/// raises `NotPortedYet` if `obj` is an object of an area that does.
fn check(obj: &Obj, name: &str) {
    if let Obj::Expr(e) = obj {
        check_expr(e, name);
    }
}

/// Whether the core's own dispatch has the methods of this area class.
pub(crate) fn in_core(e: &Expr) -> bool {
    const MODULES: [&str; 10] = [
        "sympy.algebras.",
        "sympy.categories.",
        "sympy.codegen.",
        "sympy.diffgeom.",
        "sympy.tensor.",
        "sympy.integrals.",
        "sympy.polys.rootoftools.",
        "sympy.geometry.",
        "sympy.stats.",
        "sympy.vector.",
    ];
    MODULES.iter().any(|m| e.info().path.starts_with(m))
}

/// The class attribute `name` of an object of Python code's class, if that
/// code defines it.
pub(crate) fn python_attribute(e: &Expr, name: &str) -> Option<Obj> {
    e.python()?;
    super::pyrun::nodes::own_call(e, name, vec![])
}

/// `e.name(*args, **hints)` for core code that asks an object of any class:
/// `None` if the class has no such method, or none but the core's own.
pub(crate) fn overridden(e: &Expr, name: &str, args: Vec<Obj>, hints: &Hints) -> Option<Obj> {
    if e.python().is_some() && super::pyrun::nodes::has_own(e, name) {
        let o = super::pyrun::nodes::object(e)?;
        let kw = hints.0.iter().map(|(k, v)| (k.clone(), v.to_obj()));
        let v = super::dispatch::method(&o, name, args, kw.collect());
        return Some(super::pyrun::nodes::node(&v).map_or(v, Obj::Expr));
    }
    if !e.has_own(name) || in_core(e) {
        return None;
    }
    let args = Args {
        name: name.to_string(),
        pos: args,
        kw: hints
            .0
            .iter()
            .map(|(k, v)| (k.clone(), v.to_obj()))
            .collect(),
    };
    match method(&Obj::Expr(e.clone()), name, args) {
        Ok(v) => Some(v),
        Err(_) => unreachable!("checked by method"),
    }
}

/// [`overridden`] for a method that takes expressions and gives one or
/// `None`.
pub(crate) fn overridden_expr(e: &Expr, name: &str, args: &[&Expr]) -> Option<Option<Expr>> {
    if !e.info().area && e.python().is_none() {
        return None;
    }
    let args = args.iter().map(|&a| Obj::Expr(a.clone())).collect();
    overridden(e, name, args, &Hints::default()).map(|v| optional(v, name))
}

/// An expression or `None`.
pub(crate) fn optional(v: Obj, name: &str) -> Option<Expr> {
    match v {
        Obj::Expr(e) => Some(e),
        Obj::None => None,
        o => not_ported(format!(
            "{name} that gives a {}",
            super::eval::type_name(&o)
        )),
    }
}

fn check_expr(e: &Expr, name: &str) {
    let known = e.is_cls(ClassId::AlgebraicNumber) && name == "kind";
    if !in_core(e) && e.has_own(name) && !known {
        not_ported(format!("{}.{name}", e.class_name()));
    }
}

/// The areas in the order in which they are asked about `obj`. (Only one knows
/// the objects of Python code; asking the others first takes longer than a
/// short method.)
fn areas(obj: &Obj) -> impl Iterator<Item = &'static Area> {
    static STANDARD: [&Area; 2] = [&super::core::AREA, &super::pyrun::AREA];
    // (`protocol` has the members of these)
    if matches!(obj, Obj::Inst(i) if i.class.is_mechanics()) {
        return None.into_iter().chain(STANDARD.iter().copied());
    }
    let script = match obj {
        Obj::Run(_) => true,
        Obj::Inst(i) => matches!(i.class(), Obj::Run(_)),
        Obj::Method(m) => matches!(m.0, Obj::Run(_)),
        _ => false,
    };
    // (the packages have nothing to say about these)
    let standard = matches!(obj, Obj::Inst(i) if i.path().starts_with("collections."));
    let first = script.then_some(&super::pyrun::AREA);
    let others = if standard { &STANDARD } else { AREAS };
    first.into_iter().chain(others.iter().copied())
}

pub(crate) fn call_object(obj: &Obj, args: Args) -> Result<Obj, Args> {
    // (a class or function of a module, or of Python code, is no area's;
    // asking all of them takes longer than a short call)
    if matches!(obj, Obj::Entry(_) | Obj::Lambda(_)) || super::shortcuts::is_plain_method(obj) {
        return Err(args);
    }
    let args = areas(obj).try_fold(args, |args, a| match (a.call_object)(obj, args) {
        Ok(v) => Err(v),
        Err(args) => Ok(args),
    });
    if args.is_ok() {
        check(obj, "__call__");
    }
    args.map_or_else(Ok, Err)
}

pub(crate) fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let v = areas(obj).find_map(|a| (a.attribute)(obj, name));
    if v.is_none() {
        check(obj, name);
    }
    v
}

/// Whether an area's class defines `name` in its own way and the area gives
/// no such attribute: a method, as a rule.
pub(crate) fn may_be_method(obj: &Obj, name: &str) -> bool {
    matches!(obj, Obj::Expr(e) if e.info().area && !in_core(e) && e.has_own(name))
        && AREAS.iter().all(|a| (a.attribute)(obj, name).is_none())
}

pub(crate) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let number = |o: &Obj| matches!(o, Obj::Int(_) | Obj::Float(_) | Obj::Bool(_));
    if number(a) && number(b)
        || super::shortcuts::is_plain(a) && (number(b) || super::shortcuts::is_plain(b))
        || number(a) && super::shortcuts::is_plain(b)
    {
        return None;
    }
    let v = AREAS.iter().find_map(|r| (r.binop)(op, a, b));
    if v.is_none() {
        let name = match op {
            Kind::Add => "add",
            Kind::Sub => "sub",
            Kind::Mult => "mul",
            Kind::MatMult => "matmul",
            Kind::Div => "truediv",
            Kind::Mod => "mod",
            Kind::Pow => "pow",
            Kind::FloorDiv => "floordiv",
            Kind::LShift => "lshift",
            Kind::RShift => "rshift",
            Kind::BitOr => "or",
            Kind::BitXor => "xor",
            Kind::BitAnd => "and",
            _ => return None,
        };
        if [a, b].iter().any(|o| in_area(o)) {
            check(a, &format!("__{name}__"));
            check(b, &format!("__r{name}__"));
        }
    }
    v
}

fn in_area(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if e.info().area)
}

pub(crate) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let v = AREAS.iter().find_map(|r| (r.unary)(op, a));
    if v.is_none() {
        match op {
            Kind::USub => check(a, "__neg__"),
            Kind::UAdd => check(a, "__pos__"),
            Kind::Invert => check(a, "__invert__"),
            _ => {}
        }
    }
    v
}

pub(crate) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let v = AREAS.iter().find_map(|r| (r.eq)(a, b));
    // (`Hyper_Function` hashes its args)
    let plain = |o: &Obj| matches!(o, Obj::Expr(e) if e.class_name() == "Hyper_Function");
    if v.is_none() && !(plain(a) && plain(b)) {
        for name in ["__eq__", "_hashable_content"] {
            check(a, name);
            check(b, name);
        }
    }
    v
}

pub(crate) fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    let v = AREAS.iter().find_map(|r| (r.subscript)(obj, index));
    if v.is_none() {
        check(obj, "__getitem__");
    }
    v
}

pub(crate) fn set_subscript(obj: &Obj, index: &Obj, value: &Obj) -> bool {
    AREAS.iter().any(|a| (a.set_subscript)(obj, index, value))
}

pub(crate) fn contains(obj: &Obj, item: &Obj) -> Option<bool> {
    let v = AREAS.iter().find_map(|r| (r.contains)(obj, item));
    if v.is_none() {
        check(obj, "__contains__");
    }
    v
}

pub(crate) fn iterate(obj: &Obj) -> Option<Vec<Obj>> {
    let v = AREAS.iter().find_map(|r| (r.iterate)(obj));
    if v.is_none() {
        check(obj, "__iter__");
    }
    v
}

pub(crate) fn len(obj: &Obj) -> Option<usize> {
    let v = AREAS.iter().find_map(|r| (r.len)(obj));
    if v.is_none() {
        check(obj, "__len__");
    }
    v
}

/// `name` is `__str__` or `__repr__`; the class's `__repr__` is no answer
/// for `str()`, since `Printable` has a `__str__`.
pub(crate) fn text(e: &Expr, name: &str) -> Option<String> {
    if !e.info().area {
        return None;
    }
    let v = AREAS.iter().find_map(|r| (r.text)(e, name));
    if v.is_none() {
        check_expr(e, name);
    }
    v
}

pub(crate) fn sympystr(p: &StrPrinter, e: &Expr) -> Option<String> {
    let v = AREAS.iter().find_map(|r| (r.sympystr)(p, e));
    if v.is_none() {
        check_expr(e, "_sympystr");
    }
    v
}

pub(crate) fn sympyrepr(p: &ReprPrinter, e: &Expr) -> Option<String> {
    let v = AREAS.iter().find_map(|r| (r.sympyrepr)(p, e));
    if v.is_none() {
        check_expr(e, "_sympyrepr");
    }
    v
}

pub(crate) fn latex(p: &LatexPrinter, e: &Expr, exp: Option<&str>) -> Option<String> {
    let v = AREAS.iter().find_map(|r| (r.latex)(p, e, exp));
    if v.is_none() {
        check_expr(e, "_latex");
    }
    v
}

/// (What no area prints is `NotPortedYet` in the printer: the class's
/// method is not in its table.)
pub(crate) fn pretty(p: &PrettyPrinter, e: &Expr) -> Option<Pict> {
    AREAS.iter().find_map(|r| (r.pretty)(p, e))
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;
    use crate::error::catch;

    /// No other area answers for the functions of the modules that `callable`
    /// names.
    pub(crate) fn callable_names_every_area() {
        let test = || {
            let functions = super::super::generated_signatures::SIGNATURES.iter();
            let classes = crate::generated::CLASSES.iter().map(|c| c.path);
            let x = Obj::Expr(crate::symbol::symbol("x"));
            let given = [vec![], vec![x.clone()], vec![x, Obj::Int(1.into())]];
            let mut wrong = vec![];
            for target in functions.map(|(path, _)| *path).chain(classes) {
                let Some(known) = callable(target) else {
                    continue;
                };
                for (i, a) in AREAS.iter().enumerate() {
                    if known.iter().any(|k| std::ptr::eq(*k, *a)) {
                        continue;
                    }
                    for pos in &given {
                        let args = Args {
                            name: target.to_string(),
                            pos: pos.clone(),
                            kw: vec![],
                        };
                        if !matches!(catch(|| (a.call)(target, args)), Ok(Err(_))) {
                            wrong.push(format!("{target}: area {i}"));
                        }
                    }
                }
            }
            wrong.dedup();
            assert!(wrong.is_empty(), "{}", wrong.join("\n"));
        };
        let thread = std::thread::Builder::new().stack_size(1 << 28);
        thread.spawn(test).unwrap().join().unwrap();
    }
}
