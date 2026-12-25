//! Small classes whose objects only hold what they were given: exceptions,
//! `sympy.core.logic.Logic`, `MonomialOps`, `PythonPrinter`, `LinearEntity`
//! and the domains `PythonIntegerRing` and `PythonRationalField`; and the
//! `__dict__` of a module.

use std::any::Any;
use std::rc::Rc;

use crate::error::{ErrorKind, catch, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, py_eq, type_error, type_name};
use crate::parsing::ext::PyObject;
use crate::parsing::instance::Instance;
use crate::parsing::members;
use crate::parsing::objects::ARRAY;
use crate::parsing::pyobj::Obj;
use crate::parsing::utilities::textwrap::dedent;

use super::required;
use super::sieve::SIEVE;

const LOGIC: &str = "sympy.core.logic.Logic";
const MONOMIAL_OPS: &str = "sympy.polys.monomials.MonomialOps";
const PYTHON_PRINTER: &str = "sympy.printing.python.PythonPrinter";
const LINEAR_ENTITY: &str = "sympy.geometry.line.LinearEntity";
const PYTHON_ZZ: &str = "sympy.polys.domains.pythonintegerring.PythonIntegerRing";
const PYTHON_QQ: &str = "sympy.polys.domains.pythonrationalfield.PythonRationalField";
const GMPY_ZZ: &str = "sympy.polys.domains.gmpyintegerring.GMPYIntegerRing";
const GMPY_QQ: &str = "sympy.polys.domains.gmpyrationalfield.GMPYRationalField";
const DOMAINS: [&str; 4] = [PYTHON_ZZ, PYTHON_QQ, GMPY_ZZ, GMPY_QQ];
const WARNING: &str = "sympy.utilities.exceptions.SymPyDeprecationWarning";

/// The one that derives from `Basic`.
pub(super) const BASIC: &[&str] = &[LINEAR_ENTITY];

pub(super) const CLASSES: &[&str] = &[LOGIC, MONOMIAL_OPS, PYTHON_ZZ, PYTHON_QQ, GMPY_ZZ, GMPY_QQ];

/// Whether the objects of this class of exceptions are no more than their
/// `args`.
fn is_plain_error(path: &str) -> bool {
    // (these have attributes of their own)
    const MORE: [&str; 8] = [
        "builtins.AttributeError",
        "builtins.ImportError",
        "builtins.NameError",
        "builtins.OSError",
        "builtins.StopIteration",
        "builtins.SyntaxError",
        "builtins.SystemExit",
        "builtins.UnicodeError",
    ];
    let pythons = |name| members::owner(path, name).is_none_or(|c| c.starts_with("builtins."));
    members::inherits(path, "builtins.BaseException")
        && !MORE.iter().any(|m| members::inherits(path, m))
        && ["__init__", "__new__", "__str__", "__repr__"]
            .into_iter()
            .all(pythons)
}

/// ZZ or QQ for another class of the same domain.
pub(crate) fn same_domain(i: &Instance) -> Option<rsympy_poly::Dom> {
    Some(match domain_text(i)? {
        "ZZ" => rsympy_poly::Dom::ZZ,
        _ => rsympy_poly::Dom::QQ,
    })
}

/// How the recordings write the domains.
pub(in crate::parsing) fn domain_text(i: &Instance) -> Option<&'static str> {
    match i.path() {
        PYTHON_ZZ | GMPY_ZZ => Some("ZZ"),
        PYTHON_QQ | GMPY_QQ => Some("QQ"),
        _ => None,
    }
}

fn type_name_error(o: &Obj, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", type_name(o)),
    )
}

/// `GMPYIntegerRing().from_X(a, K0)`: `a` as an integer, or None.
fn whole(name: &str, a: &Obj, k: &Obj) -> Obj {
    if name.starts_with("from_FF") {
        return dispatch::method(k, "to_int", vec![a.clone()], vec![]);
    }
    let (test, value, one) = match name {
        "from_GaussianIntegerRing" => ("y", "x", 0),
        _ => ("denominator", "numerator", 1),
    };
    match py_eq(&dispatch::attribute(a, test), &Obj::Int(one.into())) {
        true => dispatch::attribute(a, value),
        false => Obj::None,
    }
}

/// `PythonIntegerRing().name(*args)`: with Python's numbers alone, the
/// methods it has of its own do what those of ZZ do.
pub(super) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let is = |path: &str| matches!(o, Obj::Inst(i) if i.is(path));
    let integers = is(PYTHON_ZZ) || is(GMPY_ZZ);
    if !integers && !is(PYTHON_QQ) && !is(GMPY_QQ) {
        return Err(args);
    }
    let own = |path: &str| Obj::Inst(Instance::new(path, Obj::None, vec![]));
    // (these run from SymPy's source)
    if is(GMPY_ZZ) || is(GMPY_QQ) {
        // (without gmpy its functions are None and its numbers take no value)
        match name {
            "get_ring" if args.pos.is_empty() && args.kw.is_empty() => return Ok(own(GMPY_ZZ)),
            "factorial" | "sqrt" | "from_ZZ_gmpy" | "to_sympy" if integers => {}
            "numer" | "denom" | "from_QQ_gmpy" if !integers => {}
            "gcd" | "gcdex" | "lcm" if integers => type_error("'NoneType' object is not callable"),
            "from_sympy" | "to_sympy" | "div" | "quo" | "exquo" | "from_QQ_python"
            | "from_RealField"
                if !integers =>
            {
                type_error("a number of gmpy takes no arguments")
            }
            "from_FF_gmpy"
            | "from_FF_python"
            | "from_GaussianIntegerRing"
            | "from_QQ"
            | "from_QQ_gmpy"
            | "from_QQ_python"
                if let ([a, k], []) = (&args.pos[..], &args.kw[..]) =>
            {
                return Ok(whole(name, a, k));
            }
            _ => return Err(args),
        }
    } else if name == "from_QQ_gmpy" && args.pos.len() == 2 {
        type_name_error(&args.pos[0], "denom");
    }
    match name {
        "get_ring" if !args.pos.is_empty() || !args.kw.is_empty() => Err(args),
        "get_ring" => Ok(own(PYTHON_ZZ)),
        // (which give a domain made from this one)
        "frac_field" | "poly_ring" | "algebraic_field" | "unify" | "get_exact" | "inject"
        | "old_poly_ring" | "old_frac_field" => Err(args),
        _ => {
            let same =
                crate::parsing::namespace::default_global_obj(if integers { "ZZ" } else { "QQ" });
            let same = same.expect("a name of sympy");
            Ok(dispatch::method(&same, name, args.pos, args.kw))
        }
    }
}

/// `SymPyDeprecationWarning(message, *, deprecated_since_version,
/// active_deprecations_target)`.
fn deprecation(mut args: Args) -> Obj {
    let names = [
        "message",
        "deprecated_since_version",
        "active_deprecations_target",
    ];
    if args.pos.len() > 1 {
        let n = args.pos.len() + 1;
        type_error(format!(
            "SymPyDeprecationWarning.__init__() takes 2 positional arguments but {n} were given"
        ));
    }
    let [message, version, target] = args.bind(names, 3).map(required);
    let Obj::Str(v) = &version else {
        type_error(format!(
            "'deprecated_since_version' should be a string, got {version:?}"
        ));
    };
    let (Obj::Str(m), Obj::Str(t)) = (&message, &target) else {
        not_ported("a SymPyDeprecationWarning of what is no text");
    };
    if t.contains(['(', ')', '=']) {
        raise(
            ErrorKind::ValueError,
            "active_deprecations_target be the part inside of the '(...)='",
        );
    }
    let m = dedent(m);
    let full = format!(
        "\n\n{}\n\nSee https://docs.sympy.org/latest/explanation/active-deprecations.html#{t}\n\
         for details.\n\nThis has been deprecated since SymPy version {v}. It\n\
         will be removed in a future version of SymPy.\n",
        m.trim()
    );
    let held = [message.clone(), version.clone(), target.clone()];
    let mut attributes: Vec<_> = names.into_iter().zip(held.clone()).collect();
    attributes.push(("full_message", Obj::str(&full)));
    Obj::Inst(Instance::new(
        WARNING,
        Obj::tuple(held.to_vec()),
        attributes,
    ))
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let new = |attributes| Ok(Obj::Inst(Instance::new(target, Obj::None, attributes)));
    match target {
        LOGIC if args.kw.is_empty() => new(vec![("args", Obj::tuple(args.pos))]),
        MONOMIAL_OPS => {
            let [n] = args.bind(["ngens"], 1).map(required);
            new(vec![("ngens", n)])
        }
        PYTHON_ZZ | PYTHON_QQ | GMPY_ZZ | GMPY_QQ => {
            let [] = args.bind([], 0);
            let number = match target {
                GMPY_ZZ => "_GMPYInteger",
                GMPY_QQ => "_GMPYRational",
                _ => return new(vec![]),
            };
            let class = format!("sympy.polys.domains.groundtypes.{number}");
            let class = crate::parsing::pyrun::library::python_object(&class);
            let class = class.expect("it is one of the copied classes");
            let number = |n: i64| dispatch::call(&class, vec![Obj::Int(n.into())], vec![]);
            new(vec![("zero", number(0)), ("one", number(1))])
        }
        PYTHON_PRINTER if args.pos.is_empty() && args.kw.is_empty() => {
            let settings = [("order", Obj::None), ("perm_cyclic", Obj::Bool(true))];
            let settings = settings.map(|(k, v)| (Obj::str(k), v));
            new(vec![
                ("_str", dispatch::object("builtins.str", true)),
                ("_settings", Obj::dict(settings.to_vec())),
                ("_context", Obj::dict(vec![])),
                ("_print_level", Obj::Int(0.into())),
                ("symbols", Obj::list(vec![])),
                ("functions", Obj::list(vec![])),
            ])
        }
        LINEAR_ENTITY if args.pos.len() == 2 && args.kw.is_empty() => {
            let plane = |o: &Obj| matches!(o, Obj::Expr(e) if e.info().path == "sympy.geometry.point.Point2D");
            if !args.pos.iter().all(plane) {
                not_ported("a LinearEntity of what are no points of the plane");
            }
            if py_eq(&args.pos[0], &args.pos[1]) {
                raise(
                    ErrorKind::ValueError,
                    "LinearEntity.__new__ requires two unique Points.",
                );
            }
            Ok(Obj::Inst(Instance::plain(target, args.pos)))
        }
        WARNING => Ok(deprecation(args)),
        _ if args.kw.is_empty() && is_plain_error(target) => Ok(Obj::Inst(Instance::new(
            target,
            Obj::tuple(args.pos),
            vec![],
        ))),
        _ => Err(args),
    }
}

pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let is = |o: &Obj, path| matches!(o, Obj::Inst(i) if i.is(path));
    if is(a, LOGIC) && is(b, LOGIC) || is(a, WARNING) && is(b, WARNING) {
        return Some(py_eq(
            &dispatch::attribute(a, "args"),
            &dispatch::attribute(b, "args"),
        ));
    }
    // Domain.__eq__: isinstance(other, Domain) and self.dtype == other.dtype
    let dtype = |o: &Obj| match o {
        Obj::Domain(d) if d.is_zz() => Some(PYTHON_ZZ),
        Obj::Domain(d) if d.is_qq() => Some(PYTHON_QQ),
        o => DOMAINS.into_iter().find(|p| is(o, p)),
    };
    if [a, b].iter().any(|o| DOMAINS.iter().any(|p| is(o, p))) {
        return Some(dtype(a).is_some() && dtype(a) == dtype(b));
    }
    match (a, b) {
        (Obj::Inst(x), Obj::Inst(y)) if x.is(MONOMIAL_OPS) && y.is(MONOMIAL_OPS) => {
            // (`__new__` is cached)
            Some(py_eq(&x.get("ngens"), &y.get("ngens")))
        }
        (Obj::Inst(x), Obj::Inst(y)) if x.is(ARRAY) && y.is(ARRAY) => {
            Some(py_eq(&x.base(), &y.base()))
        }
        // (classes without an `__eq__`)
        (Obj::Inst(x), Obj::Inst(y))
            if x.is(SIEVE) && y.is(SIEVE)
                || [x, y]
                    .iter()
                    .all(|i| members::inherits(i.path(), "builtins.BaseException")) =>
        {
            Some(Rc::ptr_eq(x, y))
        }
        _ => None,
    }
}

/// `module.__dict__`, to look for names in.
struct Names(Obj);

impl PyObject for Names {
    fn class(&self) -> &'static str {
        "builtins.dict"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the __dict__ of a module as a value")
    }

    fn eq(&self, _: &Obj) -> bool {
        not_ported("comparing the __dict__ of a module")
    }
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    match name {
        "__dict__" if super::stdlib::is_module(o) => Some(Obj::Py(Rc::new(Names(o.clone())))),
        // (what an exception has that was never raised)
        "__cause__" | "__context__" | "__traceback__" | "__suppress_context__" => {
            let Obj::Inst(i) = o else { return None };
            if !members::inherits(i.path(), "builtins.BaseException") {
                return None;
            }
            if let Some(v) = i.find(name) {
                return Some(v);
            }
            if crate::parsing::pyrun::was_raised(i) {
                not_ported(format!("the attribute {name} of an exception"));
            }
            Some(match name {
                "__suppress_context__" => Obj::Bool(false),
                _ => Obj::None,
            })
        }
        "args" => match o {
            Obj::Inst(i) if members::inherits(i.path(), "builtins.BaseException") => {
                Some(Obj::tuple(i.args()))
            }
            _ => None,
        },
        _ => None,
    }
}

pub(super) fn contains(o: &Obj, x: &Obj) -> Option<bool> {
    let Obj::Py(p) = o else { return None };
    let Names(module) = p.as_any().downcast_ref()?;
    let Obj::Str(name) = x else {
        not_ported(format!("looking for a {} in a module", type_name(x)));
    };
    match catch(|| dispatch::attribute(module, name)) {
        Ok(_) => Some(true),
        Err(e) if e.kind == ErrorKind::AttributeError => Some(false),
        Err(e) => crate::error::reraise(e),
    }
}
