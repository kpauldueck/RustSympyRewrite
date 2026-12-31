//! How the printers see Python objects of classes that are no `Basic`: by
//! the methods they have for the class and its bases, and by the rest of
//! `Printer._print` (`emptyPrinter`).

use std::cell::Cell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::parsing::eval::{sympify_expr, type_name};
use crate::parsing::instance::{Instance, ObjClass, is_basic};
use crate::parsing::{Obj, dispatch, domainmatrix, namespace::NsKind, pyrun};

/// The classes `StrPrinter`, `LatexPrinter` and `PrettyPrinter` have methods
/// for, besides those that print as a list, a tuple, a dict or a set.
const STR: &[&str] = &[
    "Cycle",
    "DMF",
    "DMP",
    "DenseNDimArray",
    "FracElement",
    "FracField",
    "GaussianElement",
    "MatrixBase",
    "PolyElement",
    "PolyRing",
    "SparseNDimArray",
    "TableForm",
];
const LATEX: &[&str] = &[
    "ComplexField",
    "Cycle",
    "DMF",
    "DMP",
    "DiagramGrid",
    "FiniteField",
    "FracElement",
    "FractionField",
    "FreeModule",
    "FreeModuleElement",
    "IntegerRing",
    "MatrixBase",
    "MatrixHomomorphism",
    "ModuleImplementedIdeal",
    "NDimArray",
    "PolyElement",
    "PolynomialRing",
    "PolynomialRingBase",
    "PrimeIdeal",
    "QuotientModule",
    "QuotientModuleElement",
    "QuotientRing",
    "QuotientRingElement",
    "RationalField",
    "RealField",
    "SubModule",
    "SubQuotientModule",
    "TableForm",
];
const PRETTY: &[&str] = &[
    "ComplexField",
    "Cycle",
    "DMF",
    "DMP",
    "DiagramGrid",
    "FiniteField",
    "FracElement",
    "FracField",
    "FractionField",
    "FreeModule",
    "FreeModuleElement",
    "IntegerRing",
    "MatrixBase",
    "MatrixHomomorphism",
    "ModuleImplementedIdeal",
    "NDimArray",
    "PolyElement",
    "PolyRing",
    "PolynomialRing",
    "PolynomialRingBase",
    "QuotientModule",
    "QuotientModuleElement",
    "QuotientRing",
    "QuotientRingElement",
    "RationalField",
    "RealField",
    "SubModule",
    "stringPict",
];
const REPR: &[&str] = &[
    "Cycle",
    "DMP",
    "ExtensionElement",
    "FracElement",
    "FracField",
    "FractionField",
    "MatrixBase",
    "MonogenicFiniteExtension",
    "PolyElement",
    "PolyRing",
    "PolynomialRingBase",
];

/// The classes, no `Basic`, whose objects have `args`, which `srepr` shows.
const WITH_ARGS: &[&str] = &[
    "AND",
    "Compound",
    "ComplexInterval",
    "Dyadic",
    "GenericDataSeries",
    "OR",
    "PlotGrid",
    "RealInterval",
    "Vector",
];

/// The class's name and those of its bases.
fn classes(o: &Obj) -> Vec<String> {
    let short = |p: &str| p.rsplit('.').next().expect("a name").to_string();
    match o {
        Obj::Inst(i) => i.class.mro().map(short).collect(),
        Obj::Py(p) => ObjClass::of_path(p.class()).mro().map(short).collect(),
        Obj::Entry(e) if e.kind == NsKind::Type => vec!["type".to_string()],
        o => vec![short(&type_name(o))],
    }
}

/// An object of a class derived from `list`, `tuple`, `dict` or `set` that
/// the printers have no method for: the plain one they print.
pub(super) fn as_builtin(o: &Obj) -> Option<Obj> {
    let i = match o {
        Obj::Inst(i) => i,
        Obj::SubsSet(s) => return Some(s.dicts()[0].clone()),
        Obj::Py(p) => {
            return match p.class() {
                "sympy.polys.matrices.ddm.DDM" => {
                    let row = |r: &Obj| Obj::list(dispatch::iterate(r));
                    Some(Obj::list(dispatch::iterate(o).iter().map(row).collect()))
                }
                "sympy.polys.matrices.sdm.SDM" => domainmatrix::entries(o),
                "sympy.physics.mechanics.loads.Force"
                | "sympy.physics.mechanics.loads.Torque"
                | "sympy.physics.mechanics.inertia.Inertia" => {
                    Some(Obj::tuple(dispatch::iterate(o)))
                }
                _ => p.builtin(),
            };
        }
        _ => return None,
    };
    // (derived from a namedtuple)
    if i.class_name() == "Inertia" {
        let items = ["dyadic", "point"].map(|n| dispatch::attribute(o, n));
        return Some(Obj::tuple(items.to_vec()));
    }
    // (these have methods of their own in some printers)
    let own = |c: &str| matches!(c, "FreeGroupElement" | "MatrixBase" | "Cycle");
    let python = i.path().starts_with("collections.") || i.path().starts_with("sympy.");
    // (it has a `_sympystr`: see [`context_set`])
    if !python || i.path() == CONTEXT || is_basic(i) || classes(o).iter().any(|c| own(c)) {
        return None;
    }
    // (its `args` are held in the same place)
    if pyrun::is_exception_object(i) {
        return None;
    }
    let base = i.base();
    match base {
        Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::Set(_) => Some(base),
        _ => None,
    }
}

const CONTEXT: &str = "sympy.assumptions.assume.AssumptionsContext";

/// The set that the printers without a method for an `AssumptionsContext`
/// print in its place.
pub(super) fn context_set(o: &Obj) -> Option<super::Obj> {
    match o {
        Obj::Inst(i) if i.path() == CONTEXT => Some(super::obj_from_py(&i.base())),
        // (a wildcard of matchpy is a Symbol)
        Obj::Inst(i) if i.path().starts_with(WILD) => {
            let Obj::Str(name) = i.get("name") else {
                unreachable!("its name is a text")
            };
            Some(super::Obj::Expr(crate::symbol::symbol(&name)))
        }
        _ => None,
    }
}

/// `WildDot`, `WildPlus` and `WildStar`.
pub(super) const WILD: &str = "sympy.utilities.matchpy_connector.Wild";

/// `str(o)` or `repr(o)`, unless a printer that does so has no other way.
fn python_text(o: &Obj) -> String {
    if crate::parsing::ff_class_name(o).is_some() {
        return crate::parsing::FF_CLASS_TEXT.to_string();
    }
    thread_local!(static DEPTH: Cell<usize> = const { Cell::new(0) });
    struct Up;
    impl Drop for Up {
        fn drop(&mut self) {
            DEPTH.set(DEPTH.get() - 1);
        }
    }
    DEPTH.set(DEPTH.get() + 1);
    let _up = Up;
    if DEPTH.get() > 40 {
        not_ported(format!("printing <{}>", type_name(o)));
    }
    match o {
        Obj::Kind(k) => k.to_string(),
        Obj::Bytes(b) => {
            let quote = if b.contains(&b'\'') && !b.contains(&b'"') {
                '"'
            } else {
                '\''
            };
            let shown = b.iter().map(|&c| match c {
                b'\\' => "\\\\".to_string(),
                b'\t' => "\\t".to_string(),
                b'\n' => "\\n".to_string(),
                b'\r' => "\\r".to_string(),
                c if char::from(c) == quote => format!("\\{quote}"),
                b' '..=b'~' => char::from(c).to_string(),
                c => format!("\\x{c:02x}"),
            });
            format!("b{quote}{}{quote}", shown.collect::<String>())
        }
        Obj::Entry(e) if e.kind == NsKind::Type => {
            let name = e.target.strip_prefix("builtins.").unwrap_or(e.target);
            format!("<class '{name}'>")
        }
        Obj::Entry(e)
            if ["builtins.NotImplemented", "object:NotImplementedType"].contains(&e.target) =>
        {
            "NotImplemented".to_string()
        }
        // (a member of an Enum)
        Obj::Entry(e) if e.target.contains("TransitiveSubgroups.") => {
            e.target["sympy.combinatorics.galois.".len()..].to_string()
        }
        Obj::Entry(e) if e.target == "sympy.parsing.sympy_parser.T" => {
            crate::parsing::transformations_text()
        }
        Obj::Entry(e) if e.kind == NsKind::Callable && e.target.starts_with("sympy.") => {
            let name = e.target.rsplit('.').next().expect("a name");
            format!("<function {name} at 0x7f0000000000>")
        }
        // (a member of an `IntEnum`)
        o if let Some(v) = crate::physics::biomechanics::musculotendon::member_value(o) => {
            v.to_string()
        }
        // (all that these two modules hold besides numbers)
        Obj::Entry(e)
            if let Some(name) =
                (e.target.strip_prefix("math.")).or_else(|| e.target.strip_prefix("cmath.")) =>
        {
            format!("<built-in function {name}>")
        }
        Obj::Entry(_) => not_ported("printing a function"),
        o if let Some((class, name, me)) = crate::parsing::bound_method(o) => {
            let class = class.rsplit('.').next().expect("a name");
            format!(
                "<bound method {class}.{name} of {}>",
                crate::physics::py::repr(&me)
            )
        }
        Obj::Complex(re, im) => crate::parsing::pyrepr::complex_repr(*re, *im),
        Obj::PyRange(a, b, 1) => format!("range({a}, {b})"),
        Obj::PyRange(a, b, c) => format!("range({a}, {b}, {c})"),
        // (a generator: `str` would come back here)
        Obj::Iter(_) => not_ported(format!("printing <{}>", type_name(o))),
        o => crate::physics::py::str(o),
    }
}

/// `repr(complex(re, im))`.
fn complex_text(re: f64, im: f64) -> String {
    // (its parts have no `.0`)
    let part = |x: f64| {
        let t = crate::physics::py::str(&Obj::Float(x));
        t.strip_suffix(".0").map(str::to_string).unwrap_or(t)
    };
    let imaginary = part(im);
    if re == 0.0 && re.is_sign_positive() {
        return format!("{imaginary}j");
    }
    let sign = if imaginary.starts_with('-') { "" } else { "+" };
    format!("({}{sign}{imaginary}j)", part(re))
}

/// `emptyPrinter(o)` as text, for a class without a method.
fn plain(o: &Obj, methods: &[&str], printer: &str) -> String {
    if let Some(c) = classes(o).iter().find(|c| methods.contains(&c.as_str())) {
        not_ported(format!("{printer}._print_{c}"));
    }
    python_text(o)
}

/// An `IndexedIntegral` as the `Integral` it is for every printer but
/// `srepr`.
pub(super) fn as_integral(o: &Obj) -> Option<Expr> {
    let Obj::Inst(i) = o else {
        return None;
    };
    if i.class_name() != "IndexedIntegral" {
        return None;
    }
    let args = i.args();
    let args: Option<Vec<Expr>> = args.iter().map(|x| x.as_expr().cloned()).collect();
    let integral = crate::generated::ClassId::Integral;
    Some(crate::construct::raw(integral, args?))
}

/// The classes of `sympy.combinatorics` that every printer shows as
/// `Class(args)`.
fn is_plain_basic(i: &Instance) -> bool {
    is_basic(i)
        && i.path().starts_with("sympy.combinatorics.")
        && !["Partition", "PermutationGroup"].contains(&i.class_name().as_str())
}

pub(super) fn str(o: &Obj) -> String {
    if let Obj::Inst(i) = o
        && is_plain_basic(i)
    {
        // _print_Basic
        let args = dispatch::iterate(&dispatch::attribute(o, "args"));
        let args: Vec<String> = args.iter().map(crate::physics::py::str).collect();
        return format!("{}({})", i.class_name(), args.join(", "));
    }
    plain(o, STR, "StrPrinter")
}

pub(super) fn latex(o: &Obj) -> String {
    if matches!(o, Obj::Dmp(_)) {
        no_ring();
    }
    plain(o, LATEX, "LatexPrinter")
}

/// (`_print_DMP` asks for `p.ring`)
fn no_ring() -> ! {
    raise(
        ErrorKind::AttributeError,
        "'DMP_Python' object has no attribute 'ring'",
    )
}

pub(super) fn pretty(o: &Obj) -> String {
    if matches!(o, Obj::Dmp(_)) {
        no_ring();
    }
    if matches!(o, Obj::Inst(i) if i.class_name() == "Prufer" && is_plain_basic(i)) {
        return str(o);
    }
    if classes(o).iter().any(|c| c == "Tree") {
        // (a `lark.Tree` has another method of this name)
        raise(ErrorKind::TypeError, "Tree._pretty() takes 3 arguments");
    }
    plain(o, PRETTY, "PrettyPrinter")
}

/// The blocks of a `Partition`, a `FiniteSet` for the printers.
pub(super) fn partition(o: &Obj) -> Option<Expr> {
    let Obj::Inst(i) = o else { return None };
    let blocks = || dispatch::iterate(&dispatch::attribute(o, "args"));
    (i.class_name() == "Partition").then(|| {
        let blocks = blocks().iter().map(sympify_expr).collect();
        crate::sets::finite_set(blocks)
    })
}

/// `LatexPrinter._print_Basic(o)` for an object that is a `Basic`; `print`
/// is the printer.
pub(super) fn latex_basic(o: &Obj, print: &dyn Fn(&Obj) -> String) -> Option<String> {
    let Obj::Inst(i) = o else { return None };
    let name = i.class_name();
    if is_basic(i) && i.path().starts_with("sympy.liealgebras.") {
        // (all are Atoms)
        return Some(match name.split_once('_') {
            Some((a, b)) => format!(r"\text{{{a}_{{{b}}}}}"),
            None => format!(r"\text{{{name}}}"),
        });
    }
    if !is_basic(i) || !i.path().starts_with("sympy.combinatorics.") {
        return None;
    }
    let args = dispatch::iterate(&dispatch::attribute(o, "args"));
    let args: Vec<String> = args.iter().map(print).collect();
    Some(if args.is_empty() {
        format!(r"\text{{{name}}}")
    } else if name == "SchurNumber" {
        // _print_Function
        format!(
            r"\operatorname{{{name}}}{{\left({} \right)}}",
            args.join(",")
        )
    } else {
        format!(r"\operatorname{{{name}}}\left({}\right)", args.join(", "))
    })
}

/// The `(symbol, exponent)` pairs of a word of a free group, which
/// `_print_tuple` prints.
pub(super) fn word_items(word: &Rc<Instance>) -> Vec<Obj> {
    // (`len` counts letters, and a word of one is its own first item)
    let len = dispatch::object("builtins.len", false);
    let len = dispatch::call(&len, vec![Obj::Inst(word.clone())], vec![]);
    if matches!(len, Obj::Int(n) if n == 1) {
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded",
        );
    }
    word.args().to_vec()
}

/// `ReprPrinter.emptyPrinter(o)`; `print` is the printer.
pub(super) fn repr(o: &Obj, print: &dyn Fn(&Obj) -> String) -> String {
    match o {
        Obj::Entry(e)
            if e.kind == NsKind::Type
                || e.kind == NsKind::Callable && e.target.starts_with("sympy.") =>
        {
            // (__module__ and __name__, without the class that it is in)
            let mut parts: Vec<&str> = e.target.split('.').collect();
            let name = parts.pop().expect("a name");
            while parts
                .last()
                .is_some_and(|p| p.starts_with(char::is_uppercase))
            {
                parts.pop();
            }
            return format!("<'{}.{name}'>", parts.join("."));
        }
        // (for a class whose metaclass is `type`)
        Obj::Run(c)
            if let Some(text) = c.class().and_then(pyrun::classes::class_text)
                && let Some(name) = text.strip_prefix("<class ") =>
        {
            return format!("<{name}");
        }
        // (an exception has `args`, and a condition of `sympy.core.logic`)
        Obj::Inst(i)
            if pyrun::is_exception_object(i) || i.path().starts_with("sympy.core.logic.") =>
        {
            let args: Vec<String> = dispatch::iterate(&dispatch::attribute(o, "args"))
                .iter()
                .map(print)
                .collect();
            return format!("{}({})", i.class_name(), args.join(", "));
        }
        Obj::Inst(i) if i.class_name() == "FreeGroupElement" => {
            let items: Vec<String> = word_items(i).iter().map(print).collect();
            return format!("({})", items.join(", "));
        }
        // _print_tuple, for a class derived from a namedtuple
        Obj::Inst(i) if i.class_name() == "Inertia" => {
            let items = ["dyadic", "point"].map(|n| print(&dispatch::attribute(o, n)));
            return format!("({})", items.join(", "));
        }
        // _print_MatrixBase
        Obj::Inst(i) if classes(o).iter().any(|c| c == "MatrixBase") => {
            let get = |name: &str| dispatch::attribute(o, name);
            let (rows, cols) = (get("rows"), get("cols"));
            let args = match rows.truthy() != cols.truthy() {
                true => format!("{}, {}, []", print(&rows), print(&cols)),
                false => {
                    let items = dispatch::iterate(o);
                    let cols = dispatch::iterate(&dispatch::call(
                        &dispatch::object("builtins.range", true),
                        vec![cols],
                        vec![],
                    ));
                    let rows = items.chunks(cols.len().max(1));
                    print(&Obj::list(rows.map(|r| Obj::list(r.to_vec())).collect()))
                }
            };
            return format!("{}({args})", i.class_name());
        }
        // (those of these classes with `args`)
        Obj::Inst(i) if is_basic(i) || WITH_ARGS.contains(&i.class_name().as_str()) => {
            let args = dispatch::iterate(&dispatch::attribute(o, "args"));
            let args: Vec<String> = args.iter().map(print).collect();
            return format!("{}({})", i.class_name(), args.join(", "));
        }
        _ => {}
    }
    plain(o, REPR, "ReprPrinter")
}
