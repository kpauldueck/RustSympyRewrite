//! `sympy.printing`: the str, repr, LaTeX and pretty printers.
//!
//! - [`str`]: `StrPrinter` (`sstr`, `str(expr)`), `StrReprPrinter`;
//! - [`repr`]: `ReprPrinter` (`srepr`);
//! - [`latex`]: `LatexPrinter` (`latex`), `translate`, `latex_escape`;
//! - [`pretty`]: `PrettyPrinter` (`pretty`), with [`stringpict`] and
//!   [`pretty_symbology`];
//! - [`precedence`], [`conventions`]: their helpers.
//!
//! `Printer._print` picks the first `_print_<Class>` method along a class's
//! MRO. That lookup is done by the generators
//! (`oracle/gen_tables_compare.py`, `oracle/gen_tables_printing.py`), and
//! each printer matches on the method name found. This module holds what
//! the printers share: the Python objects they accept ([`Obj`]) and
//! `Printer._as_ordered_terms`.

mod arrays;
pub(crate) mod c;
pub mod code_lists;
mod code_matrices;
mod codegen_nodes;
pub mod codeprinter;
pub mod conventions;
pub mod dot;
mod fortran;
mod jscode;
mod julia;
pub mod latex;
mod latex_special;
mod loops;
mod mathematica;
pub mod mathml;
mod mathml_objects;
pub(crate) use mathml_objects::{OBJECTS as MATHML_OBJECTS, PRINTER as PRINTER_OBJECTS};
mod matrices;
mod modules;
mod others;
pub mod precedence;
pub mod pretty;
mod pretty_matrices;
pub mod pretty_symbology;
mod printer_objects;
mod python;
pub mod python_printer;
pub mod repr;
pub(crate) mod rust;
pub mod smtlib;
pub mod str;
mod str_polys;
pub mod stringpict;
mod user_functions;

pub use matrices::matrix_str;

use std::cmp::Ordering;
use std::sync::Arc;

use rsympy_num::Int;
use rsympy_poly::{Dom, El};

use crate::compare::{self, SortKey};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Expr, UndefData, WildFunctionName};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s as S;
use crate::parsing::objects::perm::cycle_text;
use crate::parsing::printers::python_class;
use crate::parsing::protocol::handles;
use crate::polys::domains;

/// `e.base**e.exp` for a method that prints a power, which `exp(x)` can be
/// too; an object of another class has no `exp`.
pub(crate) fn power_of(e: &Expr) -> Expr {
    if e.is_cls(C::Pow) {
        return e.clone();
    }
    if !e.is_cls(C::Exp) {
        let class = e.class_name();
        raise(
            ErrorKind::AttributeError,
            format!("'{class}' object has no attribute 'exp'"),
        );
    }
    crate::power::from_args(&S::exp1(), e.arg(0))
}

/// A Python object handed to a printer: `sstr`, `srepr` and `latex` also
/// print Python's containers and numbers, and classes.
#[derive(Clone, Debug)]
pub enum Obj {
    Expr(Expr),
    None,
    Bool(bool),
    Int(Int),
    Float(f64),
    Str(String),
    List(Vec<Obj>),
    Tuple(Vec<Obj>),
    /// A `dict`'s items in insertion order.
    Dict(Vec<(Obj, Obj)>),
    /// A `set`, without repeated items.
    Set(Vec<Obj>),
    FrozenSet(Vec<Obj>),
    /// A mutable matrix.
    Matrix(Arc<crate::matrices::Mat>),
    /// `Function('f')` itself.
    UndefFunction(Arc<UndefData>),
    /// A function class such as `sin` (an `Application` subclass).
    Class(C),
    /// A domain of `sympy.polys`, a ring, an element of one, a `Cycle`, or
    /// an object of a class that is not `Basic`.
    Other(crate::parsing::Obj),
}

/// The object the evaluator made, for a printer. Python objects the
/// printers have no method for raise `NotPortedYet`.
pub fn obj_from_py(o: &crate::parsing::Obj) -> Obj {
    use crate::parsing::Obj as Py;
    let all = |v: &[Py]| v.iter().map(obj_from_py).collect();
    rsympy_num::limit::tick();
    match o {
        Py::Expr(e) => Obj::Expr(e.clone()),
        Py::Matrix(m) => Obj::Matrix(Arc::new(m.borrow().clone())),
        Py::None => Obj::None,
        Py::Bool(b) => Obj::Bool(*b),
        Py::Int(i) => Obj::Int(i.clone()),
        Py::Float(x) => Obj::Float(*x),
        Py::Str(s) => Obj::Str(s.to_string()),
        Py::List(v) => Obj::List(all(&v.borrow())),
        Py::Tuple(v) => Obj::Tuple(all(v)),
        // (in the order in which Python gives them)
        Py::Set(_) => Obj::Set(all(&crate::parsing::dispatch::iterate(o))),
        Py::FrozenSet(_) => Obj::FrozenSet(all(&crate::parsing::dispatch::iterate(o))),
        Py::Dict(d) => Obj::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (obj_from_py(k), obj_from_py(v)))
                .collect(),
        ),
        Py::UndefFunction(u) => Obj::UndefFunction(u.clone()),
        Py::Entry(_) => match crate::parsing::eval::application_class(o) {
            Some(c) => Obj::Class(c),
            None => Obj::Other(o.clone()),
        },
        Py::Inst(i) if crate::categories::grids::cells(i).is_some() => Obj::Other(o.clone()),
        Py::Inst(i) if let Some(k) = crate::parsing::core::plain::same_domain(i) => {
            Obj::Other(Py::Domain(k))
        }
        // (derived from a namedtuple)
        Py::Inst(i)
            if i.path().starts_with("sympy.physics.mechanics.loads.")
                || i.path() == crate::physics::mechanics::inertia::INERTIA =>
        {
            Obj::Tuple(all(&crate::parsing::dispatch::iterate(o)))
        }
        Py::Array(_)
        | Py::Domain(_)
        | Py::Ring(_)
        | Py::Field(_)
        | Py::Order(_)
        | Py::Elem(_)
        | Py::Dmp(_)
        | Py::Kind(_) => Obj::Other(o.clone()),
        _ if handles(o).is_some()
            || python_class(o).is_some()
            || cycle_text(o).is_some()
            || modules::is_ours(o) =>
        {
            Obj::Other(o.clone())
        }
        o => match others::as_builtin(o) {
            Some(o) => obj_from_py(&o),
            None => Obj::Other(o.clone()),
        },
    }
}

/// The setting `name` of a printer. The functions among `user_functions`
/// (the conditions on the arguments) stay what they are.
pub fn setting_from_py(name: &str, o: &crate::parsing::Obj) -> Obj {
    use crate::parsing::Obj as Py;
    fn with_functions(o: &Py) -> Obj {
        match o {
            Py::Lambda(_) | Py::Run(_) => Obj::Other(o.clone()),
            Py::Entry(_) if crate::parsing::eval::application_class(o).is_none() => {
                Obj::Other(o.clone())
            }
            Py::List(v) => Obj::List(v.borrow().iter().map(with_functions).collect()),
            Py::Tuple(v) => Obj::Tuple(v.iter().map(with_functions).collect()),
            o => obj_from_py(o),
        }
    }
    match o {
        Py::Dict(d) if name == "user_functions" => Obj::Dict(
            d.borrow()
                .iter()
                .map(|(k, v)| (obj_from_py(k), with_functions(v)))
                .collect(),
        ),
        o => obj_from_py(o),
    }
}

impl std::fmt::Display for Obj {
    /// `str(obj)`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.py_str())
    }
}

impl Obj {
    /// `str(obj)` for what the printers have no method for.
    pub(crate) fn py_str(&self) -> String {
        rsympy_num::limit::tick();
        match self {
            Obj::Expr(e) => str_of(e),
            Obj::Matrix(m) => matrices::matrix_repr(m),
            Obj::None => "None".to_string(),
            Obj::Bool(true) => "True".to_string(),
            Obj::Bool(false) => "False".to_string(),
            Obj::Int(i) => py_int_str(i),
            Obj::Float(x) => crate::parsing::pyrepr::float_repr(*x),
            Obj::Str(s) => s.clone(),
            // FunctionClass.__repr__: cls.__name__
            Obj::UndefFunction(u) => u.name.to_string(),
            Obj::Class(c) => {
                let info = &crate::generated::CLASSES[*c as usize];
                if info.tags >> Tag::Application as u8 & 1 == 0 {
                    not_ported(format!("str() of the class {}", info.name));
                }
                info.name.to_string()
            }
            Obj::List(v) => format!("[{}]", comma_reprs(v)),
            Obj::Tuple(v) if v.len() == 1 => format!("({},)", v[0].py_repr()),
            Obj::Tuple(v) => format!("({})", comma_reprs(v)),
            Obj::Dict(d) => {
                let items: Vec<String> = d
                    .iter()
                    .map(|(k, v)| format!("{}: {}", k.py_repr(), v.py_repr()))
                    .collect();
                format!("{{{}}}", items.join(", "))
            }
            Obj::Other(o) if crate::parsing::ff_class_name(o).is_some() => {
                crate::parsing::FF_CLASS_TEXT.to_string()
            }
            Obj::Other(crate::parsing::Obj::Elem(e)) => domains::elem_text(&e.0, &e.1, false),
            Obj::Other(o)
                if handles(o).is_some()
                    || python_class(o).is_some()
                    || matches!(o, crate::parsing::Obj::Run(_)) =>
            {
                crate::physics::py::str(o)
            }
            Obj::Other(o) => str::StrPrinter::new(str::StrSettings::default()).print_polys(o),
            Obj::Set(v) if v.is_empty() => "set()".to_string(),
            Obj::Set(v) if v.len() == 1 => format!("{{{}}}", v[0].py_repr()),
            Obj::FrozenSet(v) if v.is_empty() => "frozenset()".to_string(),
            Obj::FrozenSet(v) if v.len() == 1 => format!("frozenset({{{}}})", v[0].py_repr()),
            Obj::Set(_) | Obj::FrozenSet(_) => not_ported("str() of a set: Python's set order"),
        }
    }

    /// `repr(obj)`: `str(obj)`, but for strings.
    pub(crate) fn py_repr(&self) -> String {
        match self {
            Obj::Str(s) => crate::py::repr_str(s),
            Obj::Other(crate::parsing::Obj::Elem(e)) => domains::elem_text(&e.0, &e.1, true),
            Obj::Other(o) if handles(o).is_some() || python_class(o).is_some() => {
                crate::physics::py::repr(o)
            }
            Obj::Other(o) if let Some(t) = cycle_text(o) => format!("Cycle{t}"),
            Obj::Other(
                o @ (crate::parsing::Obj::Inst(_)
                | crate::parsing::Obj::Py(_)
                | crate::parsing::Obj::Dmp(_)),
            ) => crate::physics::py::repr(o),
            o => o.py_str(),
        }
    }
}

/// `", ".join(map(repr, v))`.
fn comma_reprs(v: &[Obj]) -> String {
    let v: Vec<String> = v.iter().map(Obj::py_repr).collect();
    v.join(", ")
}

/// `str(e)`: `sstr(e, order=None)` with a printer of its own.
pub(crate) fn str_of(e: &Expr) -> String {
    str::sstr(e)
}

/// `StrPrinter()._print(c)` for an element of `k`.
pub(crate) fn elem_str(k: &Dom, c: &El) -> String {
    str::StrPrinter::new(str::StrSettings::default()).print_elem(k, c)
}

/// `default_sort_key(item)` for a Python object.
fn obj_sort_key(o: &Obj) -> SortKey {
    // (cls_index, 0, item.__class__.__name__), args, S.One.sort_key(), S.One
    let key = |index: i64, class: &str, args: Vec<SortKey>| {
        SortKey::tuple(vec![
            SortKey::tuple(vec![
                SortKey::Int(index),
                SortKey::Int(0),
                SortKey::Str(class.to_string()),
            ]),
            SortKey::tuple(vec![SortKey::Int(args.len() as i64), SortKey::tuple(args)]),
            compare::default_sort_key(&S::one(), None),
            SortKey::Num(S::one()),
        ])
    };
    let plain = |class: &str, o: &Obj| key(0, class, vec![SortKey::Str(o.py_str())]);
    let container = |class: &str, args: Vec<SortKey>| key(10, class, args);
    let sorted = |mut keys: Vec<SortKey>| {
        compare::py_sort_by(&mut keys, compare::key_lt);
        keys
    };
    match o {
        Obj::Expr(e) => compare::default_sort_key(e, None),
        Obj::Int(i) => compare::default_sort_key(&Expr::integer(i.clone()), None),
        Obj::Bool(true) => compare::default_sort_key(&S::true_(), None),
        Obj::Bool(false) => compare::default_sort_key(&S::false_(), None),
        Obj::Float(x) => compare::default_sort_key(&crate::numbers::float_from_f64(*x), None),
        Obj::Matrix(m) => container(
            m.cls.name(),
            m.flat()
                .iter()
                .map(|e| compare::default_sort_key(e, None))
                .collect(),
        ),
        Obj::Str(_) => plain("str", o),
        Obj::None => plain("NoneType", o),
        Obj::UndefFunction(_) => plain("UndefinedFunction", o),
        Obj::Class(_) => plain("FunctionClass", o),
        Obj::Other(crate::parsing::Obj::FrozenSet(v)) => {
            let keys = v.iter().map(|x| obj_sort_key(&obj_from_py(x))).collect();
            container("frozenset", sorted(keys))
        }
        // (an object that `sympify` does not take)
        Obj::Other(o @ crate::parsing::Obj::Inst(i)) if !crate::parsing::instance::is_basic(i) => {
            use crate::parsing::Obj as Py;
            match i.base() {
                Py::Tuple(_) | Py::List(_) => {
                    let items = crate::parsing::dispatch::iterate(o);
                    let keys = items.iter().map(|x| obj_sort_key(&obj_from_py(x)));
                    container(&i.class_name(), keys.collect())
                }
                Py::Dict(_) | Py::Set(_) => not_ported("default_sort_key of this container"),
                _ => key(
                    0,
                    &i.class_name(),
                    vec![SortKey::Str(crate::physics::py::str(o))],
                ),
            }
        }
        Obj::Other(crate::parsing::Obj::Elem(e)) => {
            // (a PolyElement is a dict)
            fn elem_key(
                k: &Dom,
                c: &El,
                key: &dyn Fn(i64, &str, Vec<SortKey>) -> SortKey,
            ) -> SortKey {
                match c {
                    El::Poly(p) => {
                        let number = |i: &i64| compare::default_sort_key(&Expr::integer(*i), None);
                        let item = |(m, c): (&Vec<i64>, &El)| {
                            let m = key(10, "tuple", m.iter().map(number).collect());
                            key(10, "tuple", vec![m, elem_key(&p.ring.domain, c, key)])
                        };
                        let mut items: Vec<SortKey> = p.d.iter().map(item).collect();
                        compare::py_sort_by(&mut items, compare::key_lt);
                        key(10, "PolyElement", items)
                    }
                    El::Frac(_) => {
                        let text = SortKey::Str(domains::elem_text(k, c, false));
                        key(0, "FracElement", vec![text])
                    }
                    El::Int(_) | El::Rat(_) => {
                        compare::default_sort_key(&domains::to_sympy(k, c), None)
                    }
                    _ => not_ported("default_sort_key of an element of this domain"),
                }
            }
            elem_key(&e.0, &e.1, &key)
        }
        Obj::Other(_) => not_ported("default_sort_key of an object of sympy.polys"),
        Obj::List(v) => container("list", v.iter().map(obj_sort_key).collect()),
        Obj::Tuple(v) => container("tuple", v.iter().map(obj_sort_key).collect()),
        // the items' keys, sorted
        Obj::Set(v) => container("set", sorted(v.iter().map(obj_sort_key).collect())),
        Obj::FrozenSet(v) => container("frozenset", sorted(v.iter().map(obj_sort_key).collect())),
        Obj::Dict(d) => {
            let item =
                |(k, v): &(Obj, Obj)| container("tuple", vec![obj_sort_key(k), obj_sort_key(v)]);
            container("dict", sorted(d.iter().map(item).collect()))
        }
    }
}

fn sort_by_key<T>(v: &[T], key: impl Fn(&T) -> SortKey) -> Vec<&T> {
    if let [one] = v {
        return vec![one];
    }
    let mut keyed: Vec<(SortKey, &T)> = v.iter().map(|x| (key(x), x)).collect();
    compare::py_sort_by(&mut keyed, |a, b| compare::key_lt(&a.0, &b.0));
    keyed.into_iter().map(|(_, x)| x).collect()
}

/// `sorted(objs, key=default_sort_key)`.
pub(crate) fn sorted_objs(v: &[Obj]) -> Vec<&Obj> {
    sort_by_key(v, obj_sort_key)
}

/// A `Dict` as the Python dict the printers treat it as.
fn dict_obj(e: &Expr) -> Obj {
    Obj::Dict(
        crate::containers::dict_items(e)
            .into_iter()
            .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
            .collect(),
    )
}

/// `sorted(d.keys(), key=default_sort_key)`, with each key's value.
fn sorted_keys(d: &[(Obj, Obj)]) -> Vec<&(Obj, Obj)> {
    sort_by_key(d, |(k, _)| obj_sort_key(k))
}

/// The items of a `Tuple` the printers index or unpack, of which they
/// need `at_least` this many.
fn items(e: &Expr, at_least: usize) -> &[Expr] {
    if !matches!(e.cls(), C::Tuple | C::TupleArg | C::ExprCondPair) {
        raise(
            ErrorKind::TypeError,
            format!("'{}' object is not subscriptable", e.class_name()),
        );
    }
    if e.args().len() < at_least {
        raise(ErrorKind::IndexError, "tuple index out of range");
    }
    e.args()
}

/// `Heaviside.pargs`: the args without a default second argument.
fn pargs(e: &Expr) -> &[Expr] {
    let args = e.args();
    match args.get(1) {
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
        Some(h) if h.is_cls(C::Half) => &args[..1],
        Some(_) => args,
    }
}

/// `str(expr.name)` for a WildFunction. `concat`: for `expr.name + '_'`,
/// which only a `str` name supports.
pub(crate) fn wild_function_name(e: &Expr, concat: bool) -> String {
    let d = e.wild_function_data().expect("a WildFunction");
    match &d.name {
        WildFunctionName::Str(t) => t.to_string(),
        WildFunctionName::Expr(x) if concat => raise(
            ErrorKind::TypeError,
            format!(
                "unsupported operand type(s) for +: '{}' and 'str'",
                x.class_name()
            ),
        ),
        WildFunctionName::Expr(x) => str_of(x),
        WildFunctionName::Unset => raise(
            ErrorKind::AttributeError,
            "'WildFunction' object has no attribute 'name'",
        ),
    }
}

/// `bool(x < 0)`.
fn lt_zero(x: &Expr) -> bool {
    crate::ops::lt(x, &S::zero()).truthy()
}

/// `-x`.
fn neg(x: &Expr) -> Expr {
    crate::ops::neg(x)
}

/// `Printer._as_ordered_terms(expr, order)` of a printer whose `order`
/// setting is `setting`.
fn as_ordered_terms(setting: Option<&str>, e: &Expr, order: Option<&str>) -> Vec<Expr> {
    // order = order or self.order
    let order = order.filter(|o| !o.is_empty()).or(setting);
    match order {
        Some("old") => {
            let mut v = e.add_args();
            compare::py_sort_by(&mut v, |a, b| compare_pretty(a, b) == Ordering::Less);
            v
        }
        Some("none") => e.args().to_vec(),
        order => compare::as_ordered_terms(e, order),
    }
}

/// `Printer._compare_pretty(a, b)`: used when `order='old'` is selected for
/// printing. This puts Order last, orders Rationals according to value,
/// puts terms in order wrt the power of the last power appearing in a term.
/// Ties are broken using `Basic.compare`.
fn compare_pretty(a: &Expr, b: &Expr) -> Ordering {
    match (a.is_cls(C::Order), b.is_cls(C::Order)) {
        (true, false) => return Ordering::Greater,
        (false, true) => return Ordering::Less,
        _ => {}
    }
    if a.is_a(Tag::Rational) && b.is_a(Tag::Rational) {
        let l = &a.p() * &b.q();
        let r = &b.p() * &a.q();
        return l.cmp(&r);
    }
    if let Some(a3) = match_last_power(a)
        && let Some(b3) = match_last_power(b)
    {
        let c = compare::compare(&a3, &b3);
        if c != Ordering::Equal {
            return c;
        }
    }
    // break ties
    compare::compare(a, b)
}

/// `e.match(p1 * p2**p3)[p3]` for `Wild`s p1, p2 and p3.
fn match_last_power(e: &Expr) -> Option<Expr> {
    let [p1, p2, p3] = ["p1", "p2", "p3"].map(|name| crate::symbol::wild(name, &[]));
    let r = e.match_(&crate::ops::mul(&p1, &crate::power::pow(&p2, &p3)))?;
    r.get(&p3).cloned()
}

/// `str(i)` for a Python int: CPython 3.13 refuses to convert an int of
/// more than `sys.get_int_max_str_digits()` (default 4300) decimal digits.
pub(crate) fn py_int_str(i: &Int) -> String {
    // (a number of 2**20 bits has more digits by far, so it is not written
    // out first)
    let long = i.bit_length() > 1 << 20;
    let s = if long { String::new() } else { i.to_string() };
    let digits = s.len() - usize::from(s.starts_with('-'));
    if long || digits > 4300 {
        raise(
            ErrorKind::ValueError,
            "Exceeds the limit (4300 digits) for integer string conversion; use \
             sys.set_int_max_str_digits() to increase the limit",
        );
    }
    s
}

/// `s.a0` of a FourierSeries with nothing else in it, which the printers
/// print alone.
fn fourier_constant(e: &Expr) -> Option<Expr> {
    use crate::series::{fourier, sequences};
    let (a0, an, bn) = fourier::coefficients(e);
    let is_zero = |q: &Expr| {
        if !q.is_cls(C::SeqFormula) {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'formula'", q.class_name()),
            );
        }
        sequences::generator(q).is_cls(C::Zero)
    };
    (is_zero(an) && is_zero(bn)).then(|| a0.clone())
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::str::sstr;
    use crate::error::{ErrorKind, catch};
    use crate::expr::Expr;

    // Checked against SymPy 1.14 on CPython 3.13: str() of an Integer or
    // Rational with a part over 4300 digits raises ValueError; 4300 digits
    // (plus a sign) print.
    pub(crate) fn int_max_str_digits() {
        let ten = Int::from(10);
        let big = |k: u64| ten.pow(k);
        let ok = Expr::integer(big(4300) - Int::from(1));
        assert_eq!(sstr(&ok).len(), 4300);
        assert_eq!(
            sstr(&Expr::integer(-(big(4300) - Int::from(1)))).len(),
            4301
        );
        for e in [
            Expr::integer(big(4300)),
            Expr::rational(big(4300), 3),
            Expr::rational(3, big(4300)),
        ] {
            let err = catch(|| sstr(&e)).expect_err("ValueError");
            assert_eq!(err.kind, ErrorKind::ValueError);
        }
    }
    use rsympy_num::Int;
}
