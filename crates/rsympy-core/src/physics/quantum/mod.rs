//! `sympy.physics.quantum`: quantum mechanics.
//!
//! # How a module plugs in
//!
//! Every Python module of the package is one Rust file with a [`Module`]:
//! the functions that run a method, a class method, a printing method or a
//! function of that module. List it in [`MODULES`]. Nothing else has to be
//! registered: classes and their members are in tables made from SymPy.
//!
//! Dispatch is Python's. [`call`]`(e, name, args, options)` looks `name` up
//! along the `__mro__` of `e`'s class in `generated_members.rs` (the names in
//! each class's own `__dict__`), and gives the module of the class that has
//! it `(class, name, e, args)`, for example `("XOp", "_apply_operator_XKet",
//! X, [|x>])`. The module matches on the pair; what it does not know
//! (`None`) becomes `NotPortedYet`, never the method of a base class. So a
//! subclass anywhere in the package supplies its own `_eval_commutator_Foo`,
//! `_apply_operator_Foo`, `_apply_from_right_to_Foo`, `_represent_Foo`,
//! `_eval_innerproduct_Foo`, `_print_contents`, ... by matching its name:
//! the base classes find them through [`dispatch_method`] as in SymPy, and
//! `qapply`, `represent`, `doit`, `Dagger` and the printers go through these.
//!
//! - `method`: methods, and properties (without arguments).
//! - `class_method`: `@classmethod`s (`default_args`, `_eval_args`,
//!   `_eval_hilbert_space`, `dual_class`, ...) and `__new__`; they get the
//!   class they are called on. [`construct`]`(cls, args)` is `cls(*args)`.
//!   A class whose `__new__` ends in `QExpr.__new__` calls [`qexpr::new`].
//! - `print`: `_sympystr`, `_sympyrepr`, `_latex`, `_print_contents`,
//!   `_print_label_latex`, ..., with the [`Printer`]; [`print`] calls one.
//! - The `_pretty` methods of all modules are in [`pretty`].
//! - `function`: the module's functions, as `module.name`.
//! - Class values that are strings, numbers or `None` (`lbracket`,
//!   `_label_separator`) are in the table already: [`text_value`].
//!
//! "super()": call the Rust function of the base class, or [`call_owner`].
//! `NotImplementedError` is raised and caught as in Python
//! ([`not_implemented`], [`or_not_implemented`]). `Options` are the keyword
//! arguments (`**options`, `**hints`).
//!
//! Core code reaches these methods too: `Pow` calls `_eval_power`, `adjoint`
//! calls `_eval_adjoint`, `doit`, `expand`, `rewrite`, `kind` and
//! `e.func(*args)` likewise (`areas::overridden` and `areas::construct`).

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{CLASSES, ClassId as C};
use crate::kind::Kind;
use crate::parsing::Obj;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind as Op;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, basic_class, type_name};
use crate::parsing::instance::Member;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyrun::{PyObj, class_nodes};
use crate::printing::latex::LatexPrinter;
use crate::printing::repr::ReprPrinter;
use crate::printing::str::StrPrinter;

pub(crate) mod anticommutator;
pub(crate) mod boson;
pub(crate) mod cartesian;
pub(crate) mod cg;
pub(crate) mod circuitplot;
pub(crate) mod circuitutils;
pub(crate) mod commutator;
pub(crate) mod constants;
pub(crate) mod dagger;
pub(crate) mod density;
pub(crate) mod fermion;
pub(crate) mod gate;
mod generated_members;
pub(crate) mod grover;
pub(crate) mod hilbert;
pub(crate) mod identitysearch;
pub(crate) mod innerproduct;
pub(crate) mod matrixcache;
pub(crate) mod matrixutils;
pub(crate) mod operator;
pub(crate) mod operatorordering;
pub(crate) mod operatorset;
pub(crate) mod pauli;
pub(crate) mod piab;
mod pretty;
pub(crate) mod qapply;
pub(crate) mod qasm;
pub(crate) mod qexpr;
pub(crate) mod qft;
pub(crate) mod qubit;
pub(crate) mod represent;
pub(crate) mod sho1d;
pub(crate) mod shor;
pub(crate) mod spin;
pub(crate) mod state;
pub(crate) mod tensorproduct;
pub(crate) mod trace;
pub(crate) mod transforms;

use generated_members::MEMBERS;

const PREFIX: &str = "sympy.physics.quantum.";

/// Keyword arguments, in the order given.
pub(crate) type Options = Vec<(String, Obj)>;

/// The Rust side of one Python module.
pub(crate) struct Module {
    /// `state` for `sympy.physics.quantum.state`.
    pub name: &'static str,
    /// `Class.name(e, *args)`: (class, name, e, args).
    pub method: fn(&str, &str, &Expr, &Args) -> Option<Obj>,
    /// `Class.name(cls, *args)`, `cls` being `Class` or a subclass.
    pub class_method: fn(&str, &str, C, &Args) -> Option<Obj>,
    /// `Class.name(e, printer)` for the methods that print.
    pub print: fn(&str, &str, &Expr, &Printer) -> Option<String>,
    /// `module.name(*args)`.
    pub function: fn(&str, &Args) -> Option<Obj>,
}

impl Module {
    pub const NONE: Module = Module {
        name: "",
        method: |_, _, _, _| None,
        class_method: |_, _, _, _| None,
        print: |_, _, _, _| None,
        function: |_, _| None,
    };
}

static MODULES: &[&Module] = &[
    &anticommutator::MODULE,
    &commutator::MODULE,
    &boson::MODULE,
    &cartesian::MODULE,
    &circuitplot::MODULE,
    &constants::MODULE,
    &dagger::MODULE,
    &density::MODULE,
    &fermion::MODULE,
    &hilbert::MODULE,
    &innerproduct::MODULE,
    &operator::MODULE,
    &operatorordering::MODULE,
    &operatorset::MODULE,
    &pauli::MODULE,
    &piab::MODULE,
    &qapply::MODULE,
    &qexpr::MODULE,
    &represent::MODULE,
    &sho1d::MODULE,
    &state::MODULE,
    &tensorproduct::MODULE,
    &trace::MODULE,
    &cg::MODULE,
    &circuitutils::MODULE,
    &gate::MODULE,
    &grover::MODULE,
    &identitysearch::MODULE,
    &matrixutils::MODULE,
    &qft::MODULE,
    &qubit::MODULE,
    &shor::MODULE,
    &spin::MODULE,
];

/// The module and the rest of `module.Class` (or `module.function`).
fn split(path: &str) -> (Option<&'static Module>, &str) {
    let (module, name) = path.split_once('.').unwrap_or(("", path));
    (MODULES.iter().find(|m| m.name == module).copied(), name)
}

/// The class that Python code derives from one of SymPy's.
type Derived = std::rc::Rc<crate::parsing::pyrun::PyClass>;

thread_local! {
    /// The class that the class method at work was called on, where Python
    /// code derives it from the [`C`] that the ported code sees.
    static DERIVED: std::cell::RefCell<Vec<Option<(C, Derived)>>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Runs `f` for this class.
fn within<T>(class: Option<(C, Derived)>, f: impl FnOnce() -> T) -> T {
    struct Leave;
    impl Drop for Leave {
        fn drop(&mut self) {
            DERIVED.with(|d| d.borrow_mut().pop());
        }
    }
    if class.is_none() && DERIVED.with(|d| d.borrow().is_empty()) {
        return f();
    }
    DERIVED.with(|d| d.borrow_mut().push(class));
    let _leave = Leave;
    f()
}

/// The class derived from `cls` that is meant where the code says `cls`.
pub(crate) fn derived(cls: C) -> Option<Derived> {
    DERIVED.with(|d| match d.borrow().last() {
        Some(Some((c, p))) if *c == cls => Some(p.clone()),
        _ => None,
    })
}

/// `type(e)` with the class of SymPy that it derives from, if Python code
/// defines it.
fn derived_of(e: &Expr) -> Option<(C, Derived)> {
    Some((e.cls(), class_nodes::class(e)?))
}

/// Whether nodes of a class that Python code derives from `cls` are known.
pub(crate) fn derivable(cls: C) -> bool {
    matches!(
        cls,
        C::Operator
            | C::HermitianOperator
            | C::UnitaryOperator
            | C::Ket
            | C::Bra
            | C::TimeDepKet
            | C::TimeDepBra
            | C::OneQubitGate
    )
}

/// `c(*args)` for a class that Python code derives from `cls`.
pub(crate) fn construct_derived(cls: C, c: &Derived, a: &Args) -> Obj {
    within(Some((cls, c.clone())), || {
        Obj::Expr(qexpr::new_with(cls, a.pos.clone(), &a.kw))
    })
}

/// `type(e)`.
pub(crate) fn class_of(e: &Expr) -> Obj {
    match class_nodes::class(e) {
        Some(c) => crate::parsing::pyrun::classes::object(&c),
        None => class_obj(e.cls()),
    }
}

/// `hasattr(e, name)` for a method that the package or Python code defines.
pub(crate) fn has(e: &Expr, name: &str) -> bool {
    lookup(e.cls(), name).is_some() || class_nodes::own(e, name).is_some()
}

/// Where `name` is defined for objects of the class: `module.Class`, and
/// what it is.
pub(crate) fn lookup(cls: C, name: &str) -> Option<(&'static str, Member)> {
    CLASSES[cls as usize].mro().iter().find_map(|p| {
        let owner = p.strip_prefix(PREFIX)?;
        let i = MEMBERS.binary_search_by(|(c, _)| (*c).cmp(owner)).ok()?;
        let names = MEMBERS[i].1;
        let j = names.binary_search_by(|(n, _)| (*n).cmp(name)).ok()?;
        Some((owner, names[j].1))
    })
}

/// Whether this is an object of a class of the package.
pub(crate) fn is_quantum(e: &Expr) -> bool {
    e.info().area && e.info().path.starts_with(PREFIX)
}

/// Positional and keyword arguments.
pub(crate) fn args(pos: Vec<Obj>, options: &Options) -> Args {
    Args {
        name: String::new(),
        pos,
        kw: options.clone(),
    }
}

/// Positional arguments only.
pub(crate) fn plain_args(pos: Vec<Obj>) -> Args {
    args(pos, &vec![])
}

/// The items of a tuple, a list or a `Tuple`.
pub(crate) fn items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Expr(e) if e.is_cls(C::Tuple) => objs(e.args()),
        o => dispatch::iterate(o),
    }
}

fn no_attribute(cls: C, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!(
            "'{}' object has no attribute '{name}'",
            CLASSES[cls as usize].name
        ),
    )
}

/// The value of a member that is no function.
fn plain_value(m: Member) -> Option<Obj> {
    Some(match m {
        Member::None => Obj::None,
        Member::Bool(b) => Obj::Bool(b),
        Member::Int(i) => Obj::Int(i.into()),
        Member::Str(s) => Obj::str(s),
        _ => return None,
    })
}

/// `e.name(*args, **options)` (`e.name` for a property or a class value) for
/// a method defined in the package.
pub(crate) fn call(e: &Expr, name: &str, pos: Vec<Obj>, options: &Options) -> Obj {
    if let Some(own) = class_nodes::own(e, name) {
        let v = class_nodes::attribute(e, name).expect("it has one");
        let callable = match &own {
            Obj::Lambda(_) => true,
            Obj::Run(p) => !matches!(**p, PyObj::Property(..)),
            _ => false,
        };
        return match callable {
            true => crate::parsing::eval::call(&v, pos, options.clone()),
            false => v,
        };
    }
    match lookup(e.cls(), name) {
        Some((owner, m)) => call_member(owner, m, name, e, &args(pos, options)),
        None => no_attribute(e.cls(), name),
    }
}

fn call_member(owner: &'static str, m: Member, name: &str, e: &Expr, a: &Args) -> Obj {
    if let Some(v) = plain_value(m) {
        return v;
    }
    let (module, class) = split(owner);
    let v = within(derived_of(e), || {
        module.and_then(|x| match m {
            Member::Class | Member::Static => (x.class_method)(class, name, e.cls(), a),
            _ => (x.method)(class, name, e, a),
        })
    });
    v.unwrap_or_else(|| not_ported(format!("{class}.{name}")))
}

/// `Owner.name(e, *args)`, `owner` being `module.Class`: for `super()`.
pub(crate) fn call_owner(owner: &str, name: &str, e: &Expr, a: &Args) -> Obj {
    let (module, class) = split(owner);
    module
        .and_then(|x| (x.method)(class, name, e, a))
        .unwrap_or_else(|| not_ported(format!("{class}.{name}")))
}

/// `cls.name(*args)` for a class method.
pub(crate) fn class_call(cls: C, name: &str, a: &Args) -> Obj {
    if let Some(c) = derived(cls)
        && c.own_or_inherited(name).is_some()
    {
        let class = crate::parsing::pyrun::classes::object(&c);
        return dispatch::method(&class, name, a.pos.clone(), a.kw.clone());
    }
    let Some((owner, _)) = lookup(cls, name) else {
        no_attribute(cls, name)
    };
    let (module, class) = split(owner);
    module
        .and_then(|x| (x.class_method)(class, name, cls, a))
        .unwrap_or_else(|| not_ported(format!("{class}.{name}")))
}

/// `cls(*args, **options)`.
pub(crate) fn construct_with(cls: C, a: &Args) -> Obj {
    let Some((owner, _)) = lookup(cls, "__new__") else {
        not_ported(format!("calling {}", CLASSES[cls as usize].name))
    };
    let (module, class) = split(owner);
    let v = within(None, || {
        module.and_then(|x| (x.class_method)(class, "__new__", cls, a))
    })
    .unwrap_or_else(|| not_ported(format!("calling {}", CLASSES[cls as usize].name)));
    // the only class of the package with an `__init__`
    if is_subclass(cls, "sympy.physics.quantum.operator.IdentityOperator") {
        operator::init_identity(a);
    }
    v
}

/// `cls(*args)`, where the answer is an expression.
pub(crate) fn construct(cls: C, args_: &[Expr]) -> Expr {
    expr(construct_with(cls, &args(objs(args_), &vec![])))
}

/// `dispatch_method(e, basename, arg, **options)`: `e._basename_Class(arg)`
/// for the class of `arg`; `NotImplementedError` if there is none or it
/// gives `None`.
pub(crate) fn dispatch_method(e: &Expr, basename: &str, arg: &Obj, options: &Options) -> Obj {
    let of = match arg {
        Obj::Entry(_) => "type".to_string(),
        o => type_name(o),
    };
    let name = format!("{basename}_{of}");
    if has(e, &name) {
        let result = call(e, &name, vec![arg.clone()], options);
        if !matches!(result, Obj::None) {
            return result;
        }
    }
    not_implemented(format!(
        "{}.{basename} cannot handle: {}",
        e.class_name(),
        crate::physics::py::repr(arg)
    ))
}

/// `module.name(*args)`, a function of the package.
pub(crate) fn function(module: &str, name: &str, pos: Vec<Obj>) -> Obj {
    function_with(module, name, &plain_args(pos))
}

/// `module.name(*args, **options)`.
pub(crate) fn function_with(module: &str, name: &str, a: &Args) -> Obj {
    MODULES
        .iter()
        .find(|m| m.name == module)
        .and_then(|m| (m.function)(name, a))
        .unwrap_or_else(|| not_ported(format!("sympy.physics.quantum.{module}.{name}")))
}

// ---------------------------------------------------------------------------
// small helpers of the ported methods

pub(crate) fn not_implemented(msg: impl Into<String>) -> ! {
    raise(ErrorKind::NotImplementedError, msg)
}

/// `try: f() except NotImplementedError: None`.
pub(crate) fn or_not_implemented<T>(f: impl FnOnce() -> T) -> Option<T> {
    crate::error::catch_kind(ErrorKind::NotImplementedError, f)
}

pub(crate) fn objs(v: &[Expr]) -> Vec<Obj> {
    v.iter().cloned().map(Obj::Expr).collect()
}

/// The expression an object is (`NotPortedYet` for a matrix and others).
pub(crate) fn expr(o: Obj) -> Expr {
    match o {
        Obj::Expr(e) => e,
        o => crate::parsing::eval::sympify_expr(&o),
    }
}

/// An expression or `None`.
pub(crate) fn optional(o: Obj) -> Option<Expr> {
    match o {
        Obj::None => None,
        o => Some(expr(o)),
    }
}

/// `options.get(name)`.
pub(crate) fn option<'a>(options: &'a Options, name: &str) -> Option<&'a Obj> {
    options.iter().find(|(k, _)| k == name).map(|(_, v)| v)
}

/// `options[name] = value`.
pub(crate) fn set_option(options: &mut Options, name: &str, value: Obj) {
    match options.iter_mut().find(|(k, _)| k == name) {
        Some(slot) => slot.1 = value,
        None => options.push((name.to_string(), value)),
    }
}

/// `options.pop(name, None)`.
pub(crate) fn pop_option(options: &mut Options, name: &str) -> Option<Obj> {
    let i = options.iter().position(|(k, _)| k == name)?;
    Some(options.remove(i).1)
}

/// `options.get('format', 'sympy')`.
pub(crate) fn format_of(options: &Options) -> String {
    match option(options, "format") {
        None => "sympy".to_string(),
        Some(Obj::Str(s)) => s.to_string(),
        Some(_) => not_ported("a format that is no string"),
    }
}

/// The function `module.name` for matrices of numpy's or scipy's, or where a
/// format of theirs is asked for: SymPy's source runs.
pub(crate) fn packages(module: &str, name: &str, a: &Args) -> Option<Obj> {
    let asked = format_of(&a.kw);
    if !crate::parsing::numpy::on()
        || !matches!(&*asked, "numpy" | "scipy.sparse")
            && !a.pos.iter().any(crate::parsing::numpy::is_foreign)
    {
        return None;
    }
    let path = format!("{PREFIX}{module}#packages.{name}");
    let f = crate::parsing::pyrun::library::python_object(&path)?;
    Some(dispatch::call(&f, a.pos.clone(), a.kw.clone()))
}

/// `a * b` for objects of any kind.
pub(crate) fn obj_mul(a: &Obj, b: &Obj) -> Obj {
    crate::parsing::eval::binop(Op::Mult, a, b)
}

/// `isinstance(o, MatrixBase)`.
pub(crate) fn is_matrix(o: &Obj) -> bool {
    match o {
        Obj::Matrix(_) => true,
        Obj::Expr(e) => e.is_instance("sympy.matrices.matrixbase.MatrixBase"),
        _ => false,
    }
}

/// `matrix_zeros(m, n, **options)` of `matrixutils`.
pub(crate) fn matrix_zeros(m: i64, n: i64, options: &Options) -> Obj {
    let pos = vec![Obj::Int(m.into()), Obj::Int(n.into())];
    let format = format_of(options);
    if format != "sympy" {
        let a = Args::new(pos, options.clone());
        return packages("matrixutils", "matrix_zeros", &a)
            .unwrap_or_else(|| not_ported(format!("the format {format}")));
    }
    call_path("sympy.matrices.dense.zeros", false, pos)
}

/// `matrix[i, j] = value`.
pub(crate) fn set_item(matrix: &Obj, i: i64, j: i64, value: Expr) {
    let at = Obj::tuple(vec![Obj::Int(i.into()), Obj::Int(j.into())]);
    if crate::parsing::scipy::is_sparse(matrix) {
        // (`float(value)`)
        let float = dispatch::object("builtins.float", true);
        let value = dispatch::call(&float, vec![Obj::Expr(value)], vec![]);
        dispatch::set_subscript(matrix, &at, &value);
    } else {
        crate::parsing::protocol::setitem(matrix, &at, Obj::Expr(value));
    }
}

/// `Matrix(rows)`.
pub(crate) fn matrix(rows: &[&[Expr]]) -> Obj {
    let rows = rows.iter().map(|r| Obj::list(objs(r))).collect();
    call_path(
        "sympy.matrices.dense.MutableDenseMatrix",
        true,
        vec![Obj::list(rows)],
    )
}

/// `path(*args)` for a class or function outside the package.
pub(crate) fn call_path(path: &str, is_class: bool, pos: Vec<Obj>) -> Obj {
    dispatch::call(&dispatch::object(path, is_class), pos, vec![])
}

/// The class as a Python object.
pub(crate) fn class_obj(cls: C) -> Obj {
    dispatch::object(CLASSES[cls as usize].path, true)
}

/// The class a Python object is, if it is one of SymPy's.
pub(crate) fn class_id(o: &Obj) -> Option<C> {
    match o {
        Obj::Entry(e) => basic_class(e),
        _ => None,
    }
}

/// `issubclass(cls, path)`.
pub(crate) fn is_subclass(cls: C, path: &str) -> bool {
    CLASSES[cls as usize].mro().contains(path)
}

/// `isinstance(e, Class)`, by `module.Class` in this package.
pub(crate) fn is(e: &Expr, class: &str) -> bool {
    e.info().area
        && e.info()
            .mro()
            .iter()
            .any(|p| p.strip_prefix(PREFIX) == Some(class))
}

pub(crate) fn is_ket(e: &Expr) -> bool {
    is(e, "state.KetBase")
}

pub(crate) fn is_bra(e: &Expr) -> bool {
    is(e, "state.BraBase")
}

pub(crate) fn is_operator(e: &Expr) -> bool {
    is(e, "operator.Operator")
}

pub(crate) fn is_qexpr(e: &Expr) -> bool {
    is(e, "qexpr.QExpr")
}

/// `e.doit(**options)`.
pub(crate) fn doit(e: &Expr, options: &Options) -> Expr {
    e.doit(&Hints::from_kwargs(options))
}

/// `e.args_cnc()`.
pub(crate) fn args_cnc(e: &Expr) -> (Vec<Expr>, Vec<Expr>) {
    e.args_cnc(true)
}

pub(crate) fn kind_obj(k: Kind) -> Obj {
    k.to_obj()
}

// ---------------------------------------------------------------------------
// printing

/// One of the printers.
pub(crate) enum Printer<'a> {
    Str(&'a StrPrinter),
    Repr(&'a ReprPrinter),
    Latex(&'a LatexPrinter),
}

impl Printer<'_> {
    /// `printer._print(e)`.
    pub fn print(&self, e: &Expr) -> String {
        match self {
            Printer::Str(p) => p.print(e),
            Printer::Repr(p) => p.print(e),
            Printer::Latex(p) => p.print(e),
        }
    }
}

/// `e.name(printer)` for a method that prints.
pub(crate) fn print(e: &Expr, name: &str, p: &Printer) -> String {
    let Some((owner, m)) = lookup(e.cls(), name) else {
        no_attribute(e.cls(), name)
    };
    if let Member::Str(s) = m {
        return s.to_string();
    }
    let (module, class) = split(owner);
    module
        .and_then(|x| (x.print)(class, name, e, p))
        .unwrap_or_else(|| not_ported(format!("{class}.{name}")))
}

/// `getattr(e, name, '')` for a class value that is a string.
pub(crate) fn text_value(e: &Expr, name: &str) -> &'static str {
    match lookup(e.cls(), name) {
        Some((_, Member::Str(s))) => s,
        None => "",
        Some((owner, _)) => not_ported(format!("{owner}.{name}")),
    }
}

/// `gate_name` or `gate_name_latex` of a gate, which Python code's classes
/// define too.
pub(crate) fn gate_text(e: &Expr, name: &str) -> String {
    match class_nodes::own(e, name) {
        Some(Obj::Str(s)) => s.to_string(),
        Some(o) => not_ported(format!("a gate whose {name} is a {}", type_name(&o))),
        None => text_value(e, name).to_string(),
    }
}

/// The printer's method `name` if the package defines it for `e`.
fn printed(e: &Expr, name: &str, p: Printer) -> Option<String> {
    (is_quantum(e) && lookup(e.cls(), name).is_some()).then(|| print(e, name, &p))
}

// ---------------------------------------------------------------------------
// the evaluator's hooks

fn hook_call(target: &str, a: Args) -> Result<Obj, Args> {
    let Some(path) = target.strip_prefix(PREFIX) else {
        return Err(a);
    };
    if let Some(cls) = crate::testing::class_by_path(target) {
        return Ok(construct_with(cls, &a));
    }
    let (module, name) = split(path);
    module.and_then(|m| (m.function)(name, &a)).ok_or(a)
}

fn hook_method(obj: &Obj, name: &str, a: Args) -> Result<Obj, Args> {
    if let Obj::Expr(e) = obj {
        if !is_quantum(e) {
            return Err(a);
        }
        if name == "kind" && e.is_cls(C::HBar) {
            return Ok(Kind::Number.to_obj());
        }
        return match lookup(e.cls(), name) {
            Some((owner, m)) => Ok(call_member(owner, m, name, e, &a)),
            None => Err(a),
        };
    }
    match class_id(obj) {
        Some(c) if matches!(lookup(c, name), Some((_, Member::Class | Member::Static))) => {
            Ok(class_call(c, name, &a))
        }
        _ => Err(a),
    }
}

fn hook_attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = obj else {
        let c = class_id(obj)?;
        return plain_value(lookup(c, name)?.1);
    };
    if !is_quantum(e) {
        return None;
    }
    // (NumberSymbol's, which the class table counts as HBar's own)
    if e.is_cls(C::HBar) {
        match name {
            "kind" => return Some(Kind::Number.to_obj()),
            "is_number" => return Some(Obj::Bool(true)),
            _ => {}
        }
    }
    // (that of Function is left out of the table)
    if e.is_cls(C::Wavefunction) && name == "is_commutative" {
        return Some(Obj::Bool(false));
    }
    let (owner, m) = lookup(e.cls(), name)?;
    match m {
        Member::Method | Member::Class | Member::Static => Some(Obj::Method(std::rc::Rc::new((
            obj.clone(),
            name.to_string(),
        )))),
        m => Some(call_member(owner, m, name, e, &args(vec![], &vec![]))),
    }
}

/// The operators of the classes that are not `Expr` (`HilbertSpace`).
fn hook_binop(op: Op, a: &Obj, b: &Obj) -> Option<Obj> {
    let (name, reflected) = match op {
        Op::Add => ("__add__", "__radd__"),
        Op::Mult => ("__mul__", "__rmul__"),
        Op::Pow => ("__pow__", "__rpow__"),
        _ => return None,
    };
    for (o, name, other) in [(a, name, b), (b, reflected, a)] {
        if let Obj::Expr(e) = o
            && is_quantum(e)
            && lookup(e.cls(), name).is_some()
        {
            return Some(call(e, name, vec![other.clone()], &vec![]));
        }
    }
    None
}

/// `Tr`'s own `_hashable_content` is in its node; the kinds are singletons.
fn hook_eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (a, b) {
        (Obj::Expr(x), Obj::Expr(y)) if x.is_cls(C::Tr) || y.is_cls(C::Tr) => Some(x == y),
        // NumberSymbol.__eq__: HBar is no other number
        (Obj::Expr(h), o) | (o, Obj::Expr(h)) if h.is_cls(C::HBar) => {
            Some(matches!(o, Obj::Expr(x) if x.is_cls(C::HBar)))
        }
        (Obj::Inst(_), Obj::Inst(_)) => Some(Kind::from_obj(a)? == Kind::from_obj(b)?),
        _ => None,
    }
}

fn hook_contains(obj: &Obj, item: &Obj) -> Option<bool> {
    let e = obj.as_expr().filter(|e| is_quantum(e))?;
    lookup(e.cls(), "__contains__")?;
    Some(call(e, "__contains__", vec![item.clone()], &vec![]).truthy())
}

/// `len(e)`.
fn hook_len(obj: &Obj) -> Option<usize> {
    let e = obj.as_expr().filter(|e| is_quantum(e))?;
    lookup(e.cls(), "__len__")?;
    crate::parsing::eval::index(&call(e, "__len__", vec![], &vec![]))?.as_usize()
}

/// `e[index]`.
fn hook_subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    let e = obj.as_expr().filter(|e| is_quantum(e))?;
    lookup(e.cls(), "__getitem__")?;
    Some(call(e, "__getitem__", vec![index.clone()], &vec![]))
}

fn hook_call_object(obj: &Obj, a: Args) -> Result<Obj, Args> {
    match obj {
        Obj::Expr(e) if is_quantum(e) && lookup(e.cls(), "__call__").is_some() => {
            Ok(call(e, "__call__", a.pos, &a.kw))
        }
        _ => Err(a),
    }
}

/// The only `__str__` of the package.
fn hook_text(e: &Expr, name: &str) -> Option<String> {
    if !e.is_cls(C::GateIdentity) || name != "__str__" {
        return None;
    }
    // str(self.circuit), the product of the gates
    Some(crate::mul::mul(e.args().to_vec()).to_string())
}

fn hook_latex(p: &LatexPrinter, e: &Expr, exp: Option<&str>) -> Option<String> {
    if e.is_cls(C::Dagger) {
        return Some(p.adjoint_latex(e, exp));
    }
    if exp.is_some() && is_quantum(e) && lookup(e.cls(), "_latex").is_some() {
        not_ported(format!("{}._latex with exp", e.class_name()));
    }
    printed(e, "_latex", Printer::Latex(p))
}

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call: hook_call,
    method: hook_method,
    attribute: hook_attribute,
    binop: hook_binop,
    eq: hook_eq,
    contains: hook_contains,
    len: hook_len,
    subscript: hook_subscript,
    call_object: hook_call_object,
    sympystr: |p, e| printed(e, "_sympystr", Printer::Str(p)),
    sympyrepr: |p, e| printed(e, "_sympyrepr", Printer::Repr(p)),
    text: hook_text,
    latex: hook_latex,
    pretty: pretty::hook,
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.quantum.",
    method: |owner, name, obj, args| {
        if name == "__repr__"
            && let Some(k) = Kind::from_obj(&Obj::Inst(obj.clone()))
        {
            return Some(Obj::str(&k.to_string()));
        }
        qasm::method(owner, name, obj, args)
    },
    function: qasm::function,
    ..ObjectArea::NONE
};
