//! The printers of `sympy.printing` as objects: `StrPrinter()`,
//! `PrettyPrinter({'order': 'lex'})`, `NumPyPrinter()`, ..., their methods, and
//! the classes that Python code derives from them.
//!
//! The printing itself is done by the printers of [`crate::printing`], made
//! for each call from the object's class and settings ([`Engine`]). Where
//! Python code comes in, they ask back:
//!
//! - [`Custom`]: a class derived from a printer defines `_print_<Class>`,
//! - [`own_method`]: the printed object's class defines `_sympystr`, `_ccode`, ...

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::matrices::MatClass;
use crate::names::print_names;
pub(crate) use crate::parsing::pyrun::PyClass;
use crate::parsing::pyrun::classes;
use crate::printing::codeprinter::CodePrinter;
use crate::printing::latex::{LatexPrinter, latex_escape};
use crate::printing::pretty::PrettyPrinter;
use crate::printing::repr::{ReprPrinter, ReprSettings};
use crate::printing::str::StrPrinter;
use crate::printing::stringpict::Pict;
use crate::printing::{Obj as P, obj_from_py, setting_from_py};

use super::code_printers;
use super::dispatch;
use super::eval::{self, Args, type_name};
use super::instance::{Member, ObjClass, class_row};
use super::objects::stringpict;
use super::pyobj::Obj;
pub(crate) use super::pyobj::PrinterObj;
use super::routes::{latex_settings, str_settings};
use super::routes_printing::{doprint_with, pretty_settings, py_from_obj};

const STR: &str = "sympy.printing.str.StrPrinter";
const STR_REPR: &str = "sympy.printing.str.StrReprPrinter";
const REPR: &str = "sympy.printing.repr.ReprPrinter";
const PRETTY: &str = "sympy.printing.pretty.pretty.PrettyPrinter";
pub(crate) const LATEX: &str = "sympy.printing.latex.LatexPrinter";
const PRINTER: &str = "sympy.printing.printer.Printer";
const VECTOR: &str = "sympy.physics.vector.printing.";

fn short(path: &str) -> &str {
    path.rsplit('.').next().expect("a name")
}

/// Whether `target` is the path of a printer class that can be an object
/// here.
pub(super) fn is_printer(target: &str) -> bool {
    matches!(target, STR | STR_REPR | REPR | PRETTY | LATEX | PRINTER)
        || target
            .strip_prefix(VECTOR)
            .is_some_and(|n| n.ends_with("Printer"))
        || target.starts_with("sympy.printing.") && CodePrinter::exists(short(target))
}

/// Whether it is a printer that is no code printer.
pub(super) fn is_plain(target: &str) -> bool {
    is_printer(target) && !is_code(target)
}

/// [`is_printer`] for a class object.
pub(super) fn is_class(class: &Obj) -> bool {
    matches!(class, Obj::Entry(e) if is_printer(e.target))
}

/// What a printer class has under this name.
fn member(class: &str, name: &str) -> Option<Member> {
    ObjClass::Known(class_row(class)?)
        .lookup(name)
        .map(|found| found.1)
}

/// `cls._default_settings` of the printers that are no code printers.
fn defaults(class: &str) -> Vec<(&'static str, Obj)> {
    let (none, no, yes) = (|| Obj::None, || Obj::Bool(false), || Obj::Bool(true));
    match short(class) {
        "Printer" => vec![],
        "ReprPrinter" => vec![("order", none()), ("perm_cyclic", yes())],
        "StrPrinter" | "StrReprPrinter" | "VectorStrPrinter" | "VectorStrReprPrinter" => vec![
            ("order", none()),
            ("full_prec", Obj::str("auto")),
            ("sympy_integers", no()),
            ("abbrev", no()),
            ("perm_cyclic", yes()),
            ("min", none()),
            ("max", none()),
            ("dps", none()),
        ],
        "PrettyPrinter" | "VectorPrettyPrinter" => vec![
            ("order", none()),
            ("full_prec", Obj::str("auto")),
            ("use_unicode", none()),
            ("wrap_line", yes()),
            ("num_columns", none()),
            ("use_unicode_sqrt_char", yes()),
            ("root_notation", yes()),
            ("mat_symbol_style", Obj::str("plain")),
            ("imaginary_unit", Obj::str("i")),
            ("perm_cyclic", yes()),
        ],
        "LatexPrinter" | "VectorLatexPrinter" => vec![
            ("full_prec", no()),
            ("fold_frac_powers", no()),
            ("fold_func_brackets", no()),
            ("fold_short_frac", none()),
            ("inv_trig_style", Obj::str("abbreviated")),
            ("itex", no()),
            ("ln_notation", no()),
            ("long_frac_ratio", none()),
            ("mat_delim", Obj::str("[")),
            ("mat_str", none()),
            ("mode", Obj::str("plain")),
            ("mul_symbol", none()),
            ("order", none()),
            ("symbol_names", Obj::dict(vec![])),
            ("root_notation", yes()),
            ("mat_symbol_style", Obj::str("plain")),
            ("imaginary_unit", Obj::str("i")),
            ("gothic_re_im", no()),
            ("decimal_separator", Obj::str("period")),
            ("perm_cyclic", yes()),
            ("parenthesize_super", yes()),
            ("min", none()),
            ("max", none()),
            ("diff_operator", Obj::str("d")),
            ("adjoint_style", Obj::str("dagger")),
            ("disable_split_super_sub", no()),
        ],
        _ => unreachable!("{class} is a code printer"),
    }
}

fn is_code(class: &str) -> bool {
    CodePrinter::exists(short(class))
}

fn as_settings(d: &Obj) -> Vec<(String, Obj)> {
    let pair = |(k, v): &(Obj, Obj)| match k {
        Obj::Str(k) => (k.to_string(), v.clone()),
        k => not_ported(format!("the setting {k:?}")),
    };
    match d {
        Obj::Dict(d) => d.borrow().iter().map(pair).collect(),
        d => not_ported(format!("the settings {d:?}")),
    }
}

fn dict(settings: Vec<(String, Obj)>) -> Obj {
    let pair = |(k, v): (String, Obj)| (Obj::str(&k), v);
    Obj::dict(settings.into_iter().map(pair).collect())
}

/// `cls._default_settings`.
fn default_settings(class: &str) -> Vec<(String, Obj)> {
    if !is_code(class) {
        let own = |(k, v): (&str, Obj)| (k.to_string(), v);
        return defaults(class).into_iter().map(own).collect();
    }
    let p = CodePrinter::new(short(class), vec![]);
    let own = |(k, v): &(String, P)| match k.as_str() {
        // (the constructor changes this one)
        "strict" => match short(class) {
            "SymPyPrinter" => (k.clone(), Obj::Bool(false)),
            _ => (k.clone(), Obj::None),
        },
        _ => (k.clone(), py_from_obj(v)),
    };
    p.settings().iter().map(own).collect()
}

thread_local! {
    /// `Printer._global_settings`, which all printer classes share.
    static GLOBAL: Obj = Obj::dict(vec![]);
}

/// The settings that no printer but those of LaTeX and of pretty has: the
/// others do not look at the global ones here.
const GLOBAL_NAMES: [&str; 13] = [
    "imaginary_unit",
    "itex",
    "gothic_re_im",
    "decimal_separator",
    "parenthesize_super",
    "diff_operator",
    "adjoint_style",
    "mode",
    "mat_str",
    "use_unicode",
    "wrap_line",
    "num_columns",
    "use_unicode_sqrt_char",
];

pub(super) fn reset() {
    GLOBAL.with(|d| {
        if let Obj::Dict(d) = d {
            d.take();
        }
    });
}

/// `cls._global_settings` for the settings that the class has.
fn global_settings(class: &str) -> Vec<(String, Obj)> {
    let mut all = GLOBAL.with(as_settings);
    if all.is_empty() {
        return all;
    }
    if let Some((k, _)) = all
        .iter()
        .find(|(k, _)| !GLOBAL_NAMES.contains(&k.as_str()))
    {
        not_ported(format!("the global setting {k}"));
    }
    let own = default_settings(class);
    all.retain(|(k, _)| own.iter().any(|(name, _)| name == k));
    all
}

/// `cls.set_global_settings(**settings)`.
pub(super) fn set_global_settings(mut args: Args) -> Obj {
    let settings = std::mem::take(&mut args.kw);
    args.bind([], 0);
    let global = GLOBAL.with(Clone::clone);
    for (k, v) in settings {
        if !matches!(v, Obj::None) {
            super::pyrun::methods::set_item(&global, &Obj::str(&k), v);
        }
    }
    Obj::None
}

/// Gives the settings of a call those that `_get_initial_settings` adds.
pub(crate) fn add_globals(class: &str, args: &mut Args) {
    for (k, v) in global_settings(class) {
        if !args.kw.iter().any(|(name, _)| *name == k) {
            args.kw.push((k, v));
        }
    }
}

/// The settings that `inspect.signature(latex)` shows.
pub(super) fn latex_defaults() -> Obj {
    dict(initial_settings("LatexPrinter"))
}

/// `cls._get_initial_settings()`.
fn initial_settings(class: &str) -> Vec<(String, Obj)> {
    let mut all = default_settings(class);
    for (k, v) in global_settings(class) {
        let own = all.iter_mut().find(|(name, _)| *name == k);
        own.expect("one of its own").1 = v;
    }
    all
}

/// `cls.name` for a printer class.
pub(super) fn class_attribute(target: &str, name: &str) -> Option<Obj> {
    if name == "_global_settings" && is_printer(target) {
        return Some(GLOBAL.with(Clone::clone));
    }
    (name == "_default_settings" && is_printer(target)).then(|| dict(default_settings(target)))
}

/// What a class derived in Python may define without the port having to look
/// at it elsewhere.
const FREE: &[&str] = &[
    "__init__",
    "__doc__",
    "__module__",
    "__qualname__",
    "_default_settings",
    "emptyPrinter",
];

/// `sympy.printing.precedence.PRECEDENCE`.
pub(super) const PRECEDENCE: &str = "sympy.printing.precedence.PRECEDENCE";

pub(super) fn precedence_table() -> Obj {
    let all = [
        ("Lambda", 1),
        ("Xor", 10),
        ("Or", 20),
        ("And", 30),
        ("Relational", 35),
        ("Add", 40),
        ("Mul", 50),
        ("Pow", 60),
        ("Func", 70),
        ("Not", 100),
        ("Atom", 1000),
        ("BitwiseOr", 36),
        ("BitwiseXor", 37),
        ("BitwiseAnd", 38),
    ];
    let pair = |(k, v): (&str, i64)| (Obj::str(k), Obj::Int(v.into()));
    Obj::dict(all.into_iter().map(pair).collect())
}

/// `type(printer)`.
pub(super) fn class_of(p: &PrinterObj) -> Obj {
    match &p.python {
        Some(c) => classes::object(c),
        None => dispatch::object(p.class, true),
    }
}

/// Methods that the printers' own methods call: their callers here would not
/// notice another definition.
static CALLED: &[&str] = &[
    "_print_Add",
    "_print_ArraySymbol",
    "_print_Atom",
    "_print_CodeBlock",
    "_print_Cycle",
    "_print_DFT",
    "_print_DMP",
    "_print_Equivalent",
    "_print_Float",
    "_print_Function",
    "_print_Function_with_args",
    "_print_Implies",
    "_print_Integer",
    "_print_LogOp",
    "_print_MatrixBase",
    "_print_Mod",
    "_print_Morphism",
    "_print_Mul",
    "_print_NaN",
    "_print_NamedMorphism",
    "_print_NumberSymbol",
    "_print_Rational",
    "_print_SeqFormula",
    "_print_SparseRepMatrix",
    "_print_Symbol",
    "_print_Tuple",
    "_print_UnifiedTransform",
    "_print_bernoulli",
    "_print_betainc",
    "_print_bool",
    "_print_caller_var",
    "_print_dict",
    "_print_list",
    "_print_math_func",
    "_print_matrix_contents",
    "_print_maximum",
    "_print_minimum",
    "_print_not_supported",
    "_print_nth_root",
    "_print_number_function",
    "_print_seq",
    "_print_set",
    "_print_struct",
    "_print_sum_",
    "_print_tuple",
];

/// Those of [`CALLED`] that methods of LatexPrinter call, but for
/// `_print_Add`, `_print_Mul` and `_print_Symbol`, whose callers ask the
/// derived class.
const CALLED_IN_LATEX: &[&str] = &[
    "_print_Cycle",
    "_print_DMP",
    "_print_Equivalent",
    "_print_Implies",
    "_print_LogOp",
    "_print_Morphism",
    "_print_NamedMorphism",
    "_print_UnifiedTransform",
    "_print_betainc",
    "_print_dict",
    "_print_matrix_contents",
    "_print_set",
    "_print_tuple",
];

/// Whether methods of the class call `self.<name>` for a name of [`CALLED`].
fn is_called(class: &str, name: &str) -> bool {
    match class {
        REPR => false,
        // (LaTeX and pretty: for a MatrixSymbol, which asks for it)
        STR | STR_REPR | PRETTY => name != "_print_Symbol",
        LATEX => CALLED_IN_LATEX.contains(&name),
        // (only _print_Zero with the setting 'sympy_integers' calls the first,
        // and _print_Pow looks for the second)
        _ if is_c(class) => !matches!(name, "_print_Integer" | "_print_Float"),
        _ => true,
    }
}

/// Whether the class is a printer of C or C++.
fn is_c(class: &str) -> bool {
    class.starts_with("sympy.printing.c.") || class.starts_with("sympy.printing.cxx.")
}

/// The names that the class (and those in Python before the printer class)
/// defines: [`NotPortedYet`](ErrorKind::NotPortedYet) for those that would
/// change what the printer's own methods do.
fn check_class(class: &str, c: &Rc<PyClass>) {
    for base in classes::mro(c) {
        let Obj::Run(p) = &base else { continue };
        for (name, _) in p.class().expect("a class").attributes() {
            let name = name.as_str();
            let known = FREE.contains(&name)
                || name == "_ns" && is_c(class)
                || name.starts_with("_print_")
                    && !(CALLED.contains(&name) && is_called(class, name))
                || member(class, name).is_none() && !is_code(class);
            // (code printers set some attributes in `__init__`)
            let attribute = is_code(class)
                && member(class, name).is_none()
                && !matches!(
                    name,
                    "reserved_words"
                        | "language"
                        | "known_functions"
                        | "math_macros"
                        | "module_imports"
                        | "printmethod"
                        | "_kf"
                        | "_kc"
                );
            if !known && !attribute {
                not_ported(format!("a printer class with its own {name}"));
            }
        }
    }
}

/// Whether `p` is a code printer that no Python code is part of:
/// [`code_printers`] answers for it.
fn is_plain_code(p: &PrinterObj) -> bool {
    p.python.is_none() && is_code(p.class) && p.running.borrow().is_none()
}

/// `p.name`.
pub(super) fn attribute(p: &Rc<PrinterObj>, name: &str) -> Obj {
    if is_plain_code(p) {
        return code_printers::attribute(p, name);
    }
    instance_attribute(p, name).unwrap_or_else(|| base_attribute(p, name))
}

/// `target(settings)` for the class of a printer.
pub(super) fn new(target: &str, mut args: Args) -> Obj {
    if is_code(target) {
        return super::routes_printing::new_printer(target, args);
    }
    let [settings] = args.bind(["settings"], 0);
    let Obj::Entry(entry) = dispatch::object(target, true) else {
        unreachable!("a class outside the namespace")
    };
    let p = PrinterObj::new(entry.target, None);
    init(&p, settings);
    Obj::Printer(p)
}

/// `cls(*args)` for a class of Python code whose base is the printer class
/// `target`.
pub(super) fn new_derived(target: &'static str, c: &Rc<PyClass>) -> Rc<PrinterObj> {
    check_class(target, c);
    PrinterObj::new(target, Some(c.clone()))
}

/// `<class>.__init__(self, settings)`.
fn init(p: &Rc<PrinterObj>, settings: Option<Obj>) {
    let class = short(p.class);
    let given: Vec<(String, Obj)> = match &settings {
        Some(Obj::None) if is_code(p.class) && !CodePrinter::takes_none(class) => raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'get'",
        ),
        None | Some(Obj::None) => vec![],
        Some(d) => as_settings(d),
    };
    let own = p
        .python
        .as_ref()
        .and_then(|c| classes::own_attribute(c, "_default_settings"));
    let mut all = match own {
        Some(d) => as_settings(&d),
        None => initial_settings(p.class),
    };
    let known = all.len();
    for (k, v) in &given {
        match all.iter_mut().find(|(name, _)| name == k) {
            Some(x) => x.1 = v.clone(),
            None => all.push((k.clone(), v.clone())),
        }
    }
    let extra: Vec<&str> = all[known..].iter().map(|(k, _)| k.as_str()).collect();
    if is_code(p.class) {
        // its constructor checks the settings, and changes `strict`
        let of_class = default_settings(p.class);
        let theirs = |k: &str| of_class.iter().any(|(name, _)| name == k);
        let shown = all
            .iter()
            .filter(|(k, _)| theirs(k) || extra.contains(&k.as_str()))
            .map(|(k, v)| (k.clone(), setting_from_py(k, v)));
        let made = CodePrinter::new(class, shown.collect());
        // (settings that a constructor takes out)
        all.truncate(known);
        if let Some(strict) = all.iter_mut().find(|(k, _)| k == "strict")
            && let Some((_, v)) = made.settings().iter().find(|(k, _)| k == "strict")
        {
            strict.1 = py_from_obj(v);
        }
        if !given.is_empty() && given.iter().any(|(k, _)| k == "math_macros") {
            p.set("math_macros", Obj::None);
        }
    } else if let Some(k) = extra.first() {
        raise(ErrorKind::TypeError, format!("Unknown setting '{k}'."));
    }
    if matches!(class, "LatexPrinter" | "VectorLatexPrinter") {
        latex_init(&mut all);
    }
    p.set_settings(all);
    if !is_code(p.class) {
        // what the constructors check
        p.engine();
    }
}

/// What `LatexPrinter.__init__` puts into the settings.
fn latex_init(all: &mut Vec<(String, Obj)>) {
    let get = |all: &[(String, Obj)], name: &str| {
        let found = all.iter().find(|(k, _)| k == name);
        found.map_or(Obj::None, |(_, v)| v.clone())
    };
    let is = |v: &Obj, text: &str| matches!(v, Obj::Str(s) if **s == *text);
    if matches!(get(all, "fold_short_frac"), Obj::None)
        && is(&get(all, "mode"), "inline")
        && let Some(x) = all.iter_mut().find(|(k, _)| k == "fold_short_frac")
    {
        x.1 = Obj::Bool(true);
    }
    let times = |v: &Obj| {
        Some(match v {
            Obj::None => r" ",
            Obj::Str(s) => match &**s {
                "ldot" => r" \,.\, ",
                "dot" => r" \cdot ",
                "times" => r" \times ",
                _ => return None,
            },
            _ => return None,
        })
    };
    let symbol = get(all, "mul_symbol");
    let text = |known: Option<&str>| known.map_or_else(|| symbol.clone(), Obj::str);
    let spaces = ["", " ", "\\", "\\,", "\\:", "\\;", "\\quad"];
    let numbers = match &symbol {
        s if !s.truthy() => Some(r" \cdot "),
        Obj::Str(s) if times(&symbol).is_none() && spaces.contains(&s.trim()) => Some(r" \cdot "),
        s => times(s),
    };
    let i = get(all, "imaginary_unit");
    let unit = match &i {
        Obj::None => Obj::str("i"),
        Obj::Str(s) => match &**s {
            "ri" => Obj::str(r"\mathrm{i}"),
            "ti" => Obj::str(r"\text{i}"),
            "rj" => Obj::str(r"\mathrm{j}"),
            "tj" => Obj::str(r"\text{j}"),
            _ => i.clone(),
        },
        _ => i.clone(),
    };
    let d = get(all, "diff_operator");
    let diff = match &d {
        Obj::None => Obj::str("d"),
        Obj::Str(s) => match &**s {
            "rd" => Obj::str(r"\mathrm{d}"),
            "td" => Obj::str(r"\text{d}"),
            _ => d.clone(),
        },
        _ => d.clone(),
    };
    for (name, v) in [
        ("mul_symbol_latex", text(times(&symbol))),
        ("mul_symbol_latex_numbers", text(numbers)),
        ("imaginary_unit_latex", unit),
        ("diff_operator_latex", diff),
    ] {
        all.push((name.to_string(), v));
    }
}

/// A printer that prints.
pub(crate) enum Engine {
    Str(StrPrinter),
    Repr(ReprPrinter),
    Pretty(Box<PrettyPrinter>),
    Latex(Box<LatexPrinter>),
    Code(Rc<CodePrinter>),
    /// `Printer` itself, which prints with `str`.
    Base,
}

impl PrinterObj {
    pub(crate) fn new(class: &'static str, python: Option<Rc<PyClass>>) -> Rc<PrinterObj> {
        Rc::new(PrinterObj {
            class,
            python,
            settings: RefCell::new(Obj::dict(vec![])),
            mangled: RefCell::default(),
            level: Cell::new(0),
            attributes: RefCell::default(),
            running: RefCell::default(),
            // defaultdict(set)
            modules: Obj::Inst(super::instance::Instance::new(
                "collections.defaultdict",
                Obj::Dict(Rc::default()),
                vec![("default_factory", dispatch::object("builtins.set", true))],
            )),
            reserved: RefCell::default(),
            printed: Cell::new(false),
            inside: Cell::new(false),
        })
    }

    /// A printer of the class `target` with these settings, which are all
    /// or the ones that are not the default.
    pub(crate) fn with_settings(target: &str, given: Vec<(String, Obj)>) -> Rc<PrinterObj> {
        let Obj::Printer(p) = new(
            target,
            Args {
                name: short(target).to_string(),
                pos: vec![dict(given)],
                kw: vec![],
            },
        ) else {
            unreachable!("a printer")
        };
        p
    }

    /// The code printer of the class `name`, as Python code gets it.
    pub(crate) fn of_code(name: &'static str, settings: &[(String, P)]) -> Rc<PrinterObj> {
        let settings = settings.iter();
        let target = super::pyrun::derived::printer_target(name);
        let Obj::Entry(entry) = dispatch::object(&target, true) else {
            unreachable!("a printer class is in the namespace")
        };
        let p = PrinterObj::new(entry.target, None);
        p.set_settings(settings.map(|(k, v)| (k.clone(), py_from_obj(v))).collect());
        p
    }

    /// `self._settings`, as pairs.
    pub fn settings(&self) -> Vec<(String, Obj)> {
        as_settings(&self.settings.borrow())
    }

    pub(crate) fn set_settings(&self, v: Vec<(String, Obj)>) {
        *self.settings.borrow_mut() = dict(v);
    }

    /// `type(self).__name__`.
    pub fn name(&self) -> String {
        match &self.python {
            Some(c) => c.name.clone(),
            None => short(self.class).to_string(),
        }
    }

    /// `self.printmethod`.
    fn printmethod(&self) -> Option<String> {
        if is_code(self.class) {
            return Some(match short(self.class) {
                // (`__init__` sets it)
                "NumPyPrinter" | "SciPyPrinter" => "_numpycode".to_string(),
                "CuPyPrinter" => "_cupycode".to_string(),
                "JaxPrinter" => "_jaxcode".to_string(),
                _ => match member(self.class, "printmethod")? {
                    Member::Str(s) => s.to_string(),
                    _ => return None,
                },
            });
        }
        match member(self.class, "printmethod")? {
            Member::Str(s) => Some(s.to_string()),
            _ => None,
        }
    }

    /// The printer that does the work, at the level of this one.
    pub(crate) fn engine(self: &Rc<Self>) -> Engine {
        if let Some(p) = &*self.running.borrow() {
            return Engine::Code(p.clone());
        }
        let custom = self.python.as_ref().map(|_| Custom(self.clone()));
        let level = self.level.get();
        let settings = self.settings();
        let mut args = Args {
            name: self.name(),
            pos: vec![],
            kw: vec![],
        };
        // (those of a derived class are its own business)
        if !is_code(self.class) {
            let known = defaults(self.class);
            let known = |k: &str| known.iter().any(|(name, _)| *name == k);
            args.kw = settings.iter().filter(|(k, _)| known(k)).cloned().collect();
        }
        let vector = self.class.starts_with(VECTOR);
        match short(self.class) {
            name if is_code(self.class) => {
                let known: Vec<String> = default_settings(self.class)
                    .into_iter()
                    .map(|(k, _)| k)
                    .collect();
                if (self.attributes.borrow().iter()).any(|(k, _)| k == "math_macros") {
                    not_ported("a printer object with math_macros of its own");
                }
                let given = settings
                    .iter()
                    .filter(|(k, _)| known.contains(k))
                    .map(|(k, v)| (k.clone(), setting_from_py(k, v)));
                let p = CodePrinter::new(name, given.collect());
                p.base.set_print_level(level);
                if let Some(c) = custom {
                    p.set_custom(c);
                }
                Engine::Code(p)
            }
            "StrPrinter" | "StrReprPrinter" | "VectorStrPrinter" | "VectorStrReprPrinter" => {
                let reprs = self.class.ends_with("ReprPrinter");
                let mut p = StrPrinter::vector(str_settings(&mut args), reprs);
                p.set_vector(vector);
                p.set_print_level(level);
                p.custom = custom;
                Engine::Str(p)
            }
            "ReprPrinter" => {
                let mut p = ReprPrinter::new(repr_settings(&args.kw));
                p.custom = custom;
                Engine::Repr(p)
            }
            "PrettyPrinter" | "VectorPrettyPrinter" => {
                let mut st = pretty_settings(&mut args);
                // `_use_unicode`: the setting only turns it on
                if st.use_unicode != Some(true) {
                    st.use_unicode = Some(stringpict::symbology().unicode);
                }
                let mut p = match vector {
                    true => PrettyPrinter::vector(st),
                    false => PrettyPrinter::new(st),
                };
                p.set_print_level(level);
                p.custom = custom;
                Engine::Pretty(Box::new(p))
            }
            "LatexPrinter" | "VectorLatexPrinter" => {
                let st = latex_settings(&mut args);
                let mut p = match vector {
                    true => LatexPrinter::vector(st),
                    false => LatexPrinter::new(st),
                };
                p.custom = custom;
                Engine::Latex(Box::new(p))
            }
            "Printer" => Engine::Base,
            name => not_ported(format!("the printer {name}")),
        }
    }
}

fn repr_settings(kw: &[(String, Obj)]) -> ReprSettings {
    let mut st = ReprSettings::default();
    for (k, v) in kw {
        match (k.as_str(), v) {
            ("order", Obj::None) => st.order = None,
            ("order", Obj::Str(s)) => st.order = Some(s.to_string()),
            ("perm_cyclic", v) => st.perm_cyclic = v.truthy(),
            _ => not_ported(format!("srepr with this {k}")),
        }
    }
    st
}

/// `self._print(o)`.
fn print(p: &Rc<PrinterObj>, o: &Obj) -> Obj {
    let o = &obj_from_py(o);
    match p.engine() {
        Engine::Str(e) => Obj::str(&e.print_obj(o)),
        Engine::Repr(e) => Obj::str(&e.print_obj(o)),
        Engine::Latex(e) => Obj::str(&e.print_obj(o)),
        Engine::Pretty(e) => stringpict::object(&e.print_obj(o)),
        Engine::Base => match p.python {
            Some(_) => not_ported("_print of a class derived from Printer"),
            None => Obj::str(&o.to_string()),
        },
        Engine::Code(e) => match o {
            _ if p.running.borrow().is_some() => Obj::str(&e.print_any(o)),
            P::Expr(x) => e.with_mangled(&p.mangled, || Obj::str(&e.bare_print(x))),
            o => not_ported(format!("_print of {o:?}")),
        },
    }
}

/// `StrPrinter`'s `stringify`, `parenthesize` and `emptyPrinter` of a code
/// printer.
fn code_text(p: &Rc<PrinterObj>, name: &str, args: &mut Args) -> Obj {
    let text = |o: &Obj| match o {
        Obj::Str(s) => s.to_string(),
        o => as_text(print(p, o)),
    };
    let level = |o: Option<Obj>| match o {
        None => 0.0,
        Some(o) => match super::eval::index(&o).and_then(|i| i.to_f64()) {
            Some(n) => n,
            None => not_ported(format!("{name} with this level")),
        },
    };
    let parenthesize = |o: &Obj, level: f64, strict: bool| {
        let prec = match o {
            Obj::Expr(e) => crate::printing::precedence::prec(e),
            Obj::Str(_) | Obj::Int(_) | Obj::Float(_) => 1000.0,
            _ => not_ported(format!("{name} of this object")),
        };
        match prec < level || !strict && prec <= level {
            true => format!("({})", text(o)),
            false => text(o),
        }
    };
    Obj::str(&match name {
        "emptyPrinter" => {
            let [expr] = args.bind(["expr"], 1);
            obj_from_py(&expr.expect("required")).to_string()
        }
        "parenthesize" => {
            let [item, at, strict] = args.bind(["item", "level", "strict"], 2);
            let strict = strict.is_some_and(|s| s.truthy());
            parenthesize(&item.expect("required"), level(at), strict)
        }
        _ => {
            let [items, sep, at] = args.bind(["args", "sep", "level"], 2);
            let at = level(at);
            let items = dispatch::iterate(&items.expect("required"));
            let items: Vec<String> = items.iter().map(|o| parenthesize(o, at, false)).collect();
            items.join(&as_text(sep.expect("required")))
        }
    })
}

/// `self.name(*args)` for a method that the printer class of SymPy defines,
/// whatever a class derived from it does.
pub(super) fn method(p: &Rc<PrinterObj>, name: &str, mut args: Args) -> Obj {
    if p.class == LATEX && p.python.is_none() && p.settings().is_empty() {
        return super::pyrun::nodes::latex_printed(name, &args);
    }
    if matches!(name, "stringify" | "parenthesize" | "emptyPrinter")
        && let Engine::Code(_) = p.engine()
    {
        return code_text(p, name, &mut args);
    }
    if is_plain_code(p) {
        return code_printers::method(&Obj::Printer(p.clone()), name, args);
    }
    match name {
        "__init__" => {
            let [settings] = args.bind(["settings"], 0);
            init(p, settings);
            return Obj::None;
        }
        "_print" => {
            let [expr] = args.bind(["expr"], 1);
            return print(p, &expr.expect("required"));
        }
        "emptyPrinter" => {
            let [expr] = args.bind(["expr"], 1);
            let o = obj_from_py(&expr.expect("required"));
            return match (p.engine(), &o) {
                (Engine::Str(_) | Engine::Base, P::Str(s)) => Obj::str(s),
                // `if hasattr(expr, "__srepr__")`, `"args"` ...
                (Engine::Repr(e), P::Expr(x)) => Obj::str(&e.method("emptyPrinter", x)),
                (Engine::Str(_) | Engine::Base, o) => Obj::str(&o.to_string()),
                (Engine::Pretty(_), o) => stringpict::object(&Pict::from(o.to_string())),
                (Engine::Repr(_), P::Str(s)) => Obj::str(s),
                (Engine::Repr(_), P::None) => Obj::str("None"),
                (Engine::Latex(_), o) => Obj::str(&format!(
                    r"\mathtt{{\text{{{}}}}}",
                    latex_escape(&match o {
                        P::Str(s) => s.to_string(),
                        o => o.to_string(),
                    })
                )),
                _ => not_ported(format!("{}.emptyPrinter", p.name())),
            };
        }
        _ => {}
    }
    if let Engine::Code(e) = p.engine() {
        if name == "doprint" {
            let [expr, assign_to] = args.bind(["expr", "assign_to"], 1);
            let assign_to = assign_to.unwrap_or(Obj::None);
            let expr = expr.expect("required");
            if p.running.borrow().is_some() {
                // (called by a method while it prints: `doprint` forgets what
                // the outer one collected, as SymPy's does)
                return doprint_with(&e, &expr, &assign_to);
            }
            return e.with_mangled(&p.mangled, || doprint_with(&e, &expr, &assign_to));
        }
        if let Some(rest) = name.strip_prefix("_print_") {
            let rational = match name {
                "_print_Pow" => args.take("rational").is_some_and(|v| v.truthy()),
                _ => false,
            };
            let [expr] = args.bind(["expr"], 1);
            let Some(Obj::Expr(x)) = expr else {
                not_ported(format!("{name} of this object"));
            };
            if rational {
                return match e.rational_pow(&x) {
                    Some(s) if p.running.borrow().is_none() && p.python.is_none() => Obj::str(&s),
                    _ => not_ported(format!("{}.{name} with rational", p.name())),
                };
            }
            if e.find_method(rest).is_none() {
                not_ported(format!("{}.{name}", p.name()));
            }
            return match p.running.borrow().is_some() {
                true => Obj::str(&e.method(rest, &x)),
                false => e.with_mangled(&p.mangled, || Obj::str(&e.bare_method(rest, &x))),
            };
        }
        not_ported(format!("{}.{name}", p.name()));
    }
    let expr = |args: &mut Args| {
        let [expr] = args.bind(["expr"], 1);
        obj_from_py(&expr.expect("required"))
    };
    match (name, p.engine()) {
        ("_print_Pow", Engine::Str(e))
            if args.pos.len() > 1
                || args.kw.iter().any(|(k, _)| k == "rational")
                || matches!(args.pos.first(), Some(Obj::Expr(x)) if !x.is_Pow()) =>
        {
            let [expr, rational] = args.bind(["expr", "rational"], 1);
            match expr {
                Some(Obj::Expr(x)) => Obj::str(&e.print_Pow(
                    &crate::printing::power_of(&x),
                    rational.is_some_and(|r| r.truthy()),
                )),
                _ => not_ported("StrPrinter._print_Pow of no Pow"),
            }
        }
        ("doprint", Engine::Str(e)) => Obj::str(&e.print_obj(&expr(&mut args))),
        ("doprint", Engine::Repr(e)) => Obj::str(&e.print_obj(&expr(&mut args))),
        ("doprint", Engine::Pretty(e)) => Obj::str(&e.doprint(&expr(&mut args))),
        ("doprint", Engine::Latex(e)) => Obj::str(&e.doprint_obj(&expr(&mut args))),
        ("doprint", Engine::Base) => match p.python {
            Some(_) => not_ported("doprint of a class derived from Printer"),
            None => Obj::str(&expr(&mut args).to_string()),
        },
        ("parenthesize", Engine::Latex(e)) => {
            let names = ["item", "level", "is_neg", "strict"];
            let [item, level, is_neg, strict] = args.bind(names, 2);
            let is = |o: Option<Obj>| o.is_some_and(|o| o.truthy());
            let level = eval::index(&level.expect("required"))
                .and_then(|n| i32::try_from(n.as_i64()?).ok())
                .unwrap_or_else(|| not_ported("parenthesize with this level"));
            match obj_from_py(&item.expect("required")) {
                P::Expr(x) => Obj::str(&e.parenthesize_neg(&x, level, is(is_neg), is(strict))),
                _ => not_ported("parenthesize of this object"),
            }
        }
        ("parenthesize_super", Engine::Latex(e)) => {
            let [s] = args.bind(["s"], 1);
            Obj::str(&e.parenthesize_super(as_text(s.expect("required"))))
        }
        ("join", Engine::Pretty(_)) => {
            let [delimiter, items] = args.bind(["delimiter", "args"], 2);
            let delimiter = as_text(delimiter.expect("required"));
            let mut out: Option<Pict> = None;
            for o in dispatch::iterate(&items.expect("required")) {
                let next = stringpict::picture(&o);
                out = Some(match out {
                    None => next,
                    Some(p) => p.right(delimiter.as_str()).right(next),
                });
            }
            stringpict::object(&out.unwrap_or_else(|| Pict::from("")))
        }
        ("parenthesize", Engine::Str(e)) => {
            let [item, level, strict] = args.bind(["item", "level", "strict"], 2);
            let strict = strict.is_some_and(|s| s.truthy());
            let level = match level {
                Some(Obj::Int(n)) => n.to_f64().unwrap_or(f64::MAX),
                Some(Obj::Expr(n)) if n.is_Integer() => n.p().to_f64().unwrap_or(f64::MAX),
                Some(Obj::Float(x)) => x,
                _ => not_ported("parenthesize with this level"),
            };
            match obj_from_py(&item.expect("required")) {
                P::Expr(x) => Obj::str(&e.parenthesize_at(&x, level, strict)),
                // (a Python int has the precedence of an atom, whatever its sign)
                P::Int(n) => Obj::str(&match level > 1000.0 || !strict && level == 1000.0 {
                    true => format!("({n})"),
                    false => n.to_string(),
                }),
                _ => not_ported("parenthesize of this object"),
            }
        }
        ("stringify", Engine::Str(e)) => {
            let [items, sep, level] = args.bind(["args", "sep", "level"], 2);
            let items = dispatch::iterate(&items.expect("required"));
            let strings: Vec<String> = items
                .iter()
                .filter_map(|o| match o {
                    Obj::Str(s) => Some(s.to_string()),
                    _ => None,
                })
                .collect();
            let all_text = strings.len() == items.len();
            let items: Option<Vec<_>> = items.iter().map(|o| o.as_expr().cloned()).collect();
            let level = match level {
                None => 0,
                Some(Obj::Int(n)) => match n.as_i64().and_then(|n| i32::try_from(n).ok()) {
                    Some(n) => n,
                    None => not_ported("stringify with this level"),
                },
                _ => not_ported("stringify with this level"),
            };
            match (items, sep) {
                (None, Some(Obj::Str(sep))) if level < 1000 && all_text => {
                    Obj::str(&strings.join(&*sep))
                }
                (Some(v), Some(Obj::Str(sep))) => Obj::str(&e.stringify(&v, &sep, level)),
                _ => not_ported("stringify of these objects"),
            }
        }
        ("reprify", Engine::Repr(e)) => {
            let [items, sep] = args.bind(["args", "sep"], 2);
            let items = dispatch::iterate(&items.expect("required"));
            let items: Vec<String> = items.iter().map(|o| e.print_obj(&obj_from_py(o))).collect();
            Obj::str(&items.join(&as_text(sep.expect("required"))))
        }
        (_, e) if name.starts_with("_print_") => {
            let P::Expr(x) = expr(&mut args) else {
                not_ported(format!("{name} of this object"));
            };
            if let Engine::Latex(e) = &e
                && name == "_print_Mul"
                && x.is_Pow()
            {
                // (_print_Pow leaves 1/x to it)
                return Obj::str(&e.print_Mul(&x));
            }
            // (these do not count a level)
            let own = found_name(p.class, &names_of(&P::Expr(x.clone())));
            if own.as_deref() != Some(name) {
                not_ported(format!("{}.{name} of a {}", p.name(), x.class_name()));
            }
            match e {
                Engine::Str(e) => Obj::str(&e.bare(&x)),
                Engine::Repr(e) => Obj::str(&e.bare(&x)),
                Engine::Pretty(e) => stringpict::object(&e.bare(&x)),
                Engine::Latex(e) => Obj::str(&e.bare(&x)),
                _ => not_ported(format!("{}.{name}", p.name())),
            }
        }
        _ => not_ported(format!("{}.{name}", p.name())),
    }
}

/// `self.name`, for what SymPy's classes and `__init__` define.
pub(super) fn base_attribute(p: &Rc<PrinterObj>, name: &str) -> Obj {
    match name {
        "_settings" => return p.settings.borrow().clone(),
        "_print_level" => return Obj::Int((p.level.get() as i64).into()),
        "_context" => {
            // (nothing in SymPy's printers reads it)
            let context = Obj::dict(vec![]);
            p.set(name, context.clone());
            return context;
        }
        "_special_function_classes" if p.class == LATEX => {
            let names = [
                ("tensor_functions.KroneckerDelta", r"\delta"),
                ("gamma_functions.gamma", r"\Gamma"),
                ("gamma_functions.lowergamma", r"\gamma"),
                ("beta_functions.beta", r"\operatorname{B}"),
                ("delta_functions.DiracDelta", r"\delta"),
                ("error_functions.Chi", r"\operatorname{Chi}"),
            ];
            let class = |c| dispatch::object(&format!("sympy.functions.special.{c}"), true);
            return Obj::dict(names.map(|(c, s)| (class(c), Obj::str(s))).to_vec());
        }
        "_delim_dict" if p.class == LATEX => {
            let pairs = [("(", ")"), ("[", "]")];
            return dict(pairs.map(|(a, b)| (a.to_string(), Obj::str(b))).to_vec());
        }
        "_str" => return dispatch::object("builtins.str", true),
        "order" => {
            return match p.settings().iter().find(|(k, _)| k == name) {
                Some((_, v)) => v.clone(),
                None => raise(ErrorKind::AttributeError, "No order defined."),
            };
        }
        "printmethod" => return p.printmethod().map_or(Obj::None, |s| Obj::str(&s)),
        "_default_settings" => return dict(default_settings(p.class)),
        _ => {}
    }
    match member(p.class, name) {
        Some(Member::Method) => Obj::Method(Rc::new((Obj::Printer(p.clone()), name.to_string()))),
        Some(Member::Str(s)) => Obj::str(s),
        Some(_) => not_ported(format!("the attribute {name} of a {}", p.name())),
        None if name.starts_with("_print_") && !is_code(p.class) => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute '{name}'", p.name()),
        ),
        // (code printers set attributes as they are made)
        None => not_ported(format!("the attribute {name} of a {}", p.name())),
    }
}

/// `self.name` for what was set on the object.
pub(super) fn instance_attribute(p: &PrinterObj, name: &str) -> Option<Obj> {
    let all = p.attributes.borrow();
    all.iter().find(|(k, _)| k == name).map(|x| x.1.clone())
}

/// Whether the printer class has the attribute.
pub(super) fn class_has(class: &Obj, name: &str) -> bool {
    let Obj::Entry(e) = class else { return false };
    match member(e.target, name) {
        Some(_) => true,
        None if name.starts_with("_print_") => false,
        None if matches!(
            name,
            "_settings"
                | "_print_level"
                | "_context"
                | "_str"
                | "known_functions"
                | "module_imports"
        ) =>
        {
            true
        }
        None => false,
    }
}

/// `self.name = v`.
pub(super) fn set_attribute(p: &Rc<PrinterObj>, name: &str, v: Obj) {
    if is_plain_code(p) {
        return super::code_printer_members::set_attribute(p, name, v);
    }
    let free = !class_has(&dispatch::object(p.class, true), name)
        && (!is_code(p.class) || p.python.is_some());
    match (name, &v) {
        ("_settings", Obj::Dict(_)) => *p.settings.borrow_mut() = v,
        _ if free || name == "_context" => p.set(name, v),
        _ => not_ported(format!("setting {name} of a {}", p.name())),
    }
}

// ---------------------------------------------------------------------------
// Python code that the printers call

/// The names of the classes `Printer._print` looks for, in order.
pub(crate) fn names_of(o: &P) -> Vec<String> {
    let list = |v: &[&str]| v.iter().map(|s| s.to_string()).collect();
    match o {
        P::Expr(e) if e.python().is_some() => {
            let o = super::pyrun::nodes::object(e).expect("it stands for one");
            class_names(&python_class(&o).expect("a class of Python code"))
        }
        P::Expr(e) => (print_names(e.cls()).iter()).map(str::to_string).collect(),
        P::Bool(_) => list(&["bool", "int"]),
        P::Int(_) => list(&["int"]),
        P::Float(_) => list(&["float"]),
        P::Str(_) => list(&["str"]),
        P::List(_) => list(&["list"]),
        P::Tuple(_) => list(&["tuple"]),
        P::Dict(_) => list(&["dict"]),
        P::Set(_) => list(&["set"]),
        P::FrozenSet(_) => list(&["frozenset"]),
        P::None => list(&["NoneType"]),
        P::UndefFunction(_) => list(&["UndefinedFunction", "FunctionClass"]),
        P::Class(_) => list(&["FunctionClass"]),
        P::Matrix(m) if m.cls.is_sparse() => list(&[
            m.cls.name(),
            "SparseRepMatrix",
            "MutableRepMatrix",
            "RepMatrix",
            "MatrixBase",
        ]),
        P::Matrix(m) if m.cls == MatClass::Rep => {
            list(&["MutableRepMatrix", "RepMatrix", "MatrixBase"])
        }
        P::Matrix(m) => list(&[
            m.cls.name(),
            "DenseMatrix",
            "MutableRepMatrix",
            "RepMatrix",
            "MatrixBase",
        ]),
        P::Other(o) => match python_class(o) {
            Some(c) => class_names(&c),
            None => match o {
                Obj::Complex(..) => list(&["complex"]),
                Obj::Inst(i) => (i.class.mro()).map(|p| short(p).to_string()).collect(),
                o if matches!(type_name(o).as_ref(), "complex") => list(&["complex"]),
                o => not_ported(format!("a printer of Python code at a {}", type_name(o))),
            },
        },
    }
}

/// [`names_of`] for the objects of a class that Python code defines.
pub(crate) fn class_names(c: &Rc<PyClass>) -> Vec<String> {
    let mut names = Vec::new();
    let mut of_sympy: Vec<&'static str> = Vec::new();
    for x in classes::mro(c) {
        match &x {
            Obj::Run(p) => names.push(p.class().expect("a class").name.clone()),
            Obj::Entry(e) => {
                match super::eval::basic_class(e) {
                    Some(c) => {
                        let mro = crate::generated::CLASSES[c as usize].mro();
                        of_sympy.extend(mro.iter().map(short));
                    }
                    None => of_sympy.push(short(e.target)),
                }
                // (what the classes without a row derive from)
                match e.target {
                    "sympy.core.function.Function" => {
                        of_sympy.extend(["Application", "Expr", "Basic"]);
                    }
                    "sympy.core.expr.Expr" => of_sympy.push("Basic"),
                    "sympy.core.operations.LatticeOp" => of_sympy.extend(["AssocOp", "Basic"]),
                    "sympy.core.operations.AssocOp" => of_sympy.push("Basic"),
                    _ => {}
                }
            }
            _ => not_ported("printing an object of this class"),
        }
    }
    names.extend(of_sympy.into_iter().map(String::from));
    // if someone subclasses a known function, e.g., gamma, and changes the
    // name, then ignore _print_gamma
    if let Some(i) = names.iter().position(|n| n == "Function") {
        let first = names[0].clone();
        let mut k = 0;
        names.retain(|n| {
            k += 1;
            k > i || *n == first || n.ends_with("Base")
        });
    }
    names
}

/// The class that Python code defines and `o` is an object of.
pub(crate) fn python_class(o: &Obj) -> Option<Rc<PyClass>> {
    classes::class_of(o)
}

/// The first `_print_<name>` that the printer class has.
fn found_name(class: &str, names: &[String]) -> Option<String> {
    let mut names = names.iter().map(|n| format!("_print_{n}"));
    names.find(|n| member(class, n).is_some())
}

/// A printer of a class that Python code derives from SymPy's, as its base
/// asks it.
#[derive(Clone)]
pub(crate) struct Custom(pub(crate) Rc<PrinterObj>);

impl Custom {
    /// Whether the class itself (and not SymPy's) has the attribute.
    pub(crate) fn defines(&self, name: &str) -> bool {
        let class = self.0.python.as_ref();
        class.is_some_and(|c| classes::own_attribute(c, name).is_some())
    }

    /// `self.method(*args)`, called while the printer is at this level.
    pub(crate) fn call(
        &self,
        method: &str,
        args: Vec<Obj>,
        level: usize,
        running: Option<Rc<CodePrinter>>,
    ) -> Obj {
        self.call_with(method, args, vec![], level, running)
    }

    /// The same with keywords.
    fn call_with(
        &self,
        method: &str,
        args: Vec<Obj>,
        kw: Vec<(String, Obj)>,
        level: usize,
        running: Option<Rc<CodePrinter>>,
    ) -> Obj {
        let p = &self.0;
        let before = p.level.replace(level);
        let ran = p.running.replace(running);
        let me = Obj::Printer(p.clone());
        let v = crate::error::catch(|| dispatch::method(&me, method, args, kw));
        p.level.set(before);
        p.running.replace(ran);
        v.unwrap_or_else(|e| crate::error::reraise(e))
    }

    /// `self._print(o)` if the class of Python code decides it: its method
    /// comes first for the class of `o`.
    pub(crate) fn print(
        &self,
        o: &P,
        level: usize,
        running: Option<Rc<CodePrinter>>,
    ) -> Option<Obj> {
        self.print_with(o, vec![], level, running)
    }

    /// `self._print(o, **kw)`, likewise.
    pub(crate) fn print_with(
        &self,
        o: &P,
        kw: Vec<(String, Obj)>,
        level: usize,
        running: Option<Rc<CodePrinter>>,
    ) -> Option<Obj> {
        let c = self.0.python.as_ref()?;
        for name in names_of(o) {
            let method = format!("_print_{name}");
            if classes::own_attribute(c, &method).is_some() {
                return Some(self.call_with(&method, vec![py_from_obj(o)], kw, level, running));
            }
            if member(self.0.class, &method).is_some() {
                return None;
            }
        }
        classes::own_attribute(c, "emptyPrinter")
            .is_some()
            .then(|| self.call("emptyPrinter", vec![py_from_obj(o)], level, running))
    }

    /// The attribute `name` of the class the user derived from the printer.
    pub(crate) fn attribute(&self, name: &str) -> Option<Obj> {
        classes::own_attribute(self.0.python.as_ref()?, name)
    }

    /// The class's own method `name`, called on `o`.
    pub(crate) fn own(
        &self,
        name: &str,
        o: &P,
        level: usize,
        running: Option<Rc<CodePrinter>>,
    ) -> Option<Obj> {
        classes::own_attribute(self.0.python.as_ref()?, name)?;
        Some(self.call(name, vec![py_from_obj(o)], level, running))
    }
}

/// What `obj._sympystr(printer)`, `obj._pretty(printer)`, ... of an object of
/// Python code's class gives, if it has the method.
pub(crate) fn own_method(
    p: &Rc<PrinterObj>,
    o: &Obj,
    running: Option<Rc<CodePrinter>>,
) -> Option<Obj> {
    let c = python_class(o)?;
    let method = p.printmethod()?;
    classes::own_attribute(&c, &method)?;
    let ran = p.running.replace(running);
    let v =
        crate::error::catch(|| dispatch::method(o, &method, vec![Obj::Printer(p.clone())], vec![]));
    p.running.replace(ran);
    Some(v.unwrap_or_else(|e| crate::error::reraise(e)))
}

/// What a printer that gives text prints for an object of Python code's
/// class: `print` is its `_print`. `None` if `o` is no such object.
pub(crate) fn text(
    p: &Rc<PrinterObj>,
    o: &Obj,
    running: Option<Rc<CodePrinter>>,
    print: &dyn Fn(&P) -> String,
) -> Option<String> {
    let c = python_class(o)?;
    if let Some(v) = own_method(p, o, running) {
        return Some(as_text(v));
    }
    if let Some(e) = standard_fraction(o) {
        // (a Fraction is a `numbers.Rational`, which `_print_Rational` takes
        // for SymPy's)
        match p.class {
            LATEX => raise(
                ErrorKind::AttributeError,
                "'Fraction' object has no attribute 'q'".to_string(),
            ),
            REPR => return Some(format!("Fraction({}, {})", e.p(), e.q())),
            _ => {}
        }
    }
    let items = || -> Vec<P> { args_of(o).iter().map(obj_from_py).collect() };
    let comma = || items().iter().map(print).collect::<Vec<_>>().join(", ");
    let is_str = matches!(short(p.class), "StrPrinter" | "StrReprPrinter");
    let own_name = classes::own_attribute(&c, "func").is_none();
    Some(match found_name(p.class, &class_names(&c)).as_deref() {
        Some("_print_Function" | "_print_Basic") if is_str && own_name => {
            format!("{}({})", c.name, comma())
        }
        Some("_print_LatticeOp") if is_str && own_name => {
            let v = items();
            let v = crate::printing::sorted_objs(&v);
            let v: Vec<String> = v.into_iter().map(print).collect();
            format!("{}({})", c.name, v.join(", "))
        }
        Some("_print_dict" | "_print_list" | "_print_tuple")
            if let Some(v) = super::pyrun::values::value(o) =>
        {
            print(&obj_from_py(&v))
        }
        Some("_print_Basic")
            if p.class == LATEX
                && own_name
                && let Some(name) = crate::printing::latex::plain_name(&c.name) =>
        {
            if args_of(o).is_empty() {
                format!(r"\text{{{name}}}")
            } else {
                format!(r"\operatorname{{{name}}}\left({}\right)", comma())
            }
        }
        // (its name, as the class is an attribute of no module)
        Some("_print_Function") if p.class == REPR && own_name => {
            format!("{}({})", c.name, comma())
        }
        // `emptyPrinter`
        None if p.class == REPR
            && c.is_basic()
            && ["args", "__srepr__"]
                .iter()
                .all(|n| classes::own_attribute(&c, n).is_none()) =>
        {
            format!("{}({})", c.name, comma())
        }
        // `emptyPrinter`
        None if (is_str || p.class == LATEX || p.class == REPR)
            && !c.is_basic()
            && (p.class != REPR
                || ["args", "__srepr__"]
                    .iter()
                    .all(|n| classes::own_attribute(&c, n).is_none())) =>
        {
            // (`args` that the object itself has, or that every exception has)
            let own = |i: &super::instance::Instance| match i.find("args") {
                None if c.bases.iter().any(super::pyrun::is_exception) => {
                    Some(dispatch::attribute(o, "args"))
                }
                own => own,
            };
            if p.class == REPR
                && let Obj::Inst(i) = o
                && let Some(own @ (Obj::List(_) | Obj::Tuple(_) | Obj::Inst(_))) = own(i)
            {
                let own = super::pyrun::python_value(&own).unwrap_or(own);
                let v: Vec<String> = dispatch::iterate(&own)
                    .iter()
                    .map(|a| print(&obj_from_py(a)))
                    .collect();
                return Some(format!("{}({})", c.name, v.join(", ")));
            }
            match classes::builtin("str", o) {
                Some(Obj::Str(s)) if p.class != LATEX => s.to_string(),
                Some(Obj::Str(s)) => crate::printing::latex::monospace(&s),
                _ => unreachable!("str() gives a string"),
            }
        }
        // (Python's own class, whose name the printer knows)
        Some("_print_Fraction") if is_str && classes::builtin("str", o).is_some() => {
            match classes::builtin("str", o) {
                Some(Obj::Str(s)) => s.to_string(),
                _ => unreachable!("str() gives a string"),
            }
        }
        m => not_ported(format!(
            "{}{} for a {}",
            p.name(),
            m.map_or(String::new(), |m| format!(".{m}")),
            c.name
        )),
    })
}

/// The method of the printer's class for an object of Python code's class;
/// `None` for `emptyPrinter`.
pub(crate) fn method_name(p: &PrinterObj, o: &Obj) -> Option<String> {
    found_name(p.class, &class_names(&python_class(o)?))
}

/// The value of a `fractions.Fraction`.
pub(crate) fn standard_fraction(o: &Obj) -> Option<crate::expr::Expr> {
    match super::pyrun::library::standard_number(o)? {
        super::pyrun::library::StandardNumber::Fraction(e) => Some(e),
        _ => None,
    }
}

/// Whether a printer of this class has neither a method for an object of
/// Python code's class nor a method of the object to call: `emptyPrinter`
/// prints it.
pub(crate) fn is_unknown(printer: &str, printmethod: &str, o: &Obj) -> bool {
    python_class(o).is_some_and(|c| {
        found_name(printer, &class_names(&c)).is_none()
            && classes::own_attribute(&c, printmethod).is_none()
            && standard_fraction(o).is_none()
    })
}

/// The expression that stands for `o`, an object of a class that Python code
/// derives from `Function` without a method `printmethod`.
pub(crate) fn python_function(o: &Obj, printmethod: &str) -> Option<crate::expr::Expr> {
    let c = python_class(o)?;
    (is_function_class(&c) && classes::own_attribute(&c, printmethod).is_none())
        .then(|| super::pyrun::nodes::node(o))?
}

/// Whether the class derives from `Function`.
pub(crate) fn is_function_class(c: &Rc<PyClass>) -> bool {
    class_names(c).iter().any(|n| n == "Function")
}

/// `o.args`.
pub(crate) fn args_of(o: &Obj) -> Vec<Obj> {
    dispatch::iterate(&dispatch::attribute(o, "args"))
}

/// What a print method returned, where text is needed.
pub(crate) fn as_text(v: Obj) -> String {
    match v {
        Obj::Str(s) => s.to_string(),
        v => not_ported(format!("a print method that returns a {}", type_name(&v))),
    }
}
