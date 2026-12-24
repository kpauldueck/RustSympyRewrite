//! `sympy.printing.codeprinter.CodePrinter`, the base of the printers of
//! program code.
//!
//! A [`CodePrinter`] is any of the classes in `PRINTERS`
//! (`generated_codeprinters.rs`): the table says which function each of its
//! `_print_*` methods is, by the `__qualname__` SymPy gives it, and
//! [`CodePrinter::call`] goes to the module holding that class's methods.
//! A `StrPrinter` is part of every code printer; it dispatches back to it.

use std::cell::{Cell, OnceCell, RefCell};
use std::rc::{Rc, Weak};

use super::codegen_nodes::Registered;
use super::precedence::prec;
use super::str::{Derived, FullPrec, StrPrinter, StrSettings};
use super::{Obj, lt_zero, neg, str_of};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::generated_codeprinters::{PRINT_NAMES, PRINTERS};
use crate::generated_printing::PRINT_INFO;
use crate::numbers::s;
use crate::parsing::Obj as Py;
use crate::parsing::printers::{self, Custom, PrinterObj, python_class};

// ===========================================================================
// What the generated tables hold

/// A condition of `known_functions`, on the arguments of the function.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Cond {
    Always,
    /// `lambda x: True`
    One,
    Integer,
    NotInteger,
    ExpIsMinusOne,
    ExpIsHalf,
    ExpIsMinusHalf,
    ExpIsThird,
    BaseIsTwo,
    ExpInteger,
    ExpNotInteger,
}

/// What `known_functions` has for a function: the name in the language, or
/// `(condition, name, style)` tuples (the style is Rust's).
#[derive(Clone, Copy, Debug)]
pub(crate) enum Known {
    Name(&'static str),
    Conds(&'static [(Cond, &'static str, u8)]),
}

/// The default value of a setting.
#[derive(Clone, Copy, Debug)]
pub(crate) enum Setting {
    None,
    Bool(bool),
    Int(i64),
    Str(&'static str),
    /// `{}`.
    Dict,
    /// `set()`.
    Set,
}

/// A code printer class.
pub(crate) struct PrinterInfo {
    pub name: &'static str,
    pub language: &'static str,
    /// `printmethod`: the method by which an object prints itself.
    pub printmethod: &'static str,
    pub standard: &'static str,
    /// `_module`: the array module of the NumPy-like printers.
    pub module: &'static str,
    /// `_ns`: the C++ namespace.
    pub ns: &'static str,
    /// The names after `_print_`, sorted, and the functions they are.
    pub methods: &'static [(&'static str, &'static str)],
    /// Whether `cls(None)` works: some constructors do `settings.get(...)`.
    pub takes_none: bool,
    pub settings: &'static [(&'static str, Setting)],
    pub known_functions: &'static [(&'static str, Known)],
    pub known_constants: &'static [(&'static str, &'static str)],
    pub reserved_words: &'static [&'static str],
    pub operators: &'static [(&'static str, &'static str)],
    /// `_rewriteable_functions`: the function, what to rewrite it to, and
    /// what must be printable too.
    pub rewriteable: &'static [(&'static str, &'static str, &'static [&'static str])],
}

fn lookup<T: Copy>(table: &[(&'static str, T)], key: &str) -> Option<T> {
    table.iter().find(|(k, _)| *k == key).map(|(_, v)| *v)
}

/// A function of the language: of the table, or given by the user.
pub(crate) enum KnownFunction {
    Table(Known),
    User(String),
    /// A list with conditions on the arguments, by the user (see
    /// [`super::user_functions`]).
    UserConds(Obj),
}

/// The value of a Piecewise printed as statements: an expression, or an
/// `Assignment` of it.
#[derive(Clone, Copy)]
pub(super) enum Target<'a> {
    Expression,
    /// The values are `Assignment`s already.
    Statements,
    AssignTo(&'a Expr),
}

// ===========================================================================

/// An item of a `CodeBlock`.
pub enum Statement {
    /// `Assignment(lhs, rhs)`.
    Assign(Expr, Expr),
    Block(Vec<Statement>),
}

/// The block with what `doprint` does to its expressions before printing.
fn checked_block(block: &[Statement]) -> Vec<Statement> {
    let check = |x: &Statement| match x {
        Statement::Assign(lhs, rhs) => {
            check_assignable(lhs, rhs);
            Statement::Assign(handle_unevaluated_expr(lhs), handle_unevaluated_expr(rhs))
        }
        Statement::Block(b) => Statement::Block(checked_block(b)),
    };
    block.iter().map(check).collect()
}

/// An instance of a subclass of `CodePrinter`.
pub struct CodePrinter {
    /// Itself.
    me: Weak<CodePrinter>,
    /// The class that Python code derives from this one: its methods come
    /// first.
    custom: OnceCell<Custom>,
    pub(crate) base: StrPrinter,
    pub(super) info: &'static PrinterInfo,
    /// `_settings`.
    settings: Vec<(String, Obj)>,
    /// `math_macros` of the C printers.
    pub(super) math_macros: Vec<(Expr, String)>,
    /// `_number_symbols`, a set.
    pub(super) number_symbols: RefCell<Vec<(Expr, Expr)>>,
    /// `_not_supported`, a set.
    pub(super) not_supported: RefCell<Vec<Expr>>,
    /// `mangled_symbols` of the Fortran printer.
    pub(crate) mangled_symbols: RefCell<Vec<(Expr, Expr)>>,
    /// The settings in `TYPE_SETTINGS` that were given.
    pub(super) type_settings: Vec<(String, Obj)>,
    /// `module_imports` of the Python printers, `headers` of the C printers
    /// and the like.
    pub(crate) registered: RefCell<Registered>,
    /// `reserved_words` that the class does not have.
    pub(super) reserved: RefCell<Vec<String>>,
    /// Whether `doprint` has not made `_not_supported` and
    /// `_number_symbols` yet.
    pub(super) bare: Cell<bool>,
}

/// The error of the methods that a subclass must have.
pub(super) fn subclass_responsibility() -> ! {
    raise(
        ErrorKind::NotImplementedError,
        "This function must be implemented by subclass of CodePrinter.",
    )
}

/// `set.add(e)`.
fn insert(set: &RefCell<Vec<Expr>>, e: &Expr) {
    let mut set = set.borrow_mut();
    if !set.contains(e) {
        set.push(e.clone());
    }
}

/// `bool(x)` for a fuzzy bool.
pub(super) fn holds(x: Option<bool>) -> bool {
    x == Some(true)
}

/// `equal_valued(x, p/q)`.
pub(super) fn is_valued(x: &Expr, p: i64, q: i64) -> bool {
    crate::numbers::equal_valued(x, &Expr::rational(p, q))
}

/// `Float(expr.evalf(n))`.
pub(super) fn float_of(e: &Expr, n: i64) -> Expr {
    crate::evalf::evalf(e, n)
}

impl Cond {
    fn holds(self, args: &[Expr]) -> bool {
        let one = || match args {
            [x] => x,
            _ => raise(
                ErrorKind::TypeError,
                format!(
                    "<lambda>() takes 1 positional argument but {} were given",
                    args.len()
                ),
            ),
        };
        let base = || &args[0];
        let exp = || &args[1];
        match self {
            Cond::Always => true,
            Cond::One => {
                one();
                true
            }
            Cond::Integer => holds(one().is_integer()),
            Cond::NotInteger => !holds(one().is_integer()),
            Cond::ExpIsMinusOne => is_valued(exp(), -1, 1),
            Cond::ExpIsHalf => is_valued(exp(), 1, 2),
            Cond::ExpIsMinusHalf => is_valued(exp(), -1, 2),
            Cond::ExpIsThird => *exp() == Expr::rational(1, 3),
            Cond::BaseIsTwo => is_valued(base(), 2, 1),
            Cond::ExpInteger => holds(exp().is_integer()),
            Cond::ExpNotInteger => !holds(exp().is_integer()),
        }
    }
}

impl Setting {
    fn obj(self) -> Obj {
        match self {
            Setting::None => Obj::None,
            Setting::Bool(b) => Obj::Bool(b),
            Setting::Int(i) => Obj::Int(i.into()),
            Setting::Str(s) => Obj::Str(s.to_string()),
            Setting::Dict => Obj::Dict(vec![]),
            Setting::Set => Obj::Set(vec![]),
        }
    }
}

/// `bool(o)`.
pub(super) fn truthy(o: &Obj) -> bool {
    match o {
        Obj::None => false,
        Obj::Bool(b) => *b,
        Obj::Int(i) => !i.is_zero(),
        Obj::Float(x) => *x != 0.0,
        Obj::Str(s) => !s.is_empty(),
        Obj::List(v) | Obj::Tuple(v) | Obj::Set(v) | Obj::FrozenSet(v) => !v.is_empty(),
        Obj::Dict(d) => !d.is_empty(),
        Obj::Expr(e) => e.truthy(),
        Obj::UndefFunction(_) | Obj::Class(_) => true,
        Obj::Other(o) => o.truthy(),
        Obj::Matrix(m) => !m.is_empty(),
    }
}

/// Settings `C89CodePrinter.__init__` and `FCodePrinter.__init__` take
/// out before `Printer.__init__` looks at them.
pub(crate) const TYPE_SETTINGS: &[&str] = &[
    "type_aliases",
    "type_mappings",
    "type_headers",
    "type_macros",
    "type_func_suffixes",
    "type_literal_suffixes",
    "type_math_macro_suffixes",
];

#[allow(non_snake_case)]
impl CodePrinter {
    /// `<class>(settings)`.
    pub fn new(class: &str, given: Vec<(String, Obj)>) -> Rc<CodePrinter> {
        let info = PRINTERS
            .iter()
            .find(|p| p.name == class)
            .unwrap_or_else(|| not_ported(format!("the printer {class}")));
        let is_c = info
            .methods
            .iter()
            .any(|m| m.1 == "C89CodePrinter._print_Float");
        let mut settings: Vec<(String, Obj)> = info
            .settings
            .iter()
            .map(|(k, v)| (k.to_string(), v.obj()))
            .collect();
        let mut math_macros = None;
        let mut type_settings = Vec::new();
        for (k, v) in given {
            if is_c && k == "math_macros" {
                math_macros = Some(super::c::macros_of(&v));
                continue;
            }
            if (is_c || class == "FCodePrinter") && TYPE_SETTINGS.contains(&&*k) {
                // (of these, FCodePrinter only knows the first two)
                if is_c || k == "type_aliases" || k == "type_mappings" {
                    type_settings.push((k, v));
                    continue;
                }
            }
            match settings.iter_mut().find(|(name, _)| *name == k) {
                Some(x) => x.1 = v,
                None => raise(ErrorKind::TypeError, format!("Unknown setting '{k}'.")),
            }
        }
        if is_c && math_macros.is_none() {
            math_macros = Some(super::c::math_macros());
        }
        let get = |k: &str| settings.iter().find(|(n, _)| n == k).map(|(_, v)| v);
        let order = match get("order") {
            None | Some(Obj::None) => None,
            Some(Obj::Str(s)) => Some(s.clone()),
            Some(o) => not_ported(format!("the order {o:?}")),
        };
        let full_prec = match get("full_prec") {
            Some(Obj::Str(s)) if s == "auto" => FullPrec::Auto,
            Some(o) if truthy(o) => FullPrec::True,
            _ => FullPrec::False,
        };
        if matches!(get("strict"), Some(Obj::None)) {
            // for backwards compatibility, human=False need not to throw:
            let human = match get("human") {
                Some(Obj::Int(i)) => i.is_one(),
                x => matches!(x, None | Some(Obj::Bool(true))),
            };
            let strict = settings.iter_mut().find(|(n, _)| n == "strict");
            strict.expect("just seen").1 = Obj::Bool(human);
        }
        let st = StrSettings {
            order,
            full_prec,
            ..StrSettings::default()
        };
        let p = Rc::new_cyclic(|me: &Weak<CodePrinter>| CodePrinter {
            me: me.clone(),
            custom: OnceCell::new(),
            base: StrPrinter::of_derived(st, me.clone()),
            info,
            settings,
            math_macros: math_macros.unwrap_or_default(),
            number_symbols: RefCell::default(),
            not_supported: RefCell::default(),
            mangled_symbols: RefCell::default(),
            type_settings,
            registered: RefCell::default(),
            reserved: RefCell::default(),
            bare: Cell::new(false),
        });
        p.check_settings();
        p
    }

    /// The checks at the end of `__init__`.
    fn check_settings(&self) {
        match self.language() {
            "Fortran" => {
                let known = [66, 77, 90, 95, 2003, 2008];
                if !self
                    .int_setting("standard")
                    .is_some_and(|i| known.contains(&i))
                {
                    raise(ErrorKind::ValueError, "Unknown Fortran standard");
                }
            }
            l if l.starts_with("Python") => match self.setting("standard") {
                Some(Obj::None) => {}
                Some(Obj::Str(s)) if s == "python3" => {}
                _ => raise(ErrorKind::ValueError, "Only Python 3 is supported."),
            },
            _ => {}
        }
        // dict(self._kf, **user_functions)
        match self.setting("user_functions") {
            None => {}
            Some(d) => super::user_functions::check(self.language(), d),
        }
    }

    // ----- settings -----

    /// The language, with `MpmathPrinter` and the like as "Python ...".
    pub(crate) fn language(&self) -> &'static str {
        self.info.language
    }

    /// Whether there is a code printer called `class`.
    pub fn exists(class: &str) -> bool {
        PRINTERS.iter().any(|p| p.name == class)
    }

    /// Whether `class(None)` works.
    pub fn takes_none(class: &str) -> bool {
        PRINTERS.iter().any(|p| p.name == class && p.takes_none)
    }

    /// `self._print(e)` outside `doprint`, which makes `_not_supported` and
    /// `_number_symbols`: without them nothing can be put there.
    pub fn bare_print(&self, e: &Expr) -> String {
        self.bare(self.print(e))
    }

    fn bare(&self, s: String) -> String {
        if !self.not_supported.borrow().is_empty() || !self.number_symbols.borrow().is_empty() {
            raise(
                ErrorKind::AttributeError,
                "object has no attribute '_not_supported'",
            );
        }
        s
    }
    /// The class, and all that the constructor would have to be given.
    pub(crate) fn given(&self) -> (&'static str, Vec<(String, Obj)>) {
        let mut given = self.settings.clone();
        let macros = self.math_macros.iter();
        let macros = macros.map(|(k, v)| (Obj::Expr(k.clone()), Obj::Str(v.clone())));
        given.push(("math_macros".to_string(), Obj::Dict(macros.collect())));
        (self.info.name, given)
    }

    /// `self._settings`.
    pub fn settings(&self) -> &[(String, Obj)] {
        &self.settings
    }

    /// `self._settings.get(name)`.
    pub(super) fn setting(&self, name: &str) -> Option<&Obj> {
        self.settings
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v)
    }

    /// `self._settings.get(name, False)`, as a condition.
    pub(super) fn flag(&self, name: &str) -> bool {
        self.setting(name).is_some_and(truthy)
    }

    pub(super) fn int_setting(&self, name: &str) -> Option<i64> {
        match self.setting(name)? {
            Obj::Int(i) => i.as_i64(),
            Obj::Expr(e) if e.is_Integer() => e.p().as_i64(),
            _ => None,
        }
    }

    pub(super) fn str_setting(&self, name: &str) -> &str {
        match self.setting(name) {
            Some(Obj::Str(s)) => s,
            o => not_ported(format!("{name} {o:?}")),
        }
    }

    /// `self._settings['precision']`.
    pub(super) fn precision(&self) -> i64 {
        match self.setting("precision") {
            None => raise(ErrorKind::KeyError, "'precision'"),
            Some(_) => self
                .int_setting("precision")
                .unwrap_or_else(|| not_ported("a precision that is no int")),
        }
    }

    /// `expr in self._settings['dereference']`.
    pub(super) fn dereferenced(&self, e: &Expr) -> bool {
        match self.setting("dereference") {
            Some(Obj::Set(v) | Obj::List(v) | Obj::Tuple(v)) => {
                v.iter().any(|x| matches!(x, Obj::Expr(x) if x == e))
            }
            None => false,
            Some(_) => not_ported("this dereference setting"),
        }
    }

    /// `self.known_functions.get(name)`.
    pub(super) fn known_function(&self, name: &str) -> Option<KnownFunction> {
        if let Some(Obj::Dict(d)) = self.setting("user_functions") {
            for (k, v) in d {
                if matches!(k, Obj::Str(k) if k == name) {
                    return Some(match v {
                        Obj::Str(s) => KnownFunction::User(s.clone()),
                        v => KnownFunction::UserConds(v.clone()),
                    });
                }
            }
        }
        lookup(self.info.known_functions, name).map(KnownFunction::Table)
    }

    /// `self.known_functions[name]`, where it is a string.
    pub(super) fn known_name(&self, name: &str) -> String {
        match self.known_function(name) {
            Some(KnownFunction::User(s)) => s,
            Some(KnownFunction::Table(Known::Name(s))) => s.to_string(),
            Some(_) => not_ported(format!("{name} with conditions")),
            None => raise(ErrorKind::KeyError, format!("'{name}'")),
        }
    }

    /// The name and style of the function `known` has for these arguments:
    /// the first one whose condition holds, or else the last.
    pub(super) fn choose(&self, known: &KnownFunction, args: &[Expr]) -> (String, u8) {
        match known {
            KnownFunction::User(s) => (s.clone(), 1),
            KnownFunction::UserConds(v) => {
                let c = self.user_choice(v, args);
                let Obj::Str(name) = c.func else {
                    not_ported("a function of user_functions that is no name here")
                };
                (name, c.style.try_into().unwrap_or(4))
            }
            KnownFunction::Table(Known::Name(s)) => (s.to_string(), 1),
            KnownFunction::Table(Known::Conds(v)) => {
                let found = v.iter().find(|c| c.0.holds(args));
                let c = found.or(v.last()).expect("a condition");
                (c.1.to_string(), c.2)
            }
        }
    }

    /// The entry of a list of the user's for these arguments.
    pub(super) fn user_choice(&self, v: &Obj, args: &[Expr]) -> super::user_functions::Chosen {
        let args: Vec<Py> = args.iter().cloned().map(Py::Expr).collect();
        super::user_functions::choose(v, &args, self.language() == "Rust")
    }

    /// Whether one of the conditions of `known` holds.
    pub(super) fn applies(&self, known: &KnownFunction, args: &[Expr]) -> bool {
        match known {
            KnownFunction::Table(Known::Conds(v)) => v.iter().any(|c| c.0.holds(args)),
            KnownFunction::UserConds(v) => self.user_choice(v, args).holds,
            _ => true,
        }
    }

    /// `_operators`.
    pub(crate) fn operators(&self) -> &'static [(&'static str, &'static str)] {
        self.info.operators
    }

    fn operator(&self, name: &str) -> Option<&'static str> {
        lookup(self.info.operators, name)
    }

    // ----- Python code -----

    /// Makes this the printer of a class that Python code derives.
    pub(crate) fn set_custom(&self, c: Custom) {
        assert!(self.custom.set(c).is_ok(), "set once");
    }

    /// What the class that Python code derives prints for `o`, if it has a
    /// method of its own for it.
    fn custom_text(&self, o: &Obj) -> Option<String> {
        let c = self.custom.get()?;
        c.print(o, self.base.print_level(), self.me.upgrade())
            .map(printers::as_text)
    }

    /// The attribute `name`, a `str`, of the class the user derived from the
    /// printer, or else that of the printer.
    pub(super) fn own_attribute(&self, name: &str, given: &str) -> String {
        let own = self.custom.get().and_then(|c| c.attribute(name));
        match own {
            None => given.to_string(),
            Some(Py::Str(s)) => s.to_string(),
            Some(_) => not_ported(format!("a printer whose {name} is no str")),
        }
    }

    /// Whether the class that the user derived from the printer has `name`.
    pub(super) fn has_own(&self, name: &str) -> bool {
        self.custom.get().is_some_and(|c| c.defines(name))
    }

    /// `self` as Python code gets it.
    fn object(&self) -> Rc<PrinterObj> {
        match self.custom.get() {
            Some(c) => c.0.clone(),
            None => PrinterObj::of_code(self.info.name, &self.settings),
        }
    }

    /// `self._print_<name>(e)` outside `doprint`, as [`CodePrinter::bare_print`].
    pub(crate) fn bare_method(&self, name: &str, e: &Expr) -> String {
        self.bare(self.method(name, e))
    }

    /// `self._print_Pow(e, rational=True)` outside `doprint`, of the Python
    /// printers whose method takes it.
    pub(crate) fn rational_pow(&self, e: &Expr) -> Option<String> {
        let exp = e.arg(1);
        let negative = exp.is_integer() == Some(true) && exp.is_negative() == Some(true);
        let text = match self.find_method("Pow")? {
            // Workaround for negative integer power error
            "NumPyPrinter._print_Pow" if negative => {
                let exp = crate::evalf::evalf(exp, 15);
                let e = crate::power::pow_with(e.arg(0), &exp, false);
                self.print_python_Pow(&e, true, "")
            }
            "PythonCodePrinter._print_Pow"
            | "CmathPrinter._print_Pow"
            | "MpmathPrinter._print_Pow"
            | "SymPyPrinter._print_Pow"
            | "NumPyPrinter._print_Pow" => self.print_python_Pow(e, true, ""),
            _ => return None,
        };
        Some(self.bare(text))
    }

    // ----- dispatch -----

    /// `getattr(self, '_print_' + name, None)`: the function it is.
    pub(crate) fn find_method(&self, name: &str) -> Option<&'static str> {
        let m = self.info.methods;
        m.binary_search_by(|x| x.0.cmp(name)).ok().map(|i| m[i].1)
    }

    /// `self._print(e)`.
    pub(super) fn print(&self, e: &Expr) -> String {
        self.base.print(e)
    }

    pub(super) fn print_all(&self, v: &[Expr]) -> Vec<String> {
        v.iter().map(|x| self.print(x)).collect()
    }

    /// `", ".join(self._print(x) for x in v)`.
    pub(super) fn comma(&self, v: &[Expr]) -> String {
        self.print_all(v).join(", ")
    }

    /// `self.parenthesize(e, precedence(of))`.
    pub(super) fn paren(&self, e: &Expr, of: &Expr) -> String {
        self.base.parenthesize_at(e, prec(of), false)
    }

    /// `self.stringify(args, ", ")`.
    pub(super) fn stringify(&self, args: &[Expr]) -> String {
        self.base.stringify(args, ", ", 0)
    }

    /// `self._print_<name>(e)`.
    pub(crate) fn method(&self, name: &str, e: &Expr) -> String {
        match self.find_method(name) {
            Some(f) => self.call(f, e),
            None => raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute '_print_{name}'",
                    self.info.name
                ),
            ),
        }
    }

    /// Calls a function by its `__qualname__`.
    pub(super) fn call(&self, function: &str, e: &Expr) -> String {
        if super::code_matrices::is_matrix_like(e)
            && let Some(text) = self.matrix_method(function, e)
        {
            return text;
        }
        let (class, name) = function.split_once('.').unwrap_or(("", function));
        match class {
            "StrPrinter" => match name {
                // self._print_Integer(Integer(0))
                "_print_Zero" => {
                    let own = self.custom.get().and_then(|c| {
                        let level = self.base.print_level();
                        c.own(
                            "_print_Integer",
                            &Obj::Expr(e.clone()),
                            level,
                            self.me.upgrade(),
                        )
                    });
                    match own {
                        Some(text) => printers::as_text(text),
                        None => self.method("Integer", e),
                    }
                }
                "_print_Quantity" | "_print_Dimension" => {
                    crate::parsing::areas::sympystr(&self.base, e).expect("a class of units")
                }
                name => self.base.method(name, e),
            },
            "CodePrinter" => match self.node_method(name, e) {
                Some(text) => text,
                None => self.code_method(name, e),
            },
            "C89CodePrinter"
            | "C99CodePrinter"
            | "C11CodePrinter"
            | "_CXXCodePrinterBase"
            | "CXX11CodePrinter"
            | "CXX17CodePrinter" => match self.c_node_method(class, name, e) {
                Some(text) => text,
                None => self.c_method(class, name, e),
            },
            ""
            | "AbstractPythonCodePrinter"
            | "PythonCodePrinter"
            | "CmathPrinter"
            | "MpmathPrinter"
            | "SymPyPrinter"
            | "NumPyPrinter"
            | "SciPyPrinter"
            | "JaxPrinter"
            | "LambdaPrinter"
            | "NumExprPrinter"
            | "IntervalPrinter"
            | "TensorflowPrinter"
            | "TorchPrinter"
            | "ArrayPrinter" => match self.python_node_method(class, name, e) {
                Some(text) => text,
                None => self.python_method(class, name, e),
            },
            "FCodePrinter" => match self.fortran_node_method(name, e) {
                Some(text) => text,
                None => self.fortran_method(name, e),
            },
            "JuliaCodePrinter" | "OctaveCodePrinter" => self.matlab_method(class, name, e),
            "MCodePrinter" => self.mathematica_method(name, e),
            "MapleCodePrinter" => self.maple_method(name, e),
            "JavascriptCodePrinter" => self.javascript_method(name, e),
            "RCodePrinter" => self.r_method(name, e),
            "GLSLPrinter" => self.glsl_method(name, e),
            "RustCodePrinter" => self.rust_method(name, e),
            _ => not_ported(format!("printing with {function}")),
        }
    }

    /// `self.emptyPrinter(e)`: `repr(e)`.
    fn empty_printer(&self, e: &Expr) -> String {
        if PRINT_INFO[e.cls() as usize].repr_print == "Token._sympyrepr" {
            return super::repr::srepr(e);
        }
        crate::tensor::printing::py_str(e)
    }

    // ----- doprint -----

    /// `self.doprint(expr)`: the text, or with `human=False` the tuple of
    /// `(name, value)` pairs, unsupported objects and the text.
    pub fn doprint(&self, e: &Expr) -> Obj {
        let e = handle_unevaluated_expr(e);
        if e.is_cls(C::StreamToken) && matches!(self.language(), "C" | "C++" | "Fortran") {
            // (the name of a stream is no `str`)
            raise(
                ErrorKind::AttributeError,
                "'String' object has no attribute 'splitlines'",
            );
        }
        if self.language() == "Fortran"
            && e.is_a(Tag::Token)
            && let Some("FCodePrinter._print_Type") = PRINT_NAMES[e.cls() as usize]
                .iter()
                .find_map(|n| self.find_method(n))
            && self.print(&e) == str_of(e.arg(0))
        {
            raise(
                ErrorKind::AttributeError,
                "'String' object has no attribute 'splitlines'",
            );
        }
        if self.info.name == "NumExprPrinter" && !e.is_a(Tag::CodegenAST) {
            // expr = NumExprEvaluate(expr)
            return self.finish(|| {
                let f = self.module_format("numexpr.evaluate");
                format!(
                    "{f}('{}', truediv=True)",
                    self.base.nested(|| self.print(&e))
                )
            });
        }
        self.finish(|| self.print(&e))
    }

    /// `self.doprint(expr, assign_to)` for an expression.
    pub fn doprint_assign(&self, e: &Expr, assign_to: &Expr) -> Obj {
        check_assignable(assign_to, e);
        let (lhs, rhs) = (
            handle_unevaluated_expr(assign_to),
            handle_unevaluated_expr(e),
        );
        self.finish(|| self.print_assignment(&lhs, &rhs))
    }

    /// `self.doprint(exprs, assign_to)` for lists: a `CodeBlock` of
    /// assignments.
    pub fn doprint_block(&self, block: &[Statement]) -> Obj {
        let block = checked_block(block);
        self.finish(|| self.base.nested(|| self.print_block(&block)))
    }

    /// `_print_CodeBlock`.
    fn print_block(&self, block: &[Statement]) -> String {
        let of_c = match self.find_method("CodeBlock") {
            Some("CodePrinter._print_CodeBlock" | "TensorflowPrinter._print_CodeBlock") => false,
            Some("C89CodePrinter._print_CodeBlock") => true,
            f => not_ported(format!("a list of assignments with {f:?}")),
        };
        let print = |x: &Statement| {
            let line = match x {
                Statement::Assign(lhs, rhs) => self.print_assignment(lhs, rhs),
                Statement::Block(b) => self.base.nested(|| self.print_block(b)),
            };
            if of_c { self.statement(line) } else { line }
        };
        block.iter().map(print).collect::<Vec<_>>().join("\n")
    }

    /// `doprint` from where the lines are printed.
    pub(super) fn finish(&self, print: impl FnOnce() -> String) -> Obj {
        self.bare.set(false);
        self.not_supported.take();
        self.number_symbols.take();
        let text = print();
        let mut lines: Vec<String> = super::stringpict::splitlines(&text)
            .into_iter()
            .map(String::from)
            .collect();
        // sorted(s, key=str)
        let mut unsupported = self.not_supported.borrow().clone();
        unsupported.sort_by_cached_key(str_of);
        let mut symbols = self.number_symbols.borrow().clone();
        symbols.sort_by_cached_key(|(k, v)| format!("({}, {})", str_of(k), str_of(v)));
        let result = if self.flag("human") {
            let mut front = Vec::new();
            if !unsupported.is_empty() {
                front.push(self.comment(&format!("Not supported in {}:", self.language())));
                front.extend(unsupported.iter().map(|e| self.comment(e.class_name())));
            }
            for (name, value) in &symbols {
                front.push(self.declare_number_const(name, value));
            }
            front.append(&mut lines);
            Obj::Str(self.format_code(front).join("\n"))
        } else {
            let lines = self.format_code(lines).join("\n");
            let symbols = symbols
                .iter()
                .map(|(k, v)| Obj::Tuple(vec![Obj::Expr(k.clone()), Obj::Str(self.print(v))]))
                .collect();
            let unsupported = unsupported.into_iter().map(Obj::Expr).collect();
            Obj::Tuple(vec![
                Obj::Set(symbols),
                Obj::Set(unsupported),
                Obj::Str(lines),
            ])
        };
        self.not_supported.take();
        self.number_symbols.take();
        result
    }

    // ----- what depends on the language -----

    /// `self._get_comment(text)`.
    pub(super) fn comment(&self, text: &str) -> String {
        match self.language() {
            "C" | "C++" => format!("/* {text} */"),
            "Fortran" => format!("! {text}"),
            "Julia" | "maple" => format!("# {text}"),
            "Octave" => format!("% {text}"),
            "Wolfram Language" => format!("(* {text} *)"),
            "JavaScript" | "Rust" | "R" | "GLSL" => format!("// {text}"),
            l if l.starts_with("Python") => format!("  # {text}"),
            _ => subclass_responsibility(),
        }
    }

    /// `self._get_statement(codestring)`.
    pub fn statement(&self, code: String) -> String {
        match self.language() {
            "C" | "C++" if code.ends_with(';') => code,
            "Fortran" | "Julia" => code,
            "C" | "C++" | "Octave" | "maple" | "JavaScript" | "Rust" | "R" | "GLSL" => {
                format!("{code};")
            }
            l if l.starts_with("Python") => code,
            _ => subclass_responsibility(),
        }
    }

    /// `self._declare_number_const(name, value)`.
    pub fn declare_number_const(&self, name: &Expr, value: &Expr) -> String {
        // "{}".format(value)
        let format = super::str::format_of;
        let (n, v) = (str_of(name), || str_of(value));
        match self.language() {
            "C" | "C++" => self.declare_c_const(name, value),
            "Fortran" => format!("parameter ({n} = {})", self.print(value)),
            "Julia" => format!("const {n} = {}", format(value)),
            "Octave" | "R" => format!("{n} = {};", format(value)),
            "maple" => format!("{n} := {};", format(&float_of(value, self.precision()))),
            "JavaScript" => format!("var {n} = {};", format(&float_of(value, self.precision()))),
            "Rust" => format!("const {n}: f64 = {};", v()),
            "GLSL" => format!("float {n} = {};", format(value)),
            l if l.starts_with("Python") => format!("{n} = {}", v()),
            _ => subclass_responsibility(),
        }
    }

    /// `self._format_code(lines)`.
    pub fn format_code(&self, lines: Vec<String>) -> Vec<String> {
        match self.language() {
            "C" | "C++" | "JavaScript" | "R" | "GLSL" => indent_braces(lines, "   "),
            "Rust" => indent_braces(lines, "    "),
            "Wolfram Language" | "maple" => lines,
            l if l.starts_with("Python") => lines,
            "Fortran" => self.format_fortran(lines),
            "Julia" => super::julia::indent_matlab(lines, "    "),
            "Octave" => super::julia::indent_matlab(lines, "  "),
            "" => subclass_responsibility(),
            l => not_ported(format!("formatting {l} code")),
        }
    }

    /// `self.indent_code(code)` for a string.
    pub fn indent_code(&self, code: &str) -> String {
        let lines = code.split_inclusive('\n').map(String::from).collect();
        self.indent_lines(lines).concat()
    }

    /// `self.indent_code(code)` for a list of lines.
    pub fn indent_lines(&self, lines: Vec<String>) -> Vec<String> {
        match self.language() {
            "Fortran" => self.indent_fortran(lines),
            _ => self.format_code(lines),
        }
    }

    /// Runs `f` on this printer with other `_settings`
    /// (`CodeGen._printer_method_with_settings`).
    pub fn with_settings<T>(
        &self,
        settings: Vec<(String, Obj)>,
        f: impl FnOnce(&CodePrinter) -> T,
    ) -> T {
        let p = CodePrinter::new(self.info.name, settings);
        p.mangled_symbols.swap(&self.mangled_symbols);
        let result = f(&p);
        p.mangled_symbols.swap(&self.mangled_symbols);
        result
    }

    /// Runs `f` with these `mangled_symbols`, which it may add to.
    pub fn with_mangled<T>(
        &self,
        mangled: &RefCell<Vec<(Expr, Expr)>>,
        f: impl FnOnce() -> T,
    ) -> T {
        self.mangled_symbols.swap(mangled);
        let result = f();
        self.mangled_symbols.swap(mangled);
        result
    }

    // ----- methods -----

    /// The methods of `CodePrinter`.
    fn code_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_Dummy" => {
                let name = e.name().expect("a Dummy");
                if name.starts_with("Dummy_") {
                    return format!("_{name}");
                }
                let index = e.symbol_data().and_then(|d| d.dummy_index);
                format!("{name}_{}", index.expect("a Dummy's index"))
            }
            "_print_Idx" => self.print(e.arg(0)),
            "_print_Symbol" => self.print_Symbol(e),
            "_print_Function" => self.print_Function(e),
            "_print_Derivative" => self.print_Derivative(e),
            "_print_NumberSymbol" => self.print_NumberSymbol(e),
            "_print_Catalan"
            | "_print_EulerGamma"
            | "_print_GoldenRatio"
            | "_print_TribonacciConstant"
            | "_print_Exp1"
            | "_print_Pi" => self.method("NumberSymbol", e),
            "_print_And" => self.print_junction(e, "and"),
            "_print_Or" => self.print_junction(e, "or"),
            "_print_Xor" => self.print_or_nnf(e, "xor"),
            "_print_Equivalent" => self.print_or_nnf(e, "equivalent"),
            "_print_Not" => {
                let not = self.operator("not").expect("an operator");
                format!("{not}{}", self.paren(e.arg(0), e))
            }
            "_print_BooleanFunction" => self.print(&crate::logic::boolalg::to_nnf(e, true)),
            "_print_Mul" => self.print_Mul(e),
            "_print_not_supported" => self.print_not_supported(e),
            name => not_ported(format!("CodePrinter.{name}")),
        }
    }

    /// `CodePrinter._print_Symbol`.
    pub(super) fn print_Symbol(&self, e: &Expr) -> String {
        self.reserved_name(self.base.print_Symbol(e))
    }

    /// The name, changed if the language reserves it.
    pub(super) fn reserved_name(&self, name: String) -> String {
        if !self.info.reserved_words.contains(&&*name) && !self.reserved.borrow().contains(&name) {
            return name;
        }
        if self.flag("error_on_reserved") {
            raise(
                ErrorKind::ValueError,
                format!(
                    "This expression includes the symbol \"{name}\" which is a reserved \
                     keyword in this language."
                ),
            );
        }
        name + self.str_setting("reserved_word_suffix")
    }

    /// `self._can_print(name)`.
    pub fn can_print(&self, name: &str) -> bool {
        self.known_function(name).is_some() || self.find_method(name).is_some()
    }

    /// What `expr.rewrite(...)` makes of a function the language does not
    /// have, if it has the functions needed for it.
    pub(super) fn rewritten(&self, e: &Expr) -> Option<Expr> {
        let name = e.class_name();
        let (_, target, required) = self.info.rewriteable.iter().find(|r| r.0 == name)?;
        if !self.can_print(target) || !required.iter().all(|f| self.can_print(f)) {
            return None;
        }
        let new = e.rewrite(target);
        if new == *e {
            // self._print(expr) from inside of self._print(expr)
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        Some(new)
    }

    /// `CodePrinter._print_Function` (and `_print_Expr`).
    pub(super) fn print_Function(&self, e: &Expr) -> String {
        if self.info.name == "CodePrinter" {
            raise(
                ErrorKind::AttributeError,
                "'CodePrinter' object has no attribute 'known_functions'",
            );
        }
        if let Some(known) = self.known_function(e.class_name()) {
            if let KnownFunction::UserConds(v) = &known {
                if let Some(text) = self.print_user_conditions(v, e) {
                    return text;
                }
                // (`None` instead of a function is as good as no function)
            } else {
                let (f, _) = self.choose(&known, e.args());
                return format!("{f}({})", self.stringify(e.args()));
            }
        } else if let Some(new) = inlined(e) {
            return self.print(&new);
        } else if let Some(new) = self.rewritten(e) {
            return format!("({})", self.print(&new));
        }
        if e.is_Function() && self.flag("allow_unknown_functions") {
            return format!("{}({})", e.class_name(), self.comma(e.args()));
        }
        self.print_not_supported(e)
    }

    /// `CodePrinter._print_Derivative`.
    fn print_Derivative(&self, e: &Expr) -> String {
        let obj = e.arg(0);
        if obj.args().iter().any(|a| !a.is_Symbol()) {
            raise(
                ErrorKind::ValueError,
                format!(
                    "{}._print_Derivative(...) only supports functions with symbols as arguments.",
                    self.custom
                        .get()
                        .map_or(self.info.name.to_string(), |c| c.0.name())
                ),
            );
        }
        let name = format!("Derivative_{}", obj.class_name());
        if let Some(text) = self.custom_derivative(&name, e) {
            return text;
        }
        match self.find_method(&name) {
            Some("MpmathPrinter._print_Derivative_zeta") => {
                let [arg] = obj.args() else {
                    raise(
                        ErrorKind::ValueError,
                        "too many values to unpack (expected 1)",
                    )
                };
                let order = e.args()[1..]
                    .iter()
                    .rev()
                    .map(|p| super::items(p, 2))
                    .find(|p| p[0] == *arg);
                let Some(order) = order else {
                    raise(ErrorKind::KeyError, str_of(arg))
                };
                format!(
                    "{}({}, derivative={})",
                    self.module_format("mpmath.zeta"),
                    self.print(arg),
                    super::str::format_of(&order[1])
                )
            }
            Some(f) => not_ported(f),
            None => self.print_without(e, Some(&name)),
        }
    }

    /// `pmeth(obj.args, seq_orders)` for a method of the class that Python
    /// code derives.
    fn custom_derivative(&self, name: &str, e: &Expr) -> Option<String> {
        let c = self.custom.get()?;
        let method = format!("_print_{name}");
        if !c.defines(&method) {
            return None;
        }
        // orders = dict(wrt_order_pairs)
        let pairs: Vec<_> = e.args()[1..].iter().map(|p| super::items(p, 2)).collect();
        let order = |x: &Expr| match pairs.iter().rev().find(|p| p[0] == *x) {
            Some(p) => Py::Expr(p[1].clone()),
            None => raise(ErrorKind::KeyError, str_of(x)),
        };
        let args = e.arg(0).args();
        let orders = args.iter().map(order).collect();
        let args = args.iter().cloned().map(Py::Expr).collect();
        let given = vec![Py::tuple(args), Py::list(orders)];
        let v = c.call(&method, given, self.base.print_level(), self.me.upgrade());
        Some(printers::as_text(v))
    }

    /// `CodePrinter._print_NumberSymbol`.
    pub(super) fn print_NumberSymbol(&self, e: &Expr) -> String {
        if self.flag("inline") {
            return self.print(&float_of(e, self.precision()));
        }
        self.register_number_symbol(e)
    }

    /// A Number symbol that is not implemented here or with _printmethod is
    /// registered and evaluated.
    pub(super) fn register_number_symbol(&self, e: &Expr) -> String {
        self.need_sets("_number_symbols");
        let value = float_of(e, self.precision());
        let mut set = self.number_symbols.borrow_mut();
        if !set.iter().any(|(k, _)| k == e) {
            set.push((e.clone(), value));
        }
        str_of(e)
    }

    /// `_print_And` and `_print_Or`.
    fn print_junction(&self, e: &Expr, op: &str) -> String {
        let mut args = e.args().to_vec();
        crate::compare::sorted_default(&mut args);
        self.join_operator(e, &args, self.operator(op).expect("an operator"))
    }

    fn join_operator(&self, e: &Expr, args: &[Expr], op: &str) -> String {
        let args: Vec<String> = args.iter().map(|a| self.paren(a, e)).collect();
        args.join(&format!(" {op} "))
    }

    /// `_print_Xor` and `_print_Equivalent`.
    fn print_or_nnf(&self, e: &Expr, op: &str) -> String {
        match self.operator(op) {
            Some(op) => self.join_operator(e, e.args(), op),
            None => self.print(&crate::logic::boolalg::to_nnf(e, true)),
        }
    }

    /// `c, e = expr.as_coeff_Mul()`: the Mul without a negative sign, and
    /// the sign.
    pub(super) fn split_sign(&self, e: &Expr) -> (Expr, &'static str) {
        let (c, x) = e.as_coeff_Mul(false);
        if lt_zero(&c) {
            (crate::mul::keep_coeff(&neg(&c), &x, true, false), "-")
        } else {
            (e.clone(), "")
        }
    }

    /// The factors of a Mul as `_print_Mul` goes through them.
    pub(super) fn factors(&self, e: &Expr) -> Vec<Expr> {
        match self.base.settings.order.as_deref() {
            // use make_args in case expr was something like -x -> x
            Some("old" | "none") => e.mul_args(),
            _ => crate::compare::as_ordered_factors(e, None),
        }
    }

    /// `CodePrinter._print_Mul`.
    pub(super) fn print_Mul(&self, e: &Expr) -> String {
        let (expr, sign) = self.split_sign(e);
        let mut f = Fraction::default();
        for item in self.factors(&expr) {
            if !f.take_denominator(&item) {
                f.a.push(item);
            }
        }
        if f.a.is_empty() {
            f.a.push(s::one());
        }
        let a_str: Vec<String> = if f.a.len() == 1 && sign == "-" {
            // Unary minus does not have a SymPy class, and hence there's no
            // precedence weight associated with it, Python's unary minus has
            // an operator precedence between multiplication and
            // exponentiation, so we use this to compute a weight.
            vec![self.base.parenthesize_at(&f.a[0], 55.0, false)]
        } else {
            f.a.iter().map(|x| self.paren(x, e)).collect()
        };
        let b_str = f.denominators(|x| self.paren(x, e));
        let a_str = a_str.join("*");
        match b_str.len() {
            0 => format!("{sign}{a_str}"),
            1 => format!("{sign}{a_str}/{}", b_str[0]),
            _ => format!("{sign}{a_str}/({})", b_str.join("*")),
        }
    }

    /// `CodePrinter._print_not_supported`.
    pub(super) fn print_not_supported(&self, e: &Expr) -> String {
        self.print_without(e, None)
    }

    /// `_print_not_supported`, or what `_print_Derivative` does without the
    /// method.
    fn print_without(&self, e: &Expr, method: Option<&str>) -> String {
        if self.flag("strict") {
            let printer = match self.custom.get() {
                Some(c) => c.0.name().to_string(),
                None => crate::parsing::pyrun::derived::printer_target(self.info.name),
            };
            let method = method.map(|m| format!("\nPrinter has no method: _print_{m}"));
            raise(
                ErrorKind::PrintMethodNotImplementedError,
                format!(
                    "Unsupported by <class '{printer}'>: <class '{}'>{}\nSet the printer option \
                     'strict' to False in order to generate partially printed code.",
                    e.info().path,
                    method.unwrap_or_default()
                ),
            );
        }
        self.need_sets("_not_supported");
        insert(&self.not_supported, e);
        self.empty_printer(e)
    }

    /// `"{} {} {}".format(lhs, op, rhs)`, the `_print_Relational` of most
    /// languages.
    pub(super) fn print_infix_relational(&self, e: &Expr) -> String {
        let (lhs, rhs) = (self.print(e.arg(0)), self.print(e.arg(1)));
        format!("{lhs} {} {rhs}", crate::relational::rel_op(e))
    }

    // ----- assignments -----

    /// `self._print(Assignment(lhs, rhs))`.
    pub(super) fn print_assignment(&self, lhs: &Expr, rhs: &Expr) -> String {
        self.base.nested(|| {
            let looped = || {
                self.flag("contract")
                    && (lhs.has_cls(C::IndexedBase) || rhs.has_cls(C::IndexedBase))
            };
            match self.find_method("Assignment").expect("a method") {
                "CodePrinter._print_Assignment" => {
                    if rhs.is_cls(C::Piecewise) {
                        return self.print_piecewise_assignment(lhs, rhs);
                    }
                    if lhs.is_cls(C::MatrixSymbol) {
                        return self.print_matrix_assignment(lhs, rhs);
                    }
                    if looped() {
                        return self.doprint_loops(rhs, lhs);
                    }
                }
                "JuliaCodePrinter._print_Assignment" | "OctaveCodePrinter._print_Assignment" => {
                    if !self.flag("inline") && rhs.is_cls(C::Piecewise) {
                        return self.print_piecewise_assignment(lhs, rhs);
                    }
                    if looped() {
                        return self.doprint_loops(rhs, lhs);
                    }
                }
                "RustCodePrinter._print_Assignment" => {
                    if looped() {
                        return self.doprint_loops(rhs, lhs);
                    }
                }
                "RCodePrinter._print_Assignment" => {
                    if lhs.is_cls(C::MatrixSymbol) {
                        return self.print_matrix_assignment(lhs, rhs);
                    }
                    if looped() {
                        return self.doprint_loops(rhs, lhs);
                    }
                }
                "MapleCodePrinter._print_Assignment" => {
                    let (lhs, rhs) = (self.print(lhs), self.print(rhs));
                    return format!("{lhs} := {rhs}");
                }
                "ArrayPrinter._print_Assignment" => return self.print_array_assignment(lhs, rhs),
                "NumExprPrinter._print_Assignment" => {
                    // (what the class before it, `CodePrinter`, does)
                    let rhs = super::codegen_nodes::evaluate(rhs);
                    if lhs.is_cls(C::MatrixSymbol) {
                        not_ported("an assignment to a MatrixSymbol for numexpr");
                    }
                    if looped() {
                        return self.doprint_loops(&rhs, lhs);
                    }
                    let (lhs, rhs) = (self.print(lhs), self.print(&rhs));
                    return self.statement(format!("{lhs} = {rhs}"));
                }
                f => not_ported(format!("an assignment with {f}")),
            }
            let (lhs, rhs) = (self.print(lhs), self.print(rhs));
            self.statement(format!("{lhs} = {rhs}"))
        })
    }

    /// `self._print(Piecewise(*((Assignment(lhs, e), c) for e, c in rhs.args)))`.
    fn print_piecewise_assignment(&self, lhs: &Expr, rhs: &Expr) -> String {
        // Assignments of the same thing are equal just when their values
        // are, so that evaluation does the same with the values alone.
        let pairs = rhs
            .args()
            .iter()
            .map(|a| (a.arg(0).clone(), a.arg(1).clone()));
        let new = crate::functions::piecewise::piecewise(pairs.collect());
        if !new.is_cls(C::Piecewise) {
            return self.print_assignment(lhs, &new);
        }
        self.base.nested(|| {
            let f = self.find_method("Piecewise");
            self.print_piecewise_with(f.unwrap_or("emptyPrinter"), &new, Target::AssignTo(lhs))
        })
    }

    /// `_print_Piecewise`, for values or for assignments of them.
    pub(super) fn print_piecewise_with(&self, f: &str, e: &Expr, target: Target<'_>) -> String {
        match f {
            "C89CodePrinter._print_Piecewise"
            | "JavascriptCodePrinter._print_Piecewise"
            | "GLSLPrinter._print_Piecewise" => self.print_c_piecewise(e, target),
            "AbstractPythonCodePrinter._print_Piecewise" => self.print_python_piecewise(e, target),
            "FCodePrinter._print_Piecewise" => self.print_fortran_piecewise(e, target),
            "JuliaCodePrinter._print_Piecewise" => self.print_matlab_piecewise(e, target, true),
            "OctaveCodePrinter._print_Piecewise" => self.print_matlab_piecewise(e, target, false),
            f => not_ported(format!("a Piecewise of assignments with {f}")),
        }
    }

    /// The value of a piece of [`CodePrinter::print_piecewise_with`].
    pub(super) fn print_piece(&self, value: &Expr, target: Target<'_>) -> String {
        match target {
            Target::Expression | Target::Statements => self.print(value),
            Target::AssignTo(lhs) => self.print_assignment(lhs, value),
        }
    }

    /// `self.module_imports`: the modules in order, each with a name.
    pub fn module_imports(&self) -> Vec<(String, String)> {
        let all = self.modules();
        let names = |(m, names): (String, Vec<String>)| {
            let one = move |n| (m.clone(), n);
            names.into_iter().map(one)
        };
        all.into_iter().flat_map(names).collect()
    }

    /// `self._module_format(fqn)` of the Python printers.
    pub(super) fn module_format(&self, fqn: &str) -> String {
        if let Some((module, name)) = fqn.rsplit_once('.') {
            self.use_module(module, name);
        }
        if self.flag("fully_qualified_modules") {
            return fqn.to_string();
        }
        let name = fqn.split(['(', '[']).next().expect("a part");
        name.rsplit('.').next().expect("a part").to_string()
    }
}

impl Derived for CodePrinter {
    fn own_add(&self, e: &Expr, order: &str) -> Option<String> {
        match self.find_method("Add")? {
            "FCodePrinter._print_Add" => raise(
                ErrorKind::TypeError,
                "FCodePrinter._print_Add() got an unexpected keyword argument 'order'",
            ),
            m if m.starts_with("StrPrinter.") => None,
            "RustCodePrinter._print_Add" => {
                let sum = super::rust::with_float_terms(e);
                Some(self.base.print_Add(&sum, Some(order)))
            }
            "GLSLPrinter._print_Add" if self.flag("use_operators") => None,
            m => Some(self.call(m, e)),
        }
    }

    /// The method `Printer._print` finds for a SymPy object.
    fn dispatch(&self, e: &Expr) -> String {
        if self.base.print_level() > 900 {
            raise(
                ErrorKind::RecursionError,
                "maximum recursion depth exceeded",
            );
        }
        if let Some(text) = self.custom_text(&Obj::Expr(e.clone())) {
            return text;
        }
        if self.language() == "Fortran"
            && let Some(text) = self.fcode(e)
        {
            return text;
        }
        if e.python().is_some() {
            let o = crate::parsing::pyrun::nodes::object(e).expect("it stands for one");
            if let Some(v) = printers::own_method(&self.object(), &o, self.me.upgrade()) {
                return printers::as_text(v);
            }
        }
        let names = PRINT_NAMES[e.cls() as usize];
        if self.info.printmethod == "_sympystr" {
            // (`CodePrinter` itself)
            if let Some(text) = crate::vector::sympystr(&self.base, e) {
                return text;
            }
            if e.has_hooks()
                && let Some(text) = crate::parsing::areas::sympystr(&self.base, e)
            {
                return text;
            }
        }
        if e.has_own(self.info.printmethod) {
            if e.is_instance("sympy.physics.biomechanics.curve.CharacteristicCurveFunction") {
                // CharacteristicCurveFunction._print_code
                use crate::functions::{HintValue, Hints};
                let hint = |k: &str| (k.to_string(), HintValue::Bool(false));
                let hints = Hints(vec![hint("deep"), hint("evaluate")]);
                let curve = match e.data() {
                    crate::expr::Data::Class(_) => {
                        crate::parsing::areas::overridden(e, "doit", vec![], &hints)
                            .map(|v| crate::parsing::eval::sympify_expr(&v))
                            .unwrap_or_else(|| not_ported("a curve without its own doit"))
                    }
                    _ => crate::physics::biomechanics::curve::doit(
                        e,
                        false,
                        false,
                        &Hints::default(),
                    ),
                };
                return self
                    .base
                    .parenthesize(&curve, super::precedence::PREC_ATOM, false);
            }
            not_ported(format!("{}.{}", e.class_name(), self.info.printmethod));
        }
        if self.info.name == "CodePrinter"
            && let Some(first) = match e.cls() {
                C::Indexed => Some(e.arg(1)),
                C::IndexedBase | C::Idx => Some(e.arg(0)),
                _ => None,
            }
        {
            // Their _sympystr calls self.doprint, which ends in _format_code.
            self.print(first);
            raise(
                ErrorKind::NotImplementedError,
                "This function must be implemented by subclass of CodePrinter.",
            );
        }
        // An undefined function's own class comes first; it is named by the
        // user but only looked for from `AppliedUndef` on.
        match names.iter().find_map(|n| self.find_method(n)) {
            Some(f) => self.call(f, e),
            None => self.empty_printer(e),
        }
    }

    /// `self._print(o)` for a Python object, in the `_print` call already
    /// counted.
    fn print_py(&self, o: &Obj) -> String {
        if let Some(text) = self.custom_text(o) {
            return text;
        }
        let names: &[&str] = match o {
            Obj::Expr(e) => return self.dispatch(e),
            Obj::Bool(_) => &["bool", "int"],
            Obj::Int(_) => &["int"],
            Obj::Float(_) => &["float"],
            Obj::Str(_) => &["str"],
            Obj::List(_) => &["list"],
            Obj::Tuple(_) => &["tuple"],
            Obj::Dict(_) => &["dict"],
            Obj::Set(_) => &["set"],
            Obj::FrozenSet(_) => &["frozenset"],
            Obj::Other(x) if python_class(x).is_some() => {
                let me = self.me.upgrade();
                return printers::text(&self.object(), x, me, &|o| self.base.print_obj(o))
                    .expect("an object of Python code's class");
            }
            Obj::None => &["NoneType"],
            Obj::UndefFunction(_) | Obj::Class(_) => &["FunctionClass"],
            Obj::Other(_) => not_ported("code printers for sympy.polys objects"),
            Obj::Matrix(_) => not_ported("code printers for matrices"),
        };
        let Some(f) = names.iter().find_map(|n| self.find_method(n)) else {
            // emptyPrinter
            return o.py_str();
        };
        if f.starts_with("StrPrinter.") {
            return self.base.print_builtin(o);
        }
        match (f, o) {
            ("FCodePrinter._print_int", _) => o.py_str(),
            // str(float(expr))
            ("GLSLPrinter._print_int", Obj::Bool(b)) => format!("{}.0", i32::from(*b)),
            ("GLSLPrinter._print_int", Obj::Int(i)) => {
                self.base
                    .print_builtin(&Obj::Float(i.to_f64().unwrap_or_else(|| {
                        crate::error::raise(
                            crate::error::ErrorKind::OverflowError,
                            "int too large to convert to float",
                        )
                    })))
            }
            ("RustCodePrinter._print_bool", Obj::Bool(b)) => b.to_string(),
            ("MapleCodePrinter._print_tuple", Obj::Tuple(v)) => {
                self.base.print_obj(&Obj::List(v.clone()))
            }
            (_, Obj::Tuple(v) | Obj::List(v)) => {
                let items = v.iter().map(|x| match x {
                    Obj::Expr(e) => e.clone(),
                    x => not_ported(format!("printing {x} in a list with {f}")),
                });
                self.call(f, &crate::containers::tuple(items.collect()))
            }
            _ => not_ported(format!("printing with {f}")),
        }
    }
}

/// `if expr.args[-1].cond != True`: the languages without a value for the
/// rest need a default.
pub(super) fn need_default(e: &Expr) {
    let Some(last) = e.args().last() else {
        raise(ErrorKind::IndexError, "tuple index out of range")
    };
    if !last.arg(1).is_cls(C::BooleanTrue) {
        raise(
            ErrorKind::ValueError,
            "All Piecewise expressions must contain an (expr, True) statement to be used as a \
             default condition. Without one, the generated expression may not evaluate to \
             anything under some condition.",
        );
    }
}

/// A Mul split into the factors above and below the fraction line.
#[derive(Default)]
pub(super) struct Fraction {
    /// Items in the numerator.
    pub a: Vec<Expr>,
    /// Items that are in the denominator (if any).
    pub b: Vec<Expr>,
    /// All pows with more than one base element and exp = -1.
    pow_paren: Vec<Expr>,
}

impl Fraction {
    /// Puts `item` in the denominator if it is a power with a negative
    /// rational exponent.
    pub fn take_denominator(&mut self, item: &Expr) -> bool {
        if !(holds(item.is_commutative())
            && item.is_Pow()
            && item.arg(1).is_a(Tag::Rational)
            && holds(item.arg(1).is_negative()))
        {
            return false;
        }
        let (base, exp) = (item.arg(0), item.arg(1));
        if exp.is_cls(C::NegativeOne) {
            if base.args().len() != 1 && base.is_Mul() {
                // To avoid situations like #14160
                self.pow_paren.push(item.clone());
            }
            self.b.push(base.clone());
        } else {
            self.b.push(crate::power::pow_with(base, &neg(exp), false));
        }
        true
    }

    /// `b_str`: the denominators, those that are a product themselves in
    /// parentheses.
    pub fn denominators(&self, print: impl Fn(&Expr) -> String) -> Vec<String> {
        let mut b_str: Vec<String> = self.b.iter().map(print).collect();
        // To parenthesize Pow with exp = -1 and having more than one Symbol
        for item in &self.pow_paren {
            if let Some(i) = self.b.iter().position(|x| x == item.arg(0)) {
                b_str[i] = format!("({})", b_str[i]);
            }
        }
        b_str
    }
}

/// `Assignment._check_args`: what can be assigned to.
pub(super) fn check_assignable(lhs: &Expr, rhs: &Expr) {
    if !(lhs.is_a(Tag::Symbol)
        || matches!(lhs.cls(), C::Indexed | C::MatrixSymbol | C::MatrixElement))
    {
        raise(
            ErrorKind::TypeError,
            format!("Cannot assign to lhs of type {}.", lhs.class_name()),
        );
    }
    super::code_matrices::check_shapes(lhs, rhs);
}

/// `CodePrinter._handle_UnevaluatedExpr`: evaluates every `re(...)` again.
pub(super) fn handle_unevaluated_expr(e: &Expr) -> Expr {
    use crate::basic::Pattern;
    use crate::matching::{ReplaceQuery, ReplaceValue};
    if !e.has_cls(C::Re) {
        return e.clone();
    }
    e.replace(
        &ReplaceQuery::Type(Pattern::Class(C::Re)),
        &ReplaceValue::Args(&|args| {
            let a = &args[0];
            Some(
                if a.is_cls(C::UnevaluatedExpr) && a.arg(0).is_real() == Some(true) {
                    a.clone()
                } else {
                    crate::functions::re(a)
                },
            )
        }),
    )
}

/// `indent_code` of the languages with braces.
fn indent_braces(code: Vec<String>, tab: &str) -> Vec<String> {
    let increase = |l: &str| l.ends_with(['{', '(']) || l.ends_with("{\n") || l.ends_with("(\n");
    let decrease = |l: &str| l.starts_with(['}', ')']);
    indent(code, tab, increase, decrease)
}

/// `indent_code`: every line behind as many `tab`s as blocks are open.
pub(super) fn indent(
    code: Vec<String>,
    tab: &str,
    increase: impl Fn(&str) -> bool,
    decrease: impl Fn(&str) -> bool,
) -> Vec<String> {
    let mut level = 0i64;
    code.iter()
        .map(|line| {
            let line = line.trim_start_matches([' ', '\t']);
            if line.is_empty() || line == "\n" {
                return line.to_string();
            }
            level -= i64::from(decrease(line));
            let out = format!("{}{line}", tab.repeat(level.max(0) as usize));
            level += i64::from(increase(line));
            out
        })
        .collect()
}

/// `expr._imp_(*expr.args)`, where `_imp_` is a `Lambda` of SymPy.
pub(super) fn inlined(e: &Expr) -> Option<Expr> {
    use crate::parsing::{Obj, dispatch, lambdify};
    let imp = e.undef_data().and_then(|u| u.imp)?;
    let f = Obj::Expr(lambdify::as_lambda(&imp.get())?.clone());
    let args = e.args().iter().cloned().map(Obj::Expr);
    match dispatch::call(&f, args.collect(), vec![]) {
        Obj::Expr(v) => Some(v),
        _ => unreachable!("a Lambda gives an expression"),
    }
}
