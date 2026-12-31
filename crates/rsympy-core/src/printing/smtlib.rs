//! `sympy.printing.smtlib`: `SMTLibPrinter` and `smtlib_code`.

use rsympy_num::InOrder;
use std::rc::Rc;

use rsympy_mpf as mlib;

use super::str::format_of;
use super::str_of;
use crate::assumptions;
use crate::basic::{Pattern, atoms};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::names::print_names;
use crate::numbers::s;
use crate::parsing::eval::{Args, basic_class, py_eq, sympify_strict};
use crate::parsing::instance::Instance;
use crate::parsing::namespace::{NsKind, builtin};
use crate::parsing::protocol::ObjectArea;
use crate::parsing::routes::{class_named, class_of};
use crate::parsing::{Obj, dispatch};

/// The printer, as an object of Python code's class gets it.
const PRINTER: &str = "sympy.printing.smtlib.SMTLibPrinter";

/// `SMTLibPrinter._s_expr`, for the methods `_smtlib` of Python code.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: PRINTER,
    method,
    ..ObjectArea::NONE
};

fn method(_owner: &str, name: &str, obj: &Rc<Instance>, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "__init__" => {
            let [settings, symbols] = args.bind(["settings", "symbol_table"], 0);
            let settings = table_of(&settings).unwrap_or_default();
            let setting = |name: &str| get(&settings, &Obj::str(name)).cloned();
            let options = Options {
                auto_assert: true,
                auto_declare: true,
                precision: match setting("precision") {
                    Some(Obj::Int(p)) => p.as_i64(),
                    None | Some(Obj::None) => None,
                    Some(o) => not_ported(format!("the precision {o:?}")),
                },
                symbol_table: None,
                known_types: setting("known_types"),
                known_constants: setting("known_constants"),
                known_functions: setting("known_functions"),
                prefix: vec![],
                suffix: vec![],
                log_warn: None,
            };
            let p = SmtLibPrinter::new(&options, table_of(&symbols).unwrap_or_default());
            let Obj::Inst(p) = p.object() else {
                unreachable!("an object of the class")
            };
            for (k, v) in p.attributes() {
                obj.set(&k, v);
            }
            Obj::None
        }
        "doprint" | "_print" => {
            let [e] = args.bind(["expr"], 1);
            Obj::str(&SmtLibPrinter::of_object(obj).print_object(&e.expect("required")))
        }
        "emptyPrinter" => {
            args.bind(["expr"], 1);
            raise(
                ErrorKind::NotImplementedError,
                "Cannot convert this to SMT.",
            )
        }
        "_s_expr" => {
            let [op, items] = args.bind(["op", "args"], 2);
            let p = SmtLibPrinter::of_object(obj);
            let items = dispatch::iterate(&items.expect("required"));
            let items: Vec<String> = items.iter().map(|x| p.print_object(x)).collect();
            Obj::str(&s_expr(&name_in(&op.expect("required")), &items))
        }
        _ => return None,
    })
}

/// One of the expressions of `smtlib_code`, which can be of a class of
/// Python code.
struct Given {
    whole: Obj,
    /// The expression itself, or those that the object is made of.
    parts: Vec<Expr>,
}

impl Given {
    fn new(whole: &Obj) -> Given {
        fn add(parts: &mut Vec<Expr>, o: &Obj) {
            match o {
                Obj::Expr(e) => parts.push(e.clone()),
                o => {
                    let args = crate::parsing::eval::getattr(o, "args");
                    dispatch::iterate(&args).iter().for_each(|x| add(parts, x));
                }
            }
        }
        let mut parts = Vec::new();
        add(&mut parts, whole);
        let whole = whole.clone();
        Given { whole, parts }
    }

    /// The expression, if it is one of SymPy's own classes.
    fn expr(&self) -> Option<&Expr> {
        match &self.whole {
            Obj::Expr(e) => Some(e),
            _ => None,
        }
    }

    /// `e.atoms(*types)`.
    fn atoms(&self, types: &[Pattern]) -> Vec<Expr> {
        if self.expr().is_some_and(|e| e.permutation().is_some()) {
            raise(
                ErrorKind::TypeError,
                "Permutation.atoms() takes 1 positional argument but 3 were given",
            );
        }
        let mut all: Vec<Expr> = Vec::new();
        for x in self.parts.iter().flat_map(|e| atoms(e, types)) {
            if !all.contains(&x) {
                all.push(x);
            }
        }
        all
    }

    /// `e.free_symbols`.
    fn free_symbols(&self) -> Vec<Expr> {
        match self.expr() {
            Some(e) => e.free_symbols().into_iter().collect(),
            None => {
                let symbols = crate::parsing::eval::getattr(&self.whole, "free_symbols");
                let symbols = dispatch::iterate(&symbols);
                symbols.iter().map(sympify_strict).collect()
            }
        }
    }
}

/// The default `known_functions` of a class, and of an instance of a class of
/// predicates.
fn known_function(cls: C) -> Option<&'static str> {
    Some(match cls {
        C::Add => "+",
        C::Mul => "*",
        C::Equality => "=",
        C::LessThan => "<=",
        C::GreaterThan => ">=",
        C::StrictLessThan => "<",
        C::StrictGreaterThan => ">",
        C::Exp => "exp",
        C::Log => "log",
        C::Abs => "abs",
        C::Sin => "sin",
        C::Cos => "cos",
        C::Tan => "tan",
        C::Asin => "arcsin",
        C::Acos => "arccos",
        C::Atan => "arctan",
        C::Atan2 => "arctan2",
        C::Sinh => "sinh",
        C::Cosh => "cosh",
        C::Tanh => "tanh",
        C::Min => "min",
        C::Max => "max",
        C::Pow => "pow",
        C::And => "and",
        C::Or => "or",
        C::Xor => "xor",
        C::Not => "not",
        C::ITE => "ite",
        C::Implies => "=>",
        C::EqualityPredicate => "=",
        C::LessThanPredicate => "<=",
        C::GreaterThanPredicate => ">=",
        C::StrictLessThanPredicate => "<",
        C::StrictGreaterThanPredicate => ">",
        _ => return None,
    })
}

/// `self._is_legal_name(s)`.
fn is_legal_name(s: &str) -> bool {
    s.chars().next().is_some_and(|c| !c.is_numeric())
        && s.chars().all(|c| c.is_alphanumeric() || c == '_')
}

fn assertion(holds: bool) {
    if !holds {
        raise(ErrorKind::AssertionError, "");
    }
}

/// `self._s_expr(op, args)`, with the args printed.
fn s_expr(op: &str, args: &[String]) -> String {
    format!("({op} {})", args.join(" "))
}

/// The class of `Q.eq`, `Q.lt`, ...: the default table has its instance only.
fn is_relation(cls: C) -> bool {
    matches!(
        cls,
        C::EqualityPredicate
            | C::LessThanPredicate
            | C::GreaterThanPredicate
            | C::StrictLessThanPredicate
            | C::StrictGreaterThanPredicate
    )
}

/// A `dict` that the caller gives, or that `smtlib_code` fills.
type Table = Vec<(Obj, Obj)>;

fn get<'a>(table: &'a Table, key: &Obj) -> Option<&'a Obj> {
    table.iter().find(|(k, _)| py_eq(k, key)).map(|(_, v)| v)
}

/// `table[key]`.
fn item<'a>(table: &'a Table, key: &Obj) -> &'a Obj {
    get(table, key).unwrap_or_else(|| raise(ErrorKind::KeyError, format!("{key:?}")))
}

/// The items of an argument that is a `dict`; none of what is false.
fn table_of(o: &Option<Obj>) -> Option<Table> {
    match o.as_ref().filter(|o| o.truthy())? {
        Obj::Dict(d) => Some(d.borrow().to_vec()),
        o => not_ported(format!("smtlib_code with {o:?} for a dict")),
    }
}

/// A name that a table gives.
fn name_in(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        o => not_ported(format!("{o:?} for a name in SMT")),
    }
}

/// The types `bool`, `int` and `float`.
fn python_type(name: &str) -> Obj {
    Obj::Entry(builtin(name).expect("a type of Python"))
}

/// An `SMTLibPrinter`.
struct SmtLibPrinter {
    precision: Option<i64>,
    known_types: Table,
    known_constants: Table,
    /// `None`: the default ones.
    known_functions: Option<Table>,
    symbol_table: Table,
}

#[allow(non_snake_case)]
impl SmtLibPrinter {
    /// `SMTLibPrinter(settings, symbol_table)`.
    fn new(options: &Options, symbol_table: Table) -> SmtLibPrinter {
        let types = [("bool", "Bool"), ("int", "Int"), ("float", "Real")];
        let types = types.map(|(t, name)| (python_type(t), Obj::str(name)));
        let p = SmtLibPrinter {
            precision: options.precision.filter(|p| *p != 0),
            known_types: table_of(&options.known_types).unwrap_or(types.to_vec()),
            known_constants: table_of(&options.known_constants).unwrap_or_default(),
            known_functions: table_of(&options.known_functions),
            symbol_table,
        };
        for (_, name) in p.known_types.iter().chain(&p.known_constants) {
            assertion(is_legal_name(&name_in(name)));
        }
        p
    }

    /// The printer that [`SmtLibPrinter::object`] made an object of.
    fn of_object(o: &Instance) -> SmtLibPrinter {
        let table = |name| match o.get(name) {
            Obj::Dict(d) => Some(d.borrow().to_vec()),
            _ => None,
        };
        SmtLibPrinter {
            precision: match o.get("precision") {
                Obj::Int(p) => p.as_i64(),
                _ => None,
            },
            known_types: table("_known_types").unwrap_or_default(),
            known_constants: table("_known_constants").unwrap_or_default(),
            known_functions: table("known_functions"),
            symbol_table: table("symbol_table").unwrap_or_default(),
        }
    }

    /// `self` for Python code.
    fn object(&self) -> Obj {
        let table = |t: &Table| Obj::dict(t.clone());
        let optional = |o: Option<Obj>| o.unwrap_or(Obj::None);
        let attributes = vec![
            (
                "precision",
                optional(self.precision.map(|p| Obj::Int(p.into()))),
            ),
            ("_known_types", table(&self.known_types)),
            ("_known_constants", table(&self.known_constants)),
            (
                "known_functions",
                optional(self.known_functions.as_ref().map(table)),
            ),
            ("symbol_table", table(&self.symbol_table)),
        ];
        Obj::Inst(Instance::new(PRINTER, Obj::None, attributes))
    }

    /// `self._known_functions.get(key)`.
    fn known(&self, key: &Obj) -> Option<String> {
        match (&self.known_functions, key) {
            (Some(table), key) => get(table, key).map(name_in),
            (None, Obj::Entry(e)) => basic_class(e)
                .filter(|c| !is_relation(*c))
                .and_then(known_function)
                .map(str::to_string),
            (None, Obj::Expr(e)) if e.is_a(Tag::Predicate) => {
                known_function(e.cls()).map(str::to_string)
            }
            (None, _) => None,
        }
    }

    /// `self._known_functions[cls]`.
    fn name_of(&self, cls: C) -> String {
        self.known(&class_named(cls))
            .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("{cls:?}")))
    }

    /// `type(e) in self._known_functions`.
    fn knows_class(&self, e: &Expr) -> bool {
        self.known(&class_of(e)).is_some()
    }

    /// `self._print(e)`.
    fn print(&self, e: &Expr) -> String {
        for name in print_names(e.cls()).iter() {
            return match name {
                "Function" | "Relational" | "BooleanFunction" | "Expr" => self.print_Function(e),
                "Unequality" => self.print_Unequality(e),
                "Piecewise" => self.print_Piecewise(e.args()),
                "Interval" => self.print_Interval(e),
                "AppliedPredicate" => self.print_AppliedPredicate(e),
                "AppliedBinaryRelation" => self.print_AppliedBinaryRelation(e),
                "BooleanTrue" => "true".to_string(),
                "BooleanFalse" => "false".to_string(),
                "Float" => self.print_Float(e),
                "Rational" => s_expr("/", &[e.p().to_string(), e.q().to_string()]),
                "Integer" => e.p().to_string(),
                "Symbol" => {
                    let name = e.name().expect("a symbol");
                    assertion(is_legal_name(name));
                    name.to_string()
                }
                "NumberSymbol" => self.print_NumberSymbol(e),
                "Exp1" => match self.known(&class_named(C::Exp)) {
                    // self._print_Function(exp(1, evaluate=False))
                    Some(op) => s_expr(&op, &["1".to_string()]),
                    None => self.print_NumberSymbol(e),
                },
                _ => continue,
            };
        }
        self.empty(&str_of(e), e.class_name())
    }

    /// `self.emptyPrinter(expr)`.
    fn empty(&self, repr: &str, class: &str) -> ! {
        raise(
            ErrorKind::NotImplementedError,
            format!("Cannot convert `{repr}` of type `{class}` to SMT."),
        )
    }

    /// `e if isinstance(e, str) else self.doprint(e)`.
    fn print_object(&self, o: &Obj) -> String {
        match o {
            Obj::Str(s) => s.to_string(),
            Obj::Expr(e) => self.print(e),
            // _print_int, also of a bool; _print_float
            Obj::Bool(_) | Obj::Int(_) => format!("{o:?}"),
            Obj::Float(_) => self.print(&sympify_strict(o)),
            Obj::List(_) | Obj::Tuple(_) | Obj::Dict(_) | Obj::None => {
                self.empty(&format!("{o:?}"), "object")
            }
            // (`printmethod`)
            o if crate::parsing::pyrun::is_basic_object(o) && has_smtlib(o) => {
                name_in(&dispatch::method(o, "_smtlib", vec![self.object()], vec![]))
            }
            o => not_ported(format!("{o:?} with the expressions of smtlib_code")),
        }
    }

    fn print_all(&self, v: &[Expr]) -> Vec<String> {
        v.iter().map(|x| self.print(x)).collect()
    }

    fn print_Function(&self, e: &Expr) -> String {
        let itself = Obj::Expr(e.clone());
        let known = || self.known(&itself).or_else(|| self.known(&class_of(e)));
        let op = match known() {
            Some(op) => op,
            None if e.is_cls(C::AppliedUndef) => e.class_name().to_string(),
            None => {
                if e.is_cls(C::AppliedBinaryRelation)
                    && let Some(op) = self.known(&Obj::Expr(e.arg(0).clone()))
                {
                    return s_expr(&op, &self.print_all(&e.args()[1..]));
                }
                raise(ErrorKind::KeyError, str_of(e))
            }
        };
        s_expr(&op, &self.print_all(e.args()))
    }

    fn print_Unequality(&self, e: &Expr) -> String {
        // (an Unequality that is made here may be true or false; its args are
        // the empty tuple)
        if self.knows_class(e) {
            return self.print_Function(e);
        }
        let (eq, not) = (self.name_of(C::Equality), self.name_of(C::Not));
        s_expr(&not, &[s_expr(&eq, &self.print_all(e.args()))])
    }

    fn print_AppliedPredicate(&self, e: &Expr) -> String {
        let relation = match e.arg(0).cls() {
            C::PositivePredicate => C::StrictGreaterThanPredicate,
            C::NegativePredicate => C::StrictLessThanPredicate,
            C::ZeroPredicate => C::EqualityPredicate,
            C::NonPositivePredicate => C::LessThanPredicate,
            C::NonNegativePredicate => C::GreaterThanPredicate,
            C::NonZeroPredicate => C::UnequalityPredicate,
            _ => raise(
                ErrorKind::ValueError,
                format!("Predicate (`{}`) is not handled.", str_of(e)),
            ),
        };
        let relation = assumptions::relation(relation, e.arg(1), &s::zero());
        self.print_AppliedBinaryRelation(&relation)
    }

    fn print_AppliedBinaryRelation(&self, e: &Expr) -> String {
        if e.arg(0).is_cls(C::UnequalityPredicate) {
            self.print_Unequality(&crate::relational::unequality(e.arg(1), e.arg(2)))
        } else {
            self.print_Function(e)
        }
    }

    fn print_NumberSymbol(&self, e: &Expr) -> String {
        match get(&self.known_constants, &Obj::Expr(e.clone())) {
            Some(name) => name_in(name),
            None => self.print_Float(&crate::evalf::evalf(e, self.precision.unwrap_or(15))),
        }
    }

    /// `_print_UndefinedFunction` of the class of `f`.
    fn print_class(&self, f: &Expr) -> String {
        let name = f.class_name();
        assertion(is_legal_name(name));
        name.to_string()
    }

    fn print_Piecewise(&self, pieces: &[Expr]) -> String {
        let (first, rest) = pieces.split_first().expect("a Piecewise has pieces");
        let (e, c) = (first.arg(0), first.arg(1));
        if rest.is_empty() {
            assertion(c.is_cls(C::BooleanTrue));
            return self.print(e);
        }
        let ite = self.name_of(C::ITE);
        let rest = self.print_Piecewise(rest);
        s_expr(&ite, &[self.print(c), self.print(e), rest])
    }

    fn print_Interval(&self, e: &Expr) -> String {
        if e.is_cls(C::Reals) {
            return String::new();
        }
        let (start, end) = (e.arg(0), e.arg(1));
        let (a, b) = (start.is_infinite(), end.is_infinite());
        if a == Some(true) && b == Some(true) {
            String::new()
        } else if a != b {
            raise(
                ErrorKind::ValueError,
                format!(
                    "One-sided intervals (`{}`) are not supported in SMT.",
                    str_of(e)
                ),
            )
        } else {
            format!("[{}, {}]", format_of(start), format_of(end))
        }
    }

    fn print_Float(&self, e: &Expr) -> String {
        let Some((m, prec)) = e.as_float() else {
            // x._prec
            raise(ErrorKind::AttributeError, "no attribute '_prec'")
        };
        let s = mlib::to_str(m, mlib::prec_to_dps(prec), true, None, None, false);
        match s.split_once('e') {
            Some((mant, exp)) => {
                let exp = exp.strip_prefix('+').unwrap_or(exp);
                let (mul, pow) = (self.name_of(C::Mul), self.name_of(C::Pow));
                format!("({mul} {mant} ({pow} 10 {exp}))")
            }
            None if s == "+inf" || s == "-inf" => raise(
                ErrorKind::ValueError,
                "Infinite values are not supported in SMT.",
            ),
            None => s,
        }
    }
}

/// Whether the class of the object has a method for this printer.
fn has_smtlib(o: &Obj) -> bool {
    crate::parsing::printers::python_class(o)
        .is_some_and(|c| crate::parsing::pyrun::own_attribute(&c, "_smtlib").is_some())
}

/// `type_signature.__args__`.
fn signature(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Inst(i) if i.path() == CALLABLE => i.args(),
        o => raise(
            ErrorKind::AttributeError,
            format!("{o:?} has no attribute '__args__'"),
        ),
    }
}

/// `typing.Callable[[...], result]`: its `__args__` are those of the object.
pub(crate) const CALLABLE: &str = "typing.Callable";

/// `safe_update({s}, inf)`.
fn update(table: &mut Table, s: &Expr, inf: &Obj) {
    let key = Obj::Expr(s.clone());
    match get(table, &key) {
        None => table.push((key, inf.clone())),
        Some(old) if py_eq(old, inf) => {}
        Some(old) => raise(
            ErrorKind::TypeError,
            format!(
                "Could not infer type of `{}`. Apparently both `{old:?}` and `{inf:?}`?",
                format_of(s)
            ),
        ),
    }
}

/// `_auto_infer_smtlib_types(*exprs, symbol_table=symbol_table)`.
fn infer_types(exprs: &[Given], mut table: Table) -> Table {
    let [bool, int, float] = ["bool", "int", "float"].map(python_type);
    let all = |p: Pattern| {
        let found = exprs.iter().map(|e| e.atoms(std::slice::from_ref(&p)));
        found.flatten().collect::<Vec<Expr>>()
    };
    let symbols = all(Pattern::Tag(Tag::Symbol));
    // EXPLICIT TYPES
    for e in exprs
        .iter()
        .filter_map(Given::expr)
        .filter(|e| e.is_Symbol())
    {
        update(&mut table, e, &bool);
    }
    for f in all(Pattern::Tag(Tag::BooleanFunction)) {
        for s in f.args().iter().filter(|s| s.is_Symbol()) {
            update(&mut table, s, &bool);
        }
    }
    // The params of the functions of the table.
    let functions = all(Pattern::Tag(Tag::Function));
    for t in [&bool, &int] {
        let mut found = Vec::new();
        for f in &functions {
            let Some(of) = get(&table, &class_of(f)) else {
                continue;
            };
            for (s, param) in f.args().iter().zip(signature(of)) {
                if s.is_Symbol() && py_eq(&param, t) {
                    found.push(s.clone());
                }
            }
        }
        found.iter().for_each(|s| update(&mut table, s, t));
    }
    for s in symbols.iter().filter(|s| s.is_integer() == Some(true)) {
        update(&mut table, s, &int);
    }
    for s in &symbols {
        if s.is_real() == Some(true) && s.is_integer() != Some(true) {
            update(&mut table, s, &float);
        }
    }

    // EQUALITY RELATION RULE
    let mut groups: Vec<Vec<Expr>> = exprs
        .iter()
        .map(|e| e.atoms(&[Pattern::Class(C::Equality)]))
        .collect();
    let sides = |groups: &[Vec<Expr>], i: usize| {
        let pairs = groups
            .iter()
            .flatten()
            .map(move |r| (r.arg(i).clone(), r.arg(1 - i).clone()));
        pairs.filter(|p| p.0.is_Symbol()).collect::<Vec<_>>()
    };
    let with = |lhs: &[(Expr, Expr)], rhs: &[(Expr, Expr)]| {
        let mut table = table.clone();
        for (infer, reltd) in lhs.iter().chain(rhs) {
            let find = |e: &Expr| get(&table, &Obj::Expr(e.clone())).cloned();
            let result = |f: &Expr| {
                let of = f.is_Function().then(|| get(&table, &class_of(f)))??;
                signature(of).pop()
            };
            let inference = find(infer)
                .or_else(|| find(reltd))
                .or_else(|| result(reltd))
                .or_else(|| {
                    if reltd.is_Boolean() {
                        Some(bool.clone())
                    } else if reltd.is_integer() == Some(true) || reltd.is_Integer() {
                        Some(int.clone())
                    } else {
                        (reltd.is_real() == Some(true)).then(|| float.clone())
                    }
                });
            if let Some(t) = inference {
                update(&mut table, infer, &t);
            }
        }
        table
    };
    let result = with(&sides(&groups, 0), &sides(&groups, 1));
    let most = groups.iter().map(Vec::len).max().unwrap_or(0);
    if most > 1 {
        // The equalities of one expression are in a set.
        groups.iter_mut().for_each(|g| g.reverse());
        let other = with(&sides(&groups, 0), &sides(&groups, 1));
        let same = |(k, v): &(Obj, Obj)| get(&other, k).is_some_and(|o| py_eq(o, v));
        if most > 2 || other.len() != result.len() || !result.iter().all(same) {
            not_ported("types inferred from equalities: Python's set order");
        }
    }
    result
}

/// The keyword arguments of `smtlib_code`; `None` where nothing is given.
pub struct Options {
    pub auto_assert: bool,
    pub auto_declare: bool,
    pub precision: Option<i64>,
    pub symbol_table: Option<Obj>,
    pub known_types: Option<Obj>,
    pub known_constants: Option<Obj>,
    pub known_functions: Option<Obj>,
    pub prefix: Vec<Obj>,
    pub suffix: Vec<Obj>,
    pub log_warn: Option<Obj>,
}

impl Options {
    /// `log_warn(message)`.
    fn warn(&self, message: String) {
        if let Some(f) = self.log_warn.as_ref().filter(|f| f.truthy()) {
            dispatch::call(f, vec![Obj::str(&message)], vec![]);
        }
    }
}

/// The later of the items with the same name takes the place of the earlier
/// one; which one that is depends on the order of a set.
fn by_name(items: Vec<(String, Expr)>, same: impl Fn(&Expr, &Expr) -> bool) -> Vec<Expr> {
    let mut out: Vec<(String, Expr)> = Vec::new();
    for (name, e) in items {
        match out.iter().find(|(n, _)| *n == name) {
            None => out.push((name, e)),
            Some((_, old)) if same(old, &e) => {}
            Some(_) => not_ported("two objects with the same name: Python's set order"),
        }
    }
    out.into_iter().map(|(_, e)| e).collect()
}

/// `_auto_declare_smtlib(sym, p, log_warn)`.
fn declare(sym: &Expr, p: &SmtLibPrinter, options: &Options) -> Option<String> {
    let known = |t: &Obj| name_in(item(&p.known_types, t));
    if sym.is_Symbol() {
        let t = item(&p.symbol_table, &Obj::Expr(sym.clone()));
        assertion(matches!(t, Obj::Entry(e) if e.kind == NsKind::Type));
        Some(s_expr("declare-const", &[p.print(sym), known(t)]))
    } else if sym.is_Function() {
        let types = signature(item(&p.symbol_table, &class_of(sym)));
        let types: Vec<String> = types.iter().map(known).collect();
        let (result, params) = types.split_last().expect("a type of the result");
        let params = format!("({})", params.join(" "));
        let name = p.print_class(sym);
        Some(s_expr("declare-fun", &[name, params, result.clone()]))
    } else {
        options.warn(format!(
            "Non-Symbol/Function `{}` will not be declared.",
            format_of(sym)
        ));
        None
    }
}

/// `_auto_assert_smtlib(e, p, log_warn)`: the text of `e`, or `None` if it is
/// no assertion.
fn assert(e: &Given, p: &SmtLibPrinter, options: &Options) -> Option<String> {
    let Some(e) = e.expr() else {
        let boolean = dispatch::object("sympy.logic.boolalg.Boolean", true);
        if crate::parsing::pyrun::isinstance(&e.whole, &boolean) != Some(true) {
            not_ported("an object of Python code's class that is no Boolean, in SMT");
        }
        return Some(s_expr("assert", &[p.print_object(&e.whole)]));
    };
    let is_bool = |t: &Obj| py_eq(t, &python_type("bool"));
    if e.is_a(Tag::Boolean)
        || get(&p.symbol_table, &Obj::Expr(e.clone())).is_some_and(is_bool)
        || e.is_Function()
            && get(&p.symbol_table, &class_of(e))
                .is_some_and(|t| signature(t).last().is_some_and(is_bool))
    {
        return Some(s_expr("assert", &[p.print(e)]));
    }
    options.warn(format!(
        "Non-Boolean expression `{}` will not be asserted. Converting to SMTLib verbatim.",
        format_of(e)
    ));
    None
}

/// `smtlib_code(expr, **options)` for the expressions of a list (or for one).
pub fn smtlib_code(exprs: &[Obj], options: &Options) -> String {
    let exprs: Vec<Given> = exprs.iter().map(Given::new).collect();
    let exprs = &*exprs;
    let table = table_of(&options.symbol_table).unwrap_or_default();
    let mut p = SmtLibPrinter::new(options, infer_types(exprs, table));

    // [FALLBACK RULES]
    for e in exprs {
        for x in e.atoms(&[Pattern::Tag(Tag::Symbol), Pattern::Tag(Tag::Function)]) {
            let key = Obj::Expr(x.clone());
            if x.is_Symbol()
                && get(&p.known_constants, &key).is_none()
                && get(&p.symbol_table, &key).is_none()
            {
                let x = format_of(&x);
                options.warn(format!(
                    "Could not infer type of `{x}`. Defaulting to float."
                ));
                p.symbol_table.push((key, python_type("float")));
            } else if x.is_Function()
                && !p.knows_class(&x)
                && get(&p.symbol_table, &class_of(&x)).is_none()
                && !x.is_Piecewise()
            {
                raise(
                    ErrorKind::TypeError,
                    format!(
                        "Unknown type of undefined function `{}`. Must be mapped to ``str`` in \
                         known_functions or mapped to ``Callable[..]`` in symbol_table.",
                        format_of(&x)
                    ),
                );
            }
        }
    }

    let mut declarations = Vec::new();
    if options.auto_declare {
        let mut constants = Vec::new();
        let mut functions = Vec::new();
        for e in exprs {
            for s in e.free_symbols() {
                if get(&p.known_constants, &Obj::Expr(s.clone())).is_none() {
                    if s.is_cls(C::BaseVector) {
                        raise(ErrorKind::AttributeError, "no attribute 'name'");
                    }
                    let name = s.name().map_or_else(|| format_of(&s), str::to_string);
                    constants.push((name, s));
                }
            }
            for f in e.atoms(&[Pattern::Tag(Tag::Function)]) {
                if p.knows_class(&f) || f.is_Piecewise() {
                    continue;
                }
                if !f.is_cls(C::AppliedUndef) {
                    raise(ErrorKind::AttributeError, "no attribute 'name'");
                }
                functions.push((f.class_name().to_string(), f));
            }
        }
        let constants = by_name(constants, |a, b| a == b);
        let functions = by_name(functions, |a, b| a.undef_data() == b.undef_data());
        for s in constants.iter().chain(&functions) {
            declarations.extend(declare(s, &p, options));
        }
    }

    let mut asserted = vec![None; exprs.len()];
    if options.auto_assert {
        for (e, text) in exprs.iter().zip(&mut asserted) {
            *text = assert(e, &p, options);
        }
    }

    let mut out: Vec<String> = options.prefix.iter().map(|o| p.print_object(o)).collect();
    declarations.in_order();
    out.append(&mut declarations);
    for (e, text) in exprs.iter().zip(asserted) {
        out.push(text.unwrap_or_else(|| p.print_object(&e.whole)));
    }
    out.extend(options.suffix.iter().map(|o| p.print_object(o)));
    out.join("\n")
}
