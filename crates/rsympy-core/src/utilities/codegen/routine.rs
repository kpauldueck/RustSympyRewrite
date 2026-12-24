//! `DataType`, `Variable` and its subclasses, `Result` and `Routine`.

use std::any::Any;
use std::cmp::Ordering;
use std::rc::Rc;

use crate::basic::Pattern;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::matrices::expressions::matrix_symbol;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, py_eq, type_error};
use crate::parsing::ext::PyObject;
use crate::parsing::instance::Inst;

use super::{given, is_a, is_matrix, items, needed, repr_of, shape_of, sympified, text_of};

pub const DATA_TYPE: &str = "sympy.utilities.codegen.DataType";
pub const VARIABLE: &str = "sympy.utilities.codegen.Variable";
pub const INPUT_ARGUMENT: &str = "sympy.utilities.codegen.InputArgument";
pub const OUTPUT_ARGUMENT: &str = "sympy.utilities.codegen.OutputArgument";
pub const INOUT_ARGUMENT: &str = "sympy.utilities.codegen.InOutArgument";
pub const RESULT_BASE: &str = "sympy.utilities.codegen.ResultBase";
pub const RESULT: &str = "sympy.utilities.codegen.Result";
pub const ROUTINE: &str = "sympy.utilities.codegen.Routine";

// ---------------------------------------------------------------------------
// names that contain a hash

/// `Symbol('result_%d' % abs(hash(expr)))` or `MatrixSymbol('out_%s' % ...)`:
/// a name with the hash of an expression in it, which is another one in each
/// run of Python. The object can be used as long as its name does not show.
pub struct HashName {
    /// `result_` or `out_`.
    prefix: &'static str,
    expr: Expr,
}

impl HashName {
    fn symbol(prefix: &'static str, expr: &Expr) -> Obj {
        // (the hash of an Integer is that of the int: itself, but for -1)
        if let Some(i) = expr
            .as_int()
            .and_then(|i| i.as_i64())
            .filter(|i| i.unsigned_abs() < (1 << 61) - 1)
        {
            let hash = if i == -1 { 2 } else { i.unsigned_abs() };
            return Obj::Expr(crate::symbol::symbol(&format!("{prefix}{hash}")));
        }
        let expr = expr.clone();
        Obj::Py(Rc::new(HashName { prefix, expr }))
    }

    pub fn of(o: &Obj) -> Option<&HashName> {
        match o {
            Obj::Py(p) => p.as_any().downcast_ref(),
            _ => None,
        }
    }

    /// The name in the message of an error.
    pub fn in_message(o: &Obj) -> Option<String> {
        HashName::of(o).map(|n| format!("{}<hash of the expression>", n.prefix))
    }

    /// The name is asked for.
    pub fn hidden() -> ! {
        not_ported("a Result named by the hash of its expression")
    }

    /// How `out_123` compares with another text, if that does not hang on
    /// the number.
    fn order(&self, other: &str) -> Ordering {
        let Some(rest) = other.strip_prefix(self.prefix) else {
            return self.prefix.cmp(other);
        };
        match rest.chars().next() {
            None => Ordering::Greater,
            Some(c) if c.is_ascii_digit() => HashName::hidden(),
            Some(c) => '0'.cmp(&c),
        }
    }
}

impl PyObject for HashName {
    fn class(&self) -> &'static str {
        "sympy.core.symbol.Symbol"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        HashName::hidden()
    }

    /// (No symbol of a user has the name.)
    fn eq(&self, other: &Obj) -> bool {
        HashName::of(other).is_some_and(|o| o.prefix == self.prefix && o.expr == self.expr)
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, _: &str) -> Option<Obj> {
        HashName::hidden()
    }
}

/// `list.sort(key=lambda x: str(x.name))`.
pub(crate) fn sort_by_name(v: &mut [Obj]) {
    let name = |o: &Obj| match o {
        Obj::Inst(i) => i.attr("_name"),
        _ => unreachable!("an argument"),
    };
    v.sort_by(|a, b| {
        let (a, b) = (name(a), name(b));
        match (HashName::of(&a), HashName::of(&b)) {
            (None, None) => text_of(&a).cmp(&text_of(&b)),
            (Some(x), None) => x.order(&text_of(&b)),
            (None, Some(y)) => y.order(&text_of(&a)).reverse(),
            (Some(_), Some(_)) if py_eq(&a, &b) => Ordering::Equal,
            _ => HashName::hidden(),
        }
    });
}

// ---------------------------------------------------------------------------
// data types

/// `default_datatypes[name]`.
pub fn default_datatype(name: &str) -> Rc<Inst> {
    let names = match name {
        "int" => ["int", "INTEGER*4", "int", "", "", "i32"],
        "float" => ["double", "REAL*8", "float", "", "", "f64"],
        _ => ["double", "COMPLEX*16", "complex", "", "", "float"],
    };
    let o = Inst::bare(DATA_TYPE);
    set_names(&o, names.map(Obj::str));
    o
}

const NAMES: [&str; 6] = ["cname", "fname", "pyname", "jlname", "octname", "rsname"];

fn set_names(o: &Inst, names: [Obj; 6]) {
    for (k, v) in NAMES.iter().zip(names) {
        o.set(k, v);
    }
}

/// `get_default_datatype(expr, complex_allowed)`. (`COMPLEX_ALLOWED`, what it
/// is if it is not given, is a global that only SymPy's tests change.)
pub fn get_default_datatype(expr: &Obj, complex_allowed: bool) -> Rc<Inst> {
    let last = if complex_allowed { "complex" } else { "float" };
    default_datatype(match expr {
        // (a MatrixSymbol)
        o if HashName::of(o).is_some_and(|h| h.prefix == "out_") => last,
        Obj::Matrix(_) => raise(ErrorKind::AttributeError, "no attribute 'is_integer'"),
        Obj::Expr(e) if e.is_integer() == Some(true) => "int",
        Obj::Expr(e) if e.is_real() == Some(true) => "float",
        Obj::Expr(e) => match e.as_mat() {
            Some(m) => {
                // check all entries
                let mut dt = "int";
                for x in m.flat() {
                    if dt == "int" && x.is_integer() != Some(true) {
                        dt = "float";
                    }
                    if dt == "float" && x.is_real() != Some(true) {
                        dt = last;
                        break;
                    }
                }
                dt
            }
            None => last,
        },
        o => match (o.attr("is_integer").truthy(), complex_allowed) {
            (true, _) => "int",
            _ => not_ported(format!("the data type of {o:?}")),
        },
    })
}

// ---------------------------------------------------------------------------
// variables

/// The optional arguments of the constructors.
#[derive(Default)]
struct Options {
    datatype: Option<Obj>,
    dimensions: Option<Obj>,
    precision: Option<Obj>,
}

/// `Variable.__init__(self, name, datatype, dimensions, precision)`.
fn init_variable(o: &Inst, name: Obj, options: Options) {
    let symbol = match &name {
        Obj::Expr(e) => e.is_a(Tag::Symbol) || e.is_cls(C::MatrixSymbol),
        o => HashName::of(o).is_some(),
    };
    if !symbol {
        type_error("The first argument must be a SymPy symbol.");
    }
    let datatype = match given(options.datatype) {
        None => get_default_datatype(&name, false),
        Some(Obj::Inst(t)) if t.is_instance(DATA_TYPE) => t,
        Some(_) => type_error("The (optional) `datatype' argument must be an instance of DataType"),
    };
    let dimensions = options.dimensions.unwrap_or(Obj::None);
    if !matches!(dimensions, Obj::Tuple(_) | Obj::List(_)) && dimensions.truthy() {
        type_error("The dimensions argument must be a sequence of tuples");
    }
    o.set("_name", name);
    let names = [
        ("C", "cname"),
        ("FORTRAN", "fname"),
        ("JULIA", "jlname"),
        ("OCTAVE", "octname"),
        ("PYTHON", "pyname"),
        ("RUST", "rsname"),
    ];
    let names = names.map(|(k, v)| (Obj::str(k), datatype.attr(v)));
    o.set("_datatype", Obj::dict(names.to_vec()));
    o.set("dimensions", dimensions);
    o.set("precision", options.precision.unwrap_or(Obj::None));
}

/// `ResultBase.__init__(self, expr, result_var)`.
fn init_result_base(o: &Inst, expr: Obj, result_var: Obj) {
    o.set("expr", expr);
    o.set("result_var", result_var);
}

/// `InputArgument(name, dimensions=dimensions)`.
pub(crate) fn input_argument(name: Obj, dimensions: Option<Obj>) -> Obj {
    let o = Inst::bare(INPUT_ARGUMENT);
    let options = Options {
        dimensions,
        ..Options::default()
    };
    init_variable(&o, name, options);
    Obj::Inst(o)
}

/// `InOutArgument.__init__`, or that of `OutputArgument`.
fn init_output(o: &Inst, name: Obj, result_var: Obj, expr: Obj, mut options: Options) {
    if o.is_instance(INOUT_ARGUMENT) && !options.datatype.as_ref().is_some_and(Obj::truthy) {
        options.datatype = Some(Obj::Inst(get_default_datatype(&expr, false)));
    }
    init_variable(o, name, options);
    init_result_base(o, expr, result_var);
}

/// `InOutArgument(symbol, out_arg, expr, dimensions=dims)`, or an
/// `OutputArgument`.
pub(crate) fn output_argument(
    inout: bool,
    symbol: Obj,
    out_arg: Obj,
    expr: Obj,
    dimensions: Obj,
) -> Obj {
    let o = Inst::bare(if inout {
        INOUT_ARGUMENT
    } else {
        OUTPUT_ARGUMENT
    });
    let options = Options {
        dimensions: Some(dimensions),
        ..Options::default()
    };
    init_output(&o, symbol, out_arg, expr, options);
    Obj::Inst(o)
}

/// The `OutputArgument` of a matrix without a name.
pub(crate) fn unnamed_output(expr: &Expr) -> Obj {
    let name = HashName::symbol("out_", expr);
    let dims = dimensions(&Obj::Expr(expr.clone()));
    output_argument(
        false,
        name.clone(),
        name,
        Obj::Expr(expr.clone()),
        Obj::tuple(dims),
    )
}

/// `[(S.Zero, dim - 1) for dim in s.shape]`.
pub(crate) fn dimensions(s: &Obj) -> Vec<Obj> {
    let zero = Obj::Expr(crate::numbers::s::zero());
    let upper = |dim: &Obj| Obj::tuple(vec![zero.clone(), super::plus(dim, -1)]);
    shape_of(s).iter().map(upper).collect()
}

/// `Result.__init__(self, expr, name, result_var, ...)`.
fn init_result(
    o: &Inst,
    expr: Obj,
    name: Option<Obj>,
    result_var: Option<Obj>,
    mut options: Options,
) {
    if !matches!(expr, Obj::Expr(_) | Obj::Matrix(_)) {
        type_error("The first argument must be a SymPy expression.");
    }
    let name = given(name);
    if given(options.datatype.clone()).is_none() {
        // try to infer data type from the expression
        options.datatype = Some(Obj::Inst(get_default_datatype(&expr, false)));
    }
    let name = match name {
        None => HashName::symbol("result_", &sympified(&expr)),
        Some(Obj::Str(s)) if is_matrix(&expr) => {
            let shape = shape_of(&expr);
            let [rows, cols] = &shape[..] else {
                unreachable!("the shape of a matrix")
            };
            let name = crate::symbol::str(&s);
            Obj::Expr(matrix_symbol(&name, &sympified(rows), &sympified(cols)))
        }
        Some(Obj::Str(s)) => Obj::Expr(crate::symbol::symbol(&s)),
        Some(name) => name,
    };
    let result_var = given(result_var).unwrap_or_else(|| name.clone());
    init_variable(o, name, options);
    init_result_base(o, expr, result_var);
}

/// `Result(expr, name=name, result_var=result_var)`.
pub(crate) fn result(expr: &Expr, name: Option<Obj>, result_var: Option<Obj>) -> Obj {
    let o = Inst::bare(RESULT);
    let expr = Obj::Expr(expr.clone());
    init_result(&o, expr, name, result_var, Options::default());
    Obj::Inst(o)
}

/// `var.get_datatype(language)`.
pub fn get_datatype(o: &Obj, language: &str) -> Obj {
    let Obj::Inst(i) = o else {
        raise(ErrorKind::AttributeError, "no attribute 'get_datatype'")
    };
    if !i.is_instance(VARIABLE) {
        i.no_attribute("get_datatype");
    }
    let names = i.attr("_datatype");
    let language = Obj::str(&language.to_uppercase());
    crate::parsing::protocol::dict_get(names.as_dict(), &language).unwrap_or_else(|| {
        let names: Vec<String> = crate::parsing::dispatch::iterate(&names)
            .iter()
            .map(text_of)
            .collect();
        raise(
            ErrorKind::CodeGenError,
            format!("Has datatypes for languages: {}", names.join(", ")),
        )
    })
}

// ---------------------------------------------------------------------------
// routines

/// `s.update(items)`.
pub(crate) fn add_all(s: &mut Vec<Obj>, items: impl IntoIterator<Item = Obj>) {
    for x in items {
        if !holds(s, &x) {
            s.push(x);
        }
    }
}

/// `x in v`.
pub(crate) fn holds(v: &[Obj], x: &Obj) -> bool {
    v.iter().any(|y| py_eq(y, x))
}

/// `expr.free_symbols`.
pub(crate) fn free_symbols(e: &Expr) -> Vec<Obj> {
    e.free_symbols().iter().cloned().map(Obj::Expr).collect()
}

/// `expr.atoms(class)`.
pub(crate) fn atoms(e: &Expr, class: C) -> Vec<Expr> {
    crate::basic::atoms(e, &[Pattern::Class(class)])
        .into_iter()
        .collect()
}

/// `r.expr.free_symbols - r.expr.atoms(Indexed)`.
fn used_symbols(o: &Inst) -> Vec<Obj> {
    let e = match o.attr("expr") {
        e @ (Obj::Expr(_) | Obj::Matrix(_)) => sympified(&e),
        _ => raise(ErrorKind::AttributeError, "no attribute 'free_symbols'"),
    };
    let indexed: Vec<Obj> = atoms(&e, C::Indexed).into_iter().map(Obj::Expr).collect();
    let mut symbols = free_symbols(&e);
    symbols.retain(|x| !holds(&indexed, x));
    symbols
}

/// `Routine(name, arguments, results, local_vars, global_vars)`.
pub fn routine(
    name: Obj,
    arguments: Obj,
    results: Obj,
    local_vars: Obj,
    global_vars: Obj,
) -> Rc<Inst> {
    let o = Inst::bare(ROUTINE);
    init_routine(&o, name, arguments, results, local_vars, global_vars);
    o
}

fn init_routine(
    o: &Inst,
    name: Obj,
    arguments: Obj,
    results: Obj,
    local_vars: Obj,
    global_vars: Obj,
) {
    let all = |o: &Obj| match o {
        Obj::Set(v) | Obj::FrozenSet(v) => v.to_vec(),
        o => crate::parsing::dispatch::iterate(o),
    };
    // extract all input symbols and all symbols appearing in an expression
    let (mut input_symbols, mut symbols) = (Vec::new(), Vec::new());
    for arg in all(&arguments) {
        match &arg {
            Obj::Inst(i) if i.is_instance(OUTPUT_ARGUMENT) => {
                add_all(&mut symbols, used_symbols(i));
            }
            Obj::Inst(i) if i.is_instance(INPUT_ARGUMENT) => input_symbols.push(i.attr("_name")),
            Obj::Inst(i) if i.is_instance(INOUT_ARGUMENT) => {
                input_symbols.push(i.attr("_name"));
                add_all(&mut symbols, used_symbols(i));
            }
            _ => raise(ErrorKind::ValueError, "Unknown Routine argument"),
        }
    }
    for r in all(&results) {
        match &r {
            Obj::Inst(i) if i.is_instance(RESULT) => add_all(&mut symbols, used_symbols(i)),
            _ => raise(ErrorKind::ValueError, "Unknown Routine result"),
        }
    }
    let mut local_symbols = Vec::new();
    for r in all(&local_vars) {
        match &r {
            Obj::Inst(i) if i.is_instance(RESULT) => {
                add_all(&mut symbols, used_symbols(i));
                local_symbols.push(i.attr("_name"));
            }
            _ => local_symbols.push(r),
        }
    }
    let label = |s: Obj| match &s {
        Obj::Expr(e) if e.is_cls(C::Idx) => Obj::Expr(e.arg(0).clone()),
        _ => s,
    };
    // Check that all symbols in the expressions are covered by
    // InputArguments/InOutArguments
    let globals = all(&global_vars);
    let covered = |s: &Obj| {
        [&input_symbols, &local_symbols, &globals]
            .iter()
            .any(|v| holds(v, s))
    };
    let missing: Vec<Obj> = symbols
        .into_iter()
        .map(label)
        .filter(|s| !covered(s))
        .collect();
    if !missing.is_empty() {
        let names: Vec<String> = missing.iter().map(text_of).collect();
        raise(
            ErrorKind::ValueError,
            format!(
                "Symbols needed for output are not in input {}",
                names.join(", ")
            ),
        );
    }
    o.set("name", name);
    o.set("arguments", arguments);
    o.set("results", results);
    o.set("local_vars", local_vars);
    o.set("global_vars", global_vars);
}

/// `routine.variables`, a set.
pub(crate) fn variables(r: &Inst) -> Vec<Obj> {
    let mut v = Vec::new();
    add_all(&mut v, items(r, "local_vars"));
    let attr = |o: &Obj, name: &str| o.attr(name);
    add_all(
        &mut v,
        items(r, "arguments").iter().map(|a| attr(a, "name")),
    );
    add_all(
        &mut v,
        items(r, "results").iter().map(|a| attr(a, "result_var")),
    );
    v
}

/// `routine.result_variables`.
pub(crate) fn result_variables(r: &Inst) -> Vec<Obj> {
    let mut args = items(r, "arguments");
    args.retain(|a| is_a(a, OUTPUT_ARGUMENT) || is_a(a, INOUT_ARGUMENT));
    args.extend(items(r, "results"));
    args
}

// ---------------------------------------------------------------------------
// the evaluator's side

pub(crate) fn property(owner: &str, name: &str, o: &Rc<Inst>) -> Option<Obj> {
    Some(match (owner, name) {
        (VARIABLE, "name") => o.attr("_name"),
        (ROUTINE, "variables") => Obj::Set(Rc::new(variables(o))),
        (ROUTINE, "result_variables") => Obj::list(result_variables(o)),
        _ => return None,
    })
}

pub(crate) fn method(owner: &str, name: &str, o: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        init(owner, o, args)?;
        return Some(Obj::None);
    }
    match name {
        "get_datatype" => {
            let [language] = args.bind(["language"], 1);
            let Obj::Str(language) = needed(language) else {
                raise(ErrorKind::AttributeError, "no attribute 'upper'")
            };
            Some(get_datatype(&Obj::Inst(o.clone()), &language))
        }
        // `__repr__ = __str__`
        "__str__" | "__repr__" => {
            args.bind([], 0);
            let shown: &[&str] = match owner {
                "Routine" => &["name", "arguments", "results", "local_vars", "global_vars"],
                "Variable" => &["_name"],
                "ResultBase" => &["expr", "result_var"],
                "OutputArgument" => &["_name", "result_var", "expr"],
                "InOutArgument" => &["_name", "expr", "result_var"],
                "Result" => &["expr", "_name", "result_var"],
                _ => return None,
            };
            let shown: Vec<String> = shown.iter().map(|a| repr_of(&o.attr(a))).collect();
            let text = format!("{}({})", o.class_name(), shown.join(", "));
            Some(Obj::str(&text))
        }
        _ => None,
    }
}

fn init(owner: &str, o: &Rc<Inst>, args: &mut Args) -> Option<()> {
    match owner {
        "Routine" => {
            let names = ["name", "arguments", "results", "local_vars", "global_vars"];
            let [name, arguments, results, local_vars, global_vars] =
                args.bind(names, 5).map(needed);
            init_routine(o, name, arguments, results, local_vars, global_vars);
        }
        "DataType" => set_names(o, args.bind(NAMES, 6).map(needed)),
        "Variable" => {
            let names = ["name", "datatype", "dimensions", "precision"];
            let [name, datatype, dimensions, precision] = args.bind(names, 1);
            let options = Options {
                datatype,
                dimensions,
                precision,
            };
            init_variable(o, needed(name), options);
        }
        "ResultBase" => {
            let [expr, result_var] = args.bind(["expr", "result_var"], 2).map(needed);
            init_result_base(o, expr, result_var);
        }
        "OutputArgument" | "InOutArgument" => {
            let names = [
                "name",
                "result_var",
                "expr",
                "datatype",
                "dimensions",
                "precision",
            ];
            let [name, result_var, expr, datatype, dimensions, precision] = args.bind(names, 3);
            let options = Options {
                datatype,
                dimensions,
                precision,
            };
            init_output(o, needed(name), needed(result_var), needed(expr), options);
        }
        "Result" => {
            let names = [
                "expr",
                "name",
                "result_var",
                "datatype",
                "dimensions",
                "precision",
            ];
            let [expr, name, result_var, datatype, dimensions, precision] = args.bind(names, 1);
            let options = Options {
                datatype,
                dimensions,
                precision,
            };
            init_result(o, needed(expr), name, result_var, options);
        }
        _ => return None,
    }
    Some(())
}
