//! `CodeGen` and its subclasses, which turn expressions into `Routine`s and
//! write those as text.

use rsympy_num::InOrder;
use std::rc::Rc;

use crate::containers::tuple;
use crate::error::{ErrorKind, SympyError, catch, catch_kind, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::dispatch::{self, iterate};
use crate::parsing::eval::{Args, py_eq, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::stringio::StringIO;
use crate::parsing::{Obj, pyrepr};

use super::routine::{
    INOUT_ARGUMENT, INPUT_ARGUMENT, OUTPUT_ARGUMENT, RESULT, RESULT_BASE, add_all, atoms,
    dimensions, free_symbols, get_datatype, get_default_datatype, holds, input_argument,
    output_argument, result, result_variables, sort_by_name, unnamed_output, variables,
};
use super::{
    class_text, formatted, given, is_a, is_matrix, items, needed, plus, printers, repr_of,
    shape_of, string, sympified, text_of,
};

/// The SymPy version in the headers.
const SYMPY_VERSION: &str = "1.14.0";

fn error(m: impl Into<String>) -> ! {
    raise(ErrorKind::CodeGenError, m)
}

/// The classes of generators.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Language {
    /// `CodeGen` itself.
    None,
    C,
    Fortran,
    Julia,
    Octave,
    Rust,
}

fn path(class: &str) -> String {
    format!("sympy.utilities.codegen.{class}")
}

fn language(g: &Inst) -> Language {
    let is = |class: &str| g.is_instance(&path(class));
    match () {
        () if is("CCodeGen") => Language::C,
        () if is("FCodeGen") => Language::Fortran,
        () if is("JuliaCodeGen") => Language::Julia,
        () if is("OctaveCodeGen") => Language::Octave,
        () if is("RustCodeGen") => Language::Rust,
        () if is("CodeGen") => Language::None,
        () => not_ported(format!("{} as a CodeGen", g.class_name())),
    }
}

/// `self.printer`.
fn printer(g: &Inst) -> Rc<Inst> {
    match g.attr("printer") {
        Obj::Inst(p) => p,
        _ => raise(ErrorKind::AttributeError, "no attribute '_settings'"),
    }
}

// ---------------------------------------------------------------------------
// making generators

/// `CodeGen.__init__(self, project, cse)`.
fn init_base(g: &Inst, project: Option<Obj>, cse: Option<Obj>) {
    g.set("project", project.unwrap_or_else(|| Obj::str("project")));
    g.set("cse", cse.unwrap_or(Obj::Bool(false)));
}

/// `printer or cls()`.
fn init_printer(g: &Inst, given: Option<Obj>) {
    let printer = match given {
        Some(p) if !matches!(p, Obj::None) && p.truthy() => printers::from_given(p),
        _ => {
            let path = match language(g) {
                Language::C => match class_text(g, "standard").to_lowercase().as_str() {
                    "c89" => "sympy.printing.c.C89CodePrinter",
                    _ => "sympy.printing.c.C99CodePrinter",
                },
                Language::Fortran => "sympy.printing.fortran.FCodePrinter",
                Language::Julia => "sympy.printing.julia.JuliaCodePrinter",
                Language::Octave => "sympy.printing.octave.OctaveCodePrinter",
                _ => "sympy.printing.rust.RustCodePrinter",
            };
            Obj::Inst(printers::default(path))
        }
    };
    g.set("printer", printer);
}

/// `get_code_generator(language, project, standard, printer)`.
pub fn get_code_generator(
    language: &Obj,
    project: Obj,
    standard: Option<Obj>,
    printer: Option<Obj>,
) -> Rc<Inst> {
    let lower = |o: &Obj| match o {
        Obj::Str(s) => s.to_lowercase(),
        _ => raise(ErrorKind::AttributeError, "no attribute 'lower'"),
    };
    let mut name = lower(language).to_uppercase();
    if matches!(language, Obj::Str(l) if &**l == "C")
        && let Some(standard) = standard
    {
        match lower(&standard).as_str() {
            "c89" => name = "C89".to_string(),
            "c99" => name = "C99".to_string(),
            _ => {}
        }
    }
    let class = match name.as_str() {
        "C" => "CCodeGen",
        "C89" => "C89CodeGen",
        "C99" => "C99CodeGen",
        "F95" => "FCodeGen",
        "JULIA" => "JuliaCodeGen",
        "OCTAVE" => "OctaveCodeGen",
        "RUST" => "RustCodeGen",
        _ => raise(
            ErrorKind::ValueError,
            format!("Language '{}' is not supported.", text_of(language)),
        ),
    };
    code_gen(class, project, printer)
}

/// `cls(project, printer)`.
pub fn code_gen(class: &str, project: Obj, printer: Option<Obj>) -> Rc<Inst> {
    let g = Inst::bare(&path(class));
    init_base(&g, Some(project), None);
    init_printer(&g, printer);
    if language(&g) == Language::C {
        init_statements(&g, None);
    }
    g
}

fn init_statements(g: &Inst, given: Option<Obj>) {
    let default = || Obj::list(vec![Obj::str("#include <math.h>")]);
    let statements = super::given(given).unwrap_or_else(default);
    g.set("preprocessor_statements", statements);
}

fn init(owner: &str, g: &Inst, args: &mut Args) -> Option<()> {
    match owner {
        "CodeGen" => {
            let [project, cse] = args.bind(["project", "cse"], 0);
            init_base(g, project, cse);
        }
        "CCodeGen" => {
            let names = ["project", "printer", "preprocessor_statements", "cse"];
            let [project, printer, statements, cse] = args.bind(names, 0);
            init_base(g, project, cse);
            init_printer(g, printer);
            init_statements(g, statements);
        }
        "FCodeGen" | "JuliaCodeGen" | "OctaveCodeGen" | "RustCodeGen" => {
            let [project, printer] = args.bind(["project", "printer"], 0);
            init_base(g, project, None);
            init_printer(g, printer);
        }
        _ => return None,
    }
    Some(())
}

// ---------------------------------------------------------------------------
// routines

/// `is_sequence(expr) and not isinstance(expr, (MatrixBase, MatrixExpr))`:
/// the items.
fn sequence(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::List(_) | Obj::Tuple(_) => Some(iterate(o)),
        Obj::Expr(e) if e.is_cls(C::Tuple) => Some(iterate(o)),
        Obj::Expr(e) if e.class_name().contains("NDimArray") || e.is_cls(C::Range) => {
            not_ported(format!("a routine of the items of a {}", e.class_name()))
        }
        Obj::Expr(_) | Obj::Matrix(_) | Obj::Int(_) | Obj::Float(_) | Obj::Str(_) => None,
        o => not_ported(format!("a routine of {o:?}")),
    }
}

/// `Tuple(*expr)`, or `Tuple(expr)` for a single one.
fn expressions(expr: &Obj) -> Vec<Expr> {
    match sequence(expr) {
        None => vec![sympified(expr)],
        Some(v) if v.is_empty() => raise(ErrorKind::ValueError, "No expression given"),
        Some(v) => v.iter().map(sympified).collect(),
    }
}

/// `symbols.remove(symbol)`.
fn remove(symbols: &mut Vec<Obj>, symbol: &Obj) {
    match symbols.iter().position(|x| py_eq(x, symbol)) {
        Some(at) => drop(symbols.remove(at)),
        None => raise(ErrorKind::KeyError, text_of(symbol)),
    }
}

/// `sorted(symbols, key=str)` for a set.
fn by_text(v: Vec<Obj>) -> Vec<Obj> {
    let mut v: Vec<(String, Obj)> = v.into_iter().map(|x| (text_of(&x), x)).collect();
    v.in_order_by(|a, b| a.0.cmp(&b.0));
    if v.windows(2).any(|w| w[0].0 == w[1].0) {
        crate::error::needs_set_order("two symbols of one name: Python's set order");
    }
    v.into_iter().map(|x| x.1).collect()
}

/// The items of an iterable, or of nothing.
fn listed(o: Option<&Obj>) -> Vec<Obj> {
    match o {
        None => vec![],
        Some(Obj::Set(v) | Obj::FrozenSet(v)) => v.to_vec(),
        Some(o) => iterate(o),
    }
}

/// `{i.label for i in e.atoms(Idx)}`.
fn index_labels(e: &Expr) -> Vec<Obj> {
    let mut labels = Vec::new();
    let of = atoms(e, C::Idx);
    add_all(&mut labels, of.iter().map(|i| Obj::Expr(i.arg(0).clone())));
    labels
}

/// The symbols that should be arguments: an index gives those of its range
/// (which the Rust generator leaves alone), an array is known by its label.
fn argument_symbols(
    free: Vec<Obj>,
    local: &[Obj],
    globals: &[Obj],
    language: Language,
) -> Vec<Obj> {
    let mut symbols = Vec::new();
    for x in free {
        if holds(local, &x) || holds(globals, &x) {
            continue;
        }
        let Obj::Expr(e) = &x else {
            unreachable!("a free symbol")
        };
        if e.is_cls(C::Indexed) {
            continue;
        }
        if e.is_cls(C::Idx) && language != Language::Rust {
            let Some(range) = e.args().get(1) else {
                raise(ErrorKind::IndexError, "tuple index out of range");
            };
            add_all(&mut symbols, free_symbols(range));
        } else {
            add_all(&mut symbols, [x]);
        }
    }
    symbols
}

/// What `cse` makes of the expressions: the common ones as `(symbol, expr)`,
/// and the simplified ones.
fn common_expressions(expr: &Obj) -> (Vec<(Obj, Obj)>, Vec<Obj>) {
    let cse = |e: Obj| {
        let f = dispatch::object("sympy.simplify.cse_main.cse", false);
        let out = iterate(&dispatch::call(&f, vec![e], vec![]));
        let common = iterate(&out[0]).iter().map(iterate).collect::<Vec<_>>();
        let common = common
            .into_iter()
            .map(|pair| (pair[0].clone(), pair[1].clone()));
        (common.collect::<Vec<_>>(), iterate(&out[1]))
    };
    let equality = |lhs: &Expr, rhs: Obj| {
        let f = dispatch::object("sympy.core.relational.Equality", true);
        dispatch::call(&f, vec![Obj::Expr(lhs.clone()), rhs], vec![])
    };
    let Some(v) = sequence(expr) else {
        return match expr {
            Obj::Expr(e) if e.is_cls(C::Equality) => {
                let (common, simplified) = cse(Obj::Expr(e.arg(1).clone()));
                (common, vec![equality(e.arg(0), simplified[0].clone())])
            }
            e => cse(e.clone()),
        };
    };
    if v.is_empty() {
        raise(ErrorKind::ValueError, "No expression given");
    }
    let sides = v.iter().map(|e| match e {
        Obj::Expr(e) if e.is_cls(C::Equality) => (e.arg(0).clone(), Obj::Expr(e.arg(1).clone())),
        Obj::Expr(_) => error("Lists of expressions must all be Equalities."),
        _ => raise(ErrorKind::AttributeError, "no attribute 'is_Equality'"),
    });
    // create a list of right hand sides and simplify them
    let (lhs, rhs): (Vec<Expr>, Vec<Obj>) = sides.unzip();
    let (common, simplified) = cse(Obj::list(rhs));
    // pack the simplified expressions back up with their left hand sides
    let packed = lhs.iter().zip(simplified).map(|(l, r)| equality(l, r));
    (common, packed.collect())
}

/// `self.routine(name, expr, argument_sequence, global_vars)`.
pub fn routine(
    g: &Inst,
    name: Obj,
    expr: &Obj,
    argument_sequence: Option<&Obj>,
    global_vars: Option<&Obj>,
) -> Rc<Inst> {
    match try_routine(g, name, expr, argument_sequence, global_vars) {
        Ok(r) => r,
        Err(missing) => missing_arguments(&missing),
    }
}

/// The `CodeGenArgumentListError` of these arguments.
pub(crate) fn missing_arguments(missing: &[Rc<Inst>]) -> ! {
    let name = |m: &Rc<Inst>| text_of(&m.attr("_name"));
    let names: Vec<String> = missing.iter().map(name).collect();
    raise(
        ErrorKind::CodeGenArgumentListError,
        format!("Argument list didn't specify: {} ", names.join(", ")),
    )
}

/// The same, or the `missing_args` of the `CodeGenArgumentListError`.
pub fn try_routine(
    g: &Inst,
    name: Obj,
    expr: &Obj,
    argument_sequence: Option<&Obj>,
    global_vars: Option<&Obj>,
) -> Result<Rc<Inst>, Vec<Rc<Inst>>> {
    match language(g) {
        Language::None | Language::C | Language::Fortran => {
            base_routine(g, name, expr, argument_sequence, global_vars)
        }
        language => returning_routine(language, name, expr, argument_sequence, global_vars),
    }
}

/// `CodeGen.routine`: one return value, and outputs that are arguments.
fn base_routine(
    g: &Inst,
    name: Obj,
    expr: &Obj,
    argument_sequence: Option<&Obj>,
    global_vars: Option<&Obj>,
) -> Result<Rc<Inst>, Vec<Rc<Inst>>> {
    let cse = g.attr("cse").truthy();
    let mut common = Vec::new();
    let expressions = if cse {
        let (c, simplified) = common_expressions(expr);
        common = c;
        simplified.iter().map(sympified).collect()
    } else {
        expressions(expr)
    };
    let local_expressions = tuple(common.iter().map(|(_, b)| sympified(b)).collect::<Vec<_>>());
    let all = tuple(expressions.clone());
    let (local_vars, local_symbols) = if cse {
        if !index_labels(&all).is_empty() {
            error("CSE and Indexed expressions do not play well together yet");
        }
        let results = common
            .iter()
            .map(|(a, b)| result(&sympified(b), Some(a.clone()), None));
        let results = Obj::list(results.collect());
        (results, common.iter().map(|(a, _)| a.clone()).collect())
    } else {
        // local variables for indexed expressions
        let labels = index_labels(&all);
        (Obj::set(labels.clone()), labels)
    };
    // global variables
    let mut globals = Vec::new();
    add_all(&mut globals, listed(global_vars));
    // symbols that should be arguments
    let mut free = free_symbols(&all);
    add_all(&mut free, free_symbols(&local_expressions));
    let mut symbols = argument_symbols(free, &local_symbols, &globals, language(g));

    // Decide whether to use output argument or return value
    let mut return_val = Vec::new();
    let mut output_args = Vec::new();
    for e in &expressions {
        if e.is_cls(C::Equality) {
            let (out_arg, e) = (e.arg(0), e.arg(1));
            let (symbol, dims) = if out_arg.is_cls(C::Indexed) {
                let dims = dimensions(&Obj::Expr(out_arg.clone()));
                (out_arg.arg(0).arg(0).clone(), Obj::tuple(dims))
            } else if out_arg.is_a(Tag::Symbol) {
                (out_arg.clone(), Obj::list(vec![]))
            } else if out_arg.is_cls(C::MatrixSymbol) {
                let dims = dimensions(&Obj::Expr(out_arg.clone()));
                (out_arg.clone(), Obj::tuple(dims))
            } else {
                error("Only Indexed, Symbol, or MatrixSymbol can define output arguments.")
            };
            let inout = e.has(&symbol);
            let symbol = Obj::Expr(symbol);
            let out_arg = Obj::Expr(out_arg.clone());
            output_args.push(output_argument(
                inout,
                symbol.clone(),
                out_arg,
                Obj::Expr(e.clone()),
                dims,
            ));
            // remove duplicate arguments when they are not local variables
            // (with cse these are Results, which equal no symbol)
            if cse || !holds(&local_symbols, &symbol) {
                remove(&mut symbols, &symbol);
            }
        } else if e.is_cls(C::ImmutableDenseMatrix) || e.is_cls(C::MatrixSlice) {
            // Create a "dummy" MatrixSymbol to use as the Output arg
            output_args.push(unnamed_output(e));
        } else {
            return_val.push(result(e, None, None));
        }
    }

    // setup input argument list
    let either = tuple(vec![all, local_expressions]);
    let (arrays, matrices) = (atoms(&either, C::Indexed), atoms(&either, C::MatrixSymbol));
    let array_dimensions = |symbol: &Obj| {
        let Obj::Expr(s) = symbol else {
            unreachable!("a symbol")
        };
        if matrices.contains(s) {
            return Some(dimensions(symbol));
        }
        let of = arrays.iter().filter(|a| a.arg(0).arg(0) == s);
        // (which of them is the last one depends on Python's hashes)
        let mut found: Vec<Result<Vec<Obj>, SympyError>> = of
            .map(|a| catch(|| dimensions(&Obj::Expr(a.clone()))))
            .collect();
        let last = found.pop()?;
        let same = |x: &Result<Vec<Obj>, SympyError>| match (x, &last) {
            (Ok(x), Ok(y)) => py_eq(&Obj::list(x.clone()), &Obj::list(y.clone())),
            (Err(x), Err(y)) => x.kind == y.kind,
            _ => false,
        };
        if !found.iter().all(same) {
            not_ported("an array with two shapes: Python's set order");
        }
        Some(last.unwrap_or_else(|e| reraise(e)))
    };
    let mut arg_list = Vec::new();
    for symbol in by_text(symbols) {
        let dims = array_dimensions(&symbol).map(Obj::list);
        arg_list.push(input_argument(symbol, dims));
    }
    sort_by_name(&mut output_args);
    arg_list.extend(output_args);
    let arg_list = in_sequence(arg_list, argument_sequence, true)?;
    Ok(super::routine::routine(
        name,
        Obj::list(arg_list),
        Obj::list(return_val),
        local_vars,
        Obj::set(globals),
    ))
}

/// The `routine` methods for Julia, Octave and Rust: every expression is a
/// return value.
fn returning_routine(
    language: Language,
    name: Obj,
    expr: &Obj,
    argument_sequence: Option<&Obj>,
    global_vars: Option<&Obj>,
) -> Result<Rc<Inst>, Vec<Rc<Inst>>> {
    let expressions = expressions(expr);
    let all = tuple(expressions.clone());
    let local_vars = index_labels(&all);
    let mut globals = Vec::new();
    add_all(&mut globals, listed(global_vars));
    // symbols that should be arguments
    let mut symbols = argument_symbols(free_symbols(&all), &local_vars, &globals, language);

    let mut return_vals = Vec::new();
    let mut output_args = Vec::new();
    for (i, e) in expressions.iter().enumerate() {
        if !e.is_cls(C::Equality) {
            // we have no name for this output
            let name = Obj::str(&format!("out{}", i + 1));
            return_vals.push(result(e, Some(name), None));
            continue;
        }
        let (out_arg, e) = (e.arg(0), e.arg(1));
        let mut symbol = out_arg.clone();
        let out = Obj::Expr(out_arg.clone());
        if out_arg.is_cls(C::Indexed) {
            symbol = out_arg.arg(0).arg(0).clone();
            if language != Language::Octave {
                let one = Obj::Expr(crate::numbers::s::one());
                let dims = shape_of(&out);
                let dims = dims
                    .iter()
                    .map(|d| Obj::tuple(vec![one.clone(), d.clone()]));
                output_args.push(output_argument(
                    true,
                    Obj::Expr(symbol.clone()),
                    out.clone(),
                    Obj::Expr(e.clone()),
                    Obj::tuple(dims.collect()),
                ));
            }
        } else if !out_arg.is_a(Tag::Symbol) && !out_arg.is_cls(C::MatrixSymbol) {
            error("Only Indexed, Symbol, or MatrixSymbol can define output arguments.");
        }
        let pure = !e.has(&symbol);
        let symbol = Obj::Expr(symbol);
        return_vals.push(result(e, Some(symbol.clone()), Some(out)));
        if pure {
            // this is a pure output: remove from the symbols list, so
            // it doesn't become an input.
            remove(&mut symbols, &symbol);
        }
    }
    // setup input argument list
    sort_by_name(&mut output_args);
    let mut arg_list = output_args;
    let inputs = by_text(symbols);
    arg_list.extend(inputs.into_iter().map(|s| input_argument(s, None)));
    let arg_list = in_sequence(arg_list, argument_sequence, false)?;
    Ok(super::routine::routine(
        name,
        Obj::list(arg_list),
        Obj::list(return_vals),
        Obj::set(local_vars),
        Obj::set(globals),
    ))
}

/// The arguments in the order of `argument_sequence`, with those that no
/// expression has; `dims`: whether these get the dimensions of a
/// `MatrixSymbol`. Or else those that the sequence misses.
fn in_sequence(
    arg_list: Vec<Obj>,
    argument_sequence: Option<&Obj>,
    dims: bool,
) -> Result<Vec<Obj>, Vec<Rc<Inst>>> {
    let Some(sequence) = argument_sequence else {
        return Ok(arg_list);
    };
    // if the user has supplied IndexedBase instances, we'll accept that
    let label = |arg: Obj| match &arg {
        Obj::Expr(e) if e.is_cls(C::IndexedBase) => Obj::Expr(e.arg(0).clone()),
        _ => arg,
    };
    let sequence: Vec<Obj> = listed(Some(sequence)).into_iter().map(label).collect();
    let name = |x: &Obj| x.attr("name");
    let missing: Vec<Rc<Inst>> = arg_list
        .iter()
        .filter(|x| !holds(&sequence, &name(x)))
        .filter_map(|x| x.as_inst().cloned())
        .collect();
    if !missing.is_empty() {
        return Err(missing);
    }
    // create redundant arguments to produce the requested sequence
    let find = |symbol: Obj| {
        if let Some(a) = arg_list.iter().rfind(|a| py_eq(&name(a), &symbol)) {
            return a.clone();
        }
        let matrix = matches!(&symbol, Obj::Expr(e) if e.is_cls(C::MatrixSymbol));
        let dims = (dims && matrix).then(|| Obj::list(dimensions(&symbol)));
        input_argument(symbol, dims)
    };
    Ok(sequence.into_iter().map(find).collect())
}

// ---------------------------------------------------------------------------
// printing

/// `[name for name in ...]`, joined.
fn joined(v: impl Iterator<Item = String>) -> String {
    v.collect::<Vec<_>>().join(", ")
}

/// `self._get_symbol(s)`: how the language writes it.
fn get_symbol(g: &Inst, s: &Obj) -> String {
    let p = printer(g);
    let text = match printers::doprint(&p, s, &Obj::None) {
        Obj::Tuple(v) if !printers::setting(&p, "human").truthy() => {
            if v[0].truthy() || v[1].truthy() {
                raise(ErrorKind::ValueError, "Failed to print");
            }
            string(&v[2])
        }
        o => string(&o),
    };
    pyrepr::strip(&text).to_string()
}

/// What `doprint` gives with `human=False`.
struct Printed {
    /// `sorted(constants, key=str)`, as texts, and the constants.
    constants: Vec<(Obj, String)>,
    /// `sorted(not_supported, key=str)`.
    not_supported: Vec<Expr>,
    code: String,
}

/// `self._printer_method_with_settings('doprint', settings, expr,
/// assign_to=assign_to)`.
fn doprint(g: &Inst, settings: &[(&str, Obj)], expr: &Obj, assign_to: &Obj) -> Printed {
    let p = printer(g);
    let out = printers::with_settings(&p, settings, || printers::doprint(&p, expr, assign_to));
    let Obj::Tuple(v) = out else {
        unreachable!("human=False")
    };
    let (Obj::Set(constants), Obj::Set(not_supported)) = (&v[0], &v[1]) else {
        unreachable!("two sets")
    };
    // (the printer has sorted them)
    let constant = |o: &Obj| match o {
        Obj::Tuple(v) => (v[0].clone(), string(&v[1])),
        _ => unreachable!("(name, value)"),
    };
    Printed {
        constants: constants.iter().map(constant).collect(),
        not_supported: not_supported.iter().map(sympified).collect(),
        code: string(&v[2]),
    }
}

fn no() -> Obj {
    Obj::Bool(false)
}

/// The name that an object the language does not know is declared with.
fn unsupported_name(e: &Expr) -> String {
    match e.is_a(Tag::Function) {
        true => e.class_name().to_string(),
        false => text_of(&Obj::Expr(e.clone())),
    }
}

/// `line.center(width)`.
fn center(line: &str, width: usize) -> String {
    let pad = width.saturating_sub(line.chars().count());
    let left = pad / 2 + (pad & width & 1);
    format!("{}{line}{}", " ".repeat(left), " ".repeat(pad - left))
}

/// `textwrap.wrap(text, width=60, break_long_words=False)`.
fn wrap(text: &str) -> Vec<String> {
    const WIDTH: usize = 60;
    if text.contains('-') {
        not_ported("wrapping names with hyphens");
    }
    // words and the white space between them
    let mut chunks: Vec<String> = Vec::new();
    for c in text.chars() {
        let c = if c.is_ascii_whitespace() { ' ' } else { c };
        match chunks.last_mut() {
            Some(last) if last.starts_with(' ') == (c == ' ') => last.push(c),
            _ => chunks.push(c.to_string()),
        }
    }
    let mut lines: Vec<String> = Vec::new();
    let mut chunks = chunks.into_iter().peekable();
    while chunks.peek().is_some() {
        if !lines.is_empty() {
            chunks.next_if(|c| c.starts_with(' '));
        }
        let mut line = String::new();
        while let Some(c) =
            chunks.next_if(|c| line.is_empty() || line.chars().count() + c.chars().count() <= WIDTH)
        {
            line.push_str(&c);
        }
        let line = line.trim_end_matches(' ');
        if !line.is_empty() {
            lines.push(line.to_string());
        }
    }
    lines
}

// ---------------------------------------------------------------------------
// the parts of a file

/// `_get_header()`.
fn get_header(g: &Inst) -> Vec<String> {
    let text = format!(
        "Code generated with SymPy {SYMPY_VERSION}\n\nSee http://www.sympy.org/ for more \
         information.\n\nThis file is part of '{}'\n",
        text_of(&g.attr("project"))
    );
    let lines = crate::printing::stringpict::splitlines(&text);
    let stars = "*".repeat(78);
    let boxed = |start: &str| -> Vec<String> {
        let line = |l: &&str| format!("{start}{}*\n", center(l, 76));
        lines.iter().map(line).collect()
    };
    let comment = |mark: &str| -> Vec<String> {
        let line = |l: &&str| match l.is_empty() {
            true => format!("{mark}\n"),
            false => format!("{mark}   {l}\n"),
        };
        lines.iter().map(line).collect()
    };
    let (first, mut middle, last) = match language(g) {
        Language::None => g.no_attribute("_get_header"),
        Language::C => (
            format!("/{stars}\n"),
            boxed(" *"),
            Some(format!(" {stars}/\n")),
        ),
        Language::Fortran => (
            format!("!{stars}\n"),
            boxed("!*"),
            Some(format!("!{stars}\n")),
        ),
        Language::Julia => (String::new(), comment("#"), None),
        Language::Octave => (String::new(), comment("%"), None),
        Language::Rust => {
            let line = |l: &&str| {
                let line = format!(" *{}", center(l, 76));
                format!("{}\n", line.trim_end_matches(pyrepr::isspace))
            };
            let middle = lines.iter().map(line).collect();
            ("/*\n".to_string(), middle, Some(" */\n".to_string()))
        }
    };
    if !first.is_empty() {
        middle.insert(0, first);
    }
    middle.extend(last);
    middle
}

/// `_preprocessor_statements(prefix)`.
fn preprocessor_statements(g: &Inst, prefix: &Obj) -> Vec<String> {
    match language(g) {
        Language::C => {
            let prefix = string(prefix);
            let base = prefix.rsplit('/').next().expect("one part");
            let given = items(g, "preprocessor_statements");
            let given = given.iter().map(|l| format!("{}\n", text_of(l)));
            std::iter::once(format!("#include \"{base}.h\"\n"))
                .chain(given)
                .collect()
        }
        Language::None => g.no_attribute("_preprocessor_statements"),
        _ => vec![],
    }
}

/// `get_prototype(routine)` of C and Rust.
pub(crate) fn prototype(g: &Inst, r: &Inst) -> String {
    let c = match language(g) {
        Language::C => true,
        Language::Rust => false,
        _ => g.no_attribute("get_prototype"),
    };
    let results = items(r, "results");
    if c && results.len() > 1 {
        error("C only supports a single or no return value.");
    }
    let of = if c { "C" } else { "Rust" };
    let types: Vec<String> = results
        .iter()
        .map(|x| text_of(&get_datatype(x, of)))
        .collect();
    let argument = |arg: &Obj| {
        let name = printers::doprint(&printer(g), &arg.attr("name"), &Obj::None);
        let pointer = arg.attr("dimensions").truthy() || is_a(arg, RESULT_BASE);
        let name = match pointer {
            true => format!("*{}", formatted(&name)),
            false => match name {
                Obj::Str(s) => s.to_string(),
                name => repr_of(&name),
            },
        };
        let t = text_of(&get_datatype(arg, of));
        match c {
            true => format!("{t} {name}"),
            false => format!("{name}: {t}"),
        }
    };
    let arguments = joined(items(r, "arguments").iter().map(argument));
    let call = format!("{}({arguments})", text_of(&r.attr("name")));
    match (c, &types[..]) {
        (true, []) => format!("void {call}"),
        (true, _) => format!("{} {call}", types[0]),
        (false, []) => format!("fn {call}"),
        (false, [t]) => format!("fn {call} -> {t}"),
        (false, _) => format!("fn {call} -> ({})", types.join(", ")),
    }
}

/// The printed names of the arguments, with commas.
fn argument_names(g: &Inst, r: &Inst) -> String {
    let name = |a: &Obj| get_symbol(g, &a.attr("name"));
    joined(items(r, "arguments").iter().map(name))
}

/// The printed names of the results.
fn result_names(g: &Inst, r: &Inst) -> Vec<String> {
    let name = |x: &Obj| match is_a(x, RESULT) {
        // Note: name not result_var; want `y` not `y[i]` for Indexed
        true => get_symbol(g, &x.attr("name")),
        false => error("unexpected object in Routine results"),
    };
    items(r, "results").iter().map(name).collect()
}

/// `_get_routine_opening(routine)`.
fn get_routine_opening(g: &Inst, r: &Inst) -> Vec<String> {
    let name = || text_of(&r.attr("name"));
    match language(g) {
        Language::None => g.no_attribute("_get_routine_opening"),
        Language::C | Language::Rust => vec![format!("{} {{\n", prototype(g, r))],
        Language::Fortran => {
            let results = items(r, "results");
            let start = match &results[..] {
                [] => "subroutine".to_string(),
                [x] => format!("{} function", string(&get_datatype(x, "fortran"))),
                _ => error("Fortran only supports a single or no return value."),
            };
            // Fortran 95 requires all lines be less than 132 characters, so
            // wrap this line before appending.
            let call = wrap(&format!("{}({})\n", name(), argument_names(g, r)));
            vec![
                format!("{start} {}\n", call.join(" &\n")),
                "implicit none\n".to_string(),
            ]
        }
        Language::Julia => {
            if items(r, "arguments")
                .iter()
                .any(|a| is_a(a, OUTPUT_ARGUMENT))
            {
                error("Julia: invalid argument of type OutputArgument");
            }
            vec![format!("function {}({})\n", name(), argument_names(g, r))]
        }
        Language::Octave => {
            for a in items(r, "arguments") {
                if is_a(&a, OUTPUT_ARGUMENT) || is_a(&a, INOUT_ARGUMENT) {
                    error("Octave: invalid argument");
                }
            }
            let outs = result_names(g, r);
            let outs = match outs.len() {
                0 | 1 => outs.concat(),
                _ => format!("[{}]", outs.join(", ")),
            };
            let args = argument_names(g, r);
            vec![format!("function {outs} = {}({args})\n", name())]
        }
    }
}

/// `_declare_arguments(routine)`.
fn declare_arguments(g: &Inst, r: &Inst) -> Vec<String> {
    match language(g) {
        Language::None => g.no_attribute("_declare_arguments"),
        Language::Fortran => {}
        // arguments are declared in prototype
        _ => return vec![],
    }
    let (mut scalars, mut arrays) = (Vec::new(), Vec::new());
    for a in items(r, "arguments") {
        let intent = match () {
            () if is_a(&a, INPUT_ARGUMENT) => "in",
            () if is_a(&a, INOUT_ARGUMENT) => "inout",
            () if is_a(&a, OUTPUT_ARGUMENT) => "out",
            () => error("Unknown Argument type"),
        };
        let info = format!(
            "{}, intent({intent})",
            text_of(&get_datatype(&a, "fortran"))
        );
        let name = a.attr("name");
        let dims = a.attr("dimensions");
        if !dims.truthy() {
            scalars.push(format!("{info} :: {}\n", get_symbol(g, &name)));
            continue;
        }
        // fortran arrays start at 1
        let bounds = |dim: &Obj| {
            let dim = iterate(dim);
            let one_more = |o: &Obj| get_symbol(g, &plus(o, 1));
            format!("{}:{}", one_more(&dim[0]), one_more(&dim[1]))
        };
        let dims = joined(iterate(&dims).iter().map(bounds));
        arrays.push(format!(
            "{info}, dimension({dims}) :: {}\n",
            get_symbol(g, &name)
        ));
    }
    // scalars first, because they can be used in array declarations
    scalars.extend(arrays);
    scalars
}

/// `_declare_globals(routine)`.
fn declare_globals(g: &Inst, r: &Inst) -> Vec<String> {
    match language(g) {
        Language::None => g.no_attribute("_declare_globals"),
        Language::Octave => {}
        _ => return vec![],
    }
    let globals = items(r, "global_vars");
    if globals.is_empty() {
        return vec![];
    }
    let mut names: Vec<String> = globals.iter().map(|x| get_symbol(g, x)).collect();
    names.in_order();
    vec![format!("global {}\n", names.join(" "))]
}

/// The arguments that were passed by a reference pointer, excluding arrays.
fn dereference(r: &Inst) -> Obj {
    let mut v = items(r, "arguments");
    v.retain(|a| is_a(a, RESULT_BASE) && !a.attr("dimensions").truthy());
    Obj::list(v.iter().map(|a| a.attr("name")).collect())
}

/// The settings with which C code is printed.
fn c_settings(r: &Inst) -> [(&'static str, Obj); 3] {
    [
        ("human", no()),
        ("dereference", dereference(r)),
        ("strict", no()),
    ]
}

fn c_constants(p: &Printed) -> impl Iterator<Item = String> {
    p.constants
        .iter()
        .map(|(name, value)| format!("double const {} = {value};\n", text_of(name)))
}

/// `_declare_locals(routine)`.
fn declare_locals(g: &Inst, r: &Inst) -> Vec<String> {
    let mut code = Vec::new();
    match language(g) {
        Language::None => g.no_attribute("_declare_locals"),
        Language::Fortran => {
            for var in by_text(items(r, "local_vars")) {
                let t = get_default_datatype(&var, false).attr("fname");
                code.push(format!("{} :: {}\n", text_of(&t), get_symbol(g, &var)));
            }
        }
        Language::C => {
            let settings = c_settings(r);
            for x in items(r, "local_vars") {
                // local variables that are simple symbols such as those used as
                // indices into for loops are defined declared elsewhere.
                if !is_a(&x, RESULT) {
                    continue;
                }
                let (name, expr) = (x.attr("name"), x.attr("expr"));
                if !py_eq(&name, &x.attr("result_var")) {
                    type_error("exceptions must derive from BaseException");
                }
                let t = text_of(&get_datatype(&x, "c"));
                let start = if is_matrix(&expr) {
                    let dims = shape_of(&expr);
                    let size = dispatch::binary("*", &dims[0], &dims[1]);
                    code.push(format!("{t} {}[{}];\n", text_of(&name), text_of(&size)));
                    String::new()
                } else {
                    format!("const {t} ")
                };
                let p = doprint(g, &settings, &expr, &name);
                code.extend(c_constants(&p));
                code.push(format!("{start}{}\n", p.code));
            }
        }
        _ => {}
    }
    code
}

/// `_get_routine_ending(routine)`.
fn get_routine_ending(g: &Inst, r: &Inst) -> Vec<String> {
    vec![match language(g) {
        Language::None => g.no_attribute("_get_routine_ending"),
        Language::C | Language::Rust => "}\n".to_string(),
        Language::Fortran if items(r, "results").len() == 1 => "end function\n".to_string(),
        Language::Fortran => "end subroutine\n".to_string(),
        Language::Julia => format!("return {}\nend\n", result_names(g, r).join(", ")),
        Language::Octave => "end\n".to_string(),
    }]
}

/// `_call_printer(routine)`: the body.
fn call_printer(g: &Inst, r: &Inst) -> Vec<String> {
    match language(g) {
        Language::None => g.no_attribute("_call_printer"),
        Language::C => c_body(g, r),
        Language::Fortran => fortran_body(g, r),
        language => returned_body(language, g, r),
    }
}

fn c_body(g: &Inst, r: &Inst) -> Vec<String> {
    let mut code = Vec::new();
    let settings = c_settings(r);
    let mut return_val = None;
    for x in result_variables(r) {
        let datatype = || text_of(&get_datatype(&x, "c"));
        let assign_to = if is_a(&x, RESULT) {
            let Obj::Str(name) = r.attr("name") else {
                type_error("the name of a routine that is no str")
            };
            let name = format!("{name}_result");
            code.push(format!("{} {name};\n", datatype()));
            return_val = Some(name.clone());
            Obj::str(&name)
        } else {
            x.attr("result_var")
        };
        let expr = x.attr("expr");
        let print = || doprint(g, &settings, &expr, &assign_to);
        let p = catch_kind(ErrorKind::AssignmentError, print).unwrap_or_else(|| {
            let assign_to = x.attr("result_var");
            code.push(format!("{} {};\n", datatype(), text_of(&assign_to)));
            doprint(g, &settings, &expr, &assign_to)
        });
        code.extend(c_constants(&p));
        code.push(format!("{}\n", p.code));
    }
    if let Some(name) = return_val {
        code.push(format!("   return {name};\n"));
    }
    code
}

fn fortran_body(g: &Inst, r: &Inst) -> Vec<String> {
    let settings = [
        ("human", no()),
        ("source_format", Obj::str("free")),
        ("standard", Obj::Int(95.into())),
        ("strict", no()),
    ];
    let (mut declarations, mut code) = (Vec::new(), Vec::new());
    for x in result_variables(r) {
        let assign_to = match is_a(&x, RESULT) {
            true => r.attr("name"),
            false => x.attr("result_var"),
        };
        let p = doprint(g, &settings, &x.attr("expr"), &assign_to);
        let type_of = |o: &Obj| text_of(&get_default_datatype(o, false).attr("fname"));
        for (name, value) in &p.constants {
            let t = type_of(name);
            declarations.push(format!("{t}, parameter :: {} = {value}\n", text_of(name)));
        }
        for e in &p.not_supported {
            let t = type_of(&Obj::Expr(e.clone()));
            declarations.push(format!("{t} :: {}\n", unsupported_name(e)));
        }
        code.push(format!("{}\n", p.code));
    }
    declarations.extend(code);
    declarations
}

/// The body where the results are variables: Julia, Octave and Rust.
fn returned_body(language: Language, g: &Inst, r: &Inst) -> Vec<String> {
    let (mut declarations, mut code) = (Vec::new(), Vec::new());
    let mut returns = Vec::new();
    for x in items(r, "results") {
        if !is_a(&x, RESULT) {
            error("unexpected object in Routine results");
        }
        let assign_to = x.attr("result_var");
        if language == Language::Rust {
            returns.push(text_of(&assign_to));
        }
        let settings = [("human", no()), ("strict", no())];
        let p = doprint(g, &settings, &x.attr("expr"), &assign_to);
        for (name, value) in &p.constants {
            let name = text_of(name);
            declarations.push(match language {
                Language::Julia => format!("{name} = {value}\n"),
                Language::Octave => format!("  {name} = {value};  % constant\n"),
                _ => format!("const {name}: f64 = {value};\n"),
            });
        }
        for e in &p.not_supported {
            let mark = match language {
                Language::Julia => "#",
                Language::Octave => "  %",
                _ => "//",
            };
            declarations.push(format!("{mark} unsupported: {}\n", unsupported_name(e)));
        }
        code.push(match language {
            Language::Rust => format!("let {}\n", p.code),
            _ => format!("{}\n", p.code),
        });
    }
    declarations.extend(code);
    if language == Language::Rust {
        if returns.len() > 1 {
            returns = vec![format!("({})", returns.join(", "))];
        }
        returns.push("\n".to_string());
        declarations.extend(returns);
    }
    declarations
}

/// `get_interface(routine)` of Fortran.
fn get_interface(g: &Inst, r: &Inst) -> String {
    let mut prototype = vec!["interface\n".to_string()];
    prototype.extend(get_routine_opening(g, r));
    prototype.extend(declare_arguments(g, r));
    prototype.extend(get_routine_ending(g, r));
    prototype.push("end interface\n".to_string());
    prototype.concat()
}

/// `_indent_code(codelines)`.
fn indent_code(g: &Inst, code: &str) -> String {
    match language(g) {
        Language::Julia => printers::indent_julia(code),
        Language::Fortran | Language::Octave => {
            let mut settings = vec![("human", no()), ("strict", no())];
            if language(g) == Language::Fortran {
                settings.push(("source_format", Obj::str("free")));
            }
            let p = printer(g);
            printers::with_settings(&p, &settings, || printers::indent_code(&p, code))
        }
        _ => printers::indent_code(&printer(g), code),
    }
}

// ---------------------------------------------------------------------------
// files

/// Whether a header comment and empty lines are written.
#[derive(Clone, Copy)]
pub struct Layout {
    pub header: bool,
    pub empty: bool,
}

/// The `Routine`s in a list.
pub(crate) fn routines_of(v: &[Obj]) -> Vec<Rc<Inst>> {
    let one = |o: &Obj| match o {
        Obj::Inst(i) if i.is(super::routine::ROUTINE) => i.clone(),
        o => not_ported(format!("{o:?} as a Routine")),
    };
    v.iter().map(one).collect()
}

/// `CodeGen.dump_code`: what it writes.
fn dump_code(g: &Inst, routines: &[Rc<Inst>], prefix: &Obj, layout: Layout) -> String {
    let mut code = preprocessor_statements(g, prefix);
    let gap = |code: &mut Vec<String>| {
        if layout.empty {
            code.push("\n".to_string());
        }
    };
    for r in routines {
        gap(&mut code);
        code.extend(get_routine_opening(g, r));
        code.extend(declare_arguments(g, r));
        code.extend(declare_globals(g, r));
        code.extend(declare_locals(g, r));
        gap(&mut code);
        code.extend(call_printer(g, r));
        gap(&mut code);
        code.extend(get_routine_ending(g, r));
    }
    let code = indent_code(g, &code.concat());
    match layout.header {
        true => get_header(g).concat() + &code,
        false => code,
    }
}

/// `FCodeGen.dump_f95`.
fn dump_f95(g: &Inst, routines: &[Rc<Inst>], prefix: &Obj, layout: Layout) -> String {
    // check that symbols are unique with ignorecase
    for r in routines {
        let names: Vec<String> = variables(r).iter().map(text_of).collect();
        let distinct = |v: Vec<String>| {
            let mut v = v;
            v.in_order();
            v.dedup();
            v.len()
        };
        let lowercase = names.iter().map(|x| x.to_lowercase()).collect();
        if distinct(lowercase) < distinct(names) {
            error("Fortran ignores case.");
        }
    }
    dump_code(g, routines, prefix, layout)
}

/// `dump_h` of C and Fortran.
fn dump_h(g: &Inst, routines: &[Rc<Inst>], prefix: &Obj, layout: Layout) -> String {
    let gap = if layout.empty { "\n" } else { "" };
    let mut out = String::new();
    if layout.header {
        out = get_header(g).concat() + "\n";
    }
    if language(g) == Language::Fortran {
        out.push_str(gap);
        // declaration of the function prototypes
        for r in routines {
            out.push_str(&get_interface(g, r));
        }
        out.push_str(gap);
        return out;
    }
    let Obj::Str(project) = g.attr("project") else {
        raise(ErrorKind::AttributeError, "no attribute 'replace'")
    };
    let guard = format!(
        "{}__{}__H",
        project.replace(' ', "_").to_uppercase(),
        string(prefix).replace('/', "_").to_uppercase()
    );
    // include guards
    out.push_str(&format!("{gap}#ifndef {guard}\n#define {guard}\n{gap}"));
    // declaration of the function prototypes
    for r in routines {
        out.push_str(&format!("{};\n", prototype(g, r)));
    }
    // end if include guards
    out.push_str(&format!("{gap}#endif\n{gap}"));
    out
}

/// `OctaveCodeGen.dump_m`.
fn dump_m(g: &Inst, routines: &[Rc<Inst>], prefix: &Obj, layout: Layout) -> String {
    let gap = |code: &mut Vec<String>| {
        if layout.empty {
            code.push("\n".to_string());
        }
    };
    let mut code = preprocessor_statements(g, prefix);
    for (i, r) in routines.iter().enumerate() {
        if i > 0 {
            gap(&mut code);
        }
        code.extend(get_routine_opening(g, r));
        if i == 0 {
            if !py_eq(&r.attr("name"), prefix) {
                raise(
                    ErrorKind::ValueError,
                    "Octave function name should match prefix",
                );
            }
            if layout.header {
                let name = string(prefix).to_uppercase();
                code.push(format!("%{name}  Autogenerated by SymPy\n"));
                code.push(get_header(g).concat());
            }
        }
        code.extend(declare_arguments(g, r));
        code.extend(declare_globals(g, r));
        code.extend(declare_locals(g, r));
        gap(&mut code);
        code.extend(call_printer(g, r));
        gap(&mut code);
        code.extend(get_routine_ending(g, r));
    }
    indent_code(g, &code.concat())
}

/// `self.dump_fns`: their names and `extension`s.
fn dump_functions(g: &Inst) -> &'static [(&'static str, &'static str)] {
    match language(g) {
        Language::None => g.no_attribute("dump_fns"),
        Language::C => &[("dump_c", "c"), ("dump_h", "h")],
        Language::Fortran => &[("dump_f95", "f90"), ("dump_h", "h")],
        Language::Julia => &[("dump_jl", "jl")],
        Language::Octave => &[("dump_m", "m")],
        Language::Rust => &[("dump_rs", "rs")],
    }
}

/// What a dump function writes.
fn dumped(g: &Inst, name: &str, routines: &[Rc<Inst>], prefix: &Obj, layout: Layout) -> String {
    match name {
        "dump_f95" => dump_f95(g, routines, prefix, layout),
        "dump_h" => dump_h(g, routines, prefix, layout),
        "dump_m" => dump_m(g, routines, prefix, layout),
        _ => dump_code(g, routines, prefix, layout),
    }
}

/// `self.write(routines, prefix, header=header, empty=empty)`: the names and
/// contents of the files.
pub fn write(g: &Inst, routines: &[Obj], prefix: &Obj, layout: Layout) -> Vec<(String, String)> {
    let routines = routines_of(routines);
    let file = |(name, extension): &(&str, &str)| {
        let file = format!("{}.{extension}", text_of(prefix));
        (file, dumped(g, name, &routines, prefix, layout))
    };
    dump_functions(g).iter().map(file).collect()
}

/// What `write` returns: `[(filename, contents), ...]`, or None if it writes
/// the files (`to_files=True`).
pub(super) fn output(files: &[(String, String)], to_files: bool) -> Obj {
    if to_files {
        crate::ctx::need_files();
        for (name, text) in files {
            if let Err(e) = std::fs::write(name, text) {
                not_ported(format!("OSError: {name}: {e}"));
            }
        }
        return Obj::None;
    }
    let file = |(name, text): &(String, String)| Obj::tuple(vec![Obj::str(name), Obj::str(text)]);
    Obj::list(files.iter().map(file).collect())
}

/// `f.write(text)`.
pub(crate) fn write_to(f: &Obj, text: &str) {
    match StringIO::of(f) {
        Some(f) => f.write(text),
        None => not_ported(format!("writing to {f:?}")),
    }
}

// ---------------------------------------------------------------------------
// the evaluator's side

/// The `Routine` that an argument is.
fn routine_argument(o: Option<Obj>) -> Rc<Inst> {
    routines_of(&[needed(o)]).remove(0)
}

fn lines(v: Vec<String>) -> Obj {
    Obj::list(v.iter().map(|l| Obj::str(l)).collect())
}

pub(super) fn method(owner: &str, name: &str, g: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        init(owner, g, args)?;
        return Some(Obj::None);
    }
    let flag = |o: Option<Obj>, default: bool| o.map_or(default, |o| o.truthy());
    // the methods that all have, or only some
    if let "_get_header"
    | "_preprocessor_statements"
    | "get_prototype"
    | "get_interface"
    | "_get_routine_opening"
    | "_declare_arguments"
    | "_declare_globals"
    | "_declare_locals"
    | "_call_printer"
    | "_get_routine_ending" = name
    {
        let part = match name {
            "_get_header" => {
                args.bind([], 0);
                return Some(lines(get_header(g)));
            }
            "_preprocessor_statements" => {
                let [prefix] = args.bind(["prefix"], 1);
                return Some(lines(preprocessor_statements(g, &needed(prefix))));
            }
            "get_prototype" | "get_interface" => {
                let [r] = args.bind(["routine"], 1);
                let r = routine_argument(r);
                return Some(Obj::str(&match name {
                    "get_prototype" => prototype(g, &r),
                    _ => get_interface(g, &r),
                }));
            }
            "_get_routine_opening" => get_routine_opening,
            "_declare_arguments" => declare_arguments,
            "_declare_globals" => declare_globals,
            "_declare_locals" => declare_locals,
            "_call_printer" => call_printer,
            _ => get_routine_ending,
        };
        let [r] = args.bind(["routine"], 1);
        return Some(lines(part(g, &routine_argument(r))));
    }
    if name.starts_with("dump_") {
        let names = ["routines", "f", "prefix", "header", "empty"];
        if name == "dump_m" {
            // (which it does not look at)
            args.take("inline");
            args.pos.truncate(names.len());
        }
        let [routines, f, prefix, header, empty] = args.bind(names, 3);
        let layout = Layout {
            header: flag(header, true),
            empty: flag(empty, true),
        };
        let f = needed(f);
        let routines = routines_of(&iterate(&needed(routines)));
        let text = dumped(g, name, &routines, &needed(prefix), layout);
        // `if code_lines:`
        if !text.is_empty() {
            write_to(&f, &text);
        }
        return Some(Obj::None);
    }
    match name {
        "routine" => {
            let names = ["name", "expr", "argument_sequence", "global_vars"];
            let required = if owner == "CodeGen" { 2 } else { 4 };
            let [name, expr, sequence, globals] = args.bind(names, required);
            Some(Obj::Inst(routine(
                g,
                needed(name),
                &needed(expr),
                given(sequence).as_ref(),
                given(globals).as_ref(),
            )))
        }
        "write" => {
            let names = ["routines", "prefix", "to_files", "header", "empty"];
            let [routines, prefix, to_files, header, empty] = args.bind(names, 2);
            let layout = Layout {
                header: flag(header, true),
                empty: flag(empty, true),
            };
            let routines = iterate(&needed(routines));
            let files = write(g, &routines, &needed(prefix), layout);
            Some(output(&files, flag(to_files, false)))
        }
        "_indent_code" => {
            let [code] = args.bind(["codelines"], 1);
            Some(Obj::str(&indent_code(g, &string(&needed(code)))))
        }
        "_get_symbol" => {
            let [s] = args.bind(["s"], 1);
            Some(Obj::str(&get_symbol(g, &needed(s))))
        }
        _ => None,
    }
}
