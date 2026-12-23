//! `sympy.utilities.codegen`: whole C, Fortran, Julia, Octave and Rust
//! routines (and their headers) from expressions.
//!
//! A [`CodeGen`] turns named expressions into [`Routine`]s and writes those
//! as text. `cse=True` is not modelled yet.

use std::rc::Rc;

use crate::basic::Pattern;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::matrices::expressions::{is_matrix, matrix_symbol, shape};
use crate::numbers::s;
use crate::printing::Obj;
use crate::printing::codeprinter::CodePrinter;
use crate::printing::str_of;
use crate::{ops, tensor};

/// The SymPy version in the headers.
const SYMPY_VERSION: &str = "1.14.0";

fn error(m: impl Into<String>) -> ! {
    raise(ErrorKind::CodeGenError, m)
}

// ---------------------------------------------------------------------------
// data types

/// `DataType`: what a type is called in each language.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum DataType {
    Int,
    Float,
}

impl DataType {
    /// `get_default_datatype(expr)`.
    pub fn default_of(e: &Expr) -> DataType {
        let int = match e.as_mat() {
            Some(m) => m.flat().iter().all(|x| x.is_integer() == Some(true)),
            None => e.is_integer() == Some(true),
        };
        match int {
            true => DataType::Int,
            false => DataType::Float,
        }
    }

    /// The names by language, as `Variable._datatype` has them.
    pub fn names(self) -> [(&'static str, &'static str); 6] {
        let (c, fortran, python, rust) = match self {
            DataType::Int => ("int", "INTEGER*4", "int", "i32"),
            DataType::Float => ("double", "REAL*8", "float", "f64"),
        };
        [
            ("C", c),
            ("FORTRAN", fortran),
            ("JULIA", ""),
            ("OCTAVE", ""),
            ("PYTHON", python),
            ("RUST", rust),
        ]
    }

    /// `get_datatype(language)`.
    fn name(self, language: &str) -> &'static str {
        let names = self.names();
        let found = names.iter().find(|n| n.0 == language);
        found.expect("one of the languages").1
    }
}

// ---------------------------------------------------------------------------
// routines

/// The subclasses of `Argument`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ArgumentKind {
    Input,
    Output,
    InOut,
}

/// The dimensions of an argument: `(lower, upper)` pairs.
#[derive(Clone, PartialEq, Debug)]
pub enum Dimensions {
    None,
    Tuple(Vec<(Expr, Expr)>),
    List(Vec<(Expr, Expr)>),
}

impl Dimensions {
    pub fn pairs(&self) -> &[(Expr, Expr)] {
        match self {
            Dimensions::None => &[],
            Dimensions::Tuple(v) | Dimensions::List(v) => v,
        }
    }
}

/// `InputArgument`, `OutputArgument` or `InOutArgument`.
#[derive(Clone, Debug)]
pub struct Argument {
    pub kind: ArgumentKind,
    pub name: Expr,
    pub datatype: DataType,
    pub dimensions: Dimensions,
    /// `expr` and `result_var` of what is an output too.
    pub output: Option<(Expr, Expr)>,
}

/// `Result`: a value the routine returns.
#[derive(Clone, Debug)]
pub struct ResultValue {
    pub expr: Expr,
    /// `None` for `result_<hash of the expression>`.
    pub name: Option<Expr>,
    pub result_var: Option<Expr>,
    pub datatype: DataType,
}

/// `Routine`.
#[derive(Clone, Debug)]
pub struct Routine {
    pub name: String,
    pub arguments: Vec<Argument>,
    pub results: Vec<ResultValue>,
    /// The labels of the loop indices.
    pub local_vars: Vec<Expr>,
    pub global_vars: Vec<Expr>,
}

/// The `isinstance(name, (Symbol, MatrixSymbol))` of `Variable.__init__`.
fn check_name(name: &Expr) {
    if !name.is_a(Tag::Symbol) && !name.is_cls(C::MatrixSymbol) {
        raise(
            ErrorKind::TypeError,
            "The first argument must be a SymPy symbol.",
        );
    }
}

fn input(name: Expr, dimensions: Dimensions) -> Argument {
    check_name(&name);
    Argument {
        kind: ArgumentKind::Input,
        datatype: DataType::default_of(&name),
        name,
        dimensions,
        output: None,
    }
}

/// `InOutArgument(name, result_var, expr, dimensions=dimensions)`, or an
/// `OutputArgument`.
fn output(
    inout: bool,
    name: Expr,
    result_var: Expr,
    expr: Expr,
    dimensions: Dimensions,
) -> Argument {
    check_name(&name);
    let (kind, datatype) = match inout {
        true => (ArgumentKind::InOut, DataType::default_of(&expr)),
        false => (ArgumentKind::Output, DataType::default_of(&name)),
    };
    Argument {
        kind,
        name,
        datatype,
        dimensions,
        output: Some((expr, result_var)),
    }
}

/// `Result(expr, name, result_var)`.
fn result(expr: Expr, name: Option<Expr>, result_var: Option<Expr>) -> ResultValue {
    if let Some(name) = &name {
        check_name(name);
    }
    ResultValue {
        datatype: DataType::default_of(&expr),
        result_var: result_var.or_else(|| name.clone()),
        expr,
        name,
    }
}

fn insert(v: &mut Vec<Expr>, items: impl IntoIterator<Item = Expr>) {
    for x in items {
        if !v.contains(&x) {
            v.push(x);
        }
    }
}

/// `dimensions(s)`: `(0, dim - 1)` for each dimension of an array.
fn dimensions(e: &Expr) -> Vec<(Expr, Expr)> {
    let upper = |dim: &Expr| (s::zero(), ops::sub(dim, &s::one()));
    match is_matrix(e) {
        true => {
            let (rows, cols) = shape(e);
            vec![upper(&rows), upper(&cols)]
        }
        false => tensor::indexed::shape(e).args().iter().map(upper).collect(),
    }
}

fn atoms(e: &Expr, class: C) -> Vec<Expr> {
    crate::basic::atoms(e, &[Pattern::Class(class)])
        .into_iter()
        .collect()
}

/// `sorted(v, key=str)`.
fn by_text(mut v: Vec<Expr>) -> Vec<Expr> {
    v.sort_by_cached_key(str_of);
    v
}

/// `sorted(v, key=lambda x: str(x.name))`.
fn sort_arguments(v: &mut [Argument]) {
    v.sort_by_cached_key(|a| str_of(&a.name));
}

impl Routine {
    /// `Routine(name, arguments, results, local_vars, global_vars)`.
    pub fn new(
        name: &str,
        arguments: Vec<Argument>,
        results: Vec<ResultValue>,
        local_vars: Vec<Expr>,
        global_vars: Vec<Expr>,
    ) -> Routine {
        let mut inputs = Vec::new();
        let mut symbols = Vec::new();
        let outputs = arguments.iter().filter_map(|a| Some(&a.output.as_ref()?.0));
        for e in outputs.chain(results.iter().map(|r| &r.expr)) {
            let indexed = atoms(e, C::Indexed);
            insert(
                &mut symbols,
                e.free_symbols()
                    .iter()
                    .filter(|x| !indexed.contains(x))
                    .cloned(),
            );
        }
        for a in &arguments {
            if a.kind != ArgumentKind::Output {
                inputs.push(a.name.clone());
            }
        }
        let symbols = symbols.iter().map(|x| match x.is_cls(C::Idx) {
            true => x.arg(0),
            false => x,
        });
        // Check that all symbols in the expressions are covered by
        // InputArguments/InOutArguments
        let missing: Vec<String> = symbols
            .filter(|x| !inputs.contains(x) && !local_vars.contains(x) && !global_vars.contains(x))
            .map(str_of)
            .collect();
        if !missing.is_empty() {
            raise(
                ErrorKind::ValueError,
                format!(
                    "Symbols needed for output are not in input {}",
                    missing.join(", ")
                ),
            );
        }
        Routine {
            name: name.to_string(),
            arguments,
            results,
            local_vars,
            global_vars,
        }
    }

    /// `result_variables`: the arguments that are outputs, then the results.
    fn result_variables(&self) -> impl Iterator<Item = Variable<'_>> {
        let outputs = self.arguments.iter().filter_map(|a| {
            let (expr, var) = a.output.as_ref()?;
            Some(Variable {
                expr,
                result_var: Some(var),
                result: None,
            })
        });
        outputs.chain(self.results.iter().map(|r| Variable {
            expr: &r.expr,
            result_var: r.result_var.as_ref(),
            result: Some(r),
        }))
    }
}

/// An item of `Routine.result_variables`.
struct Variable<'a> {
    expr: &'a Expr,
    result_var: Option<&'a Expr>,
    /// For a `Result`.
    result: Option<&'a ResultValue>,
}

// ---------------------------------------------------------------------------
// code generators

/// The subclasses of `CodeGen`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Language {
    C89,
    C99,
    Fortran,
    Julia,
    Octave,
    Rust,
}

/// `CCodeGen`, `FCodeGen`, ...
pub struct CodeGen {
    language: Language,
    project: String,
    printer: Rc<CodePrinter>,
}

/// What an expression or a list of them is given as.
pub enum Expressions {
    One(Expr),
    Sequence(Vec<Expr>),
}

/// The setting of `doprint` that every generator has.
fn settings(more: &[(&str, Obj)]) -> Vec<(String, Obj)> {
    let mut v = vec![
        ("human".to_string(), Obj::Bool(false)),
        ("strict".to_string(), Obj::Bool(false)),
    ];
    v.extend(more.iter().map(|(k, x)| (k.to_string(), x.clone())));
    v
}

/// The text of a code printer with `human=True`.
fn text(o: Obj) -> String {
    match o {
        Obj::Str(t) => t,
        o => unreachable!("printed as {o:?}"),
    }
}

/// What `doprint` gives with `human=False`.
struct Printed {
    /// `sorted(constants, key=str)`.
    constants: Vec<(Expr, String)>,
    /// `sorted(not_supported, key=str)`.
    not_supported: Vec<Expr>,
    code: String,
}

fn printed(o: Obj) -> Printed {
    let Obj::Tuple(v) = o else {
        unreachable!("human=False")
    };
    let Ok([Obj::Set(constants), Obj::Set(not_supported), Obj::Str(code)]) =
        <[Obj; 3]>::try_from(v)
    else {
        unreachable!("(constants, not_supported, code)")
    };
    let constant = |o: Obj| match o {
        Obj::Tuple(v) => match &v[..] {
            [Obj::Expr(name), Obj::Str(value)] => (name.clone(), value.clone()),
            _ => unreachable!("(name, value)"),
        },
        _ => unreachable!("(name, value)"),
    };
    let expr = |o: Obj| match o {
        Obj::Expr(e) => e,
        o => unreachable!("{o:?} is not supported"),
    };
    // (the printer has sorted them)
    Printed {
        constants: constants.into_iter().map(constant).collect(),
        not_supported: by_text(not_supported.into_iter().map(expr).collect()),
        code,
    }
}

/// The name that an object the language does not know is declared with.
fn unsupported_name(e: &Expr) -> String {
    match e.is_a(Tag::Function) {
        true => e.class_name().to_string(),
        false => str_of(e),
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

impl CodeGen {
    /// `get_code_generator(language, project, standard)`.
    pub fn new(language: &str, project: &str, standard: Option<&str>) -> CodeGen {
        let standard = standard.map(str::to_lowercase);
        let name = match (language, standard.as_deref()) {
            ("C", Some("c89")) => "C89".to_string(),
            ("C", Some("c99")) => "C99".to_string(),
            _ => language.to_uppercase(),
        };
        let (language, printer) = match name.as_str() {
            "C" | "C99" => (Language::C99, "C99CodePrinter"),
            "C89" => (Language::C89, "C89CodePrinter"),
            "F95" => (Language::Fortran, "FCodePrinter"),
            "JULIA" => (Language::Julia, "JuliaCodePrinter"),
            "OCTAVE" => (Language::Octave, "OctaveCodePrinter"),
            "RUST" => (Language::Rust, "RustCodePrinter"),
            _ => raise(
                ErrorKind::ValueError,
                format!("Language '{language}' is not supported."),
            ),
        };
        CodeGen {
            language,
            project: project.to_string(),
            printer: CodePrinter::new(printer, Vec::new()),
        }
    }

    fn is_c(&self) -> bool {
        matches!(self.language, Language::C89 | Language::C99)
    }

    // ----- routines -----

    /// `self.routine(name, expr, argument_sequence, global_vars)`.
    pub fn routine(
        &self,
        name: &str,
        expr: Expressions,
        argument_sequence: Option<Vec<Expr>>,
        global_vars: Vec<Expr>,
    ) -> Routine {
        let expressions = match expr {
            Expressions::One(e) => vec![e],
            Expressions::Sequence(v) if v.is_empty() => {
                raise(ErrorKind::ValueError, "No expression given")
            }
            Expressions::Sequence(v) => v,
        };
        let all = crate::containers::tuple(expressions.clone());
        // local variables
        let mut local_vars = Vec::new();
        insert(
            &mut local_vars,
            atoms(&all, C::Idx).iter().map(|i| i.arg(0).clone()),
        );
        // symbols that should be arguments
        let mut symbols = Vec::new();
        for x in all.free_symbols().iter() {
            if local_vars.contains(x) || global_vars.contains(x) || x.is_cls(C::Indexed) {
                continue;
            }
            match x.is_cls(C::Idx) {
                // (RustCodeGen leaves the index)
                true if self.language != Language::Rust => {
                    let Some(range) = x.args().get(1) else {
                        raise(ErrorKind::IndexError, "tuple index out of range");
                    };
                    insert(&mut symbols, range.free_symbols().iter().cloned());
                }
                _ => insert(&mut symbols, [x.clone()]),
            }
        }
        let (arguments, results) = match self.language {
            Language::C89 | Language::C99 | Language::Fortran => {
                self.outputs_as_arguments(&expressions, &all, symbols, &local_vars)
            }
            _ => self.outputs_as_results(&expressions, symbols),
        };
        let arguments = match argument_sequence {
            None => arguments,
            Some(sequence) => {
                let dims = self.is_c() || self.language == Language::Fortran;
                in_sequence(arguments, sequence, dims)
            }
        };
        Routine::new(name, arguments, results, local_vars, global_vars)
    }

    /// The arguments and results of `CodeGen.routine`: what an equation
    /// defines is an `OutputArgument` or an `InOutArgument`.
    fn outputs_as_arguments(
        &self,
        expressions: &[Expr],
        all: &Expr,
        mut symbols: Vec<Expr>,
        local_vars: &[Expr],
    ) -> (Vec<Argument>, Vec<ResultValue>) {
        let mut results = Vec::new();
        let mut outputs = Vec::new();
        for e in expressions {
            if !e.is_cls(C::Equality) {
                if e.is_cls(C::ImmutableDenseMatrix) || e.is_cls(C::MatrixSlice) {
                    not_ported("an output array named after the hash of its matrix");
                }
                results.push(result(e.clone(), None, None));
                continue;
            }
            let (var, e) = (e.arg(0), e.arg(1));
            let (symbol, dims) = if var.is_cls(C::Indexed) {
                (
                    var.arg(0).arg(0).clone(),
                    Dimensions::Tuple(dimensions(var)),
                )
            } else if var.is_a(Tag::Symbol) {
                (var.clone(), Dimensions::List(Vec::new()))
            } else if var.is_cls(C::MatrixSymbol) {
                (var.clone(), Dimensions::Tuple(dimensions(var)))
            } else {
                error("Only Indexed, Symbol, or MatrixSymbol can define output arguments.")
            };
            outputs.push(output(
                e.has(&symbol),
                symbol.clone(),
                var.clone(),
                e.clone(),
                dims,
            ));
            // remove duplicate arguments when they are not local variables
            if !local_vars.contains(&symbol) {
                remove(&mut symbols, &symbol);
            }
        }
        // setup input argument list
        let arrays = atoms(all, C::Indexed);
        let mut arguments = Vec::new();
        for symbol in by_text(symbols) {
            let mut found = arrays.iter().filter(|a| *a.arg(0).arg(0) == symbol);
            let dims = match found.next() {
                None if symbol.is_cls(C::MatrixSymbol) => Dimensions::List(dimensions(&symbol)),
                None => Dimensions::None,
                Some(a) => {
                    let dims = dimensions(a);
                    if found.any(|b| dimensions(b) != dims) {
                        not_ported("an array with two shapes: Python's set order");
                    }
                    Dimensions::List(dims)
                }
            };
            arguments.push(input(symbol, dims));
        }
        sort_arguments(&mut outputs);
        arguments.extend(outputs);
        (arguments, results)
    }

    /// The arguments and results of the `routine` methods of the other
    /// languages: what an equation defines is returned.
    fn outputs_as_results(
        &self,
        expressions: &[Expr],
        mut symbols: Vec<Expr>,
    ) -> (Vec<Argument>, Vec<ResultValue>) {
        let mut results = Vec::new();
        let mut outputs = Vec::new();
        for (i, e) in expressions.iter().enumerate() {
            if !e.is_cls(C::Equality) {
                // we have no name for this output
                let name = format!("out{}", i + 1);
                let name = match is_matrix(e) {
                    true => {
                        let (rows, cols) = shape(e);
                        matrix_symbol(&crate::symbol::str(&name), &rows, &cols)
                    }
                    false => crate::symbol::symbol(&name),
                };
                results.push(result(e.clone(), Some(name), None));
                continue;
            }
            let (var, e) = (e.arg(0), e.arg(1));
            let mut symbol = var.clone();
            if var.is_cls(C::Indexed) {
                symbol = var.arg(0).arg(0).clone();
                if self.language != Language::Octave {
                    let shape = tensor::indexed::shape(var);
                    let dims = shape.args().iter().map(|dim| (s::one(), dim.clone()));
                    outputs.push(output(
                        true,
                        symbol.clone(),
                        var.clone(),
                        e.clone(),
                        Dimensions::Tuple(dims.collect()),
                    ));
                }
            } else if !var.is_a(Tag::Symbol) && !var.is_cls(C::MatrixSymbol) {
                error("Only Indexed, Symbol, or MatrixSymbol can define output arguments.");
            }
            results.push(result(e.clone(), Some(symbol.clone()), Some(var.clone())));
            if !e.has(&symbol) {
                // this is a pure output: remove from the symbols list, so
                // it doesn't become an input.
                remove(&mut symbols, &symbol);
            }
        }
        sort_arguments(&mut outputs);
        let inputs = by_text(symbols)
            .into_iter()
            .map(|x| input(x, Dimensions::None));
        (outputs.into_iter().chain(inputs).collect(), results)
    }

    // ----- writing -----

    /// `self.write(routines, prefix, header=header, empty=empty)`: the names
    /// and contents of the files.
    pub fn write(
        &self,
        routines: &[Routine],
        prefix: &str,
        header: bool,
        empty: bool,
    ) -> Vec<(String, String)> {
        let file = |extension: &str, text: String| (format!("{prefix}.{extension}"), text);
        match self.language {
            Language::C89 | Language::C99 => vec![
                file("c", self.dump_code(routines, prefix, header, empty)),
                file("h", self.dump_c_header(routines, prefix, header, empty)),
            ],
            Language::Fortran => vec![
                file("f90", self.dump_fortran(routines, prefix, header, empty)),
                file("h", self.dump_interfaces(routines, header, empty)),
            ],
            Language::Julia => vec![file("jl", self.dump_code(routines, prefix, header, empty))],
            Language::Octave => vec![file("m", self.dump_octave(routines, prefix, header, empty))],
            Language::Rust => vec![file("rs", self.dump_code(routines, prefix, header, empty))],
        }
    }

    /// `_get_header()`.
    fn header(&self) -> String {
        let project = format!("This file is part of '{}'", self.project);
        if project.contains(['\n', '\r']) {
            not_ported("a project name of several lines");
        }
        let lines = [
            &*format!("Code generated with SymPy {SYMPY_VERSION}"),
            "",
            "See http://www.sympy.org/ for more information.",
            "",
            &*project,
        ];
        let stars = "*".repeat(78);
        let boxed = |start: &str| -> String {
            lines
                .iter()
                .map(|l| format!("{start}{}*\n", center(l, 76)))
                .collect()
        };
        let comment = |mark: &str| -> String {
            let line = |l: &&str| match l.is_empty() {
                true => format!("{mark}\n"),
                false => format!("{mark}   {l}\n"),
            };
            lines.iter().map(line).collect()
        };
        match self.language {
            Language::C89 | Language::C99 => {
                format!("/{stars}\n{} {stars}/\n", boxed(" *"))
            }
            Language::Fortran => format!("!{stars}\n{}!{stars}\n", boxed("!*")),
            Language::Julia => comment("#"),
            Language::Octave => comment("%"),
            Language::Rust => {
                let line = |l: &&str| format!("{}\n", format!(" *{}", center(l, 76)).trim_end());
                format!("/*\n{} */\n", lines.iter().map(line).collect::<String>())
            }
        }
    }

    /// `CodeGen.dump_code`.
    fn dump_code(&self, routines: &[Routine], prefix: &str, header: bool, empty: bool) -> String {
        let gap = if empty { "\n" } else { "" };
        let mut code = String::new();
        if self.is_c() {
            let base = prefix.rsplit('/').next().expect("one part");
            code = format!("#include \"{base}.h\"\n#include <math.h>\n");
        }
        for r in routines {
            code.push_str(gap);
            code.push_str(&self.opening(r));
            if self.language == Language::Fortran {
                code.push_str(&self.declare_arguments(r));
                code.push_str(&self.declare_locals(r));
            }
            code.push_str(gap);
            code.push_str(&self.body(r));
            code.push_str(gap);
            code.push_str(&self.ending(r));
        }
        let code = self.indent(&code);
        match header {
            true => self.header() + &code,
            false => code,
        }
    }

    /// `_indent_code(codelines)`.
    fn indent(&self, code: &str) -> String {
        match self.language {
            Language::Fortran => {
                let free = [("source_format", Obj::Str("free".to_string()))];
                self.printer
                    .with_settings(settings(&free), |p| p.indent_code(code))
            }
            _ => self.printer.indent_code(code),
        }
    }

    /// `_get_symbol(s)`: how the language writes it.
    fn symbol(&self, e: &Expr) -> String {
        text(self.printer.doprint(e)).trim().to_string()
    }

    /// `_get_routine_opening(routine)`.
    fn opening(&self, r: &Routine) -> String {
        let names = |v: &[Argument]| -> String {
            let v: Vec<String> = v.iter().map(|a| self.symbol(&a.name)).collect();
            v.join(", ")
        };
        match self.language {
            Language::C89 | Language::C99 | Language::Rust => {
                format!("{} {{\n", self.prototype(r))
            }
            Language::Fortran => {
                let start = match &r.results[..] {
                    [] => "subroutine".to_string(),
                    [x] => format!("{} function", x.datatype.name("FORTRAN")),
                    _ => error("Fortran only supports a single or no return value."),
                };
                // Fortran 95 requires all lines to be less than 132
                // characters, so wrap this line before appending.
                let call = wrap(&format!("{}({})\n", r.name, names(&r.arguments)));
                format!("{start} {}\nimplicit none\n", call.join(" &\n"))
            }
            Language::Julia => format!("function {}({})\n", r.name, names(&r.arguments)),
            Language::Octave => {
                let outs = self.result_names(r);
                let outs = match r.results.len() {
                    0 | 1 => outs,
                    _ => format!("[{outs}]"),
                };
                if r.arguments.iter().any(|a| a.kind != ArgumentKind::Input) {
                    error("Octave: invalid argument");
                }
                format!("function {outs} = {}({})\n", r.name, names(&r.arguments))
            }
        }
    }

    /// The names of the results, with commas.
    fn result_names(&self, r: &Routine) -> String {
        let name = |x: &ResultValue| self.symbol(x.name.as_ref().expect("given by routine()"));
        r.results.iter().map(name).collect::<Vec<_>>().join(", ")
    }

    /// `get_prototype(routine)` of C and Rust.
    fn prototype(&self, r: &Routine) -> String {
        let language = if self.is_c() { "C" } else { "RUST" };
        let types: Vec<&str> = r
            .results
            .iter()
            .map(|x| x.datatype.name(language))
            .collect();
        if self.is_c() && types.len() > 1 {
            error("C only supports a single or no return value.");
        }
        let argument = |a: &Argument| {
            let pointer = !a.dimensions.pairs().is_empty() || a.output.is_some();
            let star = if pointer { "*" } else { "" };
            let (name, t) = (
                text(self.printer.doprint(&a.name)),
                a.datatype.name(language),
            );
            match self.is_c() {
                true => format!("{t} {star}{name}"),
                false => format!("{star}{name}: {t}"),
            }
        };
        let arguments: Vec<String> = r.arguments.iter().map(argument).collect();
        let call = format!("{}({})", r.name, arguments.join(", "));
        match (self.is_c(), &types[..]) {
            (true, []) => format!("void {call}"),
            (true, _) => format!("{} {call}", types[0]),
            (false, []) => format!("fn {call}"),
            (false, [t]) => format!("fn {call} -> {t}"),
            (false, _) => format!("fn {call} -> ({})", types.join(", ")),
        }
    }

    /// `FCodeGen._declare_arguments(routine)`.
    fn declare_arguments(&self, r: &Routine) -> String {
        let (mut scalars, mut arrays) = (String::new(), String::new());
        for a in &r.arguments {
            let intent = match a.kind {
                ArgumentKind::Input => "in",
                ArgumentKind::InOut => "inout",
                ArgumentKind::Output => "out",
            };
            let info = format!("{}, intent({intent})", a.datatype.name("FORTRAN"));
            let dims = a.dimensions.pairs();
            if dims.is_empty() {
                scalars.push_str(&format!("{info} :: {}\n", self.symbol(&a.name)));
                continue;
            }
            // fortran arrays start at 1
            let one_more = |e: &Expr| self.symbol(&ops::add(e, &s::one()));
            let dims: Vec<String> = dims
                .iter()
                .map(|(from, to)| format!("{}:{}", one_more(from), one_more(to)))
                .collect();
            arrays.push_str(&format!(
                "{info}, dimension({}) :: {}\n",
                dims.join(", "),
                self.symbol(&a.name)
            ));
        }
        scalars + &arrays
    }

    /// `FCodeGen._declare_locals(routine)`.
    fn declare_locals(&self, r: &Routine) -> String {
        let declare = |x: &Expr| {
            let t = DataType::default_of(x).name("FORTRAN");
            format!("{t} :: {}\n", self.symbol(x))
        };
        by_text(r.local_vars.clone()).iter().map(declare).collect()
    }

    /// `_call_printer(routine)`.
    fn body(&self, r: &Routine) -> String {
        match self.language {
            Language::C89 | Language::C99 => self.c_body(r),
            Language::Fortran => self.fortran_body(r),
            _ => self.returned_body(r),
        }
    }

    fn doprint(&self, more: &[(&str, Obj)], e: &Expr, assign_to: &Expr) -> Printed {
        self.printer
            .with_settings(settings(more), |p| printed(p.doprint_assign(e, assign_to)))
    }

    fn c_body(&self, r: &Routine) -> String {
        // Compose a list of symbols to be dereferenced in the function
        // body. These are the arguments that were passed by a reference
        // pointer, excluding arrays.
        let dereference: Vec<Obj> = r
            .arguments
            .iter()
            .filter(|a| a.output.is_some() && a.dimensions.pairs().is_empty())
            .map(|a| Obj::Expr(a.name.clone()))
            .collect();
        let dereference = [("dereference", Obj::List(dereference))];
        let mut code = String::new();
        let mut returned = String::new();
        for x in r.result_variables() {
            let p = match x.result {
                Some(result) => {
                    let name = format!("{}_result", r.name);
                    let t = result.datatype.name("C");
                    code.push_str(&format!("{t} {name};\n"));
                    returned = format!("   return {name};\n");
                    let to = crate::symbol::symbol(&name);
                    self.doprint(&dereference, x.expr, &to)
                }
                None => {
                    let to = x.result_var.expect("of an argument");
                    let print = || self.doprint(&dereference, x.expr, to);
                    catch_kind(ErrorKind::AssignmentError, print)
                        .unwrap_or_else(|| not_ported("declaring an output array"))
                }
            };
            for (name, value) in &p.constants {
                code.push_str(&format!("double const {} = {value};\n", str_of(name)));
            }
            code.push_str(&p.code);
            code.push('\n');
        }
        code + &returned
    }

    fn fortran_body(&self, r: &Routine) -> String {
        let options = [
            ("source_format", Obj::Str("free".to_string())),
            ("standard", Obj::Int(95.into())),
        ];
        let (mut declarations, mut code) = (String::new(), String::new());
        for x in r.result_variables() {
            let p = match x.result {
                Some(_) => self.doprint(&options, x.expr, &crate::symbol::symbol(&r.name)),
                None => self.doprint(&options, x.expr, x.result_var.expect("of an argument")),
            };
            let type_of = |e: &Expr| DataType::default_of(e).name("FORTRAN");
            for (name, value) in &p.constants {
                let (t, name) = (type_of(name), str_of(name));
                declarations.push_str(&format!("{t}, parameter :: {name} = {value}\n"));
            }
            for e in &p.not_supported {
                declarations.push_str(&format!("{} :: {}\n", type_of(e), unsupported_name(e)));
            }
            code.push_str(&p.code);
            code.push('\n');
        }
        declarations + &code
    }

    /// The body where the results are variables: Julia, Octave and Rust.
    fn returned_body(&self, r: &Routine) -> String {
        let (mut declarations, mut code) = (String::new(), String::new());
        let mut returns = Vec::new();
        for x in &r.results {
            let to = x.result_var.as_ref().expect("given by routine()");
            returns.push(str_of(to));
            let p = self.doprint(&[], &x.expr, to);
            for (name, value) in &p.constants {
                let name = str_of(name);
                declarations.push_str(&match self.language {
                    Language::Julia => format!("{name} = {value}\n"),
                    Language::Octave => format!("  {name} = {value};  % constant\n"),
                    _ => format!("const {name}: f64 = {value};\n"),
                });
            }
            for e in &p.not_supported {
                let mark = match self.language {
                    Language::Julia => "#",
                    Language::Octave => "  %",
                    _ => "//",
                };
                declarations.push_str(&format!("{mark} unsupported: {}\n", unsupported_name(e)));
            }
            if self.language == Language::Rust {
                code.push_str("let ");
            }
            code.push_str(&p.code);
            code.push('\n');
        }
        if self.language == Language::Rust {
            let returns = match returns.len() {
                0 | 1 => returns.concat(),
                _ => format!("({})", returns.join(", ")),
            };
            code.push_str(&returns);
            code.push('\n');
        }
        declarations + &code
    }

    /// `_get_routine_ending(routine)`.
    fn ending(&self, r: &Routine) -> String {
        match self.language {
            Language::C89 | Language::C99 | Language::Rust => "}\n".to_string(),
            Language::Fortran if r.results.len() == 1 => "end function\n".to_string(),
            Language::Fortran => "end subroutine\n".to_string(),
            Language::Julia => format!("return {}\nend\n", self.result_names(r)),
            Language::Octave => "end\n".to_string(),
        }
    }

    /// `CCodeGen.dump_h`: the header file.
    fn dump_c_header(
        &self,
        routines: &[Routine],
        prefix: &str,
        header: bool,
        empty: bool,
    ) -> String {
        let gap = if empty { "\n" } else { "" };
        let start = match header {
            true => self.header() + "\n",
            false => String::new(),
        };
        let guard = format!(
            "{}__{}__H",
            self.project.replace(' ', "_").to_uppercase(),
            prefix.replace('/', "_").to_uppercase()
        );
        let prototypes: String = routines.iter().map(|r| self.prototype(r) + ";\n").collect();
        format!("{start}{gap}#ifndef {guard}\n#define {guard}\n{gap}{prototypes}{gap}#endif\n{gap}")
    }

    /// `FCodeGen.dump_f95`.
    fn dump_fortran(
        &self,
        routines: &[Routine],
        prefix: &str,
        header: bool,
        empty: bool,
    ) -> String {
        // check if symbols are unique with ignorecase
        for r in routines {
            let arguments = r.arguments.iter().map(|a| str_of(&a.name));
            let results = r.results.iter().filter_map(|x| x.result_var.as_ref());
            let mut names: Vec<String> = r.local_vars.iter().map(str_of).collect();
            names.extend(arguments.chain(results.map(str_of)));
            let distinct = |v: Vec<String>| {
                v.into_iter()
                    .collect::<std::collections::HashSet<_>>()
                    .len()
            };
            let lowercase = names.iter().map(|x| x.to_lowercase()).collect();
            if distinct(lowercase) < distinct(names) {
                error("Fortran ignores case.");
            }
        }
        self.dump_code(routines, prefix, header, empty)
    }

    /// `FCodeGen.dump_h`: the interfaces of the routines.
    fn dump_interfaces(&self, routines: &[Routine], header: bool, empty: bool) -> String {
        let gap = if empty { "\n" } else { "" };
        let mut text = match header {
            true => self.header() + "\n",
            false => String::new(),
        };
        text.push_str(gap);
        for r in routines {
            text.push_str("interface\n");
            text.push_str(&self.opening(r));
            text.push_str(&self.declare_arguments(r));
            text.push_str(&self.ending(r));
            text.push_str("end interface\n");
        }
        text + gap
    }

    /// `OctaveCodeGen.dump_m`.
    fn dump_octave(&self, routines: &[Routine], prefix: &str, header: bool, empty: bool) -> String {
        let gap = if empty { "\n" } else { "" };
        let mut code = String::new();
        for (i, r) in routines.iter().enumerate() {
            if i > 0 {
                code.push_str(gap);
            }
            code.push_str(&self.opening(r));
            if i == 0 {
                if r.name != prefix {
                    raise(
                        ErrorKind::ValueError,
                        "Octave function name should match prefix",
                    );
                }
                if header {
                    let name = prefix.to_uppercase();
                    code.push_str(&format!("%{name}  Autogenerated by SymPy\n"));
                    code.push_str(&self.header());
                }
            }
            if !r.global_vars.is_empty() {
                let mut names: Vec<String> = r.global_vars.iter().map(|g| self.symbol(g)).collect();
                names.sort();
                code.push_str(&format!("global {}\n", names.join(" ")));
            }
            code.push_str(gap);
            code.push_str(&self.body(r));
            code.push_str(gap);
            code.push_str(&self.ending(r));
        }
        self.indent(&code)
    }
}

/// `symbols.remove(symbol)`.
fn remove(symbols: &mut Vec<Expr>, symbol: &Expr) {
    match symbols.iter().position(|x| x == symbol) {
        Some(at) => drop(symbols.remove(at)),
        None => raise(ErrorKind::KeyError, str_of(symbol)),
    }
}

/// The arguments in the order of `argument_sequence`, with those that no
/// expression has; `dims`: whether these get the dimensions of a
/// `MatrixSymbol`.
fn in_sequence(arguments: Vec<Argument>, sequence: Vec<Expr>, dims: bool) -> Vec<Argument> {
    // if the user has supplied IndexedBase instances, we'll accept that
    let sequence: Vec<Expr> = sequence
        .into_iter()
        .map(|a| match a.is_cls(C::IndexedBase) {
            true => a.arg(0).clone(),
            false => a,
        })
        .collect();
    let missing: Vec<String> = arguments
        .iter()
        .filter(|a| !sequence.contains(&a.name))
        .map(|a| str_of(&a.name))
        .collect();
    if !missing.is_empty() {
        raise(
            ErrorKind::CodeGenArgumentListError,
            format!("Argument list didn't specify: {} ", missing.join(", ")),
        );
    }
    let find = |x: Expr| match arguments.iter().rfind(|a| a.name == x) {
        Some(a) => a.clone(),
        None if dims && x.is_cls(C::MatrixSymbol) => {
            let dims = Dimensions::List(dimensions(&x));
            input(x, dims)
        }
        None => input(x, Dimensions::None),
    };
    sequence.into_iter().map(find).collect()
}

/// `codegen(name_expr, language, prefix, project, ...)`.
#[allow(clippy::too_many_arguments)]
pub fn codegen(
    name_expr: Vec<(String, Expressions)>,
    generator: &CodeGen,
    prefix: Option<&str>,
    header: bool,
    empty: bool,
    argument_sequence: Option<Vec<Expr>>,
    global_vars: Vec<Expr>,
) -> Vec<(String, String)> {
    let prefix = match (prefix, name_expr.first()) {
        (Some(p), _) => p.to_string(),
        (None, Some((name, _))) => name.clone(),
        (None, None) => raise(ErrorKind::IndexError, "list index out of range"),
    };
    let routines: Vec<Routine> = name_expr
        .into_iter()
        .map(|(name, e)| {
            generator.routine(&name, e, argument_sequence.clone(), global_vars.clone())
        })
        .collect();
    generator.write(&routines, &prefix, header, empty)
}
