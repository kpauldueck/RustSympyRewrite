//! How the printers of C, C++, Fortran and Python print the syntax tree of
//! `sympy.codegen`, and the types that they know.

use std::sync::OnceLock;

use super::codeprinter::CodePrinter;
use super::{Obj, str_of};
use crate::codegen::ast::{self, get, text};
use crate::codegen::fnodes;
use crate::codegen::generated_tokens::{TYPE_ALIASES, TYPE_MAPPINGS, TYPE_NEEDS, TypeTable};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::ops;

/// What printing has registered, in the order it came in.
#[derive(Clone, Default)]
pub(crate) struct Registered {
    /// `headers`, `libraries` and `macros` of the C printers.
    pub needs: Vec<(&'static str, String)>,
    /// `module_imports` of the Python printers and `module_uses` of the
    /// Fortran printer: the names of a module.
    pub modules: Vec<(String, Vec<String>)>,
    /// `_context['result_name']` of the Fortran printer.
    result_name: Option<String>,
}

type Types<T> = Vec<(Expr, T)>;

/// A table of types, parsed once.
fn table(
    cache: &'static OnceLock<Vec<(&'static str, Types<&'static str>)>>,
    text: TypeTable,
    printer: &str,
) -> &'static Types<&'static str> {
    let all = cache.get_or_init(|| {
        let parse = |t: &(&'static str, &'static str)| (crate::testing::parse(t.0), t.1);
        text.iter()
            .map(|(p, t)| (*p, t.iter().map(parse).collect()))
            .collect()
    });
    static NONE: Vec<(Expr, &str)> = Vec::new();
    all.iter()
        .find(|(p, _)| *p == printer)
        .map_or(&NONE, |t| &t.1)
}

/// `d.get(key)` for a setting that is a dict of types.
fn given<'a>(p: &'a CodePrinter, setting: &str, key: &Expr) -> Option<&'a Obj> {
    let (_, d) = p.type_settings.iter().find(|(k, _)| k == setting)?;
    let Obj::Dict(d) = d else {
        not_ported(format!("{setting} that is not a dict"))
    };
    d.iter()
        .find(|(k, _)| matches!(k, Obj::Expr(k) if k == key))
        .map(|(_, v)| v)
}

fn is_none(e: &Expr) -> bool {
    e.is_cls(C::NoneToken)
}

/// Whether an attribute of this name and without parameters is in the
/// `attrs` of `node`.
fn has_attr(node: &Expr, name: &str) -> bool {
    get(node, "attrs")
        .args()
        .contains(&ast::attribute(name, vec![]))
}

fn only_range() -> ! {
    raise(
        ErrorKind::NotImplementedError,
        "Only iterable currently supported is Range",
    )
}

#[allow(non_snake_case)]
impl CodePrinter {
    // ----- what is registered -----

    /// `self.headers.add(name)` and the like.
    pub(super) fn require(&self, what: &'static str, name: &str) {
        let needs = &mut self.registered.borrow_mut().needs;
        if !needs.iter().any(|(w, n)| *w == what && n == name) {
            needs.push((what, name.to_string()));
        }
    }

    /// `self.module_imports[module].add(name)`.
    pub(super) fn use_module(&self, module: &str, name: &str) {
        let modules = &mut self.registered.borrow_mut().modules;
        let i = match modules.iter().position(|(m, _)| m == module) {
            Some(i) => i,
            None => {
                modules.push((module.to_string(), vec![]));
                modules.len() - 1
            }
        };
        if !modules[i].1.iter().any(|n| n == name) {
            modules[i].1.push(name.to_string());
        }
    }

    /// `printer.headers`, `libraries` or `macros`.
    pub fn needs(&self, what: &str) -> Vec<String> {
        let needs = &self.registered.borrow().needs;
        let of = needs.iter().filter(|(w, _)| *w == what);
        of.map(|(_, n)| n.clone()).collect()
    }

    /// `printer.module_imports` or `printer.module_uses`.
    pub fn modules(&self) -> Vec<(String, Vec<String>)> {
        self.registered.borrow().modules.clone()
    }

    // ----- types -----

    /// `self.type_aliases.get(type_, type_)`.
    pub(super) fn type_alias(&self, t: &Expr) -> Expr {
        match given(self, "type_aliases", t) {
            Some(Obj::Expr(t)) => return t.clone(),
            Some(o) => not_ported(format!("the type alias {o:?}")),
            None => {}
        }
        static CACHE: OnceLock<Vec<(&str, Types<&str>)>> = OnceLock::new();
        let known = table(&CACHE, TYPE_ALIASES, self.info.name);
        let alias = known.iter().find(|(k, _)| k == t);
        alias.map_or_else(|| t.clone(), |(_, v)| crate::testing::parse(v))
    }

    /// `self.type_headers` or `self.type_macros` for this type, registered.
    fn require_for_type(&self, setting: &str, what: &'static str, t: &Expr) {
        match given(self, setting, t) {
            Some(Obj::Set(v) | Obj::Tuple(v) | Obj::List(v)) => {
                for x in v {
                    let Obj::Str(x) = x else {
                        not_ported(format!("{x:?} in {setting}"))
                    };
                    self.require(what, x);
                }
            }
            Some(o) => not_ported(format!("{o:?} in {setting}")),
            None if what == "headers" => {
                static CACHE: OnceLock<Vec<(&str, Types<&str>)>> = OnceLock::new();
                let known = table(&CACHE, TYPE_NEEDS, self.info.name);
                if let Some((_, h)) = known.iter().find(|(k, _)| k == t) {
                    self.require(what, h);
                }
            }
            None => {}
        }
    }

    /// `_print_Type`.
    fn print_type(&self, t: &Expr) -> String {
        let fortran = self.language() == "Fortran";
        let t = &if fortran {
            self.type_alias(t)
        } else {
            t.clone()
        };
        if !fortran {
            self.require_for_type("type_headers", "headers", t);
            self.require_for_type("type_macros", "macros", t);
        }
        if fortran && *t == crate::testing::parse("sympy.codegen.ast.IntBaseType('intc')") {
            self.use_module("iso_c_binding", "c_int");
        }
        match given(self, "type_mappings", t) {
            Some(Obj::Str(s)) => return s.clone(),
            Some(o) => not_ported(format!("the type mapping {o:?}")),
            None => {}
        }
        static CACHE: OnceLock<Vec<(&str, Types<&str>)>> = OnceLock::new();
        let known = table(&CACHE, TYPE_MAPPINGS, self.info.name);
        match known.iter().find(|(k, _)| k == t) {
            Some((_, name)) => name.to_string(),
            None => text(get(t, "name")).to_string(),
        }
    }

    /// What `real` is in C, with the macros it needs registered.
    pub(super) fn c_real(&self) -> Expr {
        let t = self.type_alias(&ast::real());
        self.require_for_type("type_macros", "macros", &t);
        t
    }

    /// `_get_func_suffix(real)` ("type_func_suffixes") and
    /// `_get_literal_suffix(real)` ("type_literal_suffixes").
    pub(super) fn real_suffix(&self, setting: &str) -> String {
        let t = self.type_alias(&ast::real());
        match given(self, setting, &t) {
            Some(Obj::Str(s)) => return s.clone(),
            Some(o) => not_ported(format!("the suffix {o:?}")),
            None => {}
        }
        let name = text(get(&t, "name"));
        let suffix = match (name, setting) {
            _ if !t.is_cls(C::FloatType) => None,
            ("float32", "type_func_suffixes") => Some("f"),
            ("float80", "type_func_suffixes") => Some("l"),
            ("float32", _) => Some("F"),
            ("float80", _) => Some("L"),
            ("float64", _) => Some(""),
            _ => None,
        };
        suffix
            .unwrap_or_else(|| raise(ErrorKind::KeyError, str_of(&t)))
            .to_string()
    }

    /// `_get_math_macro_suffix(real)`.
    pub(super) fn macro_suffix(&self) -> String {
        let t = self.type_alias(&ast::real());
        for t in [&ast::real(), &t] {
            match given(self, "type_math_macro_suffixes", t) {
                Some(Obj::Str(s)) => return s.clone(),
                Some(o) => not_ported(format!("the suffix {o:?}")),
                None => {}
            }
        }
        let long = t.is_cls(C::FloatType) && text(get(&t, "name")) == "float80";
        if long { "l" } else { "" }.to_string()
    }

    // ----- all languages -----

    /// The methods of `CodePrinter` for the syntax tree.
    pub(super) fn node_method(&self, name: &str, e: &Expr) -> Option<String> {
        Some(match name {
            "_print_CodeBlock" => self.print_all(e.args()).join("\n"),
            "_print_String" => text(e).to_string(),
            "_print_QuotedString" => format!("\"{}\"", text(e)),
            "_print_Comment" => self.comment(text(e)),
            "_print_Assignment" => self.print_assignment(e.arg(0), e.arg(1)),
            "_print_AugmentedAssignment" => {
                let (lhs, rhs) = (self.print(e.arg(0)), self.print(e.arg(1)));
                self.statement(format!("{lhs} {} {rhs}", ast::op(e)))
            }
            "_print_FunctionCall" => {
                let args = self.comma(get(e, "function_args").args());
                format!("{}({args})", text(get(e, "name")))
            }
            "_print_Variable" => self.print(get(e, "symbol")),
            "_print_isnan" => format!("isnan({})", self.print(e.arg(0))),
            "_print_isinf" => format!("isinf({})", self.print(e.arg(0))),
            _ => return None,
        })
    }

    /// `RCodePrinter._print_For`.
    pub(super) fn print_r_for(&self, e: &Expr) -> String {
        let target = self.print(get(e, "target"));
        let iterable = get(e, "iterable");
        if !iterable.is_cls(C::Range) {
            only_range();
        }
        let [start, stop, step] = iterable.args() else {
            not_ported("a Range of other arguments")
        };
        let body = self.print(get(e, "body"));
        let stop = ops::sub(stop, &Expr::integer(1));
        format!("for({target} in seq(from={start}, to={stop}, by={step}){{\n{body}\n}}")
    }

    // ----- C and C++ -----

    /// The methods of the C and C++ printers for the syntax tree.
    pub(super) fn c_node_method(&self, class: &str, name: &str, e: &Expr) -> Option<String> {
        let first = |e: &Expr| self.print(e.arg(0));
        Some(match name {
            "_print_For" => {
                let target = self.print(get(e, "target"));
                let iterable = get(e, "iterable");
                if !iterable.is_cls(C::Range) {
                    only_range();
                }
                let [start, stop, step] = iterable.args() else {
                    not_ported("a Range of other arguments")
                };
                let body = self.print(get(e, "body"));
                format!(
                    "for ({target} = {start}; {target} < {stop}; {target} += {step}) {{\n{body}\n}}"
                )
            }
            "_print_Tuple" | "_print_List" => format!("{{{}}}", self.comma(e.args())),
            "_print_Type" => self.print_type(e),
            "_print_Declaration" => self.print_c_declaration(get(e, "variable")),
            "_print_Element" => {
                let (indices, strides) = (get(e, "indices"), get(e, "strides"));
                let offset = get(e, "offset");
                let index = if is_none(strides) {
                    if !is_none(offset) {
                        raise(
                            ErrorKind::ValueError,
                            "Expected strides when offset is given",
                        );
                    }
                    self.print_all(indices.args()).join("][")
                } else {
                    let mut global = crate::numbers::s::zero();
                    for (i, s) in indices.args().iter().zip(strides.args()) {
                        global = ops::add(&global, &ops::mul(i, s));
                    }
                    if !is_none(offset) {
                        global = ops::add(&global, offset);
                    }
                    self.print(&global)
                };
                format!("{}[{index}]", self.print(get(e, "symbol")))
            }
            "_print_CodeBlock" => self.print_c_block(e),
            "_print_While" => {
                let (condition, body) = (get(e, "condition"), get(e, "body"));
                let condition = self.print(condition);
                format!("while ({condition}) {{\n{}\n}}", self.print(body))
            }
            "_print_Scope" => self.print_c_scope(e),
            "_print_Print" => {
                self.require("headers", "stdio.h");
                let (file, format) = (get(e, "file"), get(e, "format_string"));
                let out = match is_none(file) {
                    true => "printf(".to_string(),
                    // (the text goes through `str.format`)
                    false => format!("fprintf({}, ", self.formatted(file)),
                };
                let format = match is_none(format) {
                    true => "%s\n".to_string(),
                    false => self.print(format),
                };
                format!(
                    "{out}{format}, {})",
                    self.comma(get(e, "print_args").args())
                )
            }
            "_print_Stream" => text(get(e, "name")).to_string(),
            "_print_FunctionPrototype" => self.print_c_prototype(e),
            "_print_FunctionDefinition" => {
                format!("{}{}", self.print_c_prototype(e), self.print_c_scope(e))
            }
            "_print_Return" => format!("return {}", first(e)),
            "_print_CommaOperator" => format!("({})", self.comma(e.args())),
            "_print_Label" => {
                let (name, body) = (text(get(e, "name")), get(e, "body"));
                if is_none(body) {
                    return Some(format!("{name}:"));
                }
                let code = self.print_c_block(body);
                match body.args().len() {
                    1 => format!("{name}:\n{code}"),
                    _ => format!("{name}:\n{{\n{code}\n}}"),
                }
            }
            "_print_goto" => format!("goto {}", text(get(get(e, "label"), "name"))),
            "_print_PreIncrement" => format!("++({})", first(e)),
            "_print_PostIncrement" => format!("({})++", first(e)),
            "_print_PreDecrement" => format!("--({})", first(e)),
            "_print_PostDecrement" => format!("({})--", first(e)),
            "_print_struct" => {
                let lines = self.print_all(get(e, "declarations").args());
                let lines: String = lines.iter().map(|l| format!("{l};\n")).collect();
                let name = str_of(get(e, "name"));
                format!("{} {name} {{\n{lines}}}", e.class_name())
            }
            "_print_BreakToken" => "break".to_string(),
            "_print_ContinueToken" => "continue".to_string(),
            "_print_alignof" => {
                self.require("headers", "stdalign.h");
                format!("alignof({})", first(e))
            }
            "_print_using" => {
                let (t, alias) = (get(e, "type"), get(e, "alias"));
                if is_none(alias) {
                    format!("using {}", str_of(t))
                } else if class == "_CXXCodePrinterBase" {
                    raise(ErrorKind::ValueError, "C++98 does not support type aliases")
                } else {
                    let t = self.print(t);
                    format!("using {} = {t}", self.print(alias))
                }
            }
            "_print_Raise" => format!("throw {}", first(e)),
            "_print_RuntimeError_" => {
                self.require("headers", "stdexcept");
                format!("{}runtime_error({})", self.namespace(), first(e))
            }
            _ => return None,
        })
    }

    /// The text of `e` where it becomes part of a `str.format` template.
    fn formatted(&self, e: &Expr) -> String {
        let text = self.print(e);
        if text.contains(['{', '}']) {
            not_ported("braces in the name of a stream");
        }
        text
    }

    fn print_c_block(&self, block: &Expr) -> String {
        let lines = block.args().iter();
        let lines: Vec<String> = lines.map(|x| self.statement(self.print(x))).collect();
        lines.join("\n")
    }

    fn print_c_scope(&self, e: &Expr) -> String {
        format!("{{\n{}\n}}", self.print_c_block(get(e, "body")))
    }

    fn print_c_declaration(&self, var: &Expr) -> String {
        let t = get(var, "type");
        if *t == ast::untyped() {
            raise(
                ErrorKind::ValueError,
                "C does not support untyped variables",
            );
        }
        let constant = if has_attr(var, "value_const") {
            "const "
        } else {
            ""
        };
        let (t, s) = (self.print(t), self.print(get(var, "symbol")));
        let mut result = if var.is_cls(C::Pointer) {
            let pointer = if has_attr(var, "pointer_const") {
                " const"
            } else {
                ""
            };
            let restrict = if has_attr(var, "restrict") {
                "restrict "
            } else {
                ""
            };
            format!("{constant}{t} *{pointer} {restrict}{s}")
        } else {
            format!("{constant}{t} {s}")
        };
        let value = get(var, "value");
        if !is_none(value) {
            result += &format!(" = {}", self.print(value));
        }
        result
    }

    fn print_c_prototype(&self, e: &Expr) -> String {
        let parameters = get(e, "parameters").args().iter();
        let parameters: Vec<String> = parameters.map(|p| self.print(&declaration(p))).collect();
        let (t, name) = (get(e, "return_type"), get(e, "name"));
        let t = self.print(t);
        format!("{t} {}({})", self.print(name), parameters.join(", "))
    }

    // ----- Fortran -----

    fn standard_from(&self, year: i64) -> bool {
        self.int_setting("standard").expect("checked when made") >= year
    }

    /// The methods of `FCodePrinter` for the syntax tree.
    pub(super) fn fortran_node_method(&self, name: &str, e: &Expr) -> Option<String> {
        let print = |name: &str| self.print(get(e, name));
        let step = || match crate::numbers::equal_valued(get(e, "step"), &Expr::integer(1)) {
            true => String::new(),
            false => format!(", {}", print("step")),
        };
        Some(match name {
            "_print_AugmentedAssignment" => {
                let (lhs, rhs) = (self.print(e.arg(0)), self.print(e.arg(1)));
                let op = ast::binop(e.cls())
                    .unwrap_or_else(|| raise(ErrorKind::AttributeError, "no attribute 'binop'"));
                self.statement(format!("{lhs} = {lhs} {op} {rhs}"))
            }
            "_print_sum_" | "_print_product_" => {
                let mut parameters = print("array");
                if !is_none(get(e, "dim")) {
                    parameters += &format!(", {}", print("dim"));
                }
                if !is_none(get(e, "mask")) {
                    parameters += &format!(", mask={}", print("mask"));
                }
                format!("{}({parameters})", e.class_name().trim_end_matches('_'))
            }
            "_print_Do" => {
                let body = print("body");
                let (counter, first, last) = (print("counter"), print("first"), print("last"));
                let step = step();
                let concurrent = match get(e, "concurrent").truthy() {
                    true => "concurrent ",
                    false => "",
                };
                format!("do {concurrent}{counter} = {first}, {last}{step}\n{body}\nend do\n")
            }
            "_print_ImpliedDoLoop" => {
                let (expr, counter) = (print("expr"), print("counter"));
                let (first, last) = (print("first"), print("last"));
                format!("({expr}, {counter} = {first}, {last}{})", step())
            }
            "_print_ArrayElement" => {
                format!("{}({})", self.print(e.arg(0)), self.comma(e.arg(1).args()))
            }
            "_print_For" => {
                let target = print("target");
                let iterable = get(e, "iterable");
                if !iterable.is_cls(C::Range) {
                    only_range();
                }
                let [start, stop, step] = iterable.args() else {
                    not_ported("a Range of other arguments")
                };
                let stop = ops::sub(stop, &Expr::integer(1));
                format!(
                    "do {target} = {start}, {stop}, {step}\n{}\nend do",
                    print("body")
                )
            }
            "_print_Type" => self.print_type(e),
            "_print_Element" => {
                let symbol = print("symbol");
                format!("{symbol}({})", self.comma(get(e, "indices").args()))
            }
            "_print_Extent" => str_of(e),
            "_print_Declaration" => self.print_fortran_declaration(get(e, "variable")),
            "_print_While" => {
                let condition = print("condition");
                format!("do while ({condition})\n{}\nend do", print("body"))
            }
            "_print_GoTo" => {
                let (labels, expr) = (get(e, "labels").args(), get(e, "expr"));
                if is_none(expr) || expr.truthy() {
                    format!("go to ({}), {}", self.comma(labels), self.print(expr))
                } else {
                    let [label] = labels else {
                        raise(
                            ErrorKind::ValueError,
                            "too many values to unpack (expected 1)",
                        )
                    };
                    format!("go to {}", self.print(label))
                }
            }
            "_print_Program" => {
                let name = print("name");
                format!("program {name}\n{}\nend program\n", print("body"))
            }
            "_print_Module" => {
                let (name, declarations) = (print("name"), print("declarations"));
                format!(
                    "module {name}\n{declarations}\n\ncontains\n\n{}\nend module\n",
                    print("definitions")
                )
            }
            "_print_Stream" => {
                let name = text(get(e, "name"));
                match name {
                    "stdout" if self.standard_from(2003) => {
                        self.use_module("iso_c_binding", "stdint=>input_unit");
                        "input_unit"
                    }
                    "stderr" if self.standard_from(2003) => {
                        self.use_module("iso_c_binding", "stdint=>error_unit");
                        "error_unit"
                    }
                    "stdout" => "*",
                    name => name,
                }
                .to_string()
            }
            "_print_Print" => {
                let (format, file) = (get(e, "format_string"), get(e, "file"));
                let head = match is_none(format) {
                    true => "print *".to_string(),
                    false => {
                        let out = match file.is_cls(C::StreamToken) {
                            true => match text(get(file, "name")) {
                                "stderr" => "0",
                                "stdout" => "6",
                                _ => "*",
                            },
                            false => "*",
                        };
                        let format = self.print(format);
                        format!("write({out}, fmt=\"{format}\", advance=\"no\")")
                    }
                };
                format!("{head}, {}", self.comma(get(e, "print_args").args()))
            }
            "_print_Return" => {
                let result = self.registered.borrow().result_name.clone();
                let result = result.unwrap_or_else(|| "sympy_result".to_string());
                format!("{result} = {}", self.print(e.arg(0)))
            }
            "_print_FortranReturn" => {
                let value = e.arg(0);
                match is_none(value) || value.truthy() {
                    true => format!("return {}", self.print(value)),
                    false => "return".to_string(),
                }
            }
            "_print_FunctionPrototype" => {
                let entity = format!("{} function ", print("return_type"));
                let head = self.fortran_head(&entity, e);
                format!("interface\n{head}\nend function\nend interface")
            }
            "_print_FunctionDefinition" => {
                let prefix = if has_attr(e, "elemental") {
                    "elemental "
                } else if has_attr(e, "pure") {
                    "pure "
                } else {
                    ""
                };
                let entity = format!("{} function ", print("return_type"));
                let name = text(get(e, "name")).to_string();
                let before = self.registered.borrow_mut().result_name.replace(name);
                let head = self.fortran_head(&entity, e);
                let body = print("body");
                self.registered.borrow_mut().result_name = before;
                format!("{prefix}{head}\n{body}\nend function\n")
            }
            "_print_Subroutine" => {
                let head = self.fortran_head("subroutine ", e);
                format!("{head}\n{}\nend subroutine\n", print("body"))
            }
            "_print_SubroutineCall" => {
                let name = print("name");
                format!(
                    "call {name}({})",
                    self.comma(get(e, "subroutine_args").args())
                )
            }
            "_print_use_rename" => {
                let local = self.print(e.arg(0));
                format!("{local} => {}", self.print(e.arg(1)))
            }
            "_print_use" => {
                let mut result = format!("use {}", print("namespace"));
                if !is_none(get(e, "rename")) {
                    result += &format!(", {}", self.comma(get(e, "rename").args()));
                }
                if !is_none(get(e, "only")) {
                    result += &format!(", only: {}", self.comma(get(e, "only").args()));
                }
                result
            }
            "_print_BreakToken" => "exit".to_string(),
            "_print_ContinueToken" => "cycle".to_string(),
            "_print_ArrayConstructor" => {
                let elements = self.comma(get(e, "elements").args());
                match self.standard_from(2003) {
                    true => format!("[{elements}]"),
                    false => format!("(/{elements}/)"),
                }
            }
            _ => return None,
        })
    }

    fn print_fortran_declaration(&self, var: &Expr) -> String {
        let value = get(var, "value");
        let dimension = ast::attr_params(var, "dimension");
        let intents: Vec<&str> = ["in", "out", "inout"]
            .into_iter()
            .filter(|i| has_attr(var, &format!("intent_{i}")))
            .collect();
        let intent = match intents[..] {
            [] => String::new(),
            [i] => format!(", intent({i})"),
            _ => raise(ErrorKind::ValueError, "Multiple intents specified"),
        };
        if var.is_cls(C::Pointer) {
            raise(
                ErrorKind::NotImplementedError,
                "Pointers are not available by default in Fortran.",
            );
        }
        let constant = has_attr(var, "value_const");
        if !self.standard_from(90) {
            // (`bool(none)` is True, so that nearly everything ends here)
            if constant || is_none(value) || value.truthy() {
                raise(
                    ErrorKind::NotImplementedError,
                    "F77 init./parameter statem. req. multiple lines.",
                );
            }
            let t = self.print(get(var, "type"));
            return format!("{t} {}", self.print(get(var, "symbol")));
        }
        let mut result = self.print(get(var, "type"));
        if constant {
            result += ", parameter";
        }
        if let Some(d) = dimension.filter(|d| !d.args().is_empty()) {
            result += &format!(", dimension({})", self.comma(d.args()));
        }
        result += &intent;
        if has_attr(var, "allocatable") {
            result += ", allocatable";
        }
        result += &format!(" :: {}", self.print(get(var, "symbol")));
        if !is_none(value) {
            result += &format!(" = {}", self.print(value));
        }
        result
    }

    /// `FCodePrinter._head(entity, fp)`.
    fn fortran_head(&self, entity: &str, fp: &Expr) -> String {
        let bind = match ast::attr_params(fp, "bind_C") {
            None => String::new(),
            Some(p) => match p.args().first() {
                Some(name) => format!(" bind(C, name=\"{}\")", str_of(name)),
                None => " bind(C)".to_string(),
            },
        };
        let name = self.print(get(fp, "name"));
        let parameters = get(fp, "parameters").args().iter();
        let names: Vec<String> = parameters
            .clone()
            .map(|p| self.print(get(p, "symbol")))
            .collect();
        let declarations: Vec<String> = parameters.map(|p| self.print(&declaration(p))).collect();
        format!(
            "{entity}{name}({}){bind}\n{}",
            names.join(", "),
            declarations.join("\n")
        )
    }

    /// `expr._fcode(self)` of the classes that have it.
    pub(super) fn fcode(&self, e: &Expr) -> Option<String> {
        if fnodes::is_literal(e.cls()) {
            let (decimals, token) = match e.is_cls(C::LiteralDp) {
                true => (17, 'd'),
                false => (9, 'e'),
            };
            // '%.17e' % self
            let x = crate::numbers::number_float(&fnodes::plain_float(e));
            let text = format!("{x:.decimals$e}");
            let (mantissa, exp) = text.split_once('e').unwrap_or((&text, "0"));
            let mantissa = mantissa.trim_matches('0').trim_end_matches('.');
            let mantissa = if mantissa.is_empty() { "0" } else { mantissa };
            return Some(format!("{mantissa}{token}{exp}"));
        }
        if !e.is_instance("sympy.codegen.fnodes.FFunction") {
            return None;
        }
        let name = e.class_name();
        let required = match e.is_instance("sympy.codegen.fnodes.F95Function") {
            true => 95,
            false => 77,
        };
        if !self.standard_from(required) {
            raise(
                ErrorKind::NotImplementedError,
                format!("{name} requires Fortran {required} or newer"),
            );
        }
        Some(format!("{name}({})", self.comma(e.args())))
    }

    // ----- Python -----

    fn indented(&self, code: &str) -> String {
        let lines: Vec<String> = code.split('\n').map(|l| format!("    {l}")).collect();
        lines.join("\n")
    }

    /// The methods of the Python printers for the syntax tree.
    pub(super) fn python_node_method(&self, class: &str, name: &str, e: &Expr) -> Option<String> {
        let first = |e: &Expr| self.print(e.arg(0));
        let body = |e: &Expr| {
            let body = self.print_all(get(e, "body").args()).join("\n");
            self.indented(&body)
        };
        Some(match (class, name) {
            ("AbstractPythonCodePrinter", "_print_FunctionDefinition") => {
                let body = body(e);
                let name = self.print(get(e, "name"));
                let parameters = get(e, "parameters").args().iter();
                let parameters: Vec<String> =
                    parameters.map(|p| self.print(get(p, "symbol"))).collect();
                format!("def {name}({}):\n{body}", parameters.join(", "))
            }
            ("AbstractPythonCodePrinter", "_print_While") => {
                let body = body(e);
                format!("while {}:\n{body}", self.print(get(e, "condition")))
            }
            ("AbstractPythonCodePrinter", "_print_Declaration") => {
                let var = get(e, "variable");
                let symbol = self.print(get(var, "symbol"));
                format!("{symbol} = {}", self.print(get(var, "value")))
            }
            ("AbstractPythonCodePrinter", "_print_BreakToken") => "break".to_string(),
            ("AbstractPythonCodePrinter", "_print_Return") => format!("return {}", first(e)),
            ("AbstractPythonCodePrinter", "_print_Raise") => format!("raise {}", first(e)),
            ("AbstractPythonCodePrinter", "_print_RuntimeError_") => {
                format!("RuntimeError({})", first(e))
            }
            ("AbstractPythonCodePrinter", "_print_Print") => {
                let mut args = self.comma(get(e, "print_args").args());
                let (format, file) = (get(e, "format_string"), get(e, "file"));
                if !is_none(format) {
                    args = format!("{} % ({args}), end=\"\"", self.print(format));
                }
                if !is_none(file) {
                    args += &format!(", file={}", self.print(file));
                }
                format!("print({args})")
            }
            ("AbstractPythonCodePrinter", "_print_Stream") => match text(get(e, "name")) {
                "stdout" => self.module_format("sys.stdout"),
                "stderr" => self.module_format("sys.stderr"),
                _ => self.print(get(e, "name")),
            },
            ("AbstractPythonCodePrinter", "_print_NoneToken") => "None".to_string(),
            ("MpmathPrinter", "_print_log2") => {
                let log = self.module_format("mpmath.log");
                format!("{log}({})/{log}(2)", first(e))
            }
            ("MpmathPrinter", "_print_log1p") => {
                format!("{}({})", self.module_format("mpmath.log1p"), first(e))
            }
            ("TensorflowPrinter", "_print_CodeBlock") => self.print_all(e.args()).join("\n"),
            ("TensorflowPrinter", "_print_isnan") => {
                format!("tensorflow.math.is_nan({})", first(e))
            }
            ("TensorflowPrinter", "_print_isinf") => {
                format!("tensorflow.math.is_inf({})", first(e))
            }
            ("TorchPrinter", "_print_isnan") => format!("torch.isnan({})", first(e)),
            ("TorchPrinter", "_print_isinf") => format!("torch.isinf({})", first(e)),
            ("NumPyPrinter", "_print_amin" | "_print_amax") => {
                let f = format!("{}.{}", self.info.module, &name["_print_".len()..]);
                let (f, array) = (self.module_format(&f), self.print(get(e, "array")));
                format!("{f}({array}, axis={})", self.print(get(e, "axis")))
            }
            ("NumExprPrinter", "_print_NumExprEvaluate") => {
                let f = self.module_format("numexpr.evaluate");
                format!("{f}('{}', truediv=True)", first(e))
            }
            ("NumExprPrinter", "_print_Return") => format!("return {}", self.evaluated(e.arg(0))),
            ("NumExprPrinter", "_print_Assignment") => self.print_assignment(e.arg(0), e.arg(1)),
            ("ArrayPrinter", "_print_Assignment") => {
                self.print_array_assignment(e.arg(0), e.arg(1))
            }
            ("NumExprPrinter", "_print_CodeBlock") => raise(
                ErrorKind::TypeError,
                "CodePrinter._print_CodeBlock() takes 2 positional arguments but 3 were given",
            ),
            _ => return None,
        })
    }

    fn evaluated(&self, e: &Expr) -> String {
        self.print(&evaluate(e))
    }

    /// `sympy.codegen.pyutils.render_as_module(content)`.
    pub fn python_module(content: &Expr) -> String {
        let p = CodePrinter::new("PythonCodePrinter", vec![]);
        let Obj::Str(code) = p.doprint(content) else {
            unreachable!("human code is text")
        };
        // `fully_qualified_modules` is set
        let imports = p.modules().into_iter().map(|(m, _)| format!("import {m}"));
        let imports: Vec<String> = imports.collect();
        format!("{}\n\n{code}", imports.join("\n"))
    }

    /// `sympy.codegen.futils.render_as_module(definitions, name,
    /// declarations, printer_settings)`, with the dummy declaration
    /// `module` already in it.
    pub fn fortran_module(
        module: &Expr,
        dummy: &Expr,
        definitions: &[Expr],
        settings: Vec<(String, Obj)>,
    ) -> String {
        let p = CodePrinter::new("FCodePrinter", settings);
        let doprint = |e: &Expr| match p.doprint(e) {
            Obj::Str(s) => s,
            _ => not_ported("render_as_module with human=False"),
        };
        let code = doprint(module);
        let uses = p.modules().into_iter().map(|(m, mut names)| {
            if names.len() > 1 {
                not_ported("the order of a set of names of a module");
            }
            format!("use {m}, only: {}", names.remove(0))
        });
        let uses: Vec<String> = uses.collect();
        let public: Vec<String> = definitions
            .iter()
            .filter_map(|d| ast::field(d, "name"))
            .filter(|n| !is_none(n) && !str_of(n).is_empty())
            .map(str_of)
            .collect();
        let head = format!(
            "   {}\n   implicit none\n   private\n   public {}\n",
            uses.join("   \n"),
            public.join(", ")
        );
        code.replace(&doprint(dummy), &head)
    }
}

/// `Declaration(variable)`.
fn declaration(var: &Expr) -> Expr {
    ast::token(C::Declaration, vec![var.clone()])
}

/// `NumExprEvaluate(e)`, unless it is one.
pub(super) fn evaluate(e: &Expr) -> Expr {
    match e.is_cls(C::NumExprEvaluate) {
        true => e.clone(),
        false => ast::token(C::NumExprEvaluate, vec![e.clone()]),
    }
}

/// Whether statements are the values of this Piecewise.
pub(super) fn has_assignment(e: &Expr) -> bool {
    e.args()
        .iter()
        .any(|p| ast::is_assignment_class(p.arg(0).cls()))
}
