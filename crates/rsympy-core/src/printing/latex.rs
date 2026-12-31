//! `sympy.printing.latex.LatexPrinter`.
//!
//! [`LatexPrinter::print`] is `Printer._print`: the `_print_<Class>` method
//! `Printer._print` picks for each class is recorded in
//! `generated_printing.rs`. `_print_Pow` prints a function raised to a power
//! by passing the exponent to the function's method (`exp=...`); a method
//! without that parameter raises `TypeError`, as Python does (so
//! `latex(Piecewise(...)**2)` fails here as in SymPy).

use rsympy_mpf as mlib;
use rsympy_num::Int;

use super::conventions::{re_digit, requires_partial, split_super_sub};
use super::precedence::{
    PREC_ATOM, PREC_FUNC, PREC_MUL, PREC_POW, prec_traditional, precedence_traditional,
};
use super::str::FullPrec;
use super::{Obj, items, neg, py_int_str, sorted_keys, sorted_objs, str_of};
use crate::categories::baseclasses as categories;
use crate::combinatorics::perm;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Flag, Tag};
use crate::generated_printing::{
    ACCEPTED_LATEX_FUNCTIONS, GREEK_LETTERS, MODIFIERS, OTHER_SYMBOLS, PRINT_INFO,
    TEX_GREEK_DICTIONARY,
};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::parsing::eval::type_error;
use crate::parsing::printers::{self, Custom};
use crate::py::PyDict;

/// `LatexPrinter.emptyPrinter` of an object whose `str` is `s`: printed as
/// monospace, like would normally be shown.
pub(crate) fn monospace(s: &str) -> String {
    format!(r"\mathtt{{\text{{{}}}}}", latex_escape(s))
}

/// `LatexPrinter._deal_with_super_sub(name)` for a name without anything to
/// raise or lower.
pub(crate) fn plain_name(name: &str) -> Option<String> {
    (name.chars().all(|c| c.is_ascii_alphabetic())).then(|| translate(name))
}

/// `latex_escape(s)`: escapes a string so that LaTeX reads it as plain text.
pub fn latex_escape(s: &str) -> String {
    let mut s = s.replace('\\', r"\textbackslash");
    for c in "&%$#_{}".chars() {
        s = s.replace(c, &format!("\\{c}"));
    }
    s.replace('~', r"\textasciitilde")
        .replace('^', r"\textasciicircum")
}

/// `translate(s)`: the LaTeX for a Greek letter or other special name, with
/// any modifiers ending it (`alphahat`) turned into accents.
pub fn translate(s: &str) -> String {
    if let Some((_, tex)) = TEX_GREEK_DICTIONARY.iter().find(|(k, _)| *k == s) {
        return tex.to_string();
    }
    let lower = s.to_lowercase();
    if GREEK_LETTERS.binary_search(&lower.as_str()).is_ok() {
        return format!("\\{lower}");
    }
    if OTHER_SYMBOLS.binary_search(&s).is_ok() {
        return format!("\\{s}");
    }
    // Process modifiers, if any, and recurse
    let n = s.chars().count();
    for (key, before, after) in MODIFIERS {
        if lower.ends_with(key) && n > key.len() {
            let head: String = s.chars().take(n - key.len()).collect();
            return format!("{before}{}{after}", translate(&head));
        }
    }
    s.to_string()
}

/// `LatexPrinter._default_settings`, with values as given to
/// `latex(expr, **settings)`.
#[derive(Clone, Debug, PartialEq)]
pub struct LatexSettings {
    /// `full_prec`: any true value (`"auto"` too) prints every digit.
    pub full_prec: FullPrec,
    pub fold_frac_powers: bool,
    pub fold_func_brackets: bool,
    pub fold_short_frac: Option<bool>,
    /// `"abbreviated"`, `"full"` or `"power"`.
    pub inv_trig_style: String,
    pub itex: bool,
    pub ln_notation: bool,
    pub long_frac_ratio: Option<f64>,
    pub mat_delim: String,
    pub mat_str: Option<String>,
    /// `"plain"`, `"inline"`, `"equation"` or `"equation*"`.
    pub mode: String,
    /// `None`, `"ldot"`, `"dot"`, `"times"`, or the LaTeX to use.
    pub mul_symbol: Option<String>,
    /// `order`: as [`super::str::StrSettings::order`].
    pub order: Option<String>,
    /// The names to print symbols (any expressions' `Symbol`s) with.
    pub symbol_names: PyDict<Expr, String>,
    pub root_notation: bool,
    pub mat_symbol_style: String,
    /// `"i"`, `"ri"`, `"ti"`, `"j"`, `"rj"`, `"tj"`, or the LaTeX to use.
    pub imaginary_unit: Option<String>,
    pub gothic_re_im: bool,
    /// `"period"` or `"comma"`.
    pub decimal_separator: String,
    pub perm_cyclic: bool,
    pub parenthesize_super: bool,
    /// `min`: `min_fixed` for Floats.
    pub min: Option<i64>,
    /// `max`: `max_fixed` for Floats.
    pub max: Option<i64>,
    /// `"d"`, `"rd"`, `"td"`, or the LaTeX to use.
    pub diff_operator: Option<String>,
    pub adjoint_style: String,
    pub disable_split_super_sub: bool,
}

impl Default for LatexSettings {
    fn default() -> Self {
        LatexSettings {
            full_prec: FullPrec::False,
            fold_frac_powers: false,
            fold_func_brackets: false,
            fold_short_frac: None,
            inv_trig_style: "abbreviated".to_string(),
            itex: false,
            ln_notation: false,
            long_frac_ratio: None,
            mat_delim: "[".to_string(),
            mat_str: None,
            mode: "plain".to_string(),
            mul_symbol: None,
            order: None,
            symbol_names: PyDict::new(),
            root_notation: true,
            mat_symbol_style: "plain".to_string(),
            imaginary_unit: Some("i".to_string()),
            gothic_re_im: false,
            decimal_separator: "period".to_string(),
            perm_cyclic: true,
            parenthesize_super: true,
            min: None,
            max: None,
            diff_operator: Some("d".to_string()),
            adjoint_style: "dagger".to_string(),
            disable_split_super_sub: false,
        }
    }
}

/// A `LatexPrinter(settings)`.
#[derive(Clone)]
pub struct LatexPrinter {
    pub settings: LatexSettings,
    /// `_settings['mul_symbol_latex']`.
    pub(super) mul_symbol_latex: String,
    /// `_settings['mul_symbol_latex_numbers']`.
    mul_symbol_latex_numbers: String,
    /// `_settings['imaginary_unit_latex']`.
    imaginary_unit_latex: String,
    /// `_settings['diff_operator_latex']`.
    diff_operator_latex: String,
    /// Whether this is a `VectorLatexPrinter` (see
    /// [`crate::physics::vector::printing`]).
    vector: bool,
    /// The class that Python code derives from this one: its methods come
    /// first.
    pub(crate) custom: Option<Custom>,
    /// The same for Rust code, which SymPy does with a class derived from
    /// this one: asked first for every node.
    pub hook: Option<Hook>,
}

/// What Rust code prints for a node; `None` leaves it to the printer.
pub type Hook = std::rc::Rc<dyn Fn(&Expr, &LatexPrinter) -> Option<String>>;

/// `(sep, open, close)` cannot be chosen for an unknown decimal separator.
fn unknown_separator() -> ! {
    raise(ErrorKind::ValueError, "Unknown Decimal Separator")
}

/// `"%s"`-formatting of one string into `template`, which can hold a name
/// the user chose (`name % args` in `_print_Function`).
fn percent(template: &str, arg: &str) -> String {
    let mut out = String::with_capacity(template.len() + arg.len());
    let mut used = false;
    let mut chars = template.chars();
    while let Some(c) = chars.next() {
        if c != '%' {
            out.push(c);
            continue;
        }
        match chars.next() {
            Some('%') => out.push('%'),
            Some('s') if !used => {
                used = true;
                out.push_str(arg);
            }
            Some('s') => raise(
                ErrorKind::TypeError,
                "not enough arguments for format string",
            ),
            None => raise(ErrorKind::ValueError, "incomplete format"),
            // the numeric conversions and %c, for a string
            Some('d' | 'i' | 'o' | 'u' | 'x' | 'X' | 'e' | 'E' | 'f' | 'F' | 'g' | 'G' | '(') => {
                raise(ErrorKind::TypeError, "a real number is required, not str")
            }
            Some(c) if "rac#0-+ .*hlL123456789".contains(c) => {
                not_ported(format!("'%{c}' in a function's name"))
            }
            Some(c) => raise(
                ErrorKind::ValueError,
                format!("unsupported format character '{c}'"),
            ),
        }
    }
    if !used {
        raise(
            ErrorKind::TypeError,
            "not all arguments converted during string formatting",
        );
    }
    out
}

/// `_between_two_numbers_p[0].search(s)`: `[0-9][} ]*$`.
fn ends_with_number(s: &str) -> bool {
    let ends = |s: &str| {
        s.trim_end_matches(['}', ' '])
            .ends_with(|c: char| c.is_ascii_digit())
    };
    ends(s) || s.strip_suffix('\n').is_some_and(ends)
}

/// `_between_two_numbers_p[1].match(s)`: `(\d|\\frac{\d+}{\d+})`.
fn starts_with_number(s: &str) -> bool {
    if s.starts_with(re_digit) {
        return true;
    }
    let digits = |s: &str| -> Option<usize> {
        let n = s.find(|c| !re_digit(c)).unwrap_or(s.len());
        (n > 0).then_some(n)
    };
    let Some(rest) = s.strip_prefix(r"\frac{") else {
        return false;
    };
    let Some(n) = digits(rest) else { return false };
    let Some(rest) = rest[n..].strip_prefix("}{") else {
        return false;
    };
    digits(rest).is_some_and(|n| rest[n..].starts_with('}'))
}

/// `isinstance(e, AssocOp)`'s neighbour for `x == int`.
fn eq_int(e: &Expr, i: i64) -> bool {
    py_eq(e, &Expr::integer(i))
}

/// Attaches `^{exp}` when there is an exponent: what most function methods
/// do with `exp`.
pub(super) fn with_exp(tex: String, exp: Option<&str>) -> String {
    match exp {
        Some(exp) => format!("{tex}^{{{exp}}}"),
        None => tex,
    }
}

/// `self._do_exponent(expr, exp)`.
fn do_exponent(tex: String, exp: Option<&str>) -> String {
    match exp {
        Some(exp) => format!(r"\left({tex}\right)^{{{exp}}}"),
        None => tex,
    }
}

/// `_do_exponent`, for the methods that test `if exp:` rather than
/// `if exp is not None:`.
fn do_exponent_if_any(tex: String, exp: Option<&str>) -> String {
    do_exponent(tex, exp.filter(|x| !x.is_empty()))
}

#[allow(non_snake_case)]
impl LatexPrinter {
    /// `LatexPrinter(settings)`. Raises `ValueError` for an unknown `mode`.
    pub fn new(mut settings: LatexSettings) -> LatexPrinter {
        if !matches!(
            settings.mode.as_str(),
            "inline" | "plain" | "equation" | "equation*"
        ) {
            raise(
                ErrorKind::ValueError,
                "'mode' must be one of 'inline', 'plain', 'equation' or 'equation*'",
            );
        }
        if settings.fold_short_frac.is_none() && settings.mode == "inline" {
            settings.fold_short_frac = Some(true);
        }

        let mul_symbol_table = |x: Option<&str>| -> Option<&'static str> {
            match x {
                None => Some(" "),
                Some("ldot") => Some(r" \,.\, "),
                Some("dot") => Some(r" \cdot "),
                Some("times") => Some(r" \times "),
                Some(_) => None,
            }
        };
        let given = settings.mul_symbol.as_deref();
        let mul_symbol_latex = match mul_symbol_table(given) {
            Some(x) => x.to_string(),
            None => given.expect("None is in the table").to_string(),
        };
        let or_dot = given.filter(|x| !x.is_empty()).unwrap_or("dot");
        let mul_symbol_latex_numbers = match mul_symbol_table(Some(or_dot)) {
            Some(x) => x.to_string(),
            None if matches!(
                crate::parsing::pyrepr::strip(or_dot),
                "" | " " | "\\" | "\\," | "\\:" | "\\;" | "\\quad"
            ) =>
            {
                r" \cdot ".to_string()
            }
            None => or_dot.to_string(),
        };

        let imaginary_unit_latex = match settings.imaginary_unit.as_deref() {
            None | Some("i") => "i",
            Some("ri") => r"\mathrm{i}",
            Some("ti") => r"\text{i}",
            Some("j") => "j",
            Some("rj") => r"\mathrm{j}",
            Some("tj") => r"\text{j}",
            Some(x) => x,
        }
        .to_string();
        let diff_operator_latex = match settings.diff_operator.as_deref() {
            None | Some("d") => "d",
            Some("rd") => r"\mathrm{d}",
            Some("td") => r"\text{d}",
            Some(x) => x,
        }
        .to_string();

        LatexPrinter {
            settings,
            mul_symbol_latex,
            mul_symbol_latex_numbers,
            imaginary_unit_latex,
            diff_operator_latex,
            vector: false,
            custom: None,
            hook: None,
        }
    }

    /// `VectorLatexPrinter(settings)`.
    pub(crate) fn vector(settings: LatexSettings) -> LatexPrinter {
        LatexPrinter {
            vector: true,
            ..LatexPrinter::new(settings)
        }
    }

    /// `self.doprint(expr)`: the printed form, wrapped as `mode` says.
    pub fn doprint(&self, e: &Expr) -> String {
        self.wrap(self.print(e))
    }

    /// [`LatexPrinter::doprint`] for any Python object.
    pub fn doprint_obj(&self, o: &Obj) -> String {
        self.wrap(self.print_obj(o))
    }

    fn wrap(&self, tex: String) -> String {
        match self.settings.mode.as_str() {
            "plain" => tex,
            "inline" => format!("${tex}$"),
            _ if self.settings.itex => format!("$${tex}$$"),
            env => format!(r"\begin{{{env}}}{tex}\end{{{env}}}"),
        }
    }

    // ----- helpers -----

    /// `self._add_parens(s)`.
    pub(super) fn add_parens(&self, s: &str) -> String {
        format!(r"\left({s}\right)")
    }

    /// `self.parenthesize(item, level, is_neg, strict)`.
    pub(crate) fn parenthesize_neg(
        &self,
        item: &Expr,
        level: i32,
        is_neg: bool,
        strict: bool,
    ) -> String {
        let prec_val = prec_traditional(item);
        if is_neg && strict {
            return self.add_parens(&self.print(item));
        }
        let level = f64::from(level);
        if prec_val < level || (!strict && prec_val <= level) {
            self.add_parens(&self.print(item))
        } else {
            self.print(item)
        }
    }

    /// `self.parenthesize(item, level, strict=strict)`.
    pub fn parenthesize(&self, item: &Expr, level: i32, strict: bool) -> String {
        self.parenthesize_neg(item, level, false, strict)
    }

    /// `self.parenthesize_super(s)`: protects superscripts in `s`.
    pub(crate) fn parenthesize_super(&self, s: String) -> String {
        if s.contains('^') {
            if self.settings.parenthesize_super {
                return self.add_parens(&s);
            }
            return format!("{{{s}}}");
        }
        s
    }

    /// `self._needs_brackets(expr)`.
    fn needs_brackets(&self, e: &Expr) -> bool {
        !((e.is_Integer() && e.is_nonnegative() == Some(true))
            || (e.is_Atom() && !e.is_cls(C::NegativeOne) && !e.is_Rational()))
    }

    /// `self._needs_function_brackets(expr)`.
    fn needs_function_brackets(&self, e: &Expr) -> bool {
        if !self.needs_brackets(e) {
            false
        } else if e.is_Mul() && !self.mul_is_clean(e) {
            // Muls of the form a*b*c... can be folded
            true
        } else if e.is_Pow() && self.needs_brackets(e.arg(0)) {
            // Pows which don't need brackets can be folded
            true
        } else {
            // Add and Function always need brackets
            e.is_Add() || e.is_Function()
        }
    }

    /// `self._needs_mul_brackets(expr, first, last)`.
    fn needs_mul_brackets(&self, e: &Expr, first: bool, last: bool) -> bool {
        if e.is_Mul() {
            if !first && e.could_extract_minus_sign() {
                return true;
            }
        } else if prec_traditional(e) < f64::from(PREC_MUL) {
            return true;
        } else if e.is_Relational() {
            return true;
        }
        if e.is_Piecewise() {
            return true;
        }
        if e.has_cls(C::Mod) {
            return true;
        }
        !last
            && [
                C::Integral,
                C::NonElementaryIntegral,
                C::IndexedIntegral,
                C::Product,
                C::Sum,
            ]
            .iter()
            .any(|&c| e.has_cls(c))
    }

    /// `self._needs_add_brackets(expr)`.
    fn needs_add_brackets(&self, e: &Expr) -> bool {
        e.is_Relational() || e.has_cls(C::Mod) || e.is_Add()
    }

    /// `self._mul_is_clean(expr)`.
    fn mul_is_clean(&self, e: &Expr) -> bool {
        !e.args().iter().any(Expr::is_Function)
    }

    pub(super) fn print_all(&self, v: &[Expr]) -> Vec<String> {
        v.iter().map(|x| self.print(x)).collect()
    }

    // ----- dispatch -----

    /// `self._print(expr)`.
    pub fn print(&self, e: &Expr) -> String {
        self.dispatch(e, None)
    }

    /// `self._print(expr, exp=exp)`.
    fn print_with_exp(&self, e: &Expr, exp: &str) -> String {
        if e.has_hooks()
            && let Some(text) = crate::parsing::areas::latex(self, e, Some(exp))
        {
            return text;
        }
        if !PRINT_INFO[e.cls() as usize].latex_exp {
            raise(
                ErrorKind::TypeError,
                format!(
                    "LatexPrinter.{}() got an unexpected keyword argument 'exp'",
                    PRINT_INFO[e.cls() as usize].latex_print()
                ),
            );
        }
        self.dispatch(e, Some(exp))
    }

    /// What the class that Python code derives prints for `o`, if it has a
    /// method of its own for it.
    fn custom_text(&self, o: &Obj, exp: Option<&str>) -> Option<String> {
        // (`_latex` of the constants comes before the printer's methods)
        if let Obj::Expr(e) = o
            && PRINT_INFO[e.cls() as usize]
                .latex_print()
                .ends_with("._latex")
        {
            return None;
        }
        // (no method of this printer looks at the level)
        let kw = exp.map(|e| ("exp".to_string(), crate::parsing::Obj::str(e)));
        let v = self
            .custom
            .as_ref()?
            .print_with(o, kw.into_iter().collect(), 1, None)?;
        Some(printers::as_text(v))
    }

    /// `self.<name>(e)` where a method of the printer calls it: that of the
    /// class that Python code derives, or `plain`.
    fn called(&self, name: &str, e: &Expr, plain: impl FnOnce() -> String) -> String {
        let own = self.custom.as_ref();
        match own.and_then(|c| c.own(name, &Obj::Expr(e.clone()), 1, None)) {
            Some(v) => printers::as_text(v),
            None => plain(),
        }
    }

    /// `self._print_<Class>(e)`, without asking the methods of a derived
    /// class.
    pub(crate) fn bare(&self, e: &Expr) -> String {
        self.own_method(e, None)
    }

    fn dispatch(&self, e: &Expr, exp: Option<&str>) -> String {
        if let Some(hook) = &self.hook
            && let Some(text) = hook(e, self)
        {
            return do_exponent(text, exp);
        }
        if let Some(text) = self.custom_text(&Obj::Expr(e.clone()), exp) {
            return text;
        }
        if e.has_hooks()
            && let Some(text) =
                crate::vector::latex(self, e).or_else(|| crate::parsing::areas::latex(self, e, exp))
        {
            return text;
        }
        if self.vector
            && let Some(text) = crate::physics::vector::printing::latex(self, e, exp)
        {
            return text;
        }
        self.own_method(e, exp)
    }

    /// The `LatexPrinter` method for `e`'s class.
    pub(crate) fn own_method(&self, e: &Expr, exp: Option<&str>) -> String {
        if e.python().is_some() && e.is_a(Tag::Function) {
            // (Printer._print ignores `_print_gamma` for a class derived from
            // gamma with another name)
            return self.print_Function(e, exp);
        }
        match PRINT_INFO[e.cls() as usize].latex_print() {
            // the constants' own `_latex`
            "Infinity._latex" => r"\infty".to_string(),
            "NegativeInfinity._latex" => r"-\infty".to_string(),
            "NaN._latex" => r"\text{NaN}".to_string(),
            "ComplexInfinity._latex" => r"\tilde{\infty}".to_string(),
            "Exp1._latex" => "e".to_string(),
            "Pi._latex" => r"\pi".to_string(),
            "GoldenRatio._latex" => r"\phi".to_string(),
            "TribonacciConstant._latex" => r"\text{TribonacciConstant}".to_string(),
            "EulerGamma._latex" => r"\gamma".to_string(),
            "Catalan._latex" => "G".to_string(),
            "ImaginaryUnit._latex" => self.imaginary_unit_latex.clone(),
            "adjoint._latex" => self.adjoint_latex(e, exp),

            "_print_Rational" => self.print_Rational(e),
            "_print_Float" => self.print_Float(e),
            "_print_Symbol" => self.print_Symbol(e),
            "_print_Object" => self.symbol_named(e.name().expect("an Object")),
            "_print_NamedMorphism" => self.print_NamedMorphism(e, categories::name(e)),
            "_print_IdentityMorphism" => self.print_NamedMorphism(e, "id"),
            "_print_CompositeMorphism" => {
                let components = categories::components(e).iter().rev();
                let names: Vec<String> = components
                    .map(|m| self.symbol_named(categories::name(m)))
                    .collect();
                format!("{}:{}", names.join("\\circ "), self.print_Morphism(e))
            }
            "_print_Category" => {
                let name = e.arg(0).name().expect("a Str");
                format!(r"\mathbf{{{}}}", self.symbol_named(name))
            }
            "_print_Diagram" => {
                let (premises, conclusions) = (categories::premises(e), categories::conclusions(e));
                if premises.args().is_empty() {
                    return self.print(&s::empty_set());
                }
                let mut tex = self.print(premises);
                if !conclusions.args().is_empty() {
                    tex += r"\Longrightarrow ";
                    tex += &self.print(conclusions);
                }
                tex
            }
            "_print_RandomSymbol" => {
                if let Some(name) = self.settings.symbol_names.get(e) {
                    return name.clone();
                }
                if e.is_cls(C::RandomIndexedSymbol) || e.arg(0).is_cls(C::Indexed) {
                    // (its name is a text)
                    return self.deal_with_super_sub(&super::str_of(e.arg(0)), false);
                }
                match e.arg(0).name() {
                    // `_print_Symbol` of this class, not of one derived from it
                    Some(_) if self.custom.is_some() => self.bare(e.arg(0)),
                    _ => self.print(e.arg(0)),
                }
            }
            "_print_RandomDomain" => match crate::stats::rv::printed_domain(e) {
                Ok(b) => format!(r"\text{{Domain: }}{}", self.print(&b)),
                Err([symbols, set]) => format!(
                    r"\text{{Domain: }}{} \in {}",
                    self.print(&symbols),
                    self.print(&set)
                ),
            },
            "_print_DFT" | "_print_IDFT" => {
                format!(r"\text{{{}}}_{{{}}}", e.class_name(), str_of(e.arg(0)))
            }
            "_print_Expectation" => {
                format!(r"\operatorname{{E}}\left[{}\right]", self.print(e.arg(0)))
            }
            "_print_Variance" => {
                format!(r"\operatorname{{Var}}\left({}\right)", self.print(e.arg(0)))
            }
            "_print_Covariance" => format!(
                r"\operatorname{{Cov}}\left({}\right)",
                self.print_all(e.args()).join(", ")
            ),
            "_print_Probability" => {
                format!(r"\operatorname{{P}}\left({}\right)", self.print(e.arg(0)))
            }
            "_print_Permutation" => {
                let a = e.permutation().expect("a Permutation");
                if crate::ctx::perm_cyclic(self.settings.perm_cyclic) {
                    return perm::cycles_latex(a);
                }
                perm::array_latex(a)
            }
            "_print_AppliedPermutation" => {
                let [p, x] = e.args() else {
                    not_ported("latex of an AppliedPermutation of this shape");
                };
                format!(r"\sigma_{{{}}}({})", self.print(p), self.print(x))
            }
            "_print_Tr" => format!(r"\operatorname{{tr}}\left({}\right)", self.print(e.arg(0))),
            "_print_Str" => e.name().expect("a Str").to_string(),
            "_print_BooleanTrue" => r"\text{True}".to_string(),
            "_print_BooleanFalse" => r"\text{False}".to_string(),
            "_print_Add" => self.print_Add(e, None),
            "_print_Mul" => self.print_Mul(e),
            "_print_Pow" => self.print_Pow(e),
            "_print_Basic" => self.print_Basic(e),

            "_print_Function" => self.print_Function(e, exp),
            "_print_ExpBase" => do_exponent(format!("e^{{{}}}", self.print(arg(e, 0))), exp),
            "_print_log" => {
                let name = if self.settings.ln_notation {
                    "ln"
                } else {
                    "log"
                };
                with_exp(
                    format!(r"\{name}{{\left({} \right)}}", self.print(arg(e, 0))),
                    exp,
                )
            }
            "_print_Abs" => with_exp(format!(r"\left|{{{}}}\right|", self.print(arg(e, 0))), exp),
            "_print_re" => self.print_re_im(e, "re", r"\Re", exp),
            "_print_im" => self.print_re_im(e, "im", r"\Im", exp),
            "_print_conjugate" => with_exp(format!(r"\overline{{{}}}", self.print(arg(e, 0))), exp),
            "_print_floor" => with_exp(
                format!(r"\left\lfloor{{{}}}\right\rfloor", self.print(arg(e, 0))),
                exp,
            ),
            "_print_ceiling" => with_exp(
                format!(r"\left\lceil{{{}}}\right\rceil", self.print(arg(e, 0))),
                exp,
            ),
            "_print_frac" => with_exp(
                format!(
                    r"\operatorname{{frac}}{{\left({}\right)}}",
                    self.print(arg(e, 0))
                ),
                exp,
            ),
            "_print_factorial" => with_exp(
                format!("{}!", self.parenthesize(arg(e, 0), PREC_FUNC, false)),
                exp,
            ),
            "_print_binomial" => with_exp(
                format!(
                    r"{{\binom{{{}}}{{{}}}}}",
                    self.print(arg(e, 0)),
                    self.print(arg(e, 1))
                ),
                exp,
            ),
            "_print_RisingFactorial" => {
                let [n, k] = unpack(e);
                let base = self.parenthesize(n, PREC_FUNC, false);
                let tex = format!(r"{{{base}}}^{{\left({}\right)}}", self.print(k));
                do_exponent(tex, exp)
            }
            "_print_FallingFactorial" => {
                let [n, k] = unpack(e);
                let sub = self.parenthesize(k, PREC_FUNC, false);
                let tex = format!(r"{{\left({}\right)}}_{{{sub}}}", self.print(n));
                do_exponent(tex, exp)
            }
            "_print_gamma" => {
                // _hprint_one_arg_func, with _print_FunctionClass(gamma)
                let tex = format!(r"\left({}\right)", self.print(arg(e, 0)));
                format!("{}{tex}", with_exp(r"\Gamma".to_string(), exp))
            }
            "_print_Mod" => {
                let tex = format!(
                    r"{} \bmod {}",
                    self.parenthesize(arg(e, 0), PREC_MUL, true),
                    self.parenthesize(arg(e, 1), PREC_MUL, true)
                );
                do_exponent(tex, exp)
            }
            "_print_Min" | "_print_Max" => {
                let mut args = e.args().to_vec();
                crate::compare::sorted_default(&mut args);
                let tex = format!(
                    r"\{}\left({}\right)",
                    e.class_name().to_lowercase(),
                    self.print_all(&args).join(", ")
                );
                with_exp(tex, exp)
            }
            "_print_DiracDelta" => {
                let tex = if e.args().len() == 1 || eq_int(arg(e, 1), 0) {
                    format!(r"\delta\left({}\right)", self.print(arg(e, 0)))
                } else {
                    format!(
                        r"\delta^{{\left( {} \right)}}\left( {} \right)",
                        self.print(arg(e, 1)),
                        self.print(arg(e, 0))
                    )
                };
                do_exponent_if_any(tex, exp)
            }
            "_print_Heaviside" => {
                let pargs = self.print_all(super::pargs(e)).join(", ");
                do_exponent_if_any(format!(r"\theta\left({pargs}\right)"), exp)
            }
            "_print_KroneckerDelta" => {
                let (i, j) = (self.print(arg(e, 0)), self.print(arg(e, 1)));
                let tex = if e.arg(0).is_Atom() && e.arg(1).is_Atom() {
                    format!(r"\delta_{{{i} {j}}}")
                } else {
                    format!(r"\delta_{{{i}, {j}}}")
                };
                do_exponent(tex, exp)
            }
            "_print_bernoulli" => self.print_number_polynomial(e, "B", exp),
            "_print_fibonacci" => self.print_number_polynomial(e, "F", exp),
            "_print_genocchi" => self.print_number_polynomial(e, "G", exp),
            "_print_tribonacci" => self.print_number_polynomial(e, "T", exp),
            "_print_euler" => self.print_number_polynomial(e, "E", exp),
            "_print_bell" if e.args().len() == 3 => {
                if !e.arg(2).is_cls(C::Tuple) {
                    type_error(format!(
                        "'{}' object is not iterable",
                        e.arg(2).class_name()
                    ));
                }
                let sub = self.print_all(&e.args()[..2]).join(", ");
                if e.arg(2).is_a(Tag::Expr) {
                    let class = e.arg(2).class_name();
                    raise(
                        ErrorKind::TypeError,
                        format!("'{class}' object is not iterable"),
                    );
                }
                let args = self.print_all(e.arg(2).args()).join(", ");
                let tex = with_exp(format!("B_{{{sub}}}"), exp);
                format!(r"{tex}\left({args}\right)")
            }
            "_print_bell" => self.print_number_polynomial(e, "B", exp),
            "_print_catalan" => with_exp(format!("C_{{{}}}", self.print(arg(e, 0))), exp),
            "_print_lucas" => with_exp(format!("L_{{{}}}", self.print(arg(e, 0))), exp),
            "_print_factorial2" => with_exp(
                format!("{}!!", self.parenthesize(arg(e, 0), PREC_FUNC, false)),
                exp,
            ),
            "_print_subfactorial" => do_exponent(
                format!("!{}", self.parenthesize(arg(e, 0), PREC_FUNC, false)),
                exp,
            ),
            "_print_LambertW" => {
                let mut tex = with_exp("W".to_string(), exp);
                if let Some(k) = e.args().get(1) {
                    tex += &format!("_{{{}}}", self.print(k));
                }
                format!(r"{tex}\left({}\right)", self.print(arg(e, 0)))
            }
            "_print_udivisor_sigma" => {
                let mut tex = with_exp(r"\sigma^*".to_string(), exp);
                if let Some(k) = e.args().get(1) {
                    tex += &format!("_{}", self.print(k));
                }
                format!(r"{tex}\left({}\right)", self.print(arg(e, 0)))
            }
            "_print_divisor_sigma" => {
                let mut tex = with_exp(r"\sigma".to_string(), exp);
                if let Some(k) = e.args().get(1) {
                    tex += &format!("_{}", self.print(k));
                }
                format!(r"{tex}\left({}\right)", self.print(arg(e, 0)))
            }
            m @ ("_print_zeta" | "_print_uppergamma" | "_print_lowergamma" | "_print_mobius") => {
                let head = match m {
                    "_print_zeta" => r"\zeta",
                    "_print_uppergamma" => r"\Gamma",
                    "_print_lowergamma" => r"\gamma",
                    _ => r"\mu",
                };
                let args = self.print_all(e.args()).join(", ");
                format!(r"{}\left({args}\right)", with_exp(head.to_string(), exp))
            }
            m @ ("_print_primenu"
            | "_print_primeomega"
            | "_print_totient"
            | "_print_reduced_totient") => {
                let head = match m {
                    "_print_primenu" => r"\nu",
                    "_print_primeomega" => r"\Omega",
                    "_print_totient" => r"\phi",
                    _ => r"\lambda",
                };
                do_exponent(
                    format!(r"{head}\left({}\right)", self.print(arg(e, 0))),
                    exp,
                )
            }
            m @ ("_print_chebyshevt" | "_print_chebyshevu") => {
                let head = if m == "_print_chebyshevt" { "T" } else { "U" };
                let (n, x) = (self.print(arg(e, 0)), self.print(arg(e, 1)));
                do_exponent(format!(r"{head}_{{{n}}}\left({x}\right)"), exp)
            }
            "_print_polar_lift" => {
                let func = with_exp(r"\operatorname{polar\_lift}".to_string(), exp);
                format!(r"{func}{{\left({} \right)}}", self.print(arg(e, 0)))
            }
            "_print_LeviCivita" => {
                let sep = if e.args().iter().all(|a| a.is_Atom()) {
                    " "
                } else {
                    ", "
                };
                let indices = self.print_all(e.args()).join(sep);
                do_exponent_if_any(format!(r"\varepsilon_{{{indices}}}"), exp)
            }

            "_print_Piecewise" => self.print_Piecewise(e),
            "_print_Tuple" => self.print_tuple(self.print_all(e.args())),
            "_print_AlgebraicNumber" => {
                let a = crate::polys::algebraicnumber::number(e).expect("an AlgebraicNumber");
                self.print(&a.printed())
            }
            "_print_ComplexRootOf" | "_print_RootSum" => {
                let root = e.is_cls(C::ComplexRootOf);
                let mut args = vec![self.print(arg(e, 0))];
                if root || !crate::functions::lambda::is_identity(arg(e, 1)) {
                    args.push(self.print(arg(e, 1)));
                }
                let name = if root { "CRootOf" } else { "RootSum" };
                format!(
                    r"\operatorname{{{name}}} {{\left({}\right)}}",
                    args.join(", ")
                )
            }
            "_print_Lambda" => {
                let [symbols, body] = unpack(e);
                let v = items(symbols, 0);
                let symbols = if v.len() == 1 {
                    self.print(&v[0])
                } else {
                    self.print_tuple(self.print_all(v))
                };
                format!(r"\left( {symbols} \mapsto {} \right)", self.print(body))
            }
            "_print_IdentityFunction" => r"\left( x \mapsto x \right)".to_string(),
            "_print_Derivative" => self.print_Derivative(e),
            "_print_Subs" => self.print_Subs(e),
            "_print_Integral" => self.print_Integral(e),
            "_print_Sum" => self.print_Sum(e, "sum"),
            "_print_Product" => self.print_Sum(e, "prod"),
            "_print_Limit" => self.print_Limit(e),
            "_print_Order" => self.print_Order(e),
            "_print_Relational" => self.print_Relational(e),
            "_print_Not" => self.print_Not(e),
            "_print_And" => self.print_sorted_LogOp(e, r"\wedge"),
            "_print_Or" => self.print_sorted_LogOp(e, r"\vee"),
            "_print_Xor" => self.print_sorted_LogOp(e, r"\veebar"),
            "_print_Equivalent" => self.print_sorted_LogOp(e, r"\Leftrightarrow"),
            "_print_Implies" => self.print_LogOp(e.args(), r"\Rightarrow"),
            "_print_Interval" => self.print_Interval(e),
            "_print_AccumulationBounds" => format!(
                r"\left\langle {}, {}\right\rangle",
                self.print(arg(e, 0)),
                self.print(arg(e, 1))
            ),
            "_print_FiniteSet" => {
                let mut v = e.args().to_vec();
                crate::compare::sorted_default(&mut v);
                self.print_set(self.print_all(&v))
            }
            "_print_EmptySet" => r"\emptyset".to_string(),
            "_print_Union" => self.print_set_op(e, r" \cup "),
            "_print_Intersection" => self.print_set_op(e, r" \cap "),
            "_print_Complement" => self.print_set_op(e, r" \setminus "),
            "_print_SymmetricDifference" => self.print_set_op(e, r" \triangle "),
            "_print_ProductSet" => match e.args() {
                // not has_variety(p.sets)
                [first, rest @ ..] if rest.iter().all(|x| x == first) => {
                    let prec = precedence_traditional(e);
                    let base = self.parenthesize(first, prec, false);
                    format!("{base}^{{{}}}", rest.len() + 1)
                }
                _ => self.print_set_op(e, r" \times "),
            },
            "_print_SeqFormula" | "_print_SeqPer" | "_print_SeqAdd" | "_print_SeqMul" => {
                self.print_SeqFormula(e)
            }
            "_print_FourierSeries" => self.print_FourierSeries(e),
            "_print_FormalPowerSeries" => {
                let sum = crate::series::formal::infinite(e);
                self.called("_print_Add", &sum, || self.print_Add(&sum, None))
            }
            "_print_UniversalSet" => r"\mathbb{U}".to_string(),
            "_print_Naturals" => r"\mathbb{N}".to_string(),
            "_print_Naturals0" => r"\mathbb{N}_0".to_string(),
            "_print_Integers" => r"\mathbb{Z}".to_string(),
            "_print_Rationals" => r"\mathbb{Q}".to_string(),
            "_print_Reals" => r"\mathbb{R}".to_string(),
            "_print_Complexes" => r"\mathbb{C}".to_string(),
            "_print_ImageSet" => {
                use crate::functions::lambda;
                let lamda = arg(e, 0);
                let sig = lambda::signature(lamda);
                let xinys: Vec<String> = sig
                    .args()
                    .iter()
                    .zip(&e.args()[1..])
                    .map(|(x, y)| format!(r"{} \in {}", self.print(x), self.print(y)))
                    .collect();
                format!(
                    r"\left\{{{}\; \middle|\; {}\right\}}",
                    self.print(&lambda::expr(lamda)),
                    xinys.join(", ")
                )
            }
            "_print_ConditionSet" => {
                let [sym, condition, base] = unpack(e);
                let (vars, condition) = (self.print(sym), self.print(condition));
                if base.is_cls(C::UniversalSet) {
                    format!(r"\left\{{{vars}\; \middle|\; {condition} \right\}}")
                } else {
                    format!(
                        r"\left\{{{vars}\; \middle|\; {vars} \in {} \wedge {condition} \right\}}",
                        self.print(base)
                    )
                }
            }
            "_print_PowerSet" => format!(r"\mathcal{{P}}\left({}\right)", self.print(arg(e, 0))),
            "_print_ComplexRegion" if e.is_cls(C::PolarComplexRegion) => {
                // expr = r*(cos(theta) + I*sin(theta)) for Dummies r, theta
                use crate::functions::{cos, sin};
                let [r, t] = ["r", "theta"].map(|n| crate::symbol::dummy(Some(n), &[]));
                let i = crate::numbers::s::imaginary_unit();
                let turn = ops::add(&cos(&t), &ops::mul(&i, &sin(&t)));
                format!(
                    r"\left\{{{}\; \middle|\; {}, {} \in {} \right\}}",
                    self.print(&ops::mul(&r, &turn)),
                    self.print(&r),
                    self.print(&t),
                    self.print(arg(e, 0))
                )
            }
            "_print_UnevaluatedExpr" => self.print(arg(e, 0)),
            "_print_OrdinalOmega" => r"\omega".to_string(),
            "_print_OmegaPower" => {
                // (its exp and mult print with str)
                let (exp, mult) = (arg(e, 0), arg(e, 1).p());
                let mut tex = r"\omega".to_string();
                if !crate::sets::ordinals::eq(exp, &Expr::integer(1)) {
                    tex += &format!("^{{{}}}", crate::sets::ordinals::text(exp));
                }
                if mult == Int::ONE {
                    tex
                } else {
                    format!("{mult} {tex}")
                }
            }
            "_print_Ordinal" => {
                let args: Vec<String> = e.args().iter().map(|a| self.print(a)).collect();
                args.join(" + ")
            }
            "_print_ComplexRegion" => {
                // expr = x + I*y for Dummies x and y
                let [x, y] = ["x", "y"].map(|n| crate::symbol::dummy(Some(n), &[]));
                let vars = format!("{}, {}", self.print(&x), self.print(&y));
                let expr = ops::add(&x, &ops::mul(&crate::numbers::s::imaginary_unit(), &y));
                format!(
                    r"\left\{{{}\; \middle|\; {vars} \in {} \right\}}",
                    self.print(&expr),
                    self.print(arg(e, 0))
                )
            }
            "_print_Predicate" => format!(
                r"\operatorname{{Q}}_{{\text{{{}}}}}",
                latex_escape(&crate::assumptions::name(e))
            ),
            "_print_AppliedPredicate" => {
                let args: Vec<String> = e.args()[1..].iter().map(|a| self.print(a)).collect();
                format!("{}({})", self.print(arg(e, 0)), args.join(", "))
            }
            "_print_Contains" => {
                let [x, set] = unpack(e);
                format!(r"{} \in {}", self.print(x), self.print(set))
            }
            "_print_Quaternion" => {
                let p = |i: usize| self.parenthesize(arg(e, i), PREC_MUL, true);
                format!("{} + {} i + {} j + {} k", p(0), p(1), p(2), p(3))
            }
            "_print_TensorProduct" => self.print_all(e.args()).join(r" \otimes "),
            "_print_WedgeProduct" => self.print_all(e.args()).join(r" \wedge "),
            "_print_Manifold" => {
                let name = crate::diffgeom::name(e);
                // _split_super_sub: a name with braces stays as it is
                let (name, supers, subs) = if name.contains('{') {
                    (name.to_string(), vec![], vec![])
                } else if self.settings.disable_split_super_sub {
                    let name = name.replace('_', "\\_").replace('^', "\\^");
                    (translate(&name), vec![], vec![])
                } else {
                    let (name, supers, subs) = split_super_sub(name);
                    let all = |v: Vec<String>| v.iter().map(|x| translate(x)).collect();
                    (translate(&name), all(supers), all(subs))
                };
                let (supers, subs): (Vec<String>, Vec<String>) = (supers, subs);
                let mut tex = format!(r"\text{{{name}}}");
                if !supers.is_empty() {
                    tex += &format!("^{{{}}}", supers.join(" "));
                }
                if !subs.is_empty() {
                    tex += &format!("_{{{}}}", subs.join(" "));
                }
                tex
            }
            "_print_Patch" => format!(
                r"\text{{{}}}_{{{}}}",
                self.print(arg(e, 0)),
                self.print(arg(e, 1))
            ),
            "_print_CoordSystem" => format!(
                r"\text{{{}}}^{{\text{{{}}}}}_{{{}}}",
                self.print(arg(e, 0)),
                self.print(arg(arg(e, 1), 0)),
                self.print(arg(arg(e, 1), 1))
            ),
            "_print_CovarDerivativeOp" => {
                format!(r"\mathbb{{\nabla}}_{{{}}}", self.print(arg(e, 0)))
            }
            "_print_BaseScalarField" => format!(r"\mathbf{{{}}}", self.print_coordinate(e)),
            "_print_BaseVectorField" => format!(r"\partial_{{{}}}", self.print_coordinate(e)),
            "_print_Differential" => {
                let field = arg(e, 0);
                if crate::diffgeom::has_coord_sys(field) {
                    format!(r"\operatorname{{d}}{}", self.print_coordinate(field))
                } else {
                    format!(r"\operatorname{{d}}\left({}\right)", self.print(field))
                }
            }
            "SetExpr._latex" => format!(r"SetExpr\left({}\right)", self.print(arg(e, 0))),
            "_print_Dict" => self.print_obj(&super::dict_obj(e)),
            "_print_Range" => self.print_Range(e),
            "_print_Indexed" => format!(
                "{{{}}}_{{{}}}",
                self.print(arg(e, 0)),
                self.print_all(&e.args()[1..]).join(",")
            ),
            "_print_IndexedBase" => self.print(arg(e, 0)),
            "_print_Idx" => self.print_Idx(e),
            "_print_TensorIndex"
            | "_print_Tensor"
            | "_print_TensorElement"
            | "_print_TensMul"
            | "_print_TensAdd"
            | "_print_PartialDerivative" => crate::tensor::printing::latex(self, e),
            "_print_MellinTransform" => self.print_UnifiedTransform(e, "M", false),
            "_print_InverseMellinTransform" => self.print_UnifiedTransform(e, "M", true),
            "_print_LaplaceTransform" => self.print_UnifiedTransform(e, "L", false),
            "_print_InverseLaplaceTransform" => self.print_UnifiedTransform(e, "L", true),
            "_print_FourierTransform" => self.print_UnifiedTransform(e, "F", false),
            "_print_InverseFourierTransform" => self.print_UnifiedTransform(e, "F", true),
            "_print_SineTransform" => self.print_UnifiedTransform(e, "SIN", false),
            "_print_InverseSineTransform" => self.print_UnifiedTransform(e, "SIN", true),
            "_print_CosineTransform" => self.print_UnifiedTransform(e, "COS", false),
            "_print_InverseCosineTransform" => self.print_UnifiedTransform(e, "COS", true),
            "_print_Poly" => self.print_Poly(crate::polys::poly::Poly::of(e).expect("a Poly")),
            m => self
                .special_method(m, e, exp)
                .or_else(|| self.print_matrix_expr(m, e))
                .or_else(|| self.print_array_expr(m, e))
                .unwrap_or_else(|| not_ported(format!("LatexPrinter.{m}"))),
        }
    }

    /// `_print_UnifiedTransform(expr, s, inverse)`.
    fn print_UnifiedTransform(&self, e: &Expr, s: &str, inverse: bool) -> String {
        format!(
            r"\mathcal{{{s}}}{}_{{{}}}\left[{}\right]\left({}\right)",
            if inverse { "^{-1}" } else { "" },
            self.print(arg(e, 1)),
            self.print(arg(e, 0)),
            self.print(arg(e, 2)),
        )
    }

    /// `__print_number_polynomial(expr, letter, exp)`, and `_print_euler`.
    fn print_number_polynomial(&self, e: &Expr, letter: &str, exp: Option<&str>) -> String {
        let tex = with_exp(format!("{letter}_{{{}}}", self.print(e.arg(0))), exp);
        match e.args().get(1) {
            Some(x) => format!(r"{tex}\left({}\right)", self.print(x)),
            None => tex,
        }
    }

    /// `self._print(expr)` for any Python object.
    pub fn print_obj(&self, o: &Obj) -> String {
        let all =
            |v: Vec<&Obj>| -> Vec<String> { v.into_iter().map(|x| self.print_obj(x)).collect() };
        if !matches!(o, Obj::Expr(_))
            && let Some(text) = self.custom_text(o, None)
        {
            return text;
        }
        match o {
            Obj::Other(x)
                if printers::python_class(x).is_some()
                    && self.custom.is_none()
                    && printers::is_unknown(printers::LATEX, "_latex", x) =>
            {
                self.print_other(x)
            }
            Obj::Other(x) if printers::python_function(x, "_latex").is_some() => {
                self.print(&printers::python_function(x, "_latex").expect("asked"))
            }
            Obj::Other(x) if printers::python_class(x).is_some() => {
                printers::text(&self.object(), x, None, &|o| self.print_obj(o))
                    .expect("an object of Python code's class")
            }
            // _print_FunctionClass
            Obj::Other(crate::parsing::Obj::Run(c)) => {
                let c = c
                    .class()
                    .unwrap_or_else(|| not_ported("LatexPrinter for a function"));
                if !printers::is_function_class(c) {
                    // emptyPrinter
                    if let Some(text) = crate::parsing::pyrun::classes::class_text(c) {
                        return monospace(&text);
                    }
                    not_ported(format!("LatexPrinter for the class {}", c.name));
                }
                // (a class of the same name as the one of SymPy it derives from)
                const SPECIAL: [(&str, C); 6] = [
                    ("KroneckerDelta", C::KroneckerDelta),
                    ("gamma", C::Gamma),
                    ("lowergamma", C::Lowergamma),
                    ("beta", C::Beta),
                    ("DiracDelta", C::DiracDelta),
                    ("Chi", C::Chi),
                ];
                let bases = &printers::class_names(c)[1..];
                match SPECIAL.iter().find(|(n, _)| *n == c.name) {
                    Some((n, class)) if bases.iter().any(|b| b == n) => {
                        self.print_obj(&Obj::Class(*class))
                    }
                    _ => self.hprint_Function(&c.name),
                }
            }
            Obj::Other(o) if let Some(set) = super::others::context_set(o) => self.print_obj(&set),
            // (a member of an `IntEnum`)
            Obj::Other(o)
                if let Some(v) = crate::physics::biomechanics::musculotendon::member_value(o) =>
            {
                v.to_string()
            }
            // (numpy's float64 is a Python float, and its bool_ has a printer)
            Obj::Other(o) if let Some(v) = crate::parsing::numpy::printed_as_python(o) => {
                self.print_obj(&v)
            }
            Obj::Other(o) => self.print_other(o),
            Obj::Expr(e) => self.print(e),
            Obj::Matrix(m) => self.print_mat(m),
            Obj::Int(i) => py_int_str(i),
            Obj::Float(x) => self.print(&crate::numbers::float_from_f64(*x)),
            // _print_bool, _print_NoneType
            Obj::Bool(_) | Obj::None => format!(r"\text{{{}}}", o.py_str()),
            Obj::Tuple(v) => self.print_tuple(all(v.iter().collect())),
            Obj::List(v) => {
                let sep = match self.settings.decimal_separator.as_str() {
                    "comma" => r"; \  ",
                    "period" => r", \  ",
                    _ => unknown_separator(),
                };
                format!(r"\left[ {}\right]", all(v.iter().collect()).join(sep))
            }
            Obj::Dict(d) => {
                let l: Vec<String> = sorted_keys(d)
                    .into_iter()
                    .map(|(k, v)| format!("{} : {}", self.print_obj(k), self.print_obj(v)))
                    .collect();
                format!(r"\left\{{ {}\right\}}", l.join(r", \  "))
            }
            Obj::Set(v) | Obj::FrozenSet(v) => self.print_set(all(sorted_objs(v))),
            // _print_UndefinedFunction, _print_FunctionClass
            Obj::UndefFunction(u) => self.hprint_Function(&u.name),
            Obj::Class(C::KroneckerDelta | C::DiracDelta) => r"\delta".to_string(),
            Obj::Class(C::Gamma) => r"\Gamma".to_string(),
            Obj::Class(C::Lowergamma) => r"\gamma".to_string(),
            Obj::Class(C::Beta) => r"\operatorname{B}".to_string(),
            Obj::Class(C::Chi) => r"\operatorname{Chi}".to_string(),
            Obj::Class(_) => self.hprint_Function(&o.py_str()),
            // emptyPrinter: printed as monospace
            Obj::Str(_) => monospace(&o.py_str()),
        }
    }

    // ----- atoms -----

    /// `_print_Rational` (and Integers).
    fn print_Rational(&self, e: &Expr) -> String {
        let (p, q) = (e.p(), e.q());
        if q.is_one() {
            return py_int_str(&p);
        }
        let (sign, p) = if p.is_negative() { ("- ", -p) } else { ("", p) };
        let (p, q) = (py_int_str(&p), py_int_str(&q));
        if self.settings.fold_short_frac == Some(true) {
            format!("{sign}{p} / {q}")
        } else {
            format!(r"{sign}\frac{{{p}}}{{{q}}}")
        }
    }

    /// `_print_Float`.
    fn print_Float(&self, e: &Expr) -> String {
        let (m, prec) = e.as_float().expect("a Float");
        let str_real = mlib::to_str(
            m,
            mlib::prec_to_dps(prec),
            self.settings.full_prec == FullPrec::False,
            self.settings.min,
            self.settings.max,
            false,
        );
        let comma = |x: &str| {
            if self.settings.decimal_separator == "comma" {
                x.replace('.', "{,}")
            } else {
                x.to_string()
            }
        };
        // Must always have a mul symbol (as 2.5 10^{20} just looks odd)
        // thus we use the number separator
        let separator = &self.mul_symbol_latex_numbers;
        if let Some((mant, exp)) = str_real.split_once('e') {
            let exp = exp.strip_prefix('+').unwrap_or(exp);
            format!("{}{separator}10^{{{exp}}}", comma(mant))
        } else if str_real == "+inf" {
            r"\infty".to_string()
        } else if str_real == "-inf" {
            r"- \infty".to_string()
        } else {
            comma(&str_real)
        }
    }

    /// `self._print(Symbol(name))`.
    fn symbol_named(&self, name: &str) -> String {
        self.print(&crate::symbol::symbol(name))
    }

    /// `_print_Morphism`.
    fn print_Morphism(&self, m: &Expr) -> String {
        let (domain, codomain) = (categories::domain(m), categories::codomain(m));
        format!(
            r"{}\rightarrow {}",
            self.print(&domain),
            self.print(&codomain)
        )
    }

    /// `_print_NamedMorphism`.
    fn print_NamedMorphism(&self, m: &Expr, name: &str) -> String {
        format!("{}:{}", self.symbol_named(name), self.print_Morphism(m))
    }

    /// `_print_Symbol`.
    fn print_Symbol(&self, e: &Expr) -> String {
        if let Some(name) = self.settings.symbol_names.get(e) {
            return name.clone();
        }
        self.deal_with_super_sub(e.name().expect("a Symbol"), false)
    }

    /// The coordinate that a field of `sympy.diffgeom` belongs to:
    /// `self._print(Symbol(field._coord_sys.symbols[field._index].name))`.
    fn print_coordinate(&self, field: &Expr) -> String {
        self.print(&crate::symbol::symbol(crate::diffgeom::symbol_name(
            field.arg(0),
            field.arg(1),
        )))
    }

    /// `self` as Python code gets it.
    fn object(&self) -> std::rc::Rc<printers::PrinterObj> {
        if let Some(c) = &self.custom {
            return c.0.clone();
        }
        if self.vector || self.settings != LatexSettings::default() {
            not_ported("a LatexPrinter with settings for an object of Python code's class");
        }
        printers::PrinterObj::with_settings("sympy.printing.latex.LatexPrinter", vec![])
    }

    /// `_print_MatrixSymbol`.
    pub(super) fn print_MatrixSymbol(&self, e: &Expr) -> String {
        if self
            .custom
            .as_ref()
            .is_some_and(|c| c.defines("_print_Symbol"))
        {
            // (`self._print_Symbol(expr, style=...)`)
            not_ported("a MatrixSymbol with another _print_Symbol");
        }
        if let Some(name) = self.settings.symbol_names.get(e) {
            return name.clone();
        }
        let bold = self.settings.mat_symbol_style == "bold";
        self.deal_with_super_sub(&crate::matrices::expressions::name(e), bold)
    }

    /// `self._deal_with_super_sub(string, style="bold" if bold else "plain")`.
    fn deal_with_super_sub(&self, string: &str, bold: bool) -> String {
        let style = |name: String| match bold {
            true => format!(r"\mathbf{{{name}}}"),
            false => name,
        };
        // self._split_super_sub(name)
        if string.contains('{') {
            return style(string.to_string());
        }
        if self.settings.disable_split_super_sub {
            return style(translate(&string.replace('_', "\\_").replace('^', "\\^")));
        }
        let (name, supers, subs) = split_super_sub(string);
        // apply the style only to the name
        let mut name = style(translate(&name));
        let glue = |v: &[String]| -> String {
            let v: Vec<String> = v.iter().map(|x| translate(x)).collect();
            v.join(" ")
        };
        // glue all items together:
        if !supers.is_empty() {
            name.push_str(&format!("^{{{}}}", glue(&supers)));
        }
        if !subs.is_empty() {
            name.push_str(&format!("_{{{}}}", glue(&subs)));
        }
        name
    }

    /// `_print_Basic`.
    fn print_Basic(&self, e: &Expr) -> String {
        let name = self.deal_with_super_sub(e.class_name(), false);
        if e.args().is_empty() {
            return format!(r"\text{{{name}}}");
        }
        format!(
            r"\operatorname{{{name}}}\left({}\right)",
            self.print_all(e.args()).join(", ")
        )
    }

    // ----- arithmetic -----

    /// `_print_Add(expr, order)`.
    pub fn print_Add(&self, e: &Expr, order: Option<&str>) -> String {
        let terms = super::as_ordered_terms(self.settings.order.as_deref(), e, order);
        let mut tex = String::new();
        for (i, term) in terms.into_iter().enumerate() {
            let mut term = term;
            if i == 0 {
            } else if term.could_extract_minus_sign() {
                tex.push_str(" - ");
                term = neg(&term);
            } else {
                tex.push_str(" + ");
            }
            let term_tex = self.print(&term);
            if self.needs_add_brackets(&term) {
                tex.push_str(&self.add_parens(&term_tex));
            } else {
                tex.push_str(&term_tex);
            }
        }
        tex
    }

    /// `convert(expr)` in `_print_Mul`.
    fn mul_convert(&self, e: &Expr) -> String {
        if !e.is_Mul() {
            return self.print(e);
        }
        let args = if !matches!(self.settings.order.as_deref(), Some("old" | "none")) {
            crate::compare::as_ordered_factors(e, None)
        } else {
            e.args().to_vec()
        };
        if !e.args().iter().any(|a| self.unit_rank(a) > 0) {
            return self.mul_convert_args(&args);
        }
        // If there are quantities or prefixes, append them at the back.
        let mut sorted: Vec<Expr> = Vec::new();
        for rank in 0..3 {
            sorted.extend(args.iter().filter(|a| self.unit_rank(a) == rank).cloned());
        }
        self.mul_convert_args(&sorted)
    }

    /// Where `convert` puts a factor: 0 for most, 1 for a prefix, 2 for a
    /// quantity or a power of one.
    fn unit_rank(&self, x: &Expr) -> u8 {
        let quantity = |x: &Expr| matches!(x.cls(), C::Quantity | C::PhysicalConstant);
        match x.cls() {
            C::Prefix => 1,
            _ if quantity(x) || x.is_Pow() && quantity(x.arg(0)) => 2,
            _ => 0,
        }
    }

    /// `convert_args(args)` in `_print_Mul`.
    fn mul_convert_args(&self, args: &[Expr]) -> String {
        let mut tex = String::new();
        let mut last_term_tex = String::new();
        for (i, term) in args.iter().enumerate() {
            let mut term_tex = self.print(term);
            let unit = !term.is_Pow() && self.unit_rank(term) > 0;
            if !unit && self.needs_mul_brackets(term, i == 0, i == args.len() - 1) {
                term_tex = self.add_parens(&term_tex);
            }
            if !unit && ends_with_number(&last_term_tex) && starts_with_number(&term_tex) {
                // between two numbers
                tex.push_str(&self.mul_symbol_latex_numbers);
            } else if !tex.is_empty() {
                tex.push_str(&self.mul_symbol_latex);
            }
            tex.push_str(&term_tex);
            last_term_tex = term_tex;
        }
        tex
    }

    /// `_print_Mul` (also called for a Pow with a negative exponent).
    pub fn print_Mul(&self, e: &Expr) -> String {
        let separator = &self.mul_symbol_latex;
        // Check for unevaluated Mul. In this case we need to make sure the
        // identities are visible, multiple Rational factors are not combined
        // etc so we display in a straight-forward form that fully preserves
        // all args and their order.
        if e.is_Mul() {
            let args = e.args();
            if args[0].is_cls(C::One) || args[1..].iter().any(|a| a.is_a(Tag::Number)) {
                return self.mul_convert_args(args);
            }
        }

        let mut expr = e.clone();
        let mut include_parens = false;
        let mut tex = String::new();
        if expr.could_extract_minus_sign() {
            expr = neg(&expr);
            tex.push_str("- ");
            if expr.is_Add() {
                tex.push('(');
                include_parens = true;
            }
        }

        let (numer, denom) = crate::exprtools::fraction(&expr, true);

        let one_over_one = crate::power::pow_with(&s::one(), &s::negative_one(), false);
        if denom.is_cls(C::One) && !expr.args().contains(&one_over_one) {
            // use the original expression here, since fraction() may have
            // altered it when producing numer and denom
            if e.is_Pow() && expr == *e {
                // Printing it calls this method again: SymPy never returns
                // for b**-2 when b**2 evaluates to 1, as Abs(1)**2 does.
                raise(
                    ErrorKind::RecursionError,
                    "maximum recursion depth exceeded",
                );
            }
            tex.push_str(&self.mul_convert(&expr));
        } else {
            let snumer = self.mul_convert(&numer);
            let sdenom = self.mul_convert(&denom);
            let words = |x: &str| {
                x.split(crate::parsing::pyrepr::isspace)
                    .filter(|w| !w.is_empty())
                    .count()
            };
            let ldenom = words(&sdenom);
            let too_long = |x: &str, ratio: f64| words(x) as f64 > ratio * ldenom as f64;
            if self.settings.fold_short_frac == Some(true) && ldenom <= 2 && !sdenom.contains('^') {
                // handle short fractions
                if self.needs_mul_brackets(&numer, false, false) {
                    tex.push_str(&format!(r"\left({snumer}\right) / {sdenom}"));
                } else {
                    tex.push_str(&format!("{snumer} / {sdenom}"));
                }
            } else if let Some(ratio) = self
                .settings
                .long_frac_ratio
                .filter(|&r| too_long(&snumer, r))
            {
                // handle long fractions
                if self.needs_mul_brackets(&numer, false, true) {
                    tex.push_str(&format!(
                        r"\frac{{1}}{{{sdenom}}}{separator}\left({snumer}\right)"
                    ));
                } else if numer.is_Mul() {
                    // split a long numerator
                    let mut a = s::one();
                    let mut b = s::one();
                    for x in numer.args() {
                        if self.needs_mul_brackets(x, false, false)
                            || too_long(&self.mul_convert(&ops::mul(&a, x)), ratio)
                            || (b.is_commutative() == Some(false)
                                && x.is_commutative() == Some(false))
                        {
                            b = ops::mul(&b, x);
                        } else {
                            a = ops::mul(&a, x);
                        }
                    }
                    let brackets = self.needs_mul_brackets(&b, false, true);
                    let (a, mut b) = (self.mul_convert(&a), self.mul_convert(&b));
                    if brackets {
                        b = self.add_parens(&b);
                    }
                    tex.push_str(&format!(r"\frac{{{a}}}{{{sdenom}}}{separator}{b}"));
                } else {
                    tex.push_str(&format!(r"\frac{{1}}{{{sdenom}}}{separator}{snumer}"));
                }
            } else {
                tex.push_str(&format!(r"\frac{{{snumer}}}{{{sdenom}}}"));
            }
        }

        if include_parens {
            tex.push(')');
        }
        tex
    }

    /// `_print_Pow`.
    pub fn print_Pow(&self, e: &Expr) -> String {
        let (base, exp) = (e.arg(0), e.arg(1));
        // Treat x**Rational(1,n) as special case
        if exp.is_Rational() {
            let (p, q) = (exp.p(), exp.q());
            let is_negative = p.is_negative();
            if (p.is_one() || (-&p).is_one()) && !q.is_one() && self.settings.root_notation {
                let base = self.print(base);
                let tex = if q == Int::from(2) {
                    format!(r"\sqrt{{{base}}}")
                } else if self.settings.itex {
                    format!(r"\root{{{}}}{{{base}}}", py_int_str(&q))
                } else {
                    format!(r"\sqrt[{}]{{{base}}}", py_int_str(&q))
                };
                return if is_negative {
                    format!(r"\frac{{1}}{{{tex}}}")
                } else {
                    tex
                };
            } else if self.settings.fold_frac_powers && !q.is_one() {
                let mut tex = self.parenthesize(base, PREC_POW, false);
                // issue #12886: add parentheses for superscripts raised to powers
                if base.is_Symbol() {
                    tex = self.parenthesize_super(tex);
                }
                let pq = format!("{}/{}", py_int_str(&p), py_int_str(&q));
                if base.is_Function() {
                    return self.print_with_exp(base, &pq);
                }
                return format!("{tex}^{{{pq}}}");
            } else if is_negative && base.is_commutative() == Some(true) {
                // special case for 1^(-x), issue 9216
                if eq_int(base, 1) {
                    return format!("{}^{{{}}}", str_of(base), str_of(exp));
                }
                // special case for (1/x)^(-y) and (-1/-x)^(-y), issue 20252
                if base.is_Rational() && base.p().is_one() {
                    let frac = format!(r"\frac{{1}}{{{}}}", py_int_str(&base.q()));
                    return if eq_int(exp, -1) {
                        format!(r"\frac{{1}}{{{frac}}}")
                    } else {
                        format!(r"\frac{{1}}{{({frac})^{{{}}}}}", str_of(&ops::abs(exp)))
                    };
                }
                // things like 1/x
                return self.called("_print_Mul", e, || self.print_Mul(e));
            }
        }
        if base.is_Function() {
            return self.print_with_exp(base, &self.print(exp));
        }
        // self._helper_print_standard_power(expr, r"%s^{%s}")
        let exp = self.print(exp);
        self.standard_power(base, |tex| format!("{tex}^{{{exp}}}"))
    }

    /// `self._helper_print_standard_power(expr, template)`, for an `expr`
    /// with this `base`.
    pub(super) fn standard_power(
        &self,
        base: &Expr,
        template: impl FnOnce(&str) -> String,
    ) -> String {
        // issue #12886: add parentheses around superscripts raised to powers
        let mut tex = self.parenthesize(base, PREC_POW, false);
        if base.is_Symbol() {
            tex = self.parenthesize_super(tex);
        } else if base.is_Float() {
            tex = format!("{{{tex}}}");
        } else if base.is_cls(C::Derivative)
            && let Some(dotted) = tex
                .strip_prefix(r"\left(")
                .and_then(|t| t.strip_suffix(r"\right)"))
            && [r"\dot", r"\ddot", r"\dddot"]
                .iter()
                .any(|d| dotted.starts_with(d))
        {
            // don't use parentheses around dotted derivative
            tex = dotted.to_string();
        }
        template(&tex)
    }

    // ----- functions -----

    /// `adjoint._latex`, which `Dagger` of sympy.physics.quantum inherits.
    pub(crate) fn adjoint_latex(&self, e: &Expr, exp: Option<&str>) -> String {
        do_exponent(format!(r"{}^{{\dagger}}", self.print(arg(e, 0))), exp)
    }

    /// `_print_re` and `_print_im`.
    fn print_re_im(&self, e: &Expr, name: &str, gothic: &str, exp: Option<&str>) -> String {
        let x = self.parenthesize(arg(e, 0), PREC_ATOM, false);
        let tex = if self.settings.gothic_re_im {
            format!("{gothic}{{{x}}}")
        } else {
            format!(r"\operatorname{{{name}}}{{{x}}}")
        };
        do_exponent(tex, exp)
    }

    /// `self._hprint_Function(func)`: a function's name, as the LaTeX
    /// command of that name, as is when it is a single letter, and inside
    /// `\operatorname{}` otherwise.
    fn hprint_Function(&self, func: &str) -> String {
        let func = self.deal_with_super_sub(func, false);
        if ACCEPTED_LATEX_FUNCTIONS.contains(&func.as_str()) {
            return format!("\\{func}");
        }
        let first = func.chars().next().map_or(0, char::len_utf8);
        let superscript = func.find('^');
        let subscript = func.find('_');
        // `len(func) == 1`, or a sub- or superscript right after one letter
        if first > 0
            && (func.len() == first
                || func.starts_with('\\')
                || subscript == Some(first)
                || superscript == Some(first))
        {
            return func;
        }
        // (an index of 0 is not `> 0`)
        let after = |i: Option<usize>| i.filter(|&i| i > 0);
        let split = match (after(superscript), after(subscript)) {
            (Some(i), Some(j)) => i.min(j),
            (Some(i), None) | (None, Some(i)) => i,
            (None, None) => func.len(),
        };
        format!(r"\operatorname{{{}}}{}", &func[..split], &func[split..])
    }

    /// `_print_Function(expr, exp)`.
    fn print_Function(&self, e: &Expr, exp: Option<&str>) -> String {
        let args = self.print_all(e.args());
        let mut func = e.class_name().to_string();
        // If it is applicable to fold the argument brackets
        let mut can_fold_brackets = self.settings.fold_func_brackets
            && args.len() == 1
            && !self.needs_function_brackets(e.arg(0));
        // If we are dealing with a power-style inverse trig function
        let mut inv_trig_power_case = false;

        // If the function is an inverse trig function, handle the style
        if matches!(
            func.as_str(),
            "asin"
                | "acos"
                | "atan"
                | "acsc"
                | "asec"
                | "acot"
                | "asinh"
                | "acosh"
                | "atanh"
                | "acsch"
                | "asech"
                | "acoth"
        ) {
            match self.settings.inv_trig_style.as_str() {
                "full" => {
                    let prefix = if func.ends_with('h') { "ar" } else { "arc" };
                    func = format!("{prefix}{}", &func[1..]);
                }
                "power" => {
                    func.remove(0);
                    inv_trig_power_case = true;
                    // Can never fold brackets if we're raised to a power
                    if exp.is_some() {
                        can_fold_brackets = false;
                    }
                }
                _ => {}
            }
        }
        let accepted = ACCEPTED_LATEX_FUNCTIONS.contains(&func.as_str());

        let mut name = if inv_trig_power_case {
            if accepted {
                format!(r"\{func}^{{-1}}")
            } else {
                format!(r"\operatorname{{{func}}}^{{-1}}")
            }
        } else {
            let func_tex = self.hprint_Function(&func);
            match exp {
                Some(exp) => format!("{}^{{{exp}}}", self.parenthesize_super(func_tex)),
                None => func_tex,
            }
        };
        if can_fold_brackets {
            // Wrap argument safely to avoid parse-time conflicts with the
            // function name itself
            name.push_str(if accepted { " {%s}" } else { "%s" });
        } else {
            name.push_str(r"{\left(%s \right)}");
        }
        if inv_trig_power_case && let Some(exp) = exp {
            name.push_str(&format!("^{{{exp}}}"));
        }
        percent(&name, &args.join(","))
    }

    /// `_print_Piecewise`.
    fn print_Piecewise(&self, e: &Expr) -> String {
        let last = e
            .args()
            .len()
            .checked_sub(1)
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"));
        let ecpairs: Vec<String> = e
            .args()
            .iter()
            .enumerate()
            .map(|(i, ec)| {
                let ec = items(ec, 2);
                if i == last && ec[1].is_cls(C::BooleanTrue) {
                    format!(r"{} & \text{{otherwise}}", self.print(&ec[0]))
                } else {
                    format!(
                        r"{} & \text{{for}}\: {}",
                        self.print(&ec[0]),
                        self.print(&ec[1])
                    )
                }
            })
            .collect();
        format!(r"\begin{{cases}} {} \end{{cases}}", ecpairs.join(r" \\"))
    }

    // ----- calculus -----

    /// `_print_Derivative`.
    fn print_Derivative(&self, e: &Expr) -> String {
        let expr = e.arg(0);
        let diff_symbol = if requires_partial(expr) {
            r"\partial"
        } else {
            &self.diff_operator_latex
        };

        let mut tex = String::new();
        let mut dim = s::zero();
        for vc in e.args()[1..].iter().rev() {
            let [x, num] = items(vc, 2) else {
                raise(ErrorKind::ValueError, "too many values to unpack")
            };
            dim = ops::add(&dim, num);
            if eq_int(num, 1) {
                tex.push_str(&format!("{diff_symbol} {}", self.print(x)));
            } else {
                tex.push_str(&format!(
                    "{diff_symbol} {}^{{{}}}",
                    self.parenthesize_super(self.print(x)),
                    self.print(num)
                ));
            }
        }
        let tex = if eq_int(&dim, 1) {
            format!(r"\frac{{{diff_symbol}}}{{{tex}}}")
        } else {
            format!(r"\frac{{{diff_symbol}^{{{}}}}}{{{tex}}}", self.print(&dim))
        };

        let is_neg = e.args().iter().any(Expr::could_extract_minus_sign);
        format!(
            "{tex} {}",
            self.parenthesize_neg(expr, PREC_MUL, is_neg, true)
        )
    }

    /// `_print_Subs`.
    fn print_Subs(&self, e: &Expr) -> String {
        let [expr, old, new] = unpack(e);
        let latex_expr = self.print(expr);
        let latex_subs: Vec<String> = items(old, 0)
            .iter()
            .zip(items(new, 0))
            .map(|(o, n)| format!("{}={}", self.print(o), self.print(n)))
            .collect();
        format!(
            r"\left. {latex_expr} \right|_{{\substack{{ {} }}}}",
            latex_subs.join(r"\\ ")
        )
    }

    /// `_print_Integral`.
    fn print_Integral(&self, e: &Expr) -> String {
        let d = &self.diff_operator_latex;
        let limits: Vec<&[Expr]> = e.args()[1..].iter().map(|l| items(l, 0)).collect();
        let mut tex = String::new();
        let mut symbols = String::new();

        // Only up to \iiiint exists
        if limits.len() <= 4 && limits.iter().all(|l| l.len() == 1) {
            tex = format!(r"\i{}nt", "i".repeat(limits.len().saturating_sub(1)));
            for l in &limits {
                symbols.push_str(&format!(r"\, {d}{}", self.print(&l[0])));
            }
        } else {
            for lim in limits.iter().rev() {
                let symbol = lim
                    .first()
                    .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"));
                tex.push_str(r"\int");
                if lim.len() > 1 {
                    if self.settings.mode != "inline" && !self.settings.itex {
                        tex.push_str(r"\limits");
                    }
                    if lim.len() == 3 {
                        tex.push_str(&format!(
                            "_{{{}}}^{{{}}}",
                            self.print(&lim[1]),
                            self.print(&lim[2])
                        ));
                    }
                    if lim.len() == 2 {
                        tex.push_str(&format!("^{{{}}}", self.print(&lim[1])));
                    }
                }
                symbols.insert_str(0, &format!(r"\, {d}{}", self.print(symbol)));
            }
        }

        let is_neg = e.args().iter().any(Expr::could_extract_minus_sign);
        format!(
            "{tex} {}{symbols}",
            self.parenthesize_neg(e.arg(0), PREC_MUL, is_neg, true)
        )
    }

    /// `_print_Sum` and `_print_Product`.
    fn print_Sum(&self, e: &Expr, op: &str) -> String {
        let limits = &e.args()[1..];
        let three = |l: &Expr| -> [String; 3] {
            let l = self.print_all(items(l, 0));
            <[String; 3]>::try_from(l).unwrap_or_else(|_| {
                raise(ErrorKind::TypeError, "wrong number of arguments to format")
            })
        };
        let mut tex = if limits.len() == 1 {
            let [x, a, b] = three(&limits[0]);
            format!(r"\{op}_{{{x}={a}}}^{{{b}}} ")
        } else {
            let l: Vec<String> = limits
                .iter()
                .map(|l| {
                    // (indexed, so more than three items are fine)
                    let l = items(l, 3);
                    format!(
                        r"{} \leq {} \leq {}",
                        self.print(&l[1]),
                        self.print(&l[0]),
                        self.print(&l[2])
                    )
                })
                .collect();
            format!(r"\{op}_{{\substack{{{}}}}} ", l.join(r"\\"))
        };
        let function = self.print(e.arg(0));
        if e.arg(0).is_Add() {
            tex.push_str(&self.add_parens(&function));
        } else {
            tex.push_str(&function);
        }
        tex
    }

    /// `_print_Limit`.
    fn print_Limit(&self, e: &Expr) -> String {
        let [expr, z, z0, dir] = unpack(e);
        let mut tex = format!(r"\lim_{{{} \to {}", self.print(z), self.print(z0));
        if !(str_of(dir) == "+-" || z0.is_cls(C::Infinity) || z0.is_cls(C::NegativeInfinity)) {
            tex.push_str(&format!("^{}", self.print(dir)));
        }
        tex.push('}');
        let expr_tex = self.print(expr);
        if expr.is_a(Tag::AssocOp) {
            format!("{tex}{}", self.add_parens(&expr_tex))
        } else {
            format!("{tex} {expr_tex}")
        }
    }

    /// `_print_Order`.
    fn print_Order(&self, e: &Expr) -> String {
        let mut s = self.print(e.arg(0));
        let vp: Vec<&[Expr]> = e.args()[1..].iter().map(|x| items(x, 2)).collect();
        let column = |i: usize| -> Vec<Expr> { vp.iter().map(|x| x[i].clone()).collect() };
        if vp.iter().any(|x| !eq_int(&x[1], 0)) || vp.len() > 1 {
            s.push_str("; ");
            if vp.len() > 1 {
                s.push_str(&self.print_tuple(self.print_all(&column(0))));
            } else {
                s.push_str(&self.print(&vp[0][0]));
            }
            s.push_str(r"\rightarrow ");
            if vp.len() > 1 {
                s.push_str(&self.print_tuple(self.print_all(&column(1))));
            } else {
                s.push_str(&self.print(&vp[0][1]));
            }
        }
        format!(r"O\left({s}\right)")
    }

    // ----- logic -----

    /// `_print_Relational`.
    fn print_Relational(&self, e: &Expr) -> String {
        let itex = self.settings.itex;
        let op = match crate::relational::rel_op(e) {
            "==" => "=",
            ">" if itex => r"\gt",
            "<" if itex => r"\lt",
            ">=" => r"\geq",
            "<=" => r"\leq",
            "!=" => r"\neq",
            op => op,
        };
        format!("{} {op} {}", self.print(e.arg(0)), self.print(e.arg(1)))
    }

    /// `_print_Not`.
    fn print_Not(&self, e: &Expr) -> String {
        let x = arg(e, 0);
        match x.cls() {
            C::Equivalent => self.print_sorted_LogOp(x, r"\not\Leftrightarrow"),
            C::Implies => self.print_LogOp(x.args(), r"\not\Rightarrow"),
            _ if x.is_Boolean() => format!(r"\neg \left({}\right)", self.print(x)),
            _ => format!(r"\neg {}", self.print(x)),
        }
    }

    /// `self._print_LogOp(args, char)`.
    fn print_LogOp(&self, args: &[Expr], char: &str) -> String {
        if args.is_empty() {
            raise(ErrorKind::IndexError, "list index out of range");
        }
        let parts: Vec<String> = args
            .iter()
            .map(|x| {
                let tex = self.print(x);
                if x.is_Boolean() && !x.flag(Flag::Not) {
                    self.add_parens(&tex)
                } else {
                    tex
                }
            })
            .collect();
        parts.join(&format!(" {char} "))
    }

    /// `self._print_LogOp(sorted(e.args, key=default_sort_key), char)`.
    fn print_sorted_LogOp(&self, e: &Expr, char: &str) -> String {
        let mut args = e.args().to_vec();
        crate::compare::sorted_default(&mut args);
        self.print_LogOp(&args, char)
    }

    // ----- containers and sets -----

    /// `_print_tuple`, of printed items.
    fn print_tuple(&self, items: Vec<String>) -> String {
        let sep = match self.settings.decimal_separator.as_str() {
            "comma" => ";",
            "period" => ",",
            _ => unknown_separator(),
        };
        if let [x] = items.as_slice() {
            // 1-tuple needs a trailing separator
            format!(r"\left( {x}{sep}\right)")
        } else {
            format!(r"\left( {}\right)", items.join(&format!(r"{sep} \  ")))
        }
    }

    /// `_print_set`, of printed items.
    fn print_set(&self, items: Vec<String>) -> String {
        let sep = match self.settings.decimal_separator.as_str() {
            "comma" => "; ",
            "period" => ", ",
            _ => unknown_separator(),
        };
        format!(r"\left\{{{}\right\}}", items.join(sep))
    }

    /// `_print_Union`, `_print_Intersection` and `_print_Complement`.
    fn print_set_op(&self, e: &Expr, op: &str) -> String {
        let prec = precedence_traditional(e);
        let args: Vec<String> = e
            .args()
            .iter()
            .map(|i| self.parenthesize(i, prec, false))
            .collect();
        args.join(op)
    }

    /// `_print_Interval`.
    fn print_Interval(&self, e: &Expr) -> String {
        let [start, end, left_open, right_open] = unpack(e);
        if py_eq(start, end) {
            return format!(r"\left\{{{}\right\}}", self.print(start));
        }
        let left = if left_open.truthy() { '(' } else { '[' };
        let right = if right_open.truthy() { ')' } else { ']' };
        format!(
            r"\left{left}{}, {}\right{right}",
            self.print(start),
            self.print(end)
        )
    }

    /// `_print_SeqFormula`, which prints every kind of sequence.
    fn print_SeqFormula(&self, e: &Expr) -> String {
        use crate::series::sequences as seq;
        let (start, stop) = (seq::start(e), seq::stop(e));
        if !start.free_symbols().is_empty() || !stop.free_symbols().is_empty() {
            if !e.is_cls(C::SeqFormula) {
                raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'formula'", e.class_name()),
                );
            }
            return format!(
                r"\left\{{{}\right\}}_{{{}={}}}^{{{}}}",
                self.print(&seq::generator(e)),
                self.print(&seq::variables(e)[0]),
                self.print(&start),
                self.print(&stop)
            );
        }
        let four = Expr::integer(4);
        const DOTS: &str = r"\ldots";
        let printset = if start.is_cls(C::NegativeInfinity) {
            let term = |i: i64| seq::coeff(e, &ops::sub(&stop, &Expr::integer(i)));
            let mut out = vec![DOTS.to_string()];
            out.extend(self.print_all(&[term(3), term(2), term(1), seq::coeff(e, &stop)]));
            out
        } else if stop.is_cls(C::Infinity) || crate::relational::gt(&seq::length(e), &four).truthy()
        {
            let mut out = self.print_all(&seq::slice(e, None, Some(&four), None));
            out.push(DOTS.to_string());
            out
        } else {
            self.print_all(&seq::terms(e))
        };
        format!(r"\left[{}\right]", printset.join(", "))
    }

    /// `_print_FourierSeries`.
    fn print_FourierSeries(&self, e: &Expr) -> String {
        if let Some(a0) = super::fourier_constant(e) {
            return self.print(&a0);
        }
        let sum = crate::series::fourier::truncate(e, Some(3));
        let sum = self.called("_print_Add", &sum, || self.print_Add(&sum, None));
        format!(r"{sum} + \ldots")
    }

    /// `_print_Range`.
    fn print_Range(&self, e: &Expr) -> String {
        use crate::sets::range;
        let [start, stop, step] = unpack(e);
        let infinite = |x: &Expr| x.is_infinite() == Some(true);
        const DOTS: &str = r"\ldots";
        let int = |i: i64| i.to_string();
        let p = |x: &Expr| self.print(x);

        let printset: Vec<String> = if infinite(start) && infinite(stop) {
            let (a, b) = if step.is_positive() == Some(true) {
                (-1, 1)
            } else {
                (1, -1)
            };
            vec![DOTS.into(), int(a), int(0), int(b), DOTS.into()]
        } else if infinite(start) {
            let last = range::last(e);
            vec![DOTS.into(), p(&ops::sub(&last, step)), p(&last)]
        } else if infinite(stop) {
            let mut it = range::first(e, 2);
            it.resize_with(2, || raise(ErrorKind::ValueError, "StopIteration"));
            vec![p(&it[0]), p(&it[1]), DOTS.into()]
        } else if range::is_empty(e).is_some() {
            let size = range::size(e);
            if ops::lt(&size, &Expr::integer(4)).is_cls(C::BooleanTrue) {
                range::first(e, 4).iter().map(p).collect()
            } else if range::is_iterable(e) {
                let it = range::first(e, 2);
                vec![p(&it[0]), p(&it[1]), DOTS.into(), p(&range::last(e))]
            } else {
                return self.print_symbolic_range(e);
            }
        } else {
            return self.print_symbolic_range(e);
        };
        format!(r"\left\{{{}\right\}}", printset.join(", "))
    }

    /// `_print_symbolic_range()`: a symbolic Range that cannot be resolved.
    fn print_symbolic_range(&self, e: &Expr) -> String {
        let args = e.args();
        let unit_step = eq_int(&args[2], 1);
        let shown = match (eq_int(&args[0], 0), unit_step) {
            (true, true) => &args[1..2],
            (false, true) => &args[..2],
            _ => args,
        };
        format!(
            r"\text{{Range}}\left({}\right)",
            self.print_all(shown).join(", ")
        )
    }

    /// `_print_Idx`.
    fn print_Idx(&self, e: &Expr) -> String {
        let label = self.print(arg(e, 0));
        // self.lower, self.upper: args[1][0] and args[1][1], or None
        let bounds = e.args().get(1).map_or(&[][..], |r| items(r, 0));
        if let Some(upper) = bounds.get(1) {
            let upper = self.print(upper);
            let lower = self.print(&bounds[0]);
            return format!(r"{{{label}}}_{{{lower}\mathrel{{..}}\nobreak {upper}}}");
        }
        // if no bounds are defined this just prints the label
        label
    }
}

/// `expr.args[i]`.
pub(super) fn arg(e: &Expr, i: usize) -> &Expr {
    e.args()
        .get(i)
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
}

/// `a, b, ... = expr.args`.
pub(super) fn unpack<const N: usize>(e: &Expr) -> &[Expr; N] {
    <&[Expr; N]>::try_from(e.args()).unwrap_or_else(|_| {
        raise(
            ErrorKind::ValueError,
            format!("cannot unpack {} args into {N}", e.args().len()),
        )
    })
}

/// `latex(expr)`.
pub fn latex(e: &Expr) -> String {
    latex_with(e, LatexSettings::default())
}

/// `latex(expr, **settings)`.
pub fn latex_with(e: &Expr, settings: LatexSettings) -> String {
    LatexPrinter::new(settings).doprint(e)
}

/// `latex(obj, **settings)` for any Python object.
pub fn latex_obj(o: &Obj, settings: LatexSettings) -> String {
    LatexPrinter::new(settings).doprint_obj(o)
}

/// `multiline_latex(lhs, rhs, terms_per_line, environment, use_dots)`: an
/// equation with one or more terms of `rhs` per line. (SymPy passes any
/// printer settings on as `LatexPrinter(**settings)`, which raises
/// `TypeError`, so there are none here.)
pub fn multiline_latex(
    lhs: &super::Obj,
    rhs: &Expr,
    terms_per_line: i64,
    environment: &str,
    use_dots: bool,
) -> String {
    let l = LatexPrinter::new(LatexSettings::default());
    let (mut result, first_term, nonumber, doubleet) = match environment {
        "eqnarray" => (r"\begin{eqnarray}".to_string(), "& = &", r"\nonumber", true),
        "IEEEeqnarray" => (
            r"\begin{IEEEeqnarray}{rCl}".to_string(),
            "& = &",
            r"\nonumber",
            true,
        ),
        "align*" => (r"\begin{align*}".to_string(), "= &", "", false),
        _ => raise(
            ErrorKind::ValueError,
            format!("Unknown environment: {environment}"),
        ),
    };
    result.push('\n');
    let dots = if use_dots { r"\dots" } else { "" };
    let terms = crate::compare::as_ordered_terms(rhs, None);
    let n_terms = terms.len();
    let mut term_count = 1;
    for (i, term) in terms.into_iter().enumerate() {
        let mut term = term;
        let mut term_start = "";
        let mut term_end = String::new();
        let mut sign = "+";
        if term_count > terms_per_line {
            term_start = if doubleet { "& & " } else { "& " };
            term_count = 1;
        }
        if term_count == terms_per_line && i < n_terms - 1 {
            // End of line, and there are terms remaining
            term_end = format!("{dots}{nonumber}\\\\\n");
        }
        if eq_int(&crate::compare::as_ordered_factors(&term, None)[0], -1) {
            term = ops::mul(&s::negative_one(), &term);
            sign = "-";
        }
        if i == 0 {
            // beginning
            if sign == "+" {
                sign = "";
            }
            result.push_str(&format!(
                "{} {first_term}{sign} {} {term_end}",
                l.doprint_obj(lhs),
                l.doprint(&term)
            ));
        } else {
            result.push_str(&format!(
                "{term_start}{sign} {} {term_end}",
                l.doprint(&term)
            ));
        }
        term_count += 1;
    }
    result.push_str(&format!("\n\\end{{{environment}}}"));
    result
}
