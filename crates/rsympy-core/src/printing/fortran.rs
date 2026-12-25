//! `sympy.printing.fortran`: the printer of Fortran code.

use super::codeprinter::{CodePrinter, Target, holds, is_valued, need_default};
use super::precedence::prec;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// `self._lead`: what the lines of a source format start with.
struct Lead {
    code: &'static str,
    cont: &'static str,
    comment: &'static str,
}

/// `-I*x`.
fn over_i(x: &Expr) -> Expr {
    ops::mul(&super::neg(&s::imaginary_unit()), x)
}

fn eq(a: &Expr, b: &Expr) -> Expr {
    crate::relational::equality(a, b)
}

#[allow(non_snake_case)]
impl CodePrinter {
    /// `self._settings["standard"]`.
    fn fortran_standard(&self) -> i64 {
        self.int_setting("standard").expect("checked when made")
    }

    fn fortran_lead(&self) -> Lead {
        match self.str_setting("source_format") {
            "fixed" => Lead {
                code: "      ",
                cont: "     @ ",
                comment: "C     ",
            },
            "free" => Lead {
                code: "",
                cont: "      ",
                comment: "! ",
            },
            f => raise(ErrorKind::ValueError, format!("Unknown source format: {f}")),
        }
    }

    /// The methods of `FCodePrinter`.
    pub(super) fn fortran_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_Symbol" => self.print_fortran_Symbol(e),
            "_print_NumberSymbol" => self.register_number_symbol(e),
            "_print_sign" => self.print_fortran_sign(e.arg(0)),
            "_print_Piecewise" => self.print_fortran_piecewise(e, Target::Expression),
            "_print_Add" => self.print_fortran_Add(e),
            "_print_Function" => {
                // All constant function args are evaluated as floats
                let n = self.precision();
                let args = e.args().iter().map(|a| crate::evalf::N(a, n)).collect();
                let new = e.func(args);
                match new.is_Function() {
                    true => self.print_Function(&new),
                    false => self.print(&new),
                }
            }
            "_print_Mod" => {
                // Fortran has the functions mod() and modulo(). modulo()
                // behaves the same wrt to the sign of the arguments as Python
                // and SymPy's modulus computations (% and Mod()) but is not
                // available in Fortran 66 or Fortran 77, thus we raise an
                // error.
                if self.fortran_standard() <= 77 {
                    raise(
                        ErrorKind::NotImplementedError,
                        "Python % operator and SymPy's Mod() function are not supported by \
                         Fortran 66 or 77 standards.",
                    );
                }
                let (x, y) = (self.print(e.arg(0)), self.print(e.arg(1)));
                format!("      modulo({x}, {y})")
            }
            "_print_ImaginaryUnit" => "cmplx(0,1)".to_string(),
            "_print_Mul" => {
                // print complex numbers nicely in Fortran.
                if e.is_number() && holds(e.is_imaginary()) {
                    return format!("cmplx(0,{})", self.print(&over_i(e)));
                }
                self.print_Mul(e)
            }
            "_print_Pow" => self.print_fortran_Pow(e),
            "_print_Rational" => format!("{}.0d0/{}.0d0", e.p(), e.q()),
            "_print_Float" => {
                let printed = self.base.print_Float(e);
                match printed.split_once('e') {
                    Some((m, x)) => format!("{m}d{x}"),
                    None => format!("{printed}d0"),
                }
            }
            "_print_Relational" => {
                let (lhs, rhs) = (self.print(e.arg(0)), self.print(e.arg(1)));
                let op = match crate::relational::rel_op(e) {
                    "!=" => "/=",
                    op => op,
                };
                format!("{lhs} {op} {rhs}")
            }
            "_print_Indexed" => {
                let indices = self.comma(&e.args()[1..]);
                format!("{}({indices})", self.print(e.arg(0).arg(0)))
            }
            "_print_Infinity" => "(huge(0d0) + 1)".to_string(),
            "_print_BooleanTrue" => ".true.".to_string(),
            "_print_BooleanFalse" => ".false.".to_string(),
            _ => not_ported(format!("FCodePrinter.{name}")),
        }
    }

    /// `_print_Symbol`: Fortran does not tell upper and lower case apart, so
    /// that names may have to be changed.
    fn print_fortran_Symbol(&self, e: &Expr) -> String {
        let mangling = match self.setting("name_mangling") {
            Some(super::Obj::Bool(b)) => *b,
            _ => not_ported("this name_mangling"),
        };
        if !mangling {
            return self.print_Symbol(e);
        }
        let known = |p: &Self| {
            let symbols = p.mangled_symbols.borrow();
            let found = symbols.iter().find(|(k, _)| k == e);
            found.map(|(_, v)| v.clone())
        };
        let mangled = known(self).unwrap_or_else(|| {
            let original = e.name().expect("a Symbol");
            let mut name = original.to_string();
            let mut symbols = self.mangled_symbols.borrow_mut();
            // self.used_name: the names given so far
            while symbols
                .iter()
                .any(|(_, v)| v.name().expect("a Symbol").to_lowercase() == name.to_lowercase())
            {
                name.push('_');
            }
            let new = match name == original {
                true => e.clone(),
                false => crate::symbol::symbol(&name),
            };
            symbols.push((e.clone(), new.clone()));
            new
        });
        self.print_Symbol(&mangled)
    }

    /// `merge(...)` needs Fortran 95.
    fn need_95(&self) {
        if self.fortran_standard() < 95 {
            raise(
                ErrorKind::NotImplementedError,
                "merge requires Fortran 95 or newer",
            );
        }
    }

    /// `_print_sign`.
    fn print_fortran_sign(&self, arg: &Expr) -> String {
        self.need_95();
        let zero = s::zero();
        // (literal_dp(0) is a Float)
        let float_zero = crate::numbers::float_from_f64(0.0);
        if holds(arg.is_integer()) {
            let cond = self.print_literal_eq(&eq(arg, &zero));
            format!("merge(0, isign(1, {}), {cond})", self.print(arg))
        } else if holds(arg.is_complex()) || holds(arg.is_infinite()) {
            let abs = crate::functions::abs(arg);
            let cond = self.print_literal_eq(&eq(&abs, &float_zero));
            let unit = self.print(&ops::div(arg, &abs));
            format!("merge(cmplx(0d0, 0d0), {unit}, {cond})")
        } else {
            let cond = self.print_literal_eq(&eq(arg, &float_zero));
            format!("merge(0d0, dsign(1d0, {}), {cond})", self.print(arg))
        }
    }

    /// Prints an equality with a `literal_dp(0)`, which prints as `0d0`.
    fn print_literal_eq(&self, e: &Expr) -> String {
        if e.is_cls(C::Equality) && e.arg(1).is_Float() {
            return format!("{} == 0d0", self.print(e.arg(0)));
        }
        self.print(e)
    }

    /// `_print_Piecewise`.
    pub(super) fn print_fortran_piecewise(&self, e: &Expr, target: Target<'_>) -> String {
        need_default(e);
        let target = match super::codegen_nodes::has_assignment(e) {
            true => Target::Statements,
            false => target,
        };
        let pieces = e.args();
        if let Target::Expression = target {
            if self.fortran_standard() < 95 {
                // `merge` is not supported prior to F95
                raise(
                    ErrorKind::NotImplementedError,
                    "Using Piecewise as an expression using inline operators is not supported \
                     in standards earlier than Fortran95.",
                );
            }
            // Only supported in F95 and newer: The piecewise was used in an
            // expression, need to do inline operators. This has the downside
            // that inline operators will not work for statements that span
            // multiple lines (Matrix or Indexed expressions).
            let (last, rest) = pieces.split_last().expect("a Piecewise has pieces");
            let mut code = self.print(last.arg(0));
            for p in rest.iter().rev() {
                let (value, cond) = (self.print(p.arg(0)), self.print(p.arg(1)));
                code = format!("merge({value}, {code}, {cond})");
            }
            return code;
        }
        let mut lines = Vec::new();
        for (i, p) in pieces.iter().enumerate() {
            if i == 0 {
                lines.push(format!("if ({}) then", self.print(p.arg(1))));
            } else if i == pieces.len() - 1 {
                lines.push("else".to_string());
            } else {
                lines.push(format!("else if ({}) then", self.print(p.arg(1))));
            }
            lines.push(self.print_piece(p.arg(0), target));
        }
        lines.push("end if".to_string());
        lines.join("\n")
    }

    /// `_print_Add`: print complex numbers nicely in Fortran.
    fn print_fortran_Add(&self, e: &Expr) -> String {
        // collect the purely real and purely imaginary parts:
        let (mut real, mut imaginary, mut mixed) = (vec![], vec![], vec![]);
        for arg in e.args() {
            if arg.is_number() && holds(arg.is_real()) {
                real.push(arg.clone());
            } else if arg.is_number() && holds(arg.is_imaginary()) {
                imaginary.push(arg.clone());
            } else {
                mixed.push(arg.clone());
            }
        }
        if imaginary.is_empty() {
            return self.base.print_Add(e, None);
        }
        let number = || {
            let (re, im) = (
                crate::add::add(real.clone()),
                crate::add::add(imaginary.clone()),
            );
            format!("cmplx({},{})", self.print(&re), self.print(&over_i(&im)))
        };
        if mixed.is_empty() {
            return number();
        }
        let term = crate::add::add(mixed.clone());
        let mut t = self.print(&term);
        let mut sign = "+";
        if let Some(rest) = t.strip_prefix('-') {
            sign = "-";
            t = rest.to_string();
        }
        if prec(&term) < prec(e) {
            t = format!("({t})");
        }
        format!("{} {sign} {t}", number())
    }

    /// `_print_Pow`.
    fn print_fortran_Pow(&self, e: &Expr) -> String {
        let (base, exp) = (e.arg(0), e.arg(1));
        if is_valued(exp, -1, 1) {
            return format!("1d0/{}", self.paren(base, e));
        }
        if is_valued(exp, 1, 2) {
            let x = self.print(base);
            // Fortran intrinsic sqrt() does not accept integer argument
            return match (holds(base.is_integer()), base.is_Number()) {
                (true, true) => format!("sqrt({x}.0d0)"),
                (true, false) => format!("sqrt(dble({x}))"),
                _ => format!("sqrt({x})"),
            };
        }
        self.base.print_Pow(e, false)
    }

    /// `_lead`, a dict.
    pub fn lead(&self) -> [(&'static str, &'static str); 3] {
        let l = self.fortran_lead();
        [("code", l.code), ("cont", l.cont), ("comment", l.comment)]
    }

    /// `_pad_leading_columns(lines)`.
    pub fn pad_leading_columns(&self, lines: Vec<String>) -> Vec<String> {
        let lead = self.fortran_lead();
        let pad = |l: &String| pad_leading_columns(&lead, l);
        lines.iter().map(pad).collect()
    }

    /// `_format_code(lines)`.
    pub(super) fn format_fortran(&self, code: Vec<String>) -> Vec<String> {
        self.wrap_fortran(self.indent_fortran(code))
    }

    /// `_wrap_fortran(lines)`: wrap long Fortran lines. A comment line is
    /// split at white space. Code lines are split with a more complex rule
    /// to give nice results.
    pub fn wrap_fortran(&self, lines: Vec<String>) -> Vec<String> {
        let lead = self.fortran_lead();
        let trailing = if lead.code.is_empty() { " &" } else { "" };
        let mut result = Vec::new();
        // `line[:pos]` and `line[pos:].lstrip()`
        fn cut(line: &[char], pos: usize) -> (String, Vec<char>) {
            let pos = pos.min(line.len());
            let rest = line[pos..].iter().copied();
            let rest = rest.skip_while(|c| c.is_whitespace()).collect();
            (line[..pos].iter().collect(), rest)
        }
        // `line.rfind(" ", from, to)`
        let rfind = |line: &[char], from: usize, to: usize| {
            let to = to.min(line.len());
            (from..to).rev().find(|&i| line[i] == ' ')
        };
        for text in lines {
            let mut line: Vec<char> = text.chars().collect();
            if text.starts_with(lead.comment) {
                // comment line
                if line.len() <= 72 {
                    result.push(text);
                    continue;
                }
                let (hunk, rest) = cut(&line, rfind(&line, 6, 72).unwrap_or(72));
                result.push(hunk);
                line = rest;
                while !line.is_empty() {
                    let pos = match rfind(&line, 0, 66) {
                        Some(pos) if line.len() >= 66 => pos,
                        _ => 66,
                    };
                    let (hunk, rest) = cut(&line, pos);
                    line = rest;
                    result.push(format!("{}{hunk}", lead.comment));
                }
            } else if text.starts_with(lead.code) {
                // code line
                let (mut start, mut end) = ("", 72);
                loop {
                    let (hunk, rest) = cut(&line, split_position(&line, end));
                    line = rest;
                    let more = if line.is_empty() { "" } else { trailing };
                    result.push(format!("{start}{}{more}", hunk.trim_end()));
                    if line.is_empty() {
                        break;
                    }
                    (start, end) = (lead.cont, 65);
                }
            } else {
                result.push(text);
            }
        }
        result
    }

    /// `indent_code(lines)`.
    pub(super) fn indent_fortran(&self, code: Vec<String>) -> Vec<String> {
        const INC: &[&str] = &["do ", "if(", "if ", "do\n", "else", "program", "interface"];
        const DEC: &[&str] = &[
            "end do",
            "enddo",
            "end if",
            "endif",
            "else",
            "end program",
            "end interface",
        ];
        let lead = self.fortran_lead();
        let free = lead.code.is_empty();
        let (mut level, mut cont_padding) = (0i64, 0);
        let mut new_code = Vec::new();
        for line in code {
            let line = line.trim_start_matches([' ', '\t']);
            if line.is_empty() || line == "\n" {
                new_code.push(line.to_string());
                continue;
            }
            let starts = |v: &[&str]| i64::from(v.iter().any(|k| line.starts_with(k)));
            level -= starts(DEC);
            let width = level * 3 + if free { cont_padding } else { 0 };
            let padded = format!("{}{line}", " ".repeat(width.max(0) as usize));
            new_code.push(match free {
                true => padded,
                false => pad_leading_columns(&lead, &padded),
            });
            cont_padding = if line.ends_with('&') || line.ends_with("&\n") {
                6
            } else {
                0
            };
            level += starts(INC);
        }
        match free {
            true => new_code,
            false => self.wrap_fortran(new_code),
        }
    }
}

fn pad_leading_columns(lead: &Lead, line: &str) -> String {
    match line.strip_prefix('!') {
        Some(comment) => format!("{}{}", lead.comment, comment.trim_start()),
        None => format!("{}{line}", lead.code),
    }
}

/// `split_pos_code(line, endpos)`: where to split a code line.
fn split_position(line: &[char], end: usize) -> usize {
    if line.len() <= end {
        return line.len();
    }
    let alnum = |c: char| c.is_ascii_alphanumeric() || "_+-.".contains(c);
    let white = |c: char| " \t()".contains(c);
    let splits = |pos: usize| {
        let (c, before) = (line[pos], line[pos - 1]);
        alnum(c) != alnum(before) || white(c) != white(before)
    };
    (1..=end).rev().find(|&pos| splits(pos)).unwrap_or(end)
}
