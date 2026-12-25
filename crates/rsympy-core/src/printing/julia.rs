//! `sympy.printing.julia` and `sympy.printing.octave`: the printers of
//! Julia and of Octave (and Matlab) code, which have much in common.

use super::codeprinter::{CodePrinter, Fraction, Target, holds, is_valued, need_default};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::misc::sqrt;
use crate::functions::special::bessel;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;

#[allow(non_snake_case)]
impl CodePrinter {
    /// The methods of `JuliaCodePrinter` and `OctaveCodePrinter`.
    pub(super) fn matlab_method(&self, class: &str, name: &str, e: &Expr) -> String {
        let julia = class == "JuliaCodePrinter";
        if name == "_print_Assignment" {
            return self.print_assignment(e.arg(0), e.arg(1));
        }
        // The name of a constant, or else its value as a declaration
        let constant = |name: &str| match self.flag("inline") {
            true => name.to_string(),
            false => self.print_NumberSymbol(e),
        };
        let unary = |f: &str| format!("{f}{})", self.print(e.arg(0)));
        match (name, julia) {
            ("_print_Mul", _) => self.print_matlab_Mul(e, julia),
            ("_print_Relational", _) => self.print_infix_relational(e),
            ("_print_Pow", _) => self.print_matlab_Pow(e, julia),
            ("_print_Pi", true) => constant("pi"),
            ("_print_Pi", false) => "pi".to_string(),
            ("_print_ImaginaryUnit", true) => "im".to_string(),
            ("_print_ImaginaryUnit", false) => "1i".to_string(),
            ("_print_Exp1", true) => constant("e"),
            ("_print_Exp1", false) => "exp(1)".to_string(),
            ("_print_EulerGamma", true) => constant("eulergamma"),
            ("_print_Catalan", true) => constant("catalan"),
            ("_print_GoldenRatio", true) => constant("golden"),
            ("_print_GoldenRatio", false) => "(1+sqrt(5))/2".to_string(),
            ("_print_Infinity", true) => "Inf".to_string(),
            ("_print_Infinity", false) => "inf".to_string(),
            ("_print_NegativeInfinity", true) => "-Inf".to_string(),
            ("_print_NegativeInfinity", false) => "-inf".to_string(),
            ("_print_NaN", _) => "NaN".to_string(),
            ("_print_list", false) => format!("{{{}}}", self.comma(e.args())),
            ("_print_tuple", true) => match e.args() {
                [x] => format!("({},)", self.print(x)),
                v => format!("({})", self.stringify(v)),
            },
            ("_print_BooleanTrue", _) => "true".to_string(),
            ("_print_BooleanFalse", _) => "false".to_string(),
            ("_print_Indexed", _) => {
                let base = self.print(e.arg(0).arg(0));
                let indices = self.print_all(&e.args()[1..]);
                match julia {
                    true => format!("{base}[{}]", indices.join(",")),
                    false => format!("{base}({})", indices.join(", ")),
                }
            }
            ("_print_Rational", true) => match e.q().is_one() {
                true => super::py_int_str(&e.p()),
                false => format!("{} // {}", e.p(), e.q()),
            },
            ("_print_sinc", _) => {
                // Divide by pi because the function is normalized
                format!("sinc({})", self.print(&ops::div(e.arg(0), &s::pi())))
            }
            ("_print_Piecewise", _) => self.print_matlab_piecewise(e, Target::Expression, julia),
            ("_print_KroneckerDelta", false) => {
                let x = |i: usize| {
                    self.base
                        .parenthesize(e.arg(i), super::precedence::PREC_POW, false)
                };
                format!("double({} == {})", x(0), x(1))
            }
            // Octave implements regularized incomplete gamma function
            ("_print_lowergamma" | "_print_uppergamma", false) => {
                let upper = if name == "_print_uppergamma" {
                    ", 'upper'"
                } else {
                    ""
                };
                let (a, x) = (self.print(e.arg(0)), self.print(e.arg(1)));
                format!("(gammainc({x}, {a}{upper}).*gamma({a}))")
            }
            // expr2 = sqrt(S.Pi/(2*x))*besselj(expr.order + S.Half, x)
            ("_print_jn" | "_print_yn", _) => {
                let (order, x) = (e.arg(0), e.arg(1));
                let half = ops::div(&s::pi(), &ops::mul(&Expr::integer(2), x));
                let order = ops::add(order, &s::half());
                let bessel = match name {
                    "_print_jn" => bessel::besselj(&order, x),
                    _ => bessel::bessely(&order, x),
                };
                self.print(&ops::mul(&sqrt(&half, None), &bessel))
            }
            ("_print_airyai", false) => unary("airy(0, "),
            ("_print_airyaiprime", false) => unary("airy(1, "),
            ("_print_airybi", false) => unary("airy(2, "),
            ("_print_airybiprime", false) => unary("airy(3, "),
            ("_print_hankel1", false) => {
                format!(
                    "besselh({}, 1, {})",
                    self.print(e.arg(0)),
                    self.print(e.arg(1))
                )
            }
            ("_print_hankel2", false) => {
                format!(
                    "besselh({}, 2, {})",
                    self.print(e.arg(0)),
                    self.print(e.arg(1))
                )
            }
            ("_print_expint", false) => match e.arg(0).is_cls(C::One) {
                true => format!("expint({})", self.print(e.arg(1))),
                false => self.print_not_supported(e),
            },
            ("_one_or_two_reversed_args", false) => {
                if e.args().len() > 2 {
                    raise(ErrorKind::AssertionError, "");
                }
                let args: Vec<String> = e.args().iter().rev().map(|x| self.print(x)).collect();
                format!("{}({})", self.known_name(e.class_name()), args.join(", "))
            }
            ("_nested_binary_math_func", false) => {
                let f = self.known_name(e.class_name());
                let first = self.print(e.arg(0));
                let rest = self.print(&e.func(e.args()[1..].to_vec()));
                format!("{f}({first}, {rest})")
            }
            ("_print_zeta", false) => match e.args() {
                [x] => format!("zeta({})", self.print(x)),
                // Matlab two argument zeta is not equivalent to SymPy's
                _ => self.print_not_supported(e),
            },
            _ => not_ported(format!("{class}.{name}")),
        }
    }

    /// `_print_Mul`.
    fn print_matlab_Mul(&self, e: &Expr, julia: bool) -> String {
        // print complex numbers nicely
        if e.is_number() && holds(e.is_imaginary()) {
            let i = s::imaginary_unit();
            let over_i = || self.print(&ops::mul(&super::neg(&i), e));
            if julia && holds(e.as_coeff_Mul(false).0.is_integer()) {
                return format!("{}im", over_i());
            }
            if !julia && ops::mul(&i, e).is_Integer() {
                return format!("{}i", over_i());
            }
        }

        // cribbed from str.py
        let (expr, sign) = self.split_sign(e);
        let mut f = Fraction::default();
        for item in self.factors(&expr) {
            if f.take_denominator(&item) {
                continue;
            }
            if item.is_a(Tag::Rational) && (!julia || item.p().is_one()) {
                let (p, q) = (item.p(), item.q());
                if !julia && !p.is_one() {
                    f.a.push(Expr::integer(p));
                }
                if julia || !q.is_one() {
                    f.b.push(Expr::integer(q));
                }
            } else {
                f.a.push(item);
            }
        }
        if f.a.is_empty() {
            f.a.push(s::one());
        }
        let a_str: Vec<String> = f.a.iter().map(|x| self.paren(x, e)).collect();
        let b_str = f.denominators(|x| self.paren(x, e));

        // from here it differs from str.py to deal with "*" and ".*"
        let space = if julia { " " } else { "" };
        let multjoin = |a: &[Expr], a_str: &[String]| {
            // here we probably are assuming the constants will come first
            let mut r = a_str[0].clone();
            for i in 1..a.len() {
                let op = if a[i - 1].is_number() { "*" } else { ".*" };
                r += &format!("{space}{op}{space}{}", a_str[i]);
            }
            r
        };
        let a = multjoin(&f.a, &a_str);
        if f.b.is_empty() {
            return format!("{sign}{a}");
        }
        let op = match f.b.iter().all(Expr::is_number) {
            true => "/",
            false => "./",
        };
        let b = match &*b_str {
            [b] => b.clone(),
            b_str => format!("({})", multjoin(&f.b, b_str)),
        };
        format!("{sign}{a}{space}{op}{space}{b}")
    }

    /// `_print_Pow`.
    fn print_matlab_Pow(&self, e: &Expr, julia: bool) -> String {
        let (base, exp) = (e.arg(0), e.arg(1));
        if is_valued(exp, 1, 2) {
            return format!("sqrt({})", self.print(base));
        }
        let space = if julia { " " } else { "" };
        if holds(e.is_commutative()) {
            let op = if base.is_number() { "/" } else { "./" };
            if is_valued(exp, -1, 2) {
                return format!("1{space}{op}{space}sqrt({})", self.print(base));
            }
            if is_valued(exp, -1, 1) {
                return format!("1{space}{op}{space}{}", self.paren(base, e));
            }
        }
        let op = match e.args().iter().all(Expr::is_number) {
            true => "^",
            false => ".^",
        };
        format!(
            "{}{space}{op}{space}{}",
            self.paren(base, e),
            self.paren(exp, e)
        )
    }

    /// `_print_Piecewise`.
    pub(super) fn print_matlab_piecewise(
        &self,
        e: &Expr,
        target: Target<'_>,
        julia: bool,
    ) -> String {
        need_default(e);
        let pieces = e.args();
        let (last, rest) = pieces.split_last().expect("a Piecewise has pieces");
        if self.flag("inline") {
            // Express each (cond, expr) pair in a nested Horner form. The
            // outer brackets are needed for 2*pw.
            let pairs: Vec<String> = rest
                .iter()
                .map(|p| {
                    let c = self.print(p.arg(1));
                    let v = self.print_piece(p.arg(0), target);
                    match julia {
                        true => format!("({c}) ? ({v}) :"),
                        false => format!("({c}).*({v}) + (~({c})).*("),
                    }
                })
                .collect();
            let last = self.print_piece(last.arg(0), target);
            return match julia {
                true => format!("({} ({last}))", pairs.join("\n")),
                false => format!(
                    "({}{last}{})",
                    pairs.join(" ...\n"),
                    ")".repeat(pairs.len())
                ),
            };
        }
        let mut lines = Vec::new();
        for (i, p) in pieces.iter().enumerate() {
            if i == 0 {
                lines.push(format!("if ({})", self.print(p.arg(1))));
            } else if i == pieces.len() - 1 {
                lines.push("else".to_string());
            } else {
                lines.push(format!("elseif ({})", self.print(p.arg(1))));
            }
            lines.push(self.print_piece(p.arg(0), target));
        }
        lines.push("end".to_string());
        lines.join("\n")
    }
}

/// `indent_code`.
pub(super) fn indent_matlab(code: Vec<String>, tab: &str) -> Vec<String> {
    const INC: &[&str] = &["function ", "if ", "elseif ", "for "];
    // (`$` also matches before a newline at the end)
    let is = |l: &str, word: &str| l.strip_suffix('\n').unwrap_or(l) == word;
    super::codeprinter::indent(
        code,
        tab,
        |l| INC.iter().any(|k| l.starts_with(k)) || is(l, "else"),
        |l| l.starts_with("elseif ") || is(l, "end") || is(l, "else"),
    )
}
