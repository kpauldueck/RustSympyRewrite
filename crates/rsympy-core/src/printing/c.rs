//! `sympy.printing.c` and `sympy.printing.cxx`: the printers of C (C89,
//! C99, C11) and C++ (C++98, C++11, C++17).

use super::Obj;
use super::codegen_nodes::has_assignment;
use super::codeprinter::{
    CodePrinter, KnownFunction, Target, float_of, holds, is_valued, need_default,
};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj as Py;
use crate::tensor::indexed::{self, Strides};

/// `C99CodePrinter._prec_funcs`: functions with versions with 'f' and 'l'
/// suffixes.
const PREC_FUNCS: &[&str] = &[
    "fabs",
    "fmod",
    "remainder",
    "remquo",
    "fma",
    "fmax",
    "fmin",
    "fdim",
    "nan",
    "exp",
    "exp2",
    "expm1",
    "log",
    "log10",
    "log2",
    "log1p",
    "pow",
    "sqrt",
    "cbrt",
    "hypot",
    "sin",
    "cos",
    "tan",
    "asin",
    "acos",
    "atan",
    "atan2",
    "sinh",
    "cosh",
    "tanh",
    "asinh",
    "acosh",
    "atanh",
    "erf",
    "erfc",
    "tgamma",
    "lgamma",
    "ceil",
    "floor",
    "trunc",
    "round",
    "nearbyint",
    "rint",
    "frexp",
    "ldexp",
    "modf",
    "scalbn",
    "ilogb",
    "logb",
    "nextafter",
    "copysign",
];

/// `settings['math_macros']`.
pub(super) fn macros_of(o: &Obj) -> Vec<(Expr, String)> {
    let Obj::Dict(d) = o else {
        not_ported("math_macros that are not a dict")
    };
    d.iter()
        .map(|item| match item {
            (Obj::Expr(k), Obj::Str(v)) => (k.clone(), v.clone()),
            _ => not_ported("math_macros other than names for expressions"),
        })
        .collect()
}

/// `get_math_macros()`: a dictionary with math-related macros from
/// math.h/cmath.
pub(crate) fn math_macros() -> Vec<(Expr, String)> {
    let n = |i: i64| Expr::integer(i);
    let log = |i: i64| crate::functions::log(&n(i));
    let sqrt = |x: &Expr| crate::power::pow(x, &Expr::rational(1, 2));
    let (one, pi) = (s::one(), s::pi());
    // log2(E), Sqrt(x)
    let log2 = crate::construct::raw(ClassId::Log2, vec![s::exp1()]);
    let c_sqrt = |x: &Expr| crate::construct::raw(ClassId::SqrtFunction, vec![x.clone()]);
    [
        (s::exp1(), "M_E"),
        (log2, "M_LOG2E"),
        (ops::div(&one, &log(2)), "M_LOG2E"),
        (log(2), "M_LN2"),
        (log(10), "M_LN10"),
        (pi.clone(), "M_PI"),
        (ops::div(&pi, &n(2)), "M_PI_2"),
        (ops::div(&pi, &n(4)), "M_PI_4"),
        (ops::div(&one, &pi), "M_1_PI"),
        (ops::div(&n(2), &pi), "M_2_PI"),
        (ops::div(&n(2), &sqrt(&pi)), "M_2_SQRTPI"),
        (ops::div(&n(2), &c_sqrt(&pi)), "M_2_SQRTPI"),
        (sqrt(&n(2)), "M_SQRT2"),
        (c_sqrt(&n(2)), "M_SQRT2"),
        (ops::div(&one, &sqrt(&n(2))), "M_SQRT1_2"),
        (ops::div(&one, &c_sqrt(&n(2))), "M_SQRT1_2"),
    ]
    .into_iter()
    .map(|(e, name)| (e, name.to_string()))
    .collect()
}

/// `expr.shape` and `expr.rank` of an Indexed: the shape of its base, or
/// from the ranges of its indices.
pub(super) fn indexed_shape(e: &Expr) -> Vec<Expr> {
    if let Some(shape) = e.arg(0).args().get(1) {
        return shape.args().to_vec();
    }
    e.args()[1..]
        .iter()
        .map(|i| {
            match i
                .args()
                .get(1)
                .filter(|_| i.is_cls(crate::generated::ClassId::Idx))
            {
                Some(range) => {
                    let [lower, upper] = range.args() else {
                        not_ported("an Idx with this range")
                    };
                    ops::add(&ops::sub(upper, lower), &s::one())
                }
                None => raise(
                    ErrorKind::IndexException,
                    format!("Range is not defined for all indices in: {e}"),
                ),
            }
        })
        .collect()
}

/// The index into the flat array: the last index runs fastest.
pub(super) fn flat_index(e: &Expr) -> Expr {
    let dims = indexed_shape(e);
    let mut elem = s::zero();
    let mut offset = s::one();
    for (i, index) in e.args()[1..].iter().enumerate().rev() {
        elem = ops::add(&elem, &ops::mul(index, &offset));
        let Some(dim) = dims.get(i) else {
            raise(ErrorKind::IndexError, "tuple index out of range")
        };
        offset = ops::mul(&offset, dim);
    }
    elem
}

/// The flat index of `C89CodePrinter._print_Indexed`, which knows the
/// `offset` and `strides` of the base.
fn strided_index(e: &Expr) -> Expr {
    let base = e.arg(0);
    let sum = |v: Vec<Expr>| ops::add(&crate::add::add(v), &indexed::offset(base));
    let indices = &e.args()[1..];
    match indexed::strides(base) {
        Strides::None => ops::add(&flat_index(e), &indexed::offset(base)),
        Strides::Str(t) if t == "C" => ops::add(&flat_index(e), &indexed::offset(base)),
        Strides::Str(t) if t == "F" => {
            let dims = indexed_shape(e);
            let mut shift = s::one();
            let mut terms = Vec::new();
            for (i, index) in indices.iter().enumerate() {
                terms.push(ops::mul(index, &shift));
                let Some(dim) = dims.get(i) else {
                    raise(ErrorKind::IndexError, "tuple index out of range")
                };
                shift = ops::mul(&shift, dim);
            }
            sum(terms)
        }
        Strides::Str(_) => not_ported("strides that are another str"),
        Strides::Tuple(v) => sum(indices
            .iter()
            .zip(&v)
            .map(|(i, s)| ops::mul(i, s))
            .collect()),
    }
}

/// `expr.rewrite(Piecewise, deep=False)`.
pub(super) fn ite_as_piecewise(e: &Expr) -> Expr {
    crate::functions::rewrite(e, "Piecewise", false, &crate::functions::Hints::default())
}

#[allow(non_snake_case)]
impl CodePrinter {
    /// The methods of the C and C++ printers.
    pub(super) fn c_method(&self, class: &str, name: &str, e: &Expr) -> String {
        if name == "_print_math_func" {
            self.require_math();
        }
        // _as_macro_if_defined
        if matches!(
            name,
            "_print_Mul" | "_print_Pow" | "_print_NumberSymbol" | "_print_math_func"
        ) && let Some(m) = self.math_macro(e)
        {
            return m;
        }
        match (class, name) {
            (_, "_print_Mul") => self.print_Mul(e),
            (_, "_print_Pow") => self.print_c_Pow(e),
            (_, "_print_NumberSymbol") => self.print_NumberSymbol(e),
            (_, "_print_Mod") => self.print_c_Mod(e),
            (_, "_print_Rational") => {
                let suffix = self.real_suffix("type_literal_suffixes");
                format!("{}.0{suffix}/{}.0{suffix}", e.p(), e.q())
            }
            (_, "_print_Indexed") => {
                let index = strided_index(e);
                let base = self.print(e.arg(0).arg(0));
                format!("{base}[{}]", self.print(&index))
            }
            ("C89CodePrinter", "_print_Infinity") => "HUGE_VAL".to_string(),
            ("C89CodePrinter", "_print_NegativeInfinity") => "-HUGE_VAL".to_string(),
            (_, "_print_Infinity") => "INFINITY".to_string(),
            (_, "_print_NegativeInfinity") => "-INFINITY".to_string(),
            (_, "_print_NaN") => "NAN".to_string(),
            (_, "_print_Piecewise") => self.print_c_piecewise(e, Target::Expression),
            (_, "_print_ITE") => self.print(&ite_as_piecewise(e)),
            (_, "_print_Symbol") => {
                let name = self.print_Symbol(e);
                match self.dereferenced(e) {
                    true => format!("(*{name})"),
                    false => name,
                }
            }
            (_, "_print_Relational") => self.print_infix_relational(e),
            (_, "_print_sign") => {
                let x = self.print(e.arg(0));
                format!("((({x}) > 0) - (({x}) < 0))")
            }
            ("C89CodePrinter", "_print_Max") => self.print_c89_minmax(e, "Max", '>'),
            ("C89CodePrinter", "_print_Min") => self.print_c89_minmax(e, "Min", '<'),
            ("C99CodePrinter", "_print_Max" | "_print_Min") => match self.math_macro(e) {
                Some(m) => m,
                None => self.print_math_func(e, true, None),
            },
            ("_CXXCodePrinterBase", "_print_Max" | "_print_Min") => {
                self.require("headers", "algorithm");
                let first = self.print(e.arg(0));
                if e.args().len() == 1 {
                    return first;
                }
                let name = if name == "_print_Max" { "max" } else { "min" };
                let rest = self.print(&e.func(e.args()[1..].to_vec()));
                format!("{}{name}({first}, {rest})", self.namespace())
            }
            (_, "_print_Float") => self.print_c_Float(e),
            (_, "_print_BooleanTrue" | "_print_BooleanFalse") => {
                self.require("headers", "stdbool.h");
                (name == "_print_BooleanTrue").to_string()
            }
            (_, "_print_math_func") => self.print_math_func(e, false, None),
            ("CXX17CodePrinter", _) => match self.math_macro(e) {
                Some(m) => m,
                None => self.print_math_func(e, false, None),
            },
            _ => not_ported(format!("{class}.{name}")),
        }
    }

    /// What `requires` registers for `_print_math_func`.
    fn require_math(&self) {
        self.require("headers", "math.h");
        self.require("libraries", "m");
    }

    /// `C89CodePrinter._declare_number_const`: a `Declaration` of a const
    /// `Variable`.
    pub(super) fn declare_c_const(&self, name: &Expr, value: &Expr) -> String {
        use crate::codegen::ast;
        let t = self.type_alias(&ast::real());
        let dig = ast::decimal_dig(&t).as_int().and_then(|i| i.as_i64());
        let value = float_of(value, dig.expect("digits"));
        let (t, name) = (self.print(&t), self.print(name));
        self.statement(format!("const {t} {name} = {}", self.print(&value)))
    }

    /// The name of the macro for `e`.
    fn math_macro(&self, e: &Expr) -> Option<String> {
        let m = self.math_macros.iter().find(|(k, _)| k == e)?;
        Some(format!("{}{}", m.1, self.macro_suffix()))
    }

    /// `C89CodePrinter._print_Pow`.
    fn print_c_Pow(&self, e: &Expr) -> String {
        if self.known_function("Pow").is_some() {
            return self.method("Function", e);
        }
        let (base, exp, ns) = (e.arg(0), e.arg(1), self.namespace());
        let suffix = self.real_suffix("type_func_suffixes");
        if is_valued(exp, -1, 1) {
            let one = crate::numbers::float_from_f64(1.0);
            let one = match self.has_own("_print_Float") {
                true => self.print(&one),
                false => self.print_c_Float(&one),
            };
            format!("{one}/{}", self.paren(base, e))
        } else if is_valued(exp, 1, 2) {
            format!("{ns}sqrt{suffix}({})", self.print(base))
        } else if *exp == Expr::rational(1, 3) && self.info.standard != "C89" {
            format!("{ns}cbrt{suffix}({})", self.print(base))
        } else {
            format!("{ns}pow{suffix}({}, {})", self.print(base), self.print(exp))
        }
    }

    /// `C89CodePrinter._print_Mod`.
    fn print_c_Mod(&self, e: &Expr) -> String {
        let (num, den) = (e.arg(0), e.arg(1));
        if holds(num.is_integer()) && holds(den.is_integer()) {
            return self.print_remainder(e);
        }
        // Not guaranteed integer
        if self.find_method("math_func").is_none() {
            raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute '_print_math_func'",
                    self.info.name
                ),
            );
        }
        match self.math_macro(e) {
            Some(m) => m,
            None => self.print_math_func(e, false, Some("fmod")),
        }
    }

    /// `%` is remainder (same sign as numerator), not modulo (same sign as
    /// denominator), in C and JavaScript. Hence, % only works as modulo if
    /// both numbers have the same sign.
    pub(super) fn print_remainder(&self, e: &Expr) -> String {
        let (num, den) = (e.arg(0), e.arg(1));
        let (n, d) = (self.paren(num, e), self.paren(den, e));
        if holds(num.is_nonnegative()) && holds(den.is_nonnegative())
            || holds(num.is_nonpositive()) && holds(den.is_nonpositive())
        {
            return format!("{n} % {d}");
        }
        format!("(({n} % {d}) + {d}) % {d}")
    }

    /// `C89CodePrinter._print_Float`.
    fn print_c_Float(&self, e: &Expr) -> String {
        let dig = crate::codegen::ast::decimal_dig(&self.c_real());
        let dig = dig.as_int().and_then(|i| i.as_i64()).expect("digits");
        let suffix = self.real_suffix("type_literal_suffixes");
        let mut num = crate::evalf::evalf(e, dig).to_string();
        if !num.contains(['e', '.']) {
            num.push_str(".0");
        }
        let (mantissa, exp) = match num.split_once('e') {
            Some((m, x)) => (m, format!("e{x}")),
            None => (&*num, String::new()),
        };
        let mantissa = mantissa.trim_end_matches('0');
        let zero = if mantissa.ends_with('.') { "0" } else { "" };
        format!("{mantissa}{zero}{exp}{suffix}")
    }

    /// `C89CodePrinter._print_Max` and `_print_Min`.
    fn print_c89_minmax(&self, e: &Expr, name: &str, op: char) -> String {
        if self.known_function(name).is_some() {
            return self.method("Function", e);
        }
        // The more natural abstraction of creating and printing smaller Max
        // objects is slow when there are many arguments.
        fn inner(p: &CodePrinter, args: &[Expr], op: char) -> String {
            if let [x] = args {
                return p.print(x);
            }
            let (a, b) = args.split_at(args.len() / 2);
            let (a, b) = (inner(p, a, op), inner(p, b, op));
            format!("(({a} {op} {b}) ? {a} : {b})")
        }
        inner(self, e.args(), op)
    }

    /// `known(self, *expr.args)` for a user's Python function, which
    /// `_print_math_func` hands the printer too.
    fn call_with_printer(&self, f: &Py, args: &[Expr]) -> String {
        let mut all = vec![crate::parsing::printer_object(self)];
        all.extend(args.iter().cloned().map(Py::Expr));
        // (after a TypeError, `self._ns + known` is another one)
        super::user_functions::code(crate::parsing::eval::call(f, all, vec![]))
    }

    /// `self._print_math_func(expr, nest, known)` called from outside.
    pub fn math_func(&self, e: &Expr, nest: bool, known: Option<&str>) -> String {
        if let Some(m) = self.math_macro(e) {
            return m;
        }
        if known.is_none() && self.known_function(e.class_name()).is_none() {
            raise(ErrorKind::KeyError, e.class_name());
        }
        if nest && e.args().is_empty() {
            raise(ErrorKind::IndexError, "tuple index out of range");
        }
        self.print_math_func(e, nest, known)
    }

    /// `C99CodePrinter._print_math_func(expr, nest, known)`.
    fn print_math_func(&self, e: &Expr, nest: bool, known: Option<&str>) -> String {
        self.require_math();
        let name = match known {
            Some(name) => name.to_string(),
            None => {
                let Some(known) = self.known_function(e.class_name()) else {
                    raise(ErrorKind::KeyError, format!("'{}'", e.class_name()))
                };
                if let KnownFunction::UserConds(v) = &known {
                    let c = self.user_choice(v, e.args());
                    if !c.holds {
                        raise(ErrorKind::ValueError, "No matching printer");
                    }
                    match c.func {
                        Obj::Str(s) => s,
                        Obj::Other(f) => return self.call_with_printer(&f, e.args()),
                        // self._ns + known
                        f => raise(
                            ErrorKind::TypeError,
                            format!("can only concatenate str to str, not {f:?}"),
                        ),
                    }
                } else {
                    if !self.applies(&known, e.args()) {
                        raise(ErrorKind::ValueError, "No matching printer");
                    }
                    self.choose(&known, e.args()).0
                }
            }
        };
        let ns = self.namespace();
        let suffix = match PREC_FUNCS.contains(&&*format!("{ns}{name}")) {
            true => self.real_suffix("type_func_suffixes"),
            false => String::new(),
        };
        let args = if nest {
            let args = e.args();
            let mut text = self.print(&args[0]);
            if let [_, middle @ .., last] = args {
                for x in middle {
                    text += &format!(", {ns}{name}{suffix}({}", self.print(x));
                }
                text += &format!(", {}", self.print(&e.func(vec![last.clone()])));
                text += &")".repeat(middle.len());
            }
            text
        } else {
            self.comma(e.args())
        };
        format!("{ns}{name}{suffix}({args})")
    }

    /// The `_print_Piecewise` of C, JavaScript and GLSL.
    pub(super) fn print_c_piecewise(&self, e: &Expr, target: Target<'_>) -> String {
        need_default(e);
        let target = match has_assignment(e) {
            true => Target::Statements,
            false => target,
        };
        let pieces = e.args();
        let (last, rest) = pieces.split_last().expect("a Piecewise has pieces");
        if let Target::Expression = target {
            // The piecewise was used in an expression, need to do inline
            // operators. This has the downside that inline operators will
            // not work for statements that span multiple lines (Matrix or
            // Indexed expressions).
            let pairs: Vec<String> = rest
                .iter()
                .map(|p| {
                    let c = self.print(p.arg(1));
                    format!("(({c}) ? (\n{}\n)\n", self.print(p.arg(0)))
                })
                .collect();
            let last = format!(": (\n{}\n)", self.print(last.arg(0)));
            return format!("{}{last}{}", pairs.join(": "), ")".repeat(pairs.len()));
        }
        let mut lines = Vec::new();
        for (i, p) in pieces.iter().enumerate() {
            if i == 0 {
                lines.push(format!("if ({}) {{", self.print(p.arg(1))));
            } else if i == pieces.len() - 1 {
                lines.push("else {".to_string());
            } else {
                lines.push(format!("else if ({}) {{", self.print(p.arg(1))));
            }
            lines.push(self.print_piece(p.arg(0), target));
            lines.push("}".to_string());
        }
        lines.join("\n")
    }
}
