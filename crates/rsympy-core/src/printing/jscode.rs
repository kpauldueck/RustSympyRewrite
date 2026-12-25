//! `sympy.printing.jscode`, `sympy.printing.rcode` and
//! `sympy.printing.glsl`: the printers of JavaScript, R and GLSL code.

use super::codeprinter::{CodePrinter, KnownFunction, Target, is_valued};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::Obj as Py;

#[allow(non_snake_case)]
impl CodePrinter {
    /// `"%s[%s]"` with the index into the flat array.
    pub(super) fn print_flat_indexed(&self, e: &Expr) -> String {
        let index = super::c::flat_index(e);
        let base = self.print(e.arg(0).arg(0));
        format!("{base}[{}]", self.print(&index))
    }

    /// The methods of `JavascriptCodePrinter`.
    pub(super) fn javascript_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_Pow" => {
                let (base, exp) = (e.arg(0), e.arg(1));
                if is_valued(exp, -1, 1) {
                    format!("1/{}", self.paren(base, e))
                } else if is_valued(exp, 1, 2) {
                    format!("Math.sqrt({})", self.print(base))
                } else if *exp == Expr::rational(1, 3) {
                    format!("Math.cbrt({})", self.print(base))
                } else {
                    format!("Math.pow({}, {})", self.print(base), self.print(exp))
                }
            }
            "_print_Rational" => format!("{}/{}", e.p(), e.q()),
            "_print_Mod" => self.print_remainder(e),
            "_print_Relational" => self.print_infix_relational(e),
            "_print_Indexed" => self.print_flat_indexed(e),
            "_print_Exp1" => "Math.E".to_string(),
            "_print_Pi" => "Math.PI".to_string(),
            "_print_Infinity" => "Number.POSITIVE_INFINITY".to_string(),
            "_print_NegativeInfinity" => "Number.NEGATIVE_INFINITY".to_string(),
            "_print_Piecewise" => self.print_c_piecewise(e, Target::Expression),
            _ => not_ported(format!("JavascriptCodePrinter.{name}")),
        }
    }

    /// The methods of `RCodePrinter`.
    pub(super) fn r_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_Pow" => {
                if self.known_function("Pow").is_some() {
                    return self.print_Function(e);
                }
                let (base, exp) = (e.arg(0), e.arg(1));
                if is_valued(exp, -1, 1) {
                    format!("1.0/{}", self.paren(base, e))
                } else if is_valued(exp, 1, 2) {
                    format!("sqrt({})", self.print(base))
                } else {
                    format!("{}^{}", self.paren(base, e), self.paren(exp, e))
                }
            }
            "_print_Rational" => format!("{}.0/{}.0", e.p(), e.q()),
            "_print_Indexed" => {
                let indices = self.comma(&e.args()[1..]);
                format!("{}[{indices}]", self.print(e.arg(0).arg(0)))
            }
            "_print_Exp1" => "exp(1)".to_string(),
            "_print_Pi" => "pi".to_string(),
            "_print_Infinity" => "Inf".to_string(),
            "_print_NegativeInfinity" => "-Inf".to_string(),
            "_print_Piecewise" => {
                // This method is called only for inline if constructs. Top
                // level piecewise is handled in doprint()
                let (last, rest) = e.args().split_last().expect("a Piecewise has pieces");
                let mut code = match last.arg(1).is_cls(C::BooleanTrue) {
                    true => self.print(last.arg(0)),
                    false => {
                        let c = self.print(last.arg(1));
                        format!("ifelse({c},{},NA)", self.print(last.arg(0)))
                    }
                };
                for p in rest.iter().rev() {
                    let c = self.print(p.arg(1));
                    code = format!("ifelse({c},{},{code})", self.print(p.arg(0)));
                }
                code
            }
            "_print_ITE" => self.print(&e.rewrite("Piecewise")),
            "_print_Symbol" => {
                let name = self.print_Symbol(e);
                match self.dereferenced(e) {
                    true => format!("(*{name})"),
                    false => name,
                }
            }
            "_print_Relational" => self.print_infix_relational(e),
            "_print_AugmentedAssignment" => {
                let (lhs, rhs) = (self.print(e.arg(0)), self.print(e.arg(1)));
                format!("{lhs} {} {rhs};", crate::codegen::ast::op(e))
            }
            "_print_Assignment" => self.print_assignment(e.arg(0), e.arg(1)),
            "_print_For" => self.print_r_for(e),
            _ => not_ported(format!("RCodePrinter.{name}")),
        }
    }

    /// The methods of `GLSLPrinter`.
    pub(super) fn glsl_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_list" => {
                let n = e.args().len();
                let l = self.comma(e.args());
                match n <= 4 && self.flag("glsl_types") {
                    true => format!("vec{n}({l})"),
                    false => format!("{}[{n}]({l})", self.str_setting("array_type")),
                }
            }
            "_print_Piecewise" => self.print_c_piecewise(e, Target::Expression),
            "_print_Indexed" => self.print_flat_indexed(e),
            "_print_Pow" => {
                let (base, exp) = (e.arg(0), e.arg(1));
                if is_valued(exp, -1, 1) {
                    return format!("1.0/{}", self.paren(base, e));
                }
                if is_valued(exp, 1, 2) {
                    return format!("sqrt({})", self.print(base));
                }
                // self._print(float(expr.exp)) where it is possible
                let x = match exp.is_number() {
                    true => match crate::evalf::evalf(exp, 15) {
                        x if x.is_Number() => {
                            crate::parsing::pyrepr::float_repr(crate::numbers::number_float(&x))
                        }
                        _ => self.print(exp),
                    },
                    false => self.print(exp),
                };
                let base = self.print(base);
                self.glsl_call("pow", &base, &x)
            }
            "_print_Rational" => format!("{}.0/{}.0", e.p(), e.q()),
            "_print_Relational" => self.print_infix_relational(e),
            "_print_Add" => {
                if self.flag("use_operators") {
                    return self.base.print_Add(e, None);
                }
                let terms = crate::compare::as_ordered_terms(e, None);
                let (neg, pos): (Vec<Expr>, Vec<Expr>) =
                    terms.into_iter().partition(Expr::could_extract_minus_sign);
                let add =
                    |v: Vec<String>| v.into_iter().reduce(|a, b| self.glsl_call("add", &a, &b));
                let pos = add(self.print_all(&pos)).unwrap_or_else(|| {
                    self.base
                        .print_obj(self.setting("zero").expect("a setting"))
                });
                // sum the absolute values of the negative terms, then
                // subtract them from the positive terms
                match add(neg.iter().map(|n| self.print(&super::neg(n))).collect()) {
                    Some(neg) => self.glsl_call("sub", &pos, &neg),
                    None => pos,
                }
            }
            "_print_Mul" => {
                if self.flag("use_operators") {
                    return self.print_Mul(e);
                }
                let terms = crate::compare::as_ordered_factors(e, None);
                let terms = self.print_all(&terms).into_iter();
                terms
                    .reduce(|a, b| self.glsl_call("mul", &a, &b))
                    .expect("a Mul has factors")
            }
            _ => not_ported(format!("GLSLPrinter.{name}")),
        }
    }

    /// `self._print_Function_with_args(func, (a, b))` for printed arguments
    /// (`parenthesize` leaves a `str` as it is).
    fn glsl_call(&self, f: &str, a: &str, b: &str) -> String {
        let Some(known) = self.known_function(f) else {
            unreachable!("known_functions has {f}")
        };
        let KnownFunction::UserConds(v) = &known else {
            return format!("{}({a}, {b})", self.known_name(f));
        };
        // cond(func_args): the conditions get the tuple itself
        let args = Py::tuple(vec![Py::str(a), Py::str(b)]);
        let c = super::user_functions::choose(v, &[args], false);
        let text = self.call_user_function(
            &c.func,
            || vec![a.to_string(), b.to_string()],
            || format!("{a}, {b}"),
        );
        text.unwrap_or_else(|| not_ported("None as code"))
    }
}
