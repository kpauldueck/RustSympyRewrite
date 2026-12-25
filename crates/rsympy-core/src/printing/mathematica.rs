//! `sympy.printing.mathematica` and `sympy.printing.maple`: the printers
//! for the Wolfram language and Maple.

use super::codeprinter::{CodePrinter, is_valued};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;

#[allow(non_snake_case)]
impl CodePrinter {
    /// The text of `self.doprint(e)` in the middle of printing: this
    /// forgets the constants and unsupported objects seen so far.
    pub(super) fn doprint_text(&self, e: &Expr) -> String {
        self.text_of(self.doprint(e))
    }

    /// The answer of `doprint` as the item of a list of texts.
    pub(super) fn text_of(&self, o: super::Obj) -> String {
        match o {
            super::Obj::Str(s) => s,
            _ => raise(
                ErrorKind::TypeError,
                "sequence item 0: expected str instance, tuple found",
            ),
        }
    }

    /// `', '.join(self.doprint(a) for a in v)`.
    fn doprint_all(&self, v: &[Expr]) -> String {
        let v: Vec<String> = v.iter().map(|x| self.doprint_text(x)).collect();
        v.join(", ")
    }

    /// The methods of `MCodePrinter`.
    pub(super) fn mathematica_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_Pow" => format!("{}^{}", self.paren(e.arg(0), e), self.paren(e.arg(1), e)),
            "_print_Mul" => {
                let (c, nc) = e.args_cnc(true);
                let mut res = self.print_Mul(&e.func(c));
                if !nc.is_empty() {
                    let nc: Vec<String> = nc.iter().map(|a| self.paren(a, e)).collect();
                    res = format!("{res}*{}", nc.join("**"));
                }
                res
            }
            "_print_Relational" => self.print_infix_relational(e),
            "_print_Zero" => "0".to_string(),
            "_print_One" => "1".to_string(),
            "_print_NegativeOne" => "-1".to_string(),
            "_print_Half" => "1/2".to_string(),
            "_print_ImaginaryUnit" => "I".to_string(),
            "_print_Infinity" => "Infinity".to_string(),
            "_print_NegativeInfinity" => "-Infinity".to_string(),
            "_print_ComplexInfinity" => "ComplexInfinity".to_string(),
            "_print_NaN" => "Indeterminate".to_string(),
            "_print_Exp1" => "E".to_string(),
            "_print_Pi" => "Pi".to_string(),
            "_print_GoldenRatio" => "GoldenRatio".to_string(),
            "_print_TribonacciConstant" => {
                // expr.expand(func=True)
                self.paren(&crate::expand::expand_func(e, true), e)
            }
            "_print_EulerGamma" => "EulerGamma".to_string(),
            "_print_Catalan" => "Catalan".to_string(),
            "_print_list" => format!("{{{}}}", self.doprint_all(e.args())),
            "_print_Function" => {
                let name = e.class_name();
                if let Some(known) = self.known_function(name) {
                    if self.applies(&known, e.args()) {
                        let (f, _) = self.choose(&known, e.args());
                        return format!("{f}[{}]", self.stringify(e.args()));
                    }
                } else if let Some(new) = self.rewritten(e) {
                    return self.print(&new);
                }
                format!("{name}[{}]", self.stringify(e.args()))
            }
            "_print_LambertW" => match e.args() {
                [x] => format!("ProductLog[{}]", self.print(x)),
                _ => format!(
                    "ProductLog[{}, {}]",
                    self.print(e.arg(1)),
                    self.print(e.arg(0))
                ),
            },
            "_print_atan2" => {
                format!("ArcTan[{}, {}]", self.print(e.arg(1)), self.print(e.arg(0)))
            }
            "_print_Integral" => {
                let args = match crate::concrete::limits(e) {
                    [l] if l.args().len() == 1 => vec![e.arg(0).clone(), l.arg(0).clone()],
                    _ => e.args().to_vec(),
                };
                format!("Hold[Integrate[{}]]", self.doprint_all(&args))
            }
            "_print_Sum" => format!("Hold[Sum[{}]]", self.doprint_all(e.args())),
            "_print_Derivative" => {
                let mut args = vec![e.arg(0).clone()];
                args.extend(e.args()[1..].iter().map(|i| match super::items(i, 2) {
                    [x, n, ..] if n.is_cls(C::One) => x.clone(),
                    _ => i.clone(),
                }));
                format!("Hold[D[{}]]", self.doprint_all(&args))
            }
            "_print_ImmutableDenseNDimArray" => {
                let list = crate::tensor::array::nested_list(e);
                self.text_of(self.finish(|| self.print_list_item(&list)))
            }
            "_print_ImmutableSparseNDimArray" => {
                let numbers = |v: &[i64], by: i64| {
                    let v: Vec<String> = v.iter().map(|i| (i + by).to_string()).collect();
                    format!("{{{}}}", v.join(", "))
                };
                let rules: Vec<String> = (crate::tensor::array::sparse_items(e).iter())
                    .map(|(at, x)| format!("{} -> {}", numbers(at, 1), self.doprint_text(x)))
                    .collect();
                let shape = numbers(&crate::tensor::array::shape(e), 0);
                format!("SparseArray[{{{}}}, {shape}]", rules.join(", "))
            }
            _ => not_ported(format!("MCodePrinter.{name}")),
        }
    }

    /// The methods of `MapleCodePrinter`.
    pub(super) fn maple_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_Assignment" => self.print_assignment(e.arg(0), e.arg(1)),
            // self._print(list(expr))
            "_print_Tuple" => self.base.print_obj(&super::Obj::List(
                e.args().iter().cloned().map(super::Obj::Expr).collect(),
            )),
            "_print_Pow" => {
                let (base, exp) = (e.arg(0), e.arg(1));
                if is_valued(exp, -1, 1) {
                    format!("1/{}", self.paren(base, e))
                } else if is_valued(exp, 1, 2) {
                    format!("sqrt({})", self.print(base))
                } else if is_valued(exp, -1, 2) {
                    format!("1/sqrt({})", self.print(base))
                } else {
                    format!("{}^{}", self.paren(base, e), self.paren(exp, e))
                }
            }
            "_print_Piecewise" => {
                super::codeprinter::need_default(e);
                let pieces: Vec<String> = e
                    .args()
                    .iter()
                    .map(|p| match p.arg(1).is_cls(C::BooleanTrue) {
                        true => self.print(p.arg(0)),
                        false => format!("{}, {}", self.print(p.arg(1)), self.print(p.arg(0))),
                    })
                    .collect();
                format!("piecewise({})", pieces.join(", "))
            }
            "_print_Rational" => format!(
                "{}/{}",
                super::py_int_str(&e.p()),
                super::py_int_str(&e.q())
            ),
            "_print_Relational" => {
                let op = match crate::relational::rel_op(e) {
                    "==" => "=",
                    "!=" => "<>",
                    op => op,
                };
                format!(
                    "{} {op} {}",
                    self.paren(e.arg(0), e),
                    self.paren(e.arg(1), e)
                )
            }
            "_print_NumberSymbol" => match e.cls() {
                C::Pi => "Pi",
                C::Exp1 => "exp(1)",
                C::Catalan => "Catalan",
                C::EulerGamma => "gamma",
                C::GoldenRatio => "(1/2 + (1/2)*sqrt(5))",
                _ => raise(ErrorKind::KeyError, super::str_of(e)),
            }
            .to_string(),
            "_print_NegativeInfinity" => "-infinity".to_string(),
            "_print_Infinity" => "infinity".to_string(),
            "_print_BooleanTrue" => "true".to_string(),
            "_print_BooleanFalse" => "false".to_string(),
            "_print_NaN" => "undefined".to_string(),
            "_print_Derivative" => {
                let [f, count] = e.args() else {
                    raise(
                        ErrorKind::ValueError,
                        "too many values to unpack (expected 2)",
                    )
                };
                let [x, n] = super::items(count, 0) else {
                    raise(ErrorKind::ValueError, "not enough values to unpack")
                };
                let mut second = self.print(x);
                if *n != s::one() {
                    second = format!("{second}${}", self.print(n));
                }
                format!("diff({}, {second})", self.print(f))
            }
            _ => not_ported(format!("MapleCodePrinter.{name}")),
        }
    }
}
