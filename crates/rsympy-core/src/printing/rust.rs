//! `sympy.printing.rust`: the printer of Rust code.

use super::codeprinter::{CodePrinter, holds, need_default};
use super::str_of;
use crate::basic::Pattern;
use crate::construct::raw;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::Head;
use crate::functions::integers::{round_eval, round_eval_is};
use crate::generated::{ClassId as C, Tag};
use crate::matching::{ReplaceQuery, ReplaceValue};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::areas::Area;
use crate::parsing::eval::sympify_expr;
use crate::printing::precedence::PREC_FUNC;

/// The head of `float_floor`: `floor`, but no integer, as Rust's.
pub(crate) struct FloatFloorHead;

/// The head of `float_ceiling`.
pub(crate) struct FloatCeilingHead;

impl Head for FloatFloorHead {
    fn class_id(&self) -> C {
        C::FloatFloor
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        round_eval(C::FloatFloor, &args[0])
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        round_eval_is(e, fact)
    }
}

impl Head for FloatCeilingHead {
    fn class_id(&self) -> C {
        C::FloatCeiling
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        round_eval(C::FloatCeiling, &args[0])
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        round_eval_is(e, fact)
    }
}

/// `TypeCast(expr, real)`. (The type is not an argument here: there is no
/// cast to another one.)
fn type_cast(e: &Expr) -> Expr {
    cast(vec![e.clone()])
}

/// `TypeCast(*args)`.
pub(crate) fn cast(args: Vec<Expr>) -> Expr {
    let e = args[0].clone();
    // self.explicit = expr.is_integer and ...
    e.is_integer();
    // self._assumptions = expr._assumptions
    let cast = raw(C::TypeCast, args);
    cast.merge_kb(e.assumptions_kb());
    cast
}

/// `TypeCast.explicit`: `expr.is_integer and type_ is not integer`.
pub(crate) fn is_explicit(cast: &Expr) -> bool {
    let to_integer = |t: &Expr| t.class_name() == "Type" && str_of(t) == "integer";
    holds(cast.arg(0).is_integer()) && !cast.args().get(1).is_some_and(to_integer)
}

pub(crate) const TYPE_CAST: &str = "sympy.printing.rust.TypeCast";

/// `TypeCast` in Python code.
pub(crate) static AREA: Area = Area {
    call: |target, mut args| {
        if target != TYPE_CAST {
            return Err(args);
        }
        let v = args.bind(["expr", "type_"], 2);
        let [e, to] = v.map(|v| sympify_expr(&v.expect("required")));
        Ok(Obj::Expr(cast(vec![e, to])))
    },
    attribute: |obj, name| match (obj, name) {
        (Obj::Expr(e), "expr") if e.is_cls(C::TypeCast) => Some(Obj::Expr(e.arg(0).clone())),
        (Obj::Expr(e), "type_") if e.is_cls(C::TypeCast) => e.args().get(1).cloned().map(Obj::Expr),
        (Obj::Expr(e), "precedence") if e.is_cls(C::TypeCast) && is_explicit(e) => {
            Some(Obj::Int(i64::from(PREC_FUNC + 10).into()))
        }
        _ => None,
    },
    ..Area::NONE
};

/// `self._cast_to_float(expr)`.
fn cast_to_float(e: &Expr) -> Expr {
    if !e.is_number() {
        type_cast(e)
    } else if holds(e.is_integer()) {
        float(e)
    } else {
        e.clone()
    }
}

/// `Float(expr)` of an integer.
fn float(e: &Expr) -> Expr {
    if !e.is_Number() {
        raise(
            ErrorKind::TypeError,
            format!("cannot create mpf from {}", str_of(e)),
        );
    }
    crate::numbers::float_of_number(e, 53)
}

/// `any(arg.is_real and not arg.is_integer for arg in expr.args)`.
fn contains_floats(e: &Expr) -> bool {
    e.args()
        .iter()
        .any(|a| holds(a.is_real()) && !holds(a.is_integer()))
}

/// `expr.replace(from, to)` for functions of one argument.
fn replace_head(e: &Expr, from: C, to: C) -> Expr {
    e.replace(
        &ReplaceQuery::Type(Pattern::Class(from)),
        &ReplaceValue::Args(&|args| Some(crate::functions::call(to, args.to_vec()))),
    )
}

/// `self._collect_functions(expr)`: the functions in `e`, one of each.
fn collect_functions(e: &Expr, found: &mut Vec<String>) {
    if !e.is_a(Tag::Expr) {
        return;
    }
    if e.is_Function() && !found.iter().any(|f| f == e.class_name()) {
        found.push(e.class_name().to_string());
    }
    for a in e.args() {
        collect_functions(a, found);
    }
}

#[allow(non_snake_case)]
impl CodePrinter {
    /// What `rust_code` does with an expression before it is printed.
    pub(crate) fn prepare_rust(&self, e: &Expr) -> Expr {
        if !e.is_a(Tag::Expr) {
            return e.clone();
        }
        // self._rewrite_known_functions(expr)
        let can_print = |f: &str| matches!(f, "floor" | "ceiling") || self.can_print(f);
        let mut functions = Vec::new();
        collect_functions(e, &mut functions);
        let mut e = e.clone();
        for f in functions {
            if let Some((_, target, required)) = self.info.rewriteable.iter().find(|r| r.0 == f)
                && can_print(target)
                && required.iter().all(|f| can_print(f))
            {
                e = e.rewrite(target);
            }
        }
        let e = replace_head(&e, C::Floor, C::FloatFloor);
        replace_head(&e, C::Ceiling, C::FloatCeiling)
    }

    /// `self._print_caller_var(expr)`.
    fn print_caller_var(&self, e: &Expr) -> String {
        // (a TypeCast has the type as its second argument)
        if e.args().len() > 1 || e.is_cls(C::TypeCast) {
            // for something like `sin(x + y + z)`,
            // make sure we can get '(x + y + z).sin()'
            // instead of 'x + y + z.sin()'
            return format!("({})", self.print(e));
        }
        if !e.is_number() {
            return self.print(e);
        }
        // self._print(expr, _type=True)
        match e.cls() {
            C::Float => self.print(e) + "_f64",
            C::Integer | C::One | C::NegativeOne => self.print(e) + "_i32",
            C::Exp1 | C::Pi | C::Infinity | C::NegativeInfinity | C::NaN => self.print(e),
            _ => raise(
                ErrorKind::TypeError,
                format!(
                    "the method printing {} got an unexpected keyword argument '_type'",
                    e.class_name()
                ),
            ),
        }
    }

    /// `RustCodePrinter._print_Function`.
    ///
    /// Function Style :
    ///
    /// 1. args[0].func(args[1:]), method with arguments
    /// 2. args[0].func(), method without arguments
    /// 3. args[1].func(), method without arguments (e.g. (e, x) => x.exp())
    /// 4. func(args), function with arguments
    fn print_rust_Function(&self, e: &Expr) -> String {
        let args = e.args();
        let Some(known) = self.known_function(e.class_name()) else {
            return match super::codeprinter::inlined(e) {
                Some(v) => self.print(&v),
                None => self.print_not_supported(e),
            };
        };
        let arg = |i: usize| {
            args.get(i)
                .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
        };
        let (f, style) = self.choose(&known, args);
        match style {
            1 => {
                let var = self.print_caller_var(arg(0));
                format!("{var}.{f}({})", self.stringify(&args[1..]))
            }
            2 => format!("{}.{f}()", self.print_caller_var(arg(0))),
            3 => format!("{}.{f}()", self.print_caller_var(arg(1))),
            _ => format!("{f}({})", self.stringify(args)),
        }
    }

    /// The methods of `RustCodePrinter`.
    pub(super) fn rust_method(&self, name: &str, e: &Expr) -> String {
        match name {
            "_print_Assignment" => self.print_assignment(e.arg(0), e.arg(1)),
            "_print_Function" => self.print_rust_Function(e),
            "_print_Mul" if contains_floats(e) => {
                let casts = e.args().iter().map(|a| match a.is_cls(C::NegativeOne) {
                    true => a.clone(),
                    false => cast_to_float(a),
                });
                self.print_Mul(&casts.reduce(|a, b| ops::mul(&a, &b)).expect("factors"))
            }
            "_print_Mul" => self.print_Mul(e),
            "_print_Add" => self.base.method("_print_Add", &with_float_terms(e)),
            "_print_Pow" => {
                let (base, exp) = (e.arg(0), e.arg(1));
                if holds(base.is_integer()) && !holds(exp.is_integer()) {
                    return self.print(&crate::power::pow(&float(base), exp));
                }
                self.print_rust_Function(e)
            }
            "_print_TypeCast" => {
                let text = self.print(e.arg(0));
                match is_explicit(e) {
                    true => format!("{text} as f64"),
                    false => text,
                }
            }
            "_print_Float" => self.base.method("_print_Float", e),
            "_print_Integer" => self.base.method("_print_Integer", e),
            "_print_Rational" => format!("{}_f64/{}.0", e.p(), e.q()),
            "_print_Relational" => {
                let (mut lhs, mut rhs) = (e.arg(0).clone(), e.arg(1).clone());
                let (l, r) = (holds(lhs.is_integer()), holds(rhs.is_integer()));
                if l != r {
                    (lhs, rhs) = (cast_to_float(&lhs), cast_to_float(&rhs));
                }
                let (lhs, rhs) = (self.print(&lhs), self.print(&rhs));
                format!("{lhs} {} {rhs}", crate::relational::rel_op(e))
            }
            "_print_Indexed" => self.print_flat_indexed(e),
            "_print_Idx" => match e.arg(0).name() {
                Some(name) => name.to_string(),
                None => raise(ErrorKind::AttributeError, "no attribute 'name'"),
            },
            "_print_Dummy" => e.name().expect("a Dummy").to_string(),
            "_print_Exp1" => "E".to_string(),
            "_print_Pi" => "PI".to_string(),
            "_print_Infinity" => "INFINITY".to_string(),
            "_print_NegativeInfinity" => "NEG_INFINITY".to_string(),
            "_print_BooleanTrue" => "true".to_string(),
            "_print_BooleanFalse" => "false".to_string(),
            "_print_NaN" => "NAN".to_string(),
            "_print_Piecewise" => {
                need_default(e);
                let mut lines: Vec<String> = Vec::new();
                for (i, piece) in e.args().iter().enumerate() {
                    let (value, c) = (piece.arg(0), piece.arg(1));
                    let head = match i {
                        0 => format!("if ({}) {{", self.print(c)),
                        _ if i == e.args().len() - 1 => " else {".to_string(),
                        _ => format!(" else if ({}) {{", self.print(c)),
                    };
                    match lines.last_mut() {
                        Some(last) => last.push_str(&head),
                        None => lines.push(head),
                    }
                    lines.push(self.print(value));
                    lines.push("}".to_string());
                }
                lines.join(if self.flag("inline") { " " } else { "\n" })
            }
            "_print_ITE" => self.print(&super::c::ite_as_piecewise(e)),
            "_print_Symbol" => {
                let name = self.print_Symbol(e);
                match self.dereferenced(e) {
                    true => format!("(*{name})"),
                    false => name,
                }
            }
            "_print_sign" => {
                let x = self.print(e.arg(0));
                format!("(if ({x} == 0.0) {{ 0.0 }} else {{ ({x}).signum() }})")
            }
            name => crate::error::not_ported(format!("RustCodePrinter.{name}")),
        }
    }
}

/// The sum that `_print_Add` prints: with a float in it, all terms are.
pub(super) fn with_float_terms(e: &Expr) -> Expr {
    match contains_floats(e) {
        true => {
            let casts = e.args().iter().map(cast_to_float);
            casts.reduce(|a, b| ops::add(&a, &b)).expect("terms")
        }
        false => e.clone(),
    }
}
