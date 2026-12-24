//! `sympy.printing.smtlib`: `smtlib_code`, with the default tables of known
//! types, functions and constants, and no symbol table given.

use rsympy_mpf as mlib;

use super::{Obj, str_of};
use crate::basic::{Pattern, atoms};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::generated_codeprinters::PRINT_NAMES;

/// `known_functions[type(e)]`.
fn known_function(cls: C) -> Option<&'static str> {
    Some(match cls {
        C::Add => "+",
        C::Mul => "*",
        C::Equality => "=",
        C::LessThan => "<=",
        C::GreaterThan => ">=",
        C::StrictLessThan => "<",
        C::StrictGreaterThan => ">",
        C::Exp => "exp",
        C::Log => "log",
        C::Abs => "abs",
        C::Sin => "sin",
        C::Cos => "cos",
        C::Tan => "tan",
        C::Asin => "arcsin",
        C::Acos => "arccos",
        C::Atan => "arctan",
        C::Atan2 => "arctan2",
        C::Sinh => "sinh",
        C::Cosh => "cosh",
        C::Tanh => "tanh",
        C::Min => "min",
        C::Max => "max",
        C::Pow => "pow",
        C::And => "and",
        C::Or => "or",
        C::Xor => "xor",
        C::Not => "not",
        C::ITE => "ite",
        C::Implies => "=>",
        _ => return None,
    })
}

/// `self._is_legal_name(s)`.
fn is_legal_name(s: &str) -> bool {
    s.chars().next().is_some_and(|c| !c.is_numeric())
        && s.chars().all(|c| c.is_alphanumeric() || c == '_')
}

fn assertion(holds: bool) {
    if !holds {
        raise(ErrorKind::AssertionError, "");
    }
}

/// `self._s_expr(op, args)`.
fn s_expr(op: &str, args: &[String]) -> String {
    format!("({op} {})", args.join(" "))
}

/// An `SMTLibPrinter`.
struct SmtLibPrinter {
    precision: Option<i64>,
}

#[allow(non_snake_case)]
impl SmtLibPrinter {
    /// `self._print(e)`.
    fn print(&self, e: &Expr) -> String {
        for name in PRINT_NAMES[e.cls() as usize] {
            return match *name {
                "Function" | "Relational" | "BooleanFunction" | "Expr" => self.print_Function(e),
                "Unequality" => {
                    let eq = s_expr("=", &self.print_all(e.args()));
                    s_expr("not", &[eq])
                }
                "Piecewise" => self.print_Piecewise(e.args()),
                "Interval" => self.print_Interval(e),
                "BooleanTrue" => "true".to_string(),
                "BooleanFalse" => "false".to_string(),
                "Float" => self.print_Float(e),
                "Rational" => s_expr("/", &[e.p().to_string(), e.q().to_string()]),
                "Integer" => e.p().to_string(),
                "Symbol" => {
                    let name = e.name().expect("a symbol");
                    assertion(is_legal_name(name));
                    name.to_string()
                }
                "NumberSymbol" => {
                    self.print_Float(&crate::evalf::evalf(e, self.precision.unwrap_or(15)))
                }
                // exp(1, evaluate=False)
                "Exp1" => s_expr("exp", &["1".to_string()]),
                _ => continue,
            };
        }
        // emptyPrinter
        raise(
            ErrorKind::NotImplementedError,
            format!(
                "Cannot convert `{}` of type `{}` to SMT.",
                str_of(e),
                e.class_name()
            ),
        )
    }

    fn print_all(&self, v: &[Expr]) -> Vec<String> {
        v.iter().map(|x| self.print(x)).collect()
    }

    fn print_Function(&self, e: &Expr) -> String {
        let op = match known_function(e.cls()) {
            Some(op) => op,
            None if e.is_cls(C::AppliedUndef) => e.class_name(),
            None => raise(ErrorKind::KeyError, str_of(e)),
        };
        s_expr(op, &self.print_all(e.args()))
    }

    fn print_Piecewise(&self, pieces: &[Expr]) -> String {
        let (first, rest) = pieces.split_first().expect("a Piecewise has pieces");
        let (e, c) = (first.arg(0), first.arg(1));
        if rest.is_empty() {
            assertion(c.is_cls(C::BooleanTrue));
            return self.print(e);
        }
        let rest = self.print_Piecewise(rest);
        s_expr("ite", &[self.print(c), self.print(e), rest])
    }

    fn print_Interval(&self, e: &Expr) -> String {
        if e.is_cls(C::Reals) {
            return String::new();
        }
        let (start, end) = (e.arg(0), e.arg(1));
        let (a, b) = (start.is_infinite(), end.is_infinite());
        if a == Some(true) && b == Some(true) {
            String::new()
        } else if a != b {
            raise(
                ErrorKind::ValueError,
                format!(
                    "One-sided intervals (`{}`) are not supported in SMT.",
                    str_of(e)
                ),
            )
        } else {
            let format = super::str::format_of;
            format!("[{}, {}]", format(start), format(end))
        }
    }

    fn print_Float(&self, e: &Expr) -> String {
        let Some((m, prec)) = e.as_float() else {
            // x._prec
            raise(ErrorKind::AttributeError, "no attribute '_prec'")
        };
        let s = mlib::to_str(m, mlib::prec_to_dps(prec), true, None, None, false);
        match s.split_once('e') {
            Some((mant, exp)) => {
                let exp = exp.strip_prefix('+').unwrap_or(exp);
                format!("(* {mant} (pow 10 {exp}))")
            }
            None if s == "+inf" || s == "-inf" => raise(
                ErrorKind::ValueError,
                "Infinite values are not supported in SMT.",
            ),
            None => s,
        }
    }
}

/// The Python type of a symbol.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Type {
    Bool,
    Int,
    Float,
}

/// `safe_update({s}, inf)`.
fn update(table: &mut Vec<(Expr, Type)>, s: &Expr, inf: Type) {
    match table.iter().find(|(k, _)| k == s) {
        None => table.push((s.clone(), inf)),
        Some((_, old)) if *old == inf => {}
        Some((_, old)) => raise(
            ErrorKind::TypeError,
            format!(
                "Could not infer type of `{}`. Apparently both `{old:?}` and `{inf:?}`?",
                str_of(s)
            ),
        ),
    }
}

/// `_auto_infer_smtlib_types(*exprs)`.
fn infer_types(exprs: &[Expr]) -> Vec<(Expr, Type)> {
    let mut table = Vec::new();
    let all = |p: Pattern| {
        exprs
            .iter()
            .flat_map(move |e| atoms(e, std::slice::from_ref(&p)))
    };
    let symbols: Vec<Expr> = all(Pattern::Tag(Tag::Symbol)).collect();
    for e in exprs.iter().filter(|e| e.is_Symbol()) {
        update(&mut table, e, Type::Bool);
    }
    for f in all(Pattern::Tag(Tag::BooleanFunction)) {
        for s in f.args().iter().filter(|s| s.is_Symbol()) {
            update(&mut table, s, Type::Bool);
        }
    }
    for s in symbols.iter().filter(|s| s.is_integer() == Some(true)) {
        update(&mut table, s, Type::Int);
    }
    for s in &symbols {
        if s.is_real() == Some(true) && s.is_integer() != Some(true) {
            update(&mut table, s, Type::Float);
        }
    }

    // EQUALITY RELATION RULE
    let equalities: Vec<Expr> = all(Pattern::Class(C::Equality)).collect();
    let sides = |i: usize| {
        let pairs = equalities
            .iter()
            .map(move |r| (r.arg(i).clone(), r.arg(1 - i).clone()));
        pairs.filter(|p| p.0.is_Symbol()).collect::<Vec<_>>()
    };
    let with = |lhs: &[(Expr, Expr)], rhs: &[(Expr, Expr)]| {
        let mut table = table.clone();
        let find = |t: &[(Expr, Type)], e: &Expr| t.iter().find(|x| x.0 == *e).map(|x| x.1);
        for (infer, reltd) in lhs.iter().chain(rhs) {
            let inference = find(&table, infer)
                .or_else(|| find(&table, reltd))
                .or_else(|| {
                    if reltd.is_Boolean() {
                        Some(Type::Bool)
                    } else if reltd.is_integer() == Some(true) || reltd.is_Integer() {
                        Some(Type::Int)
                    } else {
                        (reltd.is_real() == Some(true)).then_some(Type::Float)
                    }
                });
            if let Some(t) = inference {
                update(&mut table, infer, t);
            }
        }
        table
    };
    let (mut lhs, mut rhs) = (sides(0), sides(1));
    let result = with(&lhs, &rhs);
    if equalities.len() > 1 {
        // The equalities of a system are in a set.
        lhs.reverse();
        rhs.reverse();
        let other = with(&lhs, &rhs);
        let same = |x| other.contains(x);
        if equalities.len() > 2 || other.len() != result.len() || !result.iter().all(same) {
            not_ported("types inferred from equalities: Python's set order");
        }
    }
    result
}

/// `smtlib_code(expr, auto_assert, auto_declare, precision)` for the
/// expressions of a list (or for one).
pub fn smtlib_code(
    exprs: &[Expr],
    auto_assert: bool,
    auto_declare: bool,
    precision: Option<i64>,
    prefix: &[Obj],
    suffix: &[Obj],
) -> String {
    let mut table = infer_types(exprs);
    let p = SmtLibPrinter {
        precision: precision.filter(|p| *p != 0),
    };
    // [FALLBACK RULES]
    for e in exprs {
        for x in atoms(e, &[Pattern::Tag(Tag::Symbol), Pattern::Tag(Tag::Function)]) {
            if x.is_Symbol() && !table.iter().any(|(k, _)| *k == x) {
                table.push((x.clone(), Type::Float));
            }
            if x.is_Function() && known_function(x.cls()).is_none() && !x.is_Piecewise() {
                raise(
                    ErrorKind::TypeError,
                    format!("Unknown type of undefined function `{}`.", str_of(&x)),
                );
            }
        }
    }
    let mut lines = Vec::new();
    let given = |v: &[Obj]| -> Vec<String> {
        let print = |o: &Obj| match o {
            Obj::Str(s) => s.clone(),
            Obj::Expr(e) => p.print(e),
            o => not_ported(format!("{o} with the expressions of smtlib_code")),
        };
        v.iter().map(print).collect()
    };
    if auto_declare {
        // constants = {sym.name: sym ...}
        let mut constants: Vec<Expr> = Vec::new();
        for s in exprs.iter().flat_map(|e| e.free_symbols()) {
            if !s.is_Symbol() || constants.contains(&s) {
                continue;
            }
            if constants.iter().any(|c| c.name() == s.name()) {
                not_ported("symbols with the same name: Python's set order");
            }
            constants.push(s);
        }
        for s in constants {
            let t = table.iter().find(|(k, _)| *k == s).expect("typed above").1;
            let t = match t {
                Type::Bool => "Bool",
                Type::Int => "Int",
                Type::Float => "Real",
            };
            lines.push(s_expr("declare-const", &[p.print(&s), t.to_string()]));
        }
        lines.sort();
    }
    let assert = |e: &Expr| match auto_assert && e.is_a(Tag::Boolean) {
        true => s_expr("assert", &[p.print(e)]),
        false => p.print(e),
    };
    if auto_assert {
        // the text of the warning about each expression that is no assertion
        exprs
            .iter()
            .filter(|e| !e.is_a(Tag::Boolean))
            .for_each(|e| drop(str_of(e)));
    }
    let mut out = given(prefix);
    out.append(&mut lines);
    out.extend(exprs.iter().map(assert));
    out.append(&mut given(suffix));
    out.join("\n")
}
