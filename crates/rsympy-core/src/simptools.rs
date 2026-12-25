//! The helpers from `sympy.simplify` and `sympy.core.function` that the
//! pattern matcher calls: `count_ops` and `_coeff_isneg`
//! (`core/function.py`), and `collect` (see [`crate::radsimp`]).

use rsympy_num::Int;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::exprtools::fraction;
use crate::generated::{ClassId as C, Tag};
use crate::generated_function::FUNCTION_INFO;
use crate::ops;
use crate::py::PyDict;
pub use crate::radsimp::{collect, collect_dict};

/// `_coeff_isneg(a)`: whether the leading Number of `a` is negative.
pub fn coeff_isneg(a: &Expr) -> bool {
    let a = if a.is_cls(C::MatMul) { a.arg(0) } else { a };
    let a = if a.is_Mul() { a.arg(0) } else { a };
    a.is_Number() && a.is_extended_negative() == Some(true)
}

// ---------------------------------------------------------------------------
// count_ops

/// The sum `count_ops` builds: each operation's Symbol name and how often
/// it occurs, in the order SymPy appends them.
#[derive(Default)]
struct Ops(PyDict<String, i64>);

impl Ops {
    fn extend(&mut self, other: Ops) {
        for (k, n) in other.0 {
            self.push_n(&k, n);
        }
    }

    /// `sum(int((a.args or [1])[0]) for a in Add.make_args(ops))`: the sum
    /// of the coefficients.
    fn total(&self) -> i64 {
        self.0.values().sum()
    }
}

/// Where [`count_expr`] puts the operations.
trait Tally {
    fn push_n(&mut self, name: &str, n: i64);

    /// The operation named after the class of `e`.
    fn push_class(&mut self, prefix: &str, e: &Expr, n: i64);

    fn push(&mut self, name: &str) {
        self.push_n(name, 1);
    }
}

impl Tally for Ops {
    fn push_n(&mut self, name: &str, n: i64) {
        *self.0.setdefault_with(name.to_string(), || 0) += n;
    }

    fn push_class(&mut self, prefix: &str, e: &Expr, n: i64) {
        self.push_n(&format!("{prefix}{}", e.class_name().to_uppercase()), n);
    }
}

/// Only their number.
impl Tally for i64 {
    fn push_n(&mut self, _: &str, n: i64) {
        *self += n;
    }

    fn push_class(&mut self, _: &str, _: &Expr, n: i64) {
        *self += n;
    }
}

/// `count_ops(expr)`: how many operations `expr` has.
pub fn count_ops(expr: &Expr) -> i64 {
    if expr.is_a(Tag::Expr) && !expr.is_Relational() {
        let mut total = 0;
        count_expr(expr, &mut total);
        return total;
    }
    count(expr).total()
}

/// `count_ops(expr, visual=True)`: the operations as a sum of Symbols
/// (`ADD + 2*MUL`).
pub fn count_ops_visual(expr: &Expr) -> Expr {
    let terms = count(expr)
        .0
        .into_iter()
        .map(|(name, n)| ops::mul(&Expr::integer(n), &crate::symbol::symbol(&name)))
        .collect();
    crate::add::add(terms)
}

fn count(expr: &Expr) -> Ops {
    let mut out = Ops::default();
    if expr.is_a(Tag::Expr) && !expr.is_Relational() {
        count_expr(expr, &mut out);
    } else if expr.is_cls(C::Dict) {
        for i in expr.args().iter().flat_map(|kv| kv.args()) {
            out.extend(count(i));
        }
    } else if matches!(
        expr.cls(),
        C::Tuple | C::ExprCondPair | C::FiniteSet | C::EmptySet
    ) {
        // iterable(expr)
        for i in expr.args() {
            out.extend(count(i));
        }
    } else if expr.is_cls(C::CoordSys3D) {
        // iterable too: its base vectors
        for i in &crate::vector::coordsys::base_vectors(expr) {
            out.extend(count(i));
        }
    } else if let Some(a) = crate::tensor::array::NDimArray::of_expr(expr) {
        // iterable, down to the items
        for i in a.flat() {
            out.extend(count(&crate::parsing::eval::sympify_expr(&i)));
        }
    } else if matches!(expr.cls(), C::Union | C::Intersection | C::Complement) {
        not_ported(format!("count_ops of a {}", expr.class_name()));
    } else if expr.is_cls(C::PowerSet) && expr.arg(0).is_cls(C::FiniteSet) {
        for i in crate::sets::iter::iter(expr) {
            out.extend(count(&i));
        }
    } else if expr.is_a(Tag::Set)
        && FUNCTION_INFO[expr.cls() as usize].iterable
        && crate::sets::is_iterable(expr) == Some(true)
    {
        if crate::sets::is_finite_set(expr) != Some(true) {
            not_ported("count_ops of a set without an end");
        }
        for i in crate::sets::iter::iter(expr) {
            out.extend(count(&i));
        }
    } else if expr.is_Relational() || expr.is_a(Tag::BooleanFunction) {
        for arg in expr.args() {
            out.extend(count(arg));
        }
        // func_name(expr, short=True).upper()
        let name = match expr.cls() {
            C::GreaterThan => "GE".to_string(),
            C::StrictGreaterThan => "GT".to_string(),
            C::LessThan => "LE".to_string(),
            C::StrictLessThan => "LT".to_string(),
            C::Equality => "EQ".to_string(),
            C::Unequality => "NE".to_string(),
            _ => expr.class_name().to_uppercase(),
        };
        out.push(&name);
    } else {
        // it's Basic not isinstance(expr, Expr)
        let mut args = vec![expr.clone()];
        while let Some(a) = args.pop() {
            if !a.args().is_empty() {
                let o = a.class_name().to_uppercase();
                let n = if a.is_Boolean() {
                    a.args().len() as i64 - 1
                } else {
                    1
                };
                out.push_n(&o, n);
                args.extend(a.args().iter().cloned());
            }
        }
    }
    out
}

/// The branch of `count_ops` for an Expr.
fn count_expr(expr: &Expr, out: &mut impl Tally) {
    let mut args = vec![expr.clone()];
    while let Some(mut a) = args.pop() {
        // if the following fails because the object is
        // not Basic type, then the object should be fixed
        // since it is the intention that all args of Basic
        // should themselves be Basic
        if a.is_Rational() {
            // -1/3 = NEG + DIV
            if !a.is_cls(C::One) {
                if a.p().is_negative() {
                    out.push("NEG");
                }
                if !a.q().is_one() {
                    out.push("DIV");
                }
                continue;
            }
        } else if a.is_Mul() {
            if coeff_isneg(&a) {
                out.push("NEG");
                a = if a.arg(0).is_cls(C::NegativeOne) {
                    crate::mul::as_two_terms(&a).1
                } else {
                    ops::neg(&a)
                };
            }
            let (n, d) = fraction(&a, false);
            if n.is_Integer() {
                out.push("DIV");
                if n.p() < Int::ZERO {
                    out.push("NEG");
                }
                args.push(d);
                continue; // won't be -Mul but could be Add
            } else if !d.is_cls(C::One) {
                if !d.is_Integer() {
                    args.push(d);
                }
                out.push("DIV");
                args.push(n);
                continue; // could be -Mul
            }
        } else if a.is_Add() {
            let aargs = a.args();
            let mut negs = 0;
            for (i, ai) in aargs.iter().enumerate() {
                if coeff_isneg(ai) {
                    negs += 1;
                    args.push(ops::neg(ai));
                    if i > 0 {
                        out.push("SUB");
                    }
                } else {
                    args.push(ai.clone());
                    if i > 0 {
                        out.push("ADD");
                    }
                }
            }
            if negs == aargs.len() {
                // -x - y = NEG + SUB
                out.push("NEG");
            } else if coeff_isneg(&aargs[0]) {
                // -x + y = SUB, but already recorded ADD
                out.push("SUB");
                out.push_n("ADD", -1);
            }
            continue;
        }
        if a.is_Pow() && a.arg(1).is_cls(C::NegativeOne) {
            out.push("DIV");
            args.push(a.arg(0).clone()); // won't be -Mul but could be Add
            continue;
        }
        if a.is_cls(C::Exp1) {
            out.push("EXP");
            continue;
        }
        if a.is_Pow() && a.arg(0).is_cls(C::Exp1) {
            out.push("EXP");
            args.push(a.arg(1).clone());
            continue;
        }
        if a.is_Mul() || a.is_a(Tag::LatticeOp) {
            // count the args
            out.push_class("", &a, a.args().len() as i64 - 1);
        } else if !a.args().is_empty()
            && (a.is_Pow()
                || a.is_Function()
                || (a.is_integral()
                    || matches!(a.cls(), C::Derivative | C::ArrayDerivative | C::Sum)))
        {
            // if it's not in the list above we don't
            // consider a.func something to count, e.g.
            // Tuple, MatrixSymbol, etc...
            let undefined = a.is_a(Tag::AppliedUndef);
            out.push_class(if undefined { "FUNC_" } else { "" }, &a, 1);
        }

        if !a.is_Symbol() {
            args.extend(a.args().iter().cloned());
        }
    }
}

/// The `func` of `collect`.
pub type CoeffFunc<'a> = &'a dyn Fn(&Expr) -> Expr;

/// `collect(expr, syms, func=func, evaluate=True)`: `func` is applied to
/// each collected coefficient.
pub fn collect_func(expr: &Expr, syms: &[Expr], func: CoeffFunc<'_>) -> Expr {
    let options = crate::radsimp::CollectOptions {
        func: Some(func),
        evaluate: Some(true),
        ..Default::default()
    };
    match crate::radsimp::collect_with(expr, syms, &options) {
        crate::radsimp::Collected::Expr(e) => e,
        crate::radsimp::Collected::Dict(_) => unreachable!("evaluate=True gives an expression"),
    }
}
