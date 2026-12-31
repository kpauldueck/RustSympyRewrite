//! `sympy.simplify.simplify.dotprodsimp`: what matrix products are
//! simplified with.

use rsympy_num::Int;

use crate::expr::Expr;
use crate::exprtools::{fraction, letters_on_top};
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::mul::as_two_terms;
use crate::ops;
use crate::polyhooks::{cancel, together};
use crate::py::PyDict;
use crate::symbol::dummy;

/// The empirically tested cutoff for expensive simplification.
const MANY: isize = 6;

/// `count_ops_alg(expr)`: the number of algebraic operations, starting at
/// the top and not going into what is not algebraic, and whether the
/// expression may contain rational functions which `cancel` might optimize.
/// It is enough to know that there are `many` operations, and such functions
/// unless `quotients` says that this is not asked.
fn count_ops_alg(expr: &Expr, many: isize, quotients: bool) -> (isize, bool) {
    // (a Mul that became a Symbol counts -1)
    let mut ops = 0isize;
    let mut args = vec![expr.clone()];
    let mut ratfunc = false;

    while let Some(mut a) = args.pop() {
        if a.is_Rational() {
            // -1/3 = NEG + DIV
            ops += isize::from(a.p().is_negative()) + isize::from(a.q() != Int::ONE);
        } else if a.is_Mul() {
            if a.could_extract_minus_sign() {
                ops += 1;
                a = if a.arg(0).is_cls(C::NegativeOne) {
                    as_two_terms(&a).1
                } else {
                    ops::neg(&a)
                };
            }
            if letters_on_top(&a) == Some(true) {
                // (what `fraction` gives is not an Integer, over 1)
                ops += a.args().len() as isize - 1;
                args.extend(a.args().iter().cloned());
                continue; // (the next node looks at the number)
            }
            let (n, d) = fraction(&a, false);
            if n.is_Integer() {
                ops += 1 + isize::from(n.p().is_negative());
                args.push(d); // won't be -Mul but could be Add
            } else if !d.is_cls(C::One) {
                if !d.is_Integer() {
                    args.push(d);
                    ratfunc = true;
                }
                ops += 1;
                args.push(n); // could be -Mul
            } else {
                ops += a.args().len() as isize - 1;
                args.extend(a.args().iter().cloned());
            }
        } else if a.is_Add() {
            let mut negs = 0isize;
            for ai in a.args() {
                if ai.could_extract_minus_sign() {
                    negs += 1;
                    args.push(ops::neg(ai));
                } else {
                    args.push(ai.clone());
                }
            }
            // -x - y = NEG + SUB
            ops += a.args().len() as isize - isize::from(negs != a.args().len() as isize);
        } else if a.is_Pow() {
            ops += 1;
            args.push(a.arg(0).clone());
            if !ratfunc {
                ratfunc = a.arg(1).is_negative() != Some(false);
            }
        }
        // (no node takes away from the number)
        if ops >= many && (ratfunc || !quotients) {
            break;
        }
    }
    (ops, ratfunc)
}

/// Whether `dotprodsimp` works on `e`: an Add, a Mul or a Pow.
fn is_algebraic_node(e: &Expr) -> bool {
    e.is_Add() || e.is_Mul() || e.is_Pow()
}

/// `nonalg_subs_dummies(expr, dummies)`: `expr` with Dummies for its
/// non-algebraic parts, to avoid the evaluation of these by `cancel`.
fn nonalg_subs_dummies(expr: &Expr, dummies: &mut PyDict<Expr, Expr>) -> Expr {
    if expr.args().is_empty() {
        return expr.clone();
    }
    if is_algebraic_node(expr) {
        let args: Vec<Expr> = expr
            .args()
            .iter()
            .map(|a| nonalg_subs_dummies(a, dummies))
            .collect();
        return if args == expr.args() {
            expr.clone()
        } else {
            expr.func(args)
        };
    }
    let fresh = dummy(None, &[]);
    if let Some(d) = dummies.get(expr) {
        return d.clone();
    }
    dummies.insert(expr.clone(), fresh.clone());
    fresh
}

/// Whether `expr` is `a*b**-1 + c*d**-1` in the order of its arguments.
fn is_sum_of_two_quotients(expr: &Expr) -> bool {
    let quotient = |e: &Expr| {
        e.is_Mul()
            && e.args()
                .last()
                .is_some_and(|p| p.is_Pow() && p.arg(1).is_cls(C::NegativeOne))
    };
    expr.is_Add() && quotient(expr.arg(0)) && quotient(expr.arg(1))
}

/// `dotprodsimp(expr, withsimp=True)`: simplification for a sum of
/// products, against the blowup during a matrix multiplication; and
/// whether it can be simplified again.
pub fn dotprodsimp_with_flag(expr: &Expr) -> (Expr, bool) {
    if !is_algebraic_node(expr) {
        return (expr.clone(), false);
    }
    let mut simplified = false;
    let mut expr = expr.clone();
    let hints = [
        ("power_base", false),
        ("power_exp", false),
        ("mul", true),
        ("log", false),
        ("multinomial", true),
        ("basic", false),
    ];
    let expanded = expr.expand(true, &Hints::flags(&hints));
    if expanded != expr {
        expr = expanded;
        simplified = true;
    }

    let (exprops, ratfunc) = count_ops_alg(&expr, MANY, true);
    if exprops >= MANY {
        if ratfunc {
            let mut dummies = PyDict::new();
            let masked = nonalg_subs_dummies(&expr, &mut dummies);
            // check again after substitution
            if dummies.is_empty() || count_ops_alg(&masked, MANY, false).0 >= MANY {
                let cancelled = cancel(&masked);
                if cancelled != masked {
                    let back = dummies.into_iter().map(|(e, d)| (d, e)).collect();
                    let back = crate::basic::SubsArgs::Sequence(back);
                    expr = crate::basic::subs(&cancelled, back, false);
                    simplified = true;
                }
            }
        }
    } else if exprops == 5 && is_sum_of_two_quotients(&expr) {
        // very special case: x/(x-1) - 1/(x-1) -> 1
        let fused = together(&expr);
        if count_ops_alg(&fused, MANY, false).0 < exprops {
            expr = fused;
            simplified = true;
        }
    } else {
        simplified = true;
    }
    (expr, simplified)
}

/// `dotprodsimp(expr)`.
pub fn dotprodsimp(expr: &Expr) -> Expr {
    crate::polys::ratfunc::dotprodsimp(expr).unwrap_or_else(|| dotprodsimp_with_flag(expr).0)
}
