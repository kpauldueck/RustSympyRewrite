//! `sympy.calculus.euler`: the Euler-Lagrange equations of a functional.

use crate::basic::{Pattern, atoms};
use crate::derivative::{EVALUATED, diff_function, variables};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::relational::equality;

/// `itertools.combinations_with_replacement(items, r)`.
fn combinations_with_replacement(items: &[Expr], r: usize) -> Vec<Vec<Expr>> {
    fn extend(items: &[Expr], r: usize, head: &mut Vec<Expr>, out: &mut Vec<Vec<Expr>>) {
        if r == 0 {
            out.push(head.clone());
            return;
        }
        for (i, item) in items.iter().enumerate() {
            head.push(item.clone());
            extend(&items[i..], r - 1, head, out);
            head.pop();
        }
    }
    let mut out = Vec::new();
    extend(items, r, &mut Vec::new(), &mut out);
    out
}

/// `euler_equations(L, funcs, vars)`. No `funcs`: every function in `L`;
/// no `vars`: the arguments of the first function.
pub fn euler_equations(l: &Expr, funcs: &[Expr], vars: &[Expr]) -> Vec<Expr> {
    let funcs = if funcs.is_empty() {
        atoms(l, &[Pattern::Tag(Tag::Function)])
    } else {
        if let Some(f) = funcs.iter().find(|f| !f.is_a(Tag::Function)) {
            raise(ErrorKind::TypeError, format!("Function expected, got: {f}"));
        }
        funcs.to_vec()
    };
    let vars = if vars.is_empty() {
        let Some(f) = funcs.first() else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        f.args().to_vec()
    } else {
        vars.to_vec()
    };
    if !vars.iter().all(|v| v.is_a(Tag::Symbol)) {
        raise(ErrorKind::TypeError, "Variables are not symbols");
    }
    if let Some(f) = funcs.iter().find(|f| f.args() != vars) {
        raise(
            ErrorKind::ValueError,
            format!("Variables do not match args: {f}"),
        );
    }

    let order = atoms(l, &[Pattern::Class(C::Derivative)])
        .iter()
        .filter(|d| funcs.contains(d.arg(0)))
        .map(|d| variables(d).len())
        .max()
        .unwrap_or(0);

    let diff = |e: &Expr, v: &[Expr]| diff_function(e, v, EVALUATED);
    let mut eqns = Vec::new();
    for f in &funcs {
        let mut eq = diff(l, std::slice::from_ref(f));
        for i in 1..=order {
            for p in combinations_with_replacement(&vars, i) {
                let mut wrt = vec![diff(f, &p)];
                wrt.extend(p);
                let sign = ops::pow(&s::negative_one(), &Expr::integer(i as i64));
                eq = ops::add(&eq, &ops::mul(&sign, &diff(l, &wrt)));
            }
        }
        let new_eq = equality(&eq, &s::zero());
        if new_eq.is_cls(C::Equality) {
            eqns.push(new_eq);
        }
    }
    eqns
}
