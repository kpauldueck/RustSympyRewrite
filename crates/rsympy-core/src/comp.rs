//! `sympy.core.numbers.comp`: whether two numbers agree in their digits.

use rsympy_mpf::prec_to_dps;

use crate::error::{ErrorKind, raise};
use crate::evalf::pure_complex;
use crate::expr::Expr;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, sympify, v};

/// `pure_complex(v, or_real)` for any Python value.
fn complex_parts(x: &V, or_real: bool) -> Option<(Expr, Expr)> {
    pure_complex(&x.expr(), or_real)
}

/// `comp(z1, z2, tol=None)`.
pub(crate) fn comp(mut a: Args) -> Obj {
    let [z1, z2, tol] = a.bind(["z1", "z2", "tol"], 2);
    let (z1, z2) = (z1.expect("required"), z2.expect("required"));
    run(V(z1), V(z2), V(tol.unwrap_or(Obj::None))).0
}

fn run(z1: V, z2: V, tol: V) -> V {
    if let Obj::Str(text) = &z2.0 {
        let number = sympify(&z1.0);
        if !matches!(&number.0, Obj::Expr(e) if pure_complex(e, true).is_some()) {
            raise(
                ErrorKind::ValueError,
                "when z2 is a str z1 must be a Number",
            );
        }
        return v(z1.str() == **text);
    }
    let (z1, z2) = if z1.truthy() { (z1, z2) } else { (z2, z1) };
    if !z1.truthy() {
        return v(true);
    }
    if !tol.truthy() {
        if matches!(tol.0, Obj::Str(_)) {
            return v(z1.str() == z2.str());
        }
        if tol.is_none() {
            return digits(sympify(&z1.0), sympify(&z2.0));
        }
    }
    let abs = |x: V| call("builtins.abs", args![x], vec![]);
    let diff = abs(&z1 - &z2);
    let az1 = abs(z1);
    if z2.truthy() && az1.cmp(">", 1) {
        (diff / az1).op("<=", tol)
    } else {
        diff.op("<=", tol)
    }
}

/// The branch without a tolerance.
fn digits(mut a: V, mut b: V) -> V {
    let number = |x: &V| x.attr("is_number").truthy();
    if !number(&a) || !number(&b) {
        raise(ErrorKind::ValueError, "expecting 2 numbers");
    }
    // the precisions of a.atoms(Float)
    let precisions = |x: &V| -> Vec<i64> {
        let floats = x.expr().atoms_where(|e| e.is_Float());
        floats.iter().map(precision).collect()
    };
    let (mut fa, mut fb) = (precisions(&a), precisions(&b));
    if fa.is_empty() && fb.is_empty() {
        // no floats -- compare exactly
        return v(a == b);
    }
    let rounded = |x: &V, p: &[i64]| {
        let p = p.iter().min().expect("a Float");
        x.m("n", args![prec_to_dps(*p)])
    };
    // get a to be pure_complex
    let mut ca = None;
    for _ in 0..2 {
        ca = complex_parts(&a, true);
        if ca.is_none() {
            if !fa.is_empty() {
                a = rounded(&a, &fa);
                ca = complex_parts(&a, true);
                break;
            }
            std::mem::swap(&mut fa, &mut fb);
            std::mem::swap(&mut a, &mut b);
        }
    }
    let mut cb = complex_parts(&b, false);
    if cb.is_none() && !fb.is_empty() {
        b = rounded(&b, &fb);
        cb = complex_parts(&b, true);
    }
    if let (Some(ca), Some(cb)) = (&ca, &cb)
        && (ca.1.truthy() || cb.1.truthy())
    {
        let none = || V(Obj::None);
        let same = |x: &Expr, y: &Expr| run(v(x), v(y), none()).truthy();
        return v(same(&ca.0, &cb.0) && same(&ca.1, &cb.1));
    }
    let (ea, eb) = (a.expr(), b.expr());
    if !ea.is_Float() {
        crate::error::not_ported("comp of a number without a precision");
    }
    let p = precision(&ea);
    let p = if eb.is_Float() { p.min(precision(&eb)) } else { p };
    let tol = v(10).pow(prec_to_dps(p));
    let x = f("Abs", args![a - b]) * tol;
    v(call("builtins.int", args![x], vec![]).cmp("<=", 5))
}

/// `x._prec` of a Float.
fn precision(e: &Expr) -> i64 {
    e.as_float().expect("a Float").1
}
