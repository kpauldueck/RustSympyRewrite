//! The functions of `sympy/simplify/simplify.py` for one kind of function
//! or number: `hypersimp`, `hypersimilar`, `inversecombine`,
//! `kroneckersimp`, `besselsimp` and `nthroot`.

use crate::basic::Pattern;
use crate::compare::py_sort_by;
use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::evalf;
use crate::expand::{expand_func, mexpand};
use crate::expr::Expr;
use crate::functions::exponential::is_exp;
use crate::functions::piecewise::piecewise_fold;
use crate::functions::{FunctionClass, Hints, head_of, hook_owner};
use crate::generated::ClassId as C;
use crate::generated_function::Hook;
use crate::matching::replace_where;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks;
use crate::powsimp::powsimp_deep_exp;
use crate::relational::equality;
use crate::sqrtdenest::sqrtdenest;
use crate::symbol::symbol;
use crate::traversal::bottom_up;

use super::pipeline::{SimplifyOptions, simplify_with};
use super::stages;

/// `hypersimp(f, k)`: the simplified ratio `f(k+1)/f(k)` of a combinatorial
/// term, or `None` when `f` is not hypergeometric.
pub fn hypersimp(f: &Expr, k: &Expr) -> Option<Expr> {
    let next = f.subs(k, &ops::add(k, &s::one()));
    let mut g = ops::div(&next, f).rewrite("gamma");
    if g.has_cls(C::Piecewise) {
        g = piecewise_fold(&g, Some(true));
        g = g.args().last().expect("an argument").arg(0).clone();
    }
    g = powsimp_deep_exp(&expand_func(&g, true));
    if g.is_rational_function(std::slice::from_ref(k)) != Some(true) {
        return None;
    }
    let opts = SimplifyOptions {
        ratio: f64::INFINITY,
        ..SimplifyOptions::default()
    };
    Some(simplify_with(&g, &opts))
}

/// `hypersimilar(f, g, k)`: whether the quotient of `f` and `g` is a
/// rational function in `k`.
pub fn hypersimilar(f: &Expr, g: &Expr, k: &Expr) -> Option<bool> {
    let h = ops::div(f, g).rewrite("gamma");
    let h = h.expand(true, &Hints::flags(&[("func", true), ("basic", false)]));
    h.is_rational_function(std::slice::from_ref(k))
}

/// `inversecombine(expr)`: a function of its inverse is the argument,
/// whether it is a left or a right inverse.
pub fn inversecombine(expr: &Expr) -> Expr {
    bottom_up(expr, &inversecombine_node, false)
}

/// `f(rv)` in `inversecombine`.
fn inversecombine_node(rv: &Expr) -> Expr {
    let mut rv = rv.clone();
    if rv.is_cls(C::Log) {
        let arg = rv.arg(0);
        if is_exp(arg) {
            // arg.exp
            rv = arg.args().last().expect("an exponent").clone();
        }
    } else if rv.is_Function()
        && rv.args().len() == 1
        && rv.arg(0).args().len() == 1
        && is_inverse(&rv, rv.arg(0))
    {
        rv = rv.arg(0).arg(0).clone();
    }
    if rv.is_Pow() && rv.arg(0).is_cls(C::Exp1) && rv.arg(1).is_cls(C::Log) {
        rv = rv.arg(1).arg(0).clone();
    }
    rv
}

/// `hasattr(rv, "inverse") and isinstance(arg, rv.inverse(argindex=1))`.
fn is_inverse(rv: &Expr, arg: &Expr) -> bool {
    let head = head_of(rv);
    if hook_owner(head, Hook::Inverse).is_empty() {
        return false;
    }
    if rv.is_cls(C::Conjugate) {
        raise(
            ErrorKind::TypeError,
            "conjugate.inverse() got an unexpected keyword argument 'argindex'",
        );
    }
    match head.inverse(rv, 1) {
        FunctionClass::Defined(c) => Pattern::Class(c),
        FunctionClass::Undefined(u) => Pattern::Undef(u),
    }
    .isinstance(arg)
}

/// `kroneckersimp(expr)`: a product of KroneckerDeltas that cannot all be 1
/// is 0.
pub fn kroneckersimp(expr: &Expr) -> Expr {
    let is_delta = |e: &Expr| e.is_cls(C::KroneckerDelta);
    if !expr.has_cls(C::KroneckerDelta) {
        return expr.clone();
    }
    let mut newexpr = if expr.has_cls(C::Piecewise) {
        expr.rewrite("KroneckerDelta")
    } else {
        expr.clone()
    };

    let cancel_kronecker_mul = |m: &Expr| {
        let deltas: Vec<&Expr> = m.args().iter().filter(|a| is_delta(a)).collect();
        for (n, delta1) in deltas.iter().enumerate() {
            for delta2 in &deltas[n + 1..] {
                if args_cancel(delta1.args(), delta2.args()) {
                    return ops::mul(&s::zero(), m); // In case of oo etc
                }
            }
        }
        m.clone()
    };
    loop {
        let expr = newexpr;
        newexpr = replace_where(&expr, &Expr::is_Mul, &cancel_kronecker_mul);
        if newexpr == expr {
            return expr;
        }
    }
}

/// `args_cancel(args1, args2)` in `kroneckersimp`: whether the deltas have
/// one index in common and the others different.
fn args_cancel(args1: &[Expr], args2: &[Expr]) -> bool {
    (0..2).any(|i1| {
        (0..2).any(|i2| {
            equality(&args1[i1], &args2[i2]).is_cls(C::BooleanTrue)
                && equality(&args1[1 - i1], &args2[1 - i2]).is_cls(C::BooleanFalse)
        })
    })
}

/// `besselsimp(expr)`.
pub fn besselsimp(_expr: &Expr) -> Expr {
    not_ported("besselsimp (sympy.functions.special.bessel)")
}

/// `_is_sum_surds(p)` of `sympy/polys/numberfields/minpoly.py`.
fn is_sum_surds(p: &Expr) -> bool {
    let two = Expr::integer(2);
    p.add_args()
        .iter()
        .all(|y| ops::pow(y, &two).is_Rational() && y.is_extended_real() == Some(true))
}

/// `nthroot(expr, n, max_len, prec)`: a real nth root of a sum of surds.
pub fn nthroot(expr: &Expr, n: &Expr, max_len: usize) -> Expr {
    let root = |e: &Expr| ops::pow(e, &rational_reciprocal(n));
    let mut p = root(expr);
    if n.is_integer() != Some(true) || !is_sum_surds(expr) {
        return p;
    }
    let mut surds = Vec::new();
    for (x, y) in expr.args().iter().map(|x| x.as_coeff_Mul(false)) {
        if x.is_rational() != Some(true) {
            return p;
        }
        if y.is_cls(C::One) {
            continue;
        }
        if !(y.is_Pow() && y.arg(1).is_cls(C::Half) && y.arg(0).is_integer() == Some(true)) {
            return p;
        }
        surds.push(y);
    }
    py_sort_by(&mut surds, |a, b| ops::lt(a, b).truthy());
    surds.truncate(max_len);
    if ops::lt(expr, &s::zero()).truthy() && n.p().is_odd() {
        let minus = ops::neg(expr);
        p = root(&minus);
        let a = stages::nsimplify_constants(&p, &surds);
        let found = mexpand(&ops::pow(&a, n)) == mexpand(&minus);
        return ops::neg(if found { &a } else { &p });
    }
    let a = stages::nsimplify_constants(&p, &surds);
    // (`is not` in SymPy, on results that come from its cache)
    if mexpand(&a) != mexpand(&p) && mexpand(&ops::pow(&a, n)) == mexpand(expr) {
        return mexpand(&a);
    }
    nthroot_solve(expr, n).unwrap_or(p)
}

/// `Rational(1, n)`: TypeError unless `n` is a Rational.
fn rational_reciprocal(n: &Expr) -> Expr {
    if !n.is_Rational() {
        not_ported("nthroot with an n that is not a Rational");
    }
    ops::div(&s::one(), n)
}

/// `_nthroot_solve(p, n, prec)`: denests `p**Rational(1, n)` using its
/// minimal polynomial.
fn nthroot_solve(p: &Expr, n: &Expr) -> Option<Expr> {
    let mut p = p.clone();
    let mut n = n.p();
    let half = Expr::rational(1, 2);
    while !n.is_odd() {
        p = sqrtdenest(&ops::pow(&p, &half), 3);
        n = n.floor_div(&2.into()).expect("2 is not 0");
    }
    if n.is_one() {
        return Some(p);
    }
    let pn = ops::pow(&p, &rational_reciprocal(&Expr::integer(n.clone())));
    let x = symbol("x");
    let f = polyhooks::minimal_polynomial_sq(&p, &Expr::integer(n.clone()), &x)?;
    let bound = crate::numbers::float_from_f64(1e-15); // 1./10**prec
    for sol in polyhooks::solve(&f, &x) {
        let distance = evalf(&ops::abs(&ops::sub(&sol, &pn)), 15);
        if ops::lt(&distance, &bound).truthy() {
            let sol = sqrtdenest(&sol, 3);
            if mexpand(&ops::pow(&sol, &Expr::integer(n.clone()))) == p {
                return Some(sol);
            }
        }
    }
    None
}
