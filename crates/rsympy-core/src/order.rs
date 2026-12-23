//! `sympy.series.order.Order`, the `O(...)` of series.
//!
//! `Order(expr, ...)` keeps the leading term of `expr`, which in general
//! takes series expansions and limits. Ported is what a monomial needs: a
//! product of powers of the variables, with exponents free of them, and
//! anything without them. The rest raises `NotPortedYet`.

use rsympy_num::{Int, Rational};

use crate::basic::{Pattern, SubsArgs, has, subs};
use crate::compare::{default_sort_key, key_eq, key_lt, py_sort_by};
use crate::derivative::{pair, unpack2};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::symbol::dummy;

/// `Order(expr, *args)`: each of `args` a Tuple `(variable, point)`, or all
/// of them variables (at the point 0); with none, the free symbols of
/// `expr` at 0.
pub fn order(expr: &Expr, args: &[Expr]) -> Expr {
    let vp: Vec<(Expr, Expr)> = match args.first() {
        None if expr.is_Order() => variables(expr),
        // (variables are sorted at the end; a set in SymPy)
        None => expr
            .free_symbols()
            .into_iter()
            .map(|v| (v, s::zero()))
            .collect(),
        Some(a) if a.is_cls(C::Tuple) => args.iter().map(unpack2).collect(),
        Some(_) => args.iter().map(|v| (v.clone(), s::zero())).collect(),
    };
    order_at(expr, vp)
}

/// `o.args[1:]` as `(variable, point)` pairs.
pub fn variables(o: &Expr) -> Vec<(Expr, Expr)> {
    o.args()[1..].iter().map(unpack2).collect()
}

/// `Order(expr, *vp)`.
pub fn order_at(expr: &Expr, mut vp: Vec<(Expr, Expr)>) -> Expr {
    let mut expr = expr.clone();
    if vp.iter().any(|(v, _)| !v.is_symbol()) {
        raise(ErrorKind::TypeError, "Variables are not symbols");
    }
    if vp
        .iter()
        .enumerate()
        .any(|(i, (v, _))| vp[..i].iter().any(|(w, _)| w == v))
    {
        raise(
            ErrorKind::ValueError,
            "Variables are supposed to be unique symbols",
        );
    }

    if expr.is_Order() {
        let mut new_vp: PyDict<Expr, Expr> = variables(&expr).into_iter().collect();
        let before = new_vp.len();
        for (v, p) in vp {
            match new_vp.get(&v) {
                Some(q) if *q != p => raise(
                    ErrorKind::NotImplementedError,
                    "Mixing Order at different points is not supported.",
                ),
                Some(_) => {}
                None => {
                    new_vp.insert(v, p);
                }
            }
        }
        if new_vp.len() == before {
            return expr;
        }
        not_ported("Order of an Order in more variables");
    }

    if expr.is_cls(C::NaN) {
        return expr;
    }

    if vp.iter().any(|(_, p)| {
        let free = p.free_symbols();
        vp.iter().any(|(x, _)| free.contains(x))
    }) {
        raise(ErrorKind::ValueError, "Got a variable as a point.");
    }

    if let Some((_, p0)) = vp.first() {
        let p0 = p0.clone();
        if vp.iter().any(|(_, p)| *p != p0) {
            raise(
                ErrorKind::NotImplementedError,
                "Multivariable orders at different points are not supported.",
            );
        }
        let times_i = |x: &Expr| ops::mul(&s::imaginary_unit(), x);
        // what replaces each variable, and what undoes it
        let to_zero = |v: &Expr, d: &Expr| -> ((Expr, Expr), (Expr, Expr)) {
            let one = s::one();
            if p0 == s::infinity() || p0 == times_i(&s::infinity()) {
                (
                    (v.clone(), ops::div(&one, d)),
                    (d.clone(), ops::div(&one, v)),
                )
            } else if p0 == s::negative_infinity() || p0 == times_i(&s::negative_infinity()) {
                let minus_one = s::negative_one();
                (
                    (v.clone(), ops::div(&minus_one, d)),
                    (d.clone(), ops::div(&minus_one, v)),
                )
            } else {
                ((v.clone(), ops::add(d, &p0)), (d.clone(), ops::sub(v, &p0)))
            }
        };
        let mut args: Vec<Expr> = vp.iter().map(|(v, _)| v.clone()).collect();
        let mut undo = None;
        if let [x] = args.as_slice()
            && p0 != s::zero()
            && p0.is_finite() != Some(false)
            && expr.is_Mul() | expr.is_Pow() | expr.is_Symbol()
            && expr.mul_args().iter().all(|f| {
                f == x || f.is_Pow() && f.arg(0) == x && f.arg(1).is_Integer() || f.is_Number()
            })
        {
            // a power of x near a point where it is neither zero nor
            // infinite
            expr = s::one();
        } else if p0 != s::zero() {
            let ds: Vec<Expr> = vp.iter().map(|_| dummy(None, &[])).collect();
            let (there, back): (Vec<_>, Vec<_>) =
                args.iter().zip(&ds).map(|(v, d)| to_zero(v, d)).unzip();
            expr = subs(&expr, SubsArgs::Unordered(there), false);
            args = ds;
            undo = Some(back);
            expr = leading_monomial(&expr, &args);
        } else {
            expr = leading_monomial(&expr, &args);
        }
        if let Some(back) = undo {
            expr = subs(&expr, SubsArgs::Unordered(back), false);
        }
    }

    if expr.is_Order() {
        expr = expr.arg(0).clone();
    }

    let vars: Vec<Pattern> = vp.iter().map(|(v, _)| Pattern::Expr(v.clone())).collect();
    if !has(&expr, &vars) && expr.is_zero() != Some(true) {
        expr = s::one();
    }

    // create Order instance:
    let mut keyed: Vec<_> = vp
        .drain(..)
        .map(|vp| (default_sort_key(&vp.0, None), vp))
        .collect();
    py_sort_by(&mut keyed, |a, b| !key_eq(&a.0, &b.0) && key_lt(&a.0, &b.0));
    let mut args = vec![expr];
    args.extend(keyed.iter().map(|(_, (v, p))| pair(v, p)));
    crate::construct::raw(C::Order, args)
}

/// `not e.has_free(*args)` for symbols.
fn free(e: &Expr, args: &[Expr]) -> bool {
    !e.free_symbols().iter().any(|x| args.contains(x))
}

/// The leading term of `expr` at `args` -> 0 without its constant factor,
/// for a monomial.
fn leading_monomial(expr: &Expr, args: &[Expr]) -> Expr {
    if expr == &s::zero() {
        return expr.clone();
    }
    if let Some(f) = expr.mul_args().iter().find(|f| !f.is_a(Tag::Expr)) {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'as_leading_term'",
                f.class_name()
            ),
        );
    }
    // (-x)**q -> x**q: the sign of the argument is irrelevant
    if let [x] = args
        && expr.is_Pow()
        && *expr.arg(0) == ops::neg(x)
        && expr.arg(1).is_real() == Some(true)
        && free(expr.arg(1), args)
    {
        return ops::pow(x, expr.arg(1));
    }
    let free = |e: &Expr| free(e, args);
    if !expr.is_Add() && free(expr) {
        // as_independent(*args)[1]
        return if expr.is_zero() == Some(true) {
            s::zero()
        } else {
            s::one()
        };
    }
    let depend: Vec<Expr> = expr.mul_args().into_iter().filter(|f| !free(f)).collect();
    let power = |f: &Expr| {
        args.contains(f)
            || args.len() == 1 && undefined(f)
            || f.is_Pow()
                && args.contains(f.arg(0))
                && free(f.arg(1))
                && (f.is_commutative() == Some(true) || !expr.is_Mul())
    };
    if expr.is_Add() || depend.is_empty() || !depend.iter().all(power) {
        if let [x] = args
            && let Some(power) = leading_power(expr, x)
        {
            return power;
        }
        not_ported("Order of what is not a monomial (as_leading_term)");
    }
    if expr.is_zero() == Some(true) {
        return s::zero();
    }
    // (what Expr.as_leading_term does to each result)
    crate::powsimp::powsimp_deep_exp(&crate::mul::mul(depend))
}

/// The exponent and the coefficient of the leading term at `x` -> 0 of a sum
/// of integer powers of `x`, times powers of exp, sin and cos of such sums
/// that vanish at 0. The coefficients are polynomials in other symbols (for
/// them, "expands to zero" decides whether they vanish). SymPy factors a
/// sum and multiplies the leading terms, which gives the same power.
fn leading(expr: &Expr, x: &Expr) -> Option<(Int, Expr)> {
    let plain = |e: &Expr| e.expand(true, &crate::functions::Hints::default());
    let mut lowest: Option<(Int, Vec<Expr>)> = None;
    for term in plain(expr).add_args() {
        let mut n = Int::from(0);
        let mut coeff = Vec::new();
        for f in term.mul_args() {
            let (base, k) = if f.is_Pow() && f.arg(1).is_Integer() {
                (f.arg(0).clone(), f.arg(1).p())
            } else {
                (f.clone(), Int::from(1))
            };
            if base == *x {
                n = &n + &k;
            } else if matches!(base.cls(), C::Exp | C::Sin | C::Cos) {
                let (m, c) = leading(base.arg(0), x)?;
                if m < Int::from(1) {
                    return None;
                }
                if base.is_cls(C::Sin) {
                    n = &n + &(&m * &k);
                    coeff.push(ops::pow(&c, &Expr::integer(k)));
                }
            } else if f.is_commutative() == Some(true)
                && !f.free_symbols().contains(x)
                && f.is_polynomial(&[]) == Some(true)
            {
                coeff.push(f);
            } else {
                return None;
            }
        }
        let c = crate::mul::mul(coeff);
        match &mut lowest {
            Some((m, cs)) if *m == n => cs.push(c),
            Some((m, _)) if *m < n => {}
            _ => lowest = Some((n, vec![c])),
        }
    }
    let (n, cs) = lowest?;
    let c = plain(&crate::add::add(cs));
    // (a symbol can be known to be zero)
    (c != s::zero() && c.is_zero() != Some(true)).then_some((n, c))
}

/// The leading power of `x` in `expr`: Rational powers of `x` times what
/// [`leading`] takes.
fn leading_power(expr: &Expr, x: &Expr) -> Option<Expr> {
    let (powers, rest): (Vec<Expr>, Vec<Expr>) = expr
        .mul_args()
        .into_iter()
        .partition(|f| f.is_Pow() && f.arg(0) == x && f.arg(1).is_Rational());
    let (n, _) = leading(&crate::mul::mul(rest), x)?;
    let mut all = powers;
    all.push(ops::pow(x, &Expr::integer(n)));
    Some(crate::mul::mul(all))
}

/// Whether `f` is a function with an undefined class, or an integer power
/// of one: it is its own leading term, and has no limits.
fn undefined(f: &Expr) -> bool {
    let is_undef = |e: &Expr| e.is_a(Tag::AppliedUndef);
    is_undef(f) || f.is_Pow() && is_undef(f.arg(0)) && f.arg(1).is_Integer()
}

/// The exponents of a monomial with Rational exponents in `vars`, times a
/// constant.
fn exponents(e: &Expr, vars: &[Expr]) -> Option<Vec<Rational>> {
    let mut out = vec![Rational::from(0); vars.len()];
    for f in e.mul_args() {
        if f.is_Number() {
            continue;
        }
        let (b, x) = if f.is_Pow() {
            (f.arg(0).clone(), f.arg(1).clone())
        } else {
            (f, s::one())
        };
        let i = vars.iter().position(|v| *v == b)?;
        if !x.is_Rational() {
            return None;
        }
        let x = Rational::new(x.p(), x.q()).expect("a nonzero denominator");
        out[i] = &out[i] + &x;
    }
    Some(out)
}

/// `o.contains(expr)`: whether `expr` is in `O(...)`.
pub fn contains(o: &Expr, expr: &Expr) -> Option<bool> {
    if expr.is_zero() == Some(true) {
        return Some(true);
    }
    if expr.is_cls(C::NaN) {
        return Some(false);
    }
    let vp = variables(o);
    let point = vp.first().map_or_else(s::zero, |(_, p)| p.clone());
    let slf = o.arg(0);
    if expr.is_Order() {
        let evp = variables(expr);
        if evp.iter().chain(&vp).any(|(_, p)| *p != point) {
            return None;
        }
        let other = expr.arg(0);
        if other == slf {
            // O(1) + O(1), O(1) + O(1, x), etc.
            return Some(expr.args()[1..].iter().all(|x| o.args()[1..].contains(x)));
        }
        if other.is_Add() || slf.is_Add() {
            not_ported("Order.contains of a sum");
        }
        let common: Vec<Expr> = if !vp.is_empty() && !evp.is_empty() {
            vp.iter()
                .filter(|(v, _)| evp.iter().any(|(w, _)| w == v))
                .map(|(v, _)| v.clone())
                .collect()
        } else {
            vp.iter().chain(&evp).map(|(v, _)| v.clone()).collect()
        };
        if common.is_empty() {
            return None;
        }
        // sign of the exponents that tend to infinity at the point
        let up = if point == s::zero() {
            false
        } else if point == s::infinity() {
            true
        } else {
            not_ported("Order.contains at this point (needs limits)")
        };
        if let [(symbol, _)] = vp.as_slice()
            && slf.is_Pow()
            && vp == evp
        {
            let other = other
                .as_independent(&[Pattern::Expr(symbol.clone())], Some(false))
                .1;
            if other.is_Pow() && other.arg(0) == symbol && slf.arg(0) == symbol {
                let d = ops::sub(slf.arg(1), other.arg(1));
                let rv = if up {
                    d.is_nonnegative()
                } else {
                    d.is_nonpositive()
                };
                if rv.is_some() {
                    return rv;
                }
            }
        }
        // Limit(ratio, s, point) != 0 for each common symbol
        let all: Vec<Expr> = vp
            .iter()
            .chain(evp.iter().filter(|x| !vp.contains(x)))
            .map(|(v, _)| v.clone())
            .collect();
        let ratio = crate::powsimp::powsimp_deep_exp(&ops::div(slf, other));
        if ratio == s::zero() {
            return Some(false);
        }
        if let [x] = all.as_slice()
            && ratio.mul_args().iter().any(undefined)
            && ratio.mul_args().iter().all(|f| {
                undefined(f) || exponents(f, &all).is_some() || !f.free_symbols().contains(x)
            })
        {
            // the Limit stays unevaluated
            return None;
        }
        let Some(exps) = exponents(&ratio, &all) else {
            not_ported("Order.contains (needs limits)")
        };
        let nonzero = |v: &Expr| {
            let i = all.iter().position(|w| w == v).expect("a variable");
            let zero = Rational::from(0);
            if up { exps[i] >= zero } else { exps[i] <= zero }
        };
        let r = nonzero(&common[0]);
        return common.iter().all(|v| nonzero(v) == r).then_some(r);
    }

    if let [(symbol, _)] = vp.as_slice()
        && slf.is_Pow()
    {
        let other = expr
            .as_independent(&[Pattern::Expr(symbol.clone())], Some(false))
            .1;
        if other.is_Pow() && other.arg(0) == symbol && slf.arg(0) == symbol {
            let d = ops::sub(slf.arg(1), other.arg(1));
            let rv = if point.is_zero() == Some(true) {
                d.is_nonpositive()
            } else if point.is_infinite() == Some(true) {
                d.is_nonnegative()
            } else {
                not_ported("Order.contains at a finite point")
            };
            if rv.is_some() {
                return rv;
            }
        }
    }
    contains(o, &order(expr, &o.args()[1..]))
}

/// `Order._eval_subs(old, new)`.
pub(crate) fn eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    let mut vp = variables(e);
    let i = vp.iter().position(|(v, _)| v == old)?;
    let newexpr = e.arg(0).subs(old, new);
    if new.is_symbol() {
        vp[i].0 = new.clone();
    } else {
        let syms = new.free_symbols();
        let has_old = syms.contains(old);
        if syms.len() == 1 || has_old {
            let var = if has_old { &vp[i].0 } else { &syms[0] }.clone();
            // First, try to substitute self.point in the "new"
            // expr to see if this is a fixed point.
            // E.g.  O(y).subs(y, sin(x))
            if new.has_cls(C::Order) {
                not_ported("Order._eval_subs: a value with an Order");
            }
            let point = new.subs(&var, &vp[i].1);
            if point != vp[i].1 {
                not_ported("Order._eval_subs: solveset for the new point");
            }
            vp[i] = (var, point);
        } else {
            vp.remove(i);
            // (no symbols are left in new to add when it is the point)
        }
    }
    if vp.is_empty() {
        return Some(order(&newexpr, &[]));
    }
    Some(order_at(&newexpr, vp))
}

/// `Order._eval_derivative(x)`.
pub(crate) fn eval_derivative(e: &Expr, x: &Expr) -> Expr {
    order(&e.arg(0).diff(x), &e.args()[1..])
}

/// `Order._eval_power(e)`.
pub(crate) fn eval_power(b: &Expr, e: &Expr) -> Option<Expr> {
    if e.is_Number() && e.is_nonnegative() == Some(true) {
        return Some(order(&ops::pow(b.arg(0), e), &b.args()[1..]));
    }
    if *e == order(&s::one(), &[]) {
        return Some(b.clone());
    }
    None
}

/// `Order._eval_conjugate()` or `_eval_transpose()`, for `f` that of
/// `self.expr`.
pub(crate) fn map(e: &Expr, f: fn(&Expr) -> Option<Expr>) -> Option<Expr> {
    f(e.arg(0)).map(|x| order(&x, &e.args()[1..]))
}

/// `o.as_expr_variables(order_symbols)`.
pub(crate) fn as_expr_variables(
    o: &Expr,
    order_symbols: Option<Vec<(Expr, Expr)>>,
) -> (Expr, Vec<(Expr, Expr)>) {
    let own = variables(o);
    let Some(mut symbols) = order_symbols else {
        return (o.arg(0).clone(), own);
    };
    // self.point[0], when it is looked at
    let point = || match own.first() {
        Some((_, p)) => p,
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    };
    if symbols.iter().any(|(_, p)| *p != symbols[0].1) && own.iter().any(|(_, p)| p != point()) {
        raise(
            ErrorKind::NotImplementedError,
            "Order at points other than 0 or oo not supported",
        );
    }
    if let Some((_, p)) = symbols.first()
        && p != point()
    {
        raise(
            ErrorKind::NotImplementedError,
            "Multiplying Order at different points is not supported.",
        );
    }
    for (v, p) in own.iter().cloned() {
        if !symbols.iter().any(|(w, _)| *w == v) {
            symbols.push((v, p));
        }
    }
    let mut keyed: Vec<_> = symbols
        .into_iter()
        .map(|vp| (default_sort_key(&vp.0, None), vp))
        .collect();
    py_sort_by(&mut keyed, |a, b| !key_eq(&a.0, &b.0) && key_lt(&a.0, &b.0));
    (
        o.arg(0).clone(),
        keyed.into_iter().map(|(_, vp)| vp).collect(),
    )
}
