//! `sympy.series.order.Order`, the `O(...)` of series.
//!
//! `Order(expr, ...)` keeps the leading term of `expr`, which in general
//! takes series expansions, and `contains` takes limits. A monomial (a
//! product of powers of the variables, with exponents free of them) needs
//! neither, and `leading_monomial` and `exponents` say so at once.

use rsympy_num::InOrder;
use rsympy_num::Rational;

use crate::add::add;
use crate::basic::{Pattern, SubsArgs, has, subs};
use crate::compare::{default_sort_key, key_eq, key_lt, py_sort_by};
use crate::derivative::{pair, unpack2};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expand::{expand_log, expand_power_base};
use crate::expr::Expr;
use crate::functions::{Hints, exp, log};
use crate::generated::{ClassId as C, Tag};
use crate::limit::compute_limit;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::series::protocol;
use crate::sets;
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
        vp = new_vp.into_iter().collect();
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
        // +-oo and +-oo*I
        let is_end = |p: &Expr| {
            let ends = [s::infinity(), s::negative_infinity()];
            ends.iter().any(|x| p == x || *p == times_i(x))
        };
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
        let mut undo = vec![];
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
            // (v - point[0]).together() for a point like oo*sign(y)
            let moved = ops::sub(&ops::add(&args[0], &p0), &p0);
            if expr.truthy() && moved.is_cls(C::NaN) && !is_end(&p0) {
                if expr.is_Add() {
                    not_ported("Order of a sum at an infinity with a sign");
                }
                raise(ErrorKind::ValueError, "expecting a Symbol but got nan");
            }
            let ds: Vec<Expr> = vp.iter().map(|_| dummy(None, &[])).collect();
            let (there, back): (Vec<_>, Vec<_>) =
                args.iter().zip(&ds).map(|(v, d)| to_zero(v, d)).unzip();
            expr = subs(&expr, SubsArgs::Unordered(there), false);
            args = ds;
            undo = back;
        }
        expr = match leading_monomial(&expr, &args) {
            Some(e) => e,
            None => leading_expr(expr, &args),
        };
        expr = subs(&expr, SubsArgs::Unordered(undo), false);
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

/// What the loop in `Order.__new__` gives for a monomial at `args` -> 0:
/// the leading term without its constant factor. `None` for what is not a
/// monomial.
fn leading_monomial(expr: &Expr, args: &[Expr]) -> Option<Expr> {
    if expr == &s::zero() {
        return Some(expr.clone());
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
        return Some(ops::pow(x, expr.arg(1)));
    }
    let free = |e: &Expr| free(e, args);
    if !expr.is_Add() && free(expr) {
        // as_independent(*args)[1]
        return Some(if expr.is_zero() == Some(true) {
            s::zero()
        } else {
            s::one()
        });
    }
    let depend: Vec<Expr> = expr.mul_args().into_iter().filter(|f| !free(f)).collect();
    let power = |f: &Expr| {
        args.contains(f)
            || f.is_Pow()
                && args.contains(f.arg(0))
                && free(f.arg(1))
                && (f.is_commutative() == Some(true) || !expr.is_Mul())
    };
    if expr.is_Add() || depend.is_empty() || !depend.iter().all(power) {
        return None;
    }
    if expr.is_zero() == Some(true) {
        return Some(s::zero());
    }
    // (what Expr.as_leading_term does to each result)
    Some(crate::powsimp::powsimp_deep_exp(&crate::mul::mul(depend)))
}

/// Whether a sum has one term for each monomial in `args` (with Rational
/// exponents), times numbers and powers of symbols that are not zero.
fn is_sum_of_monomials(expr: &Expr, args: &[Expr]) -> bool {
    let simple = |f: &Expr| {
        let b = if f.is_Pow() && f.arg(1).is_Rational() {
            f.arg(0)
        } else {
            f
        };
        (b.is_symbol() || b.is_Rational() || b.is_NumberSymbol() || b.is_cls(C::ImaginaryUnit))
            && b.is_commutative() == Some(true)
            && b.is_zero() != Some(true)
    };
    let mut seen: Vec<Vec<Rational>> = Vec::new();
    expr.args().iter().all(|t| {
        let (coeff, monomial): (Vec<Expr>, Vec<Expr>) =
            t.mul_args().into_iter().partition(|f| free(f, args));
        let exps = exponents(&crate::mul::mul(monomial), args);
        coeff.iter().all(simple)
            && exps.is_some_and(|x| {
                let new = !seen.contains(&x);
                seen.push(x);
                new
            })
    })
}

/// `expr.factor()` for a sum. Of a sum of monomials it is not needed: for
/// one variable, the leading term is that of the lowest power however the
/// sum is factored, and for several, `expand` undoes the factoring.
fn factor_sum(expr: &Expr, args: &[Expr]) -> Expr {
    if is_sum_of_monomials(expr, args) {
        return expr.clone();
    }
    crate::polyhooks::factor(expr)
}

/// `expr.as_leading_term(*args)`.
fn as_leading_term(expr: &Expr, args: &[Expr]) -> Expr {
    let mut c = expr.clone();
    for x in args {
        c = protocol::as_leading_term(&c, x, None, &s::zero());
    }
    c
}

/// `Order.__new__` from the substitution of the point on: the expression
/// for `O(expr)` at `args` -> 0.
fn leading_expr(mut expr: Expr, args: &[Expr]) -> Expr {
    if expr.is_Add() {
        expr = factor_sum(&expr, args);
    }
    if args.len() > 1 {
        // XXX: better way?  We need this expand() to
        // workaround e.g: expr = x*(x + y).
        // (x*(x + y)).as_leading_term(x, y) currently returns
        // x*y (wrong order term!).  That's why we want to deal with
        // expand()'ed expr (handled in "if expr.is_Add" branch below).
        expr = expr.expand(true, &Hints::default());
    }
    loop {
        let old_expr = expr.clone();
        if expr.is_Add() {
            let lst = extract_leading_order(&expr, args, None);
            expr = add(lst.iter().map(|(_, f)| f.arg(0).clone()).collect());
        } else if expr.truthy() {
            expr = match catch_kind(ErrorKind::PoleError, || as_leading_term(&expr, args)) {
                Some(lt) => lt,
                None => leading_of_parts(&expr, args),
            };
            expr = normalize(&expr, args);
        }
        if expr == old_expr {
            return expr;
        }
    }
}

/// The part of `Order.__new__` for an expression that has no leading term
/// (`as_leading_term` raises `PoleError`).
fn leading_of_parts(expr: &Expr, args: &[Expr]) -> Expr {
    if expr.is_Function() || expr.args().iter().all(Expr::is_Function) {
        // It is not possible to simplify an expression
        // containing only functions (which raise error on
        // call to leading term) further
        return expr.clone();
    }
    let at_zero = || -> Vec<Expr> { args.iter().map(|x| pair(x, &s::zero())).collect() };
    let orders: Vec<Expr> = expr
        .args()
        .iter()
        .map(|arg| {
            let lt = catch_kind(ErrorKind::PoleError, || as_leading_term(arg, args))
                .unwrap_or_else(|| arg.clone());
            if args.contains(&lt) {
                order(&lt, &at_zero())
            } else {
                order(&lt, &[])
            }
        })
        .collect();
    // (expr is no Add here)
    if expr.is_Mul() {
        crate::mul::mul(orders.iter().map(|a| a.arg(0).clone()).collect())
    } else if expr.is_Pow() {
        exp(&ops::mul(expr.arg(1), &log(expr.arg(0))))
    } else {
        expr.clone()
    }
}

/// What `Order.__new__` does to each leading term: the constant factor
/// and the signs of the variable go.
fn normalize(expr: &Expr, args: &[Expr]) -> Expr {
    // It would probably be better to handle this somewhere
    // else. This is needed for a testcase in which there is a
    // symbol with the assumptions zero=True.
    let mut expr = if expr.is_zero() == Some(true) {
        s::zero()
    } else {
        let deps: Vec<Pattern> = args.iter().cloned().map(Pattern::Expr).collect();
        expr.as_independent(&deps, Some(false)).1
    };
    expr = expand_power_base(&expr, true, false);
    expr = expand_log(&expr, true, false, false);

    let [x] = args else {
        return expr;
    };
    // The definition of O(f(x)) symbol explicitly stated that
    // the argument of f(x) is irrelevant.  That's why we can
    // combine some power exponents (only "on top" of the
    // expression tree for f(x)), e.g.:
    // x**p * (-x)**q -> x**(p+q) for real p, q.
    let minus_x = ops::neg(x);
    let is_x = |b: &Expr| b == x || *b == minus_x;
    let real = |q: &Expr| q.is_real() == Some(true);
    // (b**r)**q -> x**(r*q)
    let nested = |b: &Expr, q: &Expr| -> Option<Expr> {
        let (b, r) = (b.arg(0), b.arg(1));
        (is_x(b) && real(r)).then(|| ops::pow(x, &ops::mul(r, q)))
    };
    let margs = expr
        .as_independent(&[Pattern::Expr(x.clone())], Some(false))
        .1
        .mul_args()
        .into_iter()
        .map(|t| {
            if !t.is_Pow() {
                return t;
            }
            let (b, q) = (t.arg(0), t.arg(1));
            let new = if is_x(b) && real(q) && !q.has(x) {
                Some(ops::pow(x, q))
            } else if b.is_Pow() && !b.arg(1).has(x) {
                nested(b, q)
            } else if b.is_Mul() && b.arg(0).is_cls(C::NegativeOne) {
                let b = ops::neg(b);
                if b.is_Pow() && !b.arg(1).has(x) {
                    nested(&b, q)
                } else {
                    None
                }
            } else {
                None
            };
            new.unwrap_or(t)
        })
        .collect();
    crate::mul::mul(margs)
}

/// `Add.extract_leading_order(symbols, point)`: the terms no other term
/// dominates, each with its Order.
pub fn extract_leading_order(
    e: &Expr,
    symbols: &[Expr],
    point: Option<&[Expr]>,
) -> Vec<(Expr, Expr)> {
    let zeros = vec![s::zero(); symbols.len()];
    let point = point.filter(|p| !p.is_empty()).unwrap_or(&zeros);
    let vp: Vec<Expr> = symbols.iter().zip(point).map(|(v, p)| pair(v, p)).collect();
    let seq: Vec<(Expr, Expr)> = e
        .args()
        .iter()
        .map(|f| (f.clone(), order(f, &vp)))
        .collect();
    let mut lst: Vec<(Expr, Expr)> = Vec::new();
    for (ef, of) in seq {
        if lst
            .iter()
            .any(|(_, o)| contains(o, &of) == Some(true) && *o != of)
        {
            continue;
        }
        let mut new_lst = vec![(ef, of.clone())];
        for (e, o) in lst {
            if contains(&of, &o) == Some(true) && o != of {
                continue;
            }
            new_lst.push((e, o));
        }
        lst = new_lst;
    }
    lst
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

/// Whether `O(symbol**p)` at `point` contains `O(other)`, for `other` a
/// power of the same symbol times a constant; `None` when that is not what
/// they are or the exponents do not decide.
fn contains_power(slf: &Expr, symbol: &Expr, point: &Expr, other: &Expr) -> Option<bool> {
    if !slf.is_Pow() {
        return None;
    }
    let other = other
        .as_independent(&[Pattern::Expr(symbol.clone())], Some(false))
        .1;
    if !(other.is_Pow() && other.arg(0) == symbol && slf.arg(0) == symbol) {
        return None;
    }
    let d = ops::sub(slf.arg(1), other.arg(1));
    if point.is_infinite() == Some(true) {
        d.is_nonnegative()
    } else if point.is_zero() == Some(true) {
        d.is_nonpositive()
    } else {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'rv' where it is not associated with a value",
        )
    }
}

/// `Limit(ratio, symbol, point).doit(heuristics=False) != 0`, `None` when
/// the limit is not found.
fn limit_is_nonzero(ratio: &Expr, symbol: &Expr, point: &Expr, all: &[Expr]) -> Option<bool> {
    // a monomial needs no series
    if (*point == s::zero() || *point == s::infinity())
        && *ratio != s::zero()
        && let Some(exps) = exponents(ratio, all)
    {
        let i = all
            .iter()
            .position(|w| w == symbol)
            .expect("a common symbol");
        let zero = Rational::from(0);
        if exps[i] != zero && ratio != symbol {
            // the limit would use a Dummy, which counts for the names of later ones
            crate::ctx::next_dummy_index();
        }
        return Some(if *point == s::zero() {
            exps[i] <= zero
        } else {
            exps[i] >= zero
        });
    }
    let l = crate::limit::limit(ratio, symbol, point, "+")
        .doit(&Hints::flags(&[("heuristics", false)]));
    (!l.is_cls(C::Limit)).then(|| l != s::zero())
}

/// `o.contains(expr)`: whether `expr` is in `O(...)`; `None` when that
/// cannot be told (for example when they have different symbols).
pub fn contains(o: &Expr, expr: &Expr) -> Option<bool> {
    // two powers are compared faster than looked up
    if let [_, args] = o.args()
        && !expr.is_Order()
        && let Some(rv) = contains_power(o.arg(0), args.arg(0), args.arg(1), expr)
    {
        return Some(rv);
    }
    crate::series::gruntz::cached_contains(o, expr, || contains_uncached(o, expr))
}

fn contains_uncached(o: &Expr, expr: &Expr) -> Option<bool> {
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
        if other.is_Add() {
            return Some(other.args().iter().all(|x| contains(o, x) == Some(true)));
        }
        if slf.is_Add() && point.is_zero() == Some(true) {
            return Some(
                slf.args()
                    .iter()
                    .any(|x| contains(&order(x, &o.args()[1..]), expr) == Some(true)),
            );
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
        if let [(symbol, _)] = vp.as_slice()
            && vp == evp
            && let Some(rv) = contains_power(slf, symbol, &point, other)
        {
            return Some(rv);
        }
        let all: Vec<Expr> = vp
            .iter()
            .chain(evp.iter().filter(|x| !vp.contains(x)))
            .map(|(v, _)| v.clone())
            .collect();
        let ratio = crate::powsimp::powsimp_deep_exp(&ops::div(slf, other));
        let mut r: Option<bool> = None;
        for symbol in &common {
            let l = limit_is_nonzero(&ratio, symbol, &point, &all);
            if r.is_none() {
                r = l;
            } else if r != l {
                return None;
            }
        }
        return r;
    }

    if let [(symbol, _)] = vp.as_slice()
        && let Some(rv) = contains_power(slf, symbol, &point, expr)
    {
        return Some(rv);
    }
    if let [(symbol, _)] = vp.as_slice()
        && point == s::zero()
        && let (Some((p, m)), Some((q, n))) = (growth(slf, symbol), growth(expr, symbol))
    {
        // what the limit of `symbol**d*log(symbol)**(m - n)` at 0 says, for
        // `d = p - q`
        let d = &p - &q;
        if d != Rational::from(0) && d != Rational::from(1) {
            // (as in [`limit_is_nonzero`])
            crate::ctx::next_dummy_index();
        }
        let zero = Rational::from(0);
        return Some(d < zero || d == zero && m >= n);
    }
    contains(o, &order(expr, &o.args()[1..]))
}

/// `(p, n)`, if `e` goes to 0 or infinity as a nonzero constant times
/// `x**p*log(x)**n` for `x` to 0, and is made of `x`, logarithms of its
/// multiples and constants of a simple kind.
fn growth(e: &Expr, x: &Expr) -> Option<(Rational, i64)> {
    let zero = || Rational::from(0);
    if e == x {
        return Some((Rational::from(1), 0));
    }
    if is_simple_constant(e, x) {
        return Some((zero(), 0));
    }
    if e.is_Mul() {
        let mut sum = (zero(), 0i64);
        for a in e.args() {
            let (p, n) = growth(a, x)?;
            sum = (&sum.0 + &p, sum.1.checked_add(n)?);
        }
        return Some(sum);
    }
    if e.is_Add() {
        // one term outgrows the others (if two were alike, they could cancel)
        let all: Option<Vec<_>> = e.args().iter().map(|a| growth(a, x)).collect();
        let mut all = all?;
        all.in_order_by(|a, b| a.0.cmp(&b.0).then(b.1.cmp(&a.1)));
        return (all[0] != all[1]).then(|| all.swap_remove(0));
    }
    if e.is_Pow() {
        let k = e.arg(1);
        if e.arg(0) == x {
            return Some((k.as_rational()?, 0));
        }
        if k.is_Rational() && is_simple_constant(e.arg(0), x) {
            return Some((zero(), 0));
        }
        let k = k.is_Integer().then(|| k.p().as_i64())??;
        let (p, n) = growth(e.arg(0), x)?;
        return Some((&p * &Rational::from(k), n.checked_mul(k)?));
    }
    if e.is_cls(C::Log) && e.args().len() == 1 {
        let (c, a) = e.arg(0).as_coeff_Mul(true);
        return (a == *x && c != s::zero()).then(|| (zero(), 1));
    }
    None
}

/// Whether `e` is a commutative constant, not known to be zero, made of
/// numbers, other symbols than `x`, and their logarithms.
fn is_simple_constant(e: &Expr, x: &Expr) -> bool {
    let known = e.is_Rational()
        || e.is_cls(C::Pi)
        || e.is_cls(C::Exp1)
        || e.is_cls(C::ImaginaryUnit)
        || e.is_symbol() && e != x && e.is_commutative() == Some(true)
        || e.is_cls(C::Log) && e.args().len() == 1 && is_simple_constant(e.arg(0), x);
    known && e.is_zero() != Some(true)
}

/// `expr in o`: raises when that cannot be told.
pub fn is_in(expr: &Expr, o: &Expr) -> bool {
    contains(o, expr)
        .unwrap_or_else(|| raise(ErrorKind::TypeError, "contains did not evaluate to a bool"))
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
            if new.has_cls(C::Order)
                && let Some(o) = protocol::get_o(new)
            {
                let to = variables(&o).first().map(|(_, p)| p.clone());
                let to =
                    to.unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"));
                if compute_limit(o.arg(0), &var, &to, "+") == vp[i].1 {
                    return Some(order_at(&newexpr, vec![(var, to)]));
                }
            }
            let mut point = new.subs(&var, &vp[i].1);
            if point != vp[i].1 {
                let d = dummy(None, &[]);
                let sol = first_solution(&ops::sub(old, &new.subs(&var, &d)), &d);
                point = compute_limit(&sol, old, &vp[i].1, "+");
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

/// `d.subs(dict(zip((d,), solveset(f, d))))`: the first solution of `f`, or
/// `d` when there is none.
fn first_solution(f: &Expr, d: &Expr) -> Expr {
    if let Some(x) = crate::polyhooks::only_solution(f, d) {
        return x;
    }
    let sol = crate::polyhooks::solveset(f, Some(d), &sets::complexes());
    let mut items = if sol.is_cls(C::Complement) {
        // set(e1) - set(e2)
        let without: Vec<Expr> = sets::iter::iter(sol.arg(1)).collect();
        let left: Vec<Expr> = sets::iter::iter(sol.arg(0))
            .filter(|x| !without.contains(x))
            .collect();
        if left.len() > 1 {
            crate::error::needs_set_order("the first item of a Python set");
        }
        Box::new(left.into_iter())
    } else {
        sets::iter::iter(&sol)
    };
    items.next().unwrap_or_else(|| d.clone())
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
