//! `imageset`, `set_add`, `set_sub`, `set_mul`, `set_div`, `set_pow` and
//! `set_function`, with the rules of `sympy.sets.handlers.add`, `mul`,
//! `power` and `functions`.
//!
//! The image of an Interval needs singularities, limits and the zeros of
//! the derivative. For a polynomial with rational coefficients whose
//! derivative is linear or constant they are read off here; the others
//! ask `singularities`, `limit` and `solveset` by name.

use super::{
    dispatch, end, finite_set, image_set, intersection, interval_with, is_in, is_set, left_open,
    min_max, range, right_open, start, union, whole_interval,
};
use crate::add::add;
use crate::basic::Pattern;
use crate::calculus::singularities::singularities;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::exponential::match_real_imag;
use crate::functions::lambda;
use crate::generated::{ClassId as C, Tag};
use crate::generated_sets::{SET_ADD, SET_DIV, SET_FUNCTION, SET_MUL, SET_POW, SET_SUB};
use crate::limit::compute_limit;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::polyhooks;
use crate::symbol::{dummy, symbol, wild_with};
use crate::univariate::coeffs;
use rsympy_num::Rational;

/// The coefficients of `e` as a polynomial in `v`, constant first, when
/// they are Rationals and `e` has no Float.
pub(crate) fn rational_coeffs(e: &Expr, v: &Expr) -> Option<Vec<Rational>> {
    if v.has_cls(C::Float) {
        // (a random variable whose space has Floats)
        let x = dummy(Some("x"), &[]);
        let e = e.xreplace(&std::iter::once((v.clone(), x.clone())).collect());
        return rational_coeffs(&e, &x);
    }
    if e.has_cls(C::Float) {
        return None;
    }
    coeffs(e, v)
}

/// `(a, b)` with `e == a*v + b`, both Rational and `a` not zero.
pub(crate) fn linear(e: &Expr, v: &Expr) -> Option<(Expr, Expr)> {
    match rational_coeffs(e, v)?.as_slice() {
        [b, a] => Some((Expr::from_rational(a), Expr::from_rational(b))),
        _ => None,
    }
}

/// The real roots of a polynomial of degree two, in order, or `None` for
/// another degree.
pub(crate) fn quadratic_roots(p: &[Rational]) -> Option<Vec<Expr>> {
    let [c, b, a] = p else {
        return None;
    };
    let four = Rational::from(4);
    let disc = &(b * b) - &(&(&four * a) * c);
    let (a, b) = (Expr::from_rational(a), Expr::from_rational(b));
    let two_a = ops::mul(&Expr::integer(2), &a);
    let mid = ops::neg(&ops::div(&b, &two_a));
    Some(match disc.signum() {
        -1 => vec![],
        0 => vec![mid],
        _ => {
            let root = ops::pow(&Expr::from_rational(&disc), &s::half());
            let half = ops::div(&root, &ops::abs(&two_a));
            vec![ops::sub(&mid, &half), ops::add(&mid, &half)]
        }
    })
}

/// `(a, b)` with `e == a*v + b`, both real numbers that can be compared
/// with zero and `a` not zero.
pub(crate) fn real_linear(e: &Expr, v: &Expr) -> Option<(Expr, Expr)> {
    if !e.is_a(Tag::Expr) || e.is_polynomial(std::slice::from_ref(v)) != Some(true) {
        return None;
    }
    let a = e.diff(v);
    let b = e.subs(v, &s::zero());
    (a.is_comparable() && b.is_comparable() && a.is_nonzero() == Some(true)).then_some((a, b))
}

// ===========================================================================
// imageset
// ===========================================================================

fn first_variable(f: &Expr) -> Expr {
    lambda::variables(f)
        .into_iter()
        .next()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
}

/// `imageset(f, *sets)` for a Lambda `f`.
pub fn imageset(f: &Expr, sets: Vec<Expr>) -> Expr {
    if !matches!(f.cls(), C::Lambda | C::IdentityFunction) {
        raise(
            ErrorKind::TypeError,
            format!(
                "expecting lambda, Lambda, or FunctionClass, not '{}'.",
                f.class_name()
            ),
        );
    }
    if sets.is_empty() {
        raise(
            ErrorKind::ValueError,
            "imageset expects at least 2 args, got: 1",
        );
    }
    if !sets.iter().all(is_set) {
        raise(
            ErrorKind::ValueError,
            "arguments after mapping should be sets",
        );
    }
    let [set] = sets.as_slice() else {
        return image_set(f, sets);
    };
    // TypeError if arg count != set dimensions
    let r = catch_kind(ErrorKind::TypeError, || set_function(f, set)).flatten();
    if let Some(r) = &r
        && !r.truthy()
    {
        return r.clone();
    }
    let r = r.unwrap_or_else(|| image_set(f, vec![set.clone()]));
    let (mut f, mut set) = (f.clone(), set.clone());
    if r.is_cls(C::ImageSet) {
        let [g, base] = r.args() else {
            raise(ErrorKind::ValueError, "too many values to unpack");
        };
        (f, set) = (g.clone(), base.clone());
    }
    if first_variable(&f) == lambda::expr(&f) {
        return set;
    }
    if set.is_cls(C::ImageSet)
        && let ([x], [y]) = (
            lambda::variables(set.arg(0)).as_slice(),
            lambda::variables(&f).as_slice(),
        )
    {
        let body = lambda::expr(&f).subs(y, &lambda::expr(set.arg(0)));
        return imageset(&lambda::lambda(x, &body), set.args()[1..].to_vec());
    }
    r
}

/// `is_function_invertible_in_set(func, setv)`, for a Lambda: whether its
/// derivative has one sign.
fn is_invertible(f: &Expr) -> bool {
    let u = dummy(Some("u"), &[]);
    let d = lambda::call(f, std::slice::from_ref(&u)).diff(&u);
    let zero = s::zero();
    [ops::gt(&d, &zero), ops::lt(&d, &zero)]
        .iter()
        .any(|c| c.is_cls(C::BooleanTrue))
}

/// `ImageSet(Lambda(_x, f(_x)), x)`.
fn image_of(f: &Expr, set: &Expr) -> Expr {
    let x = symbol("x");
    let body = lambda::call(f, std::slice::from_ref(&x));
    image_set(&lambda::lambda(&x, &body), vec![set.clone()])
}

/// `set_function(f, x)`: `_set_function` for a Lambda. `None` where it has
/// no simpler form.
pub fn set_function(f: &Expr, x: &Expr) -> Option<Expr> {
    let is_expr = || lambda::expr(f).is_a(Tag::Expr);
    let call = |v: Expr| lambda::call(f, &[v]);
    match dispatch(&SET_FUNCTION, f, x) {
        "FunctionClass, FiniteSet / Lambda, FiniteSet" => {
            Some(finite_set(x.args().iter().cloned().map(call).collect()))
        }
        "Lambda, Interval" => interval_image(f, x),
        "FunctionClass, Union / Lambda, Union" => Some(union(
            x.args()
                .iter()
                .map(|a| imageset(f, vec![a.clone()]))
                .collect(),
        )),
        "FunctionClass, Intersection / Lambda, Intersection" => {
            // If the function is invertible, intersect the maps of the sets.
            Some(if is_invertible(f) {
                intersection(
                    x.args()
                        .iter()
                        .map(|a| imageset(f, vec![a.clone()]))
                        .collect(),
                )
            } else {
                image_of(f, x)
            })
        }
        "FunctionClass, EmptySet / Lambda, EmptySet" => Some(x.clone()),
        "FunctionClass, Set / Lambda, Set" => Some(image_of(f, x)),
        "FunctionClass, Range / Lambda, Range" => range_image(f, x),
        "FunctionClass, Integers / Lambda, Integers" if is_expr() => integers_image(f),
        "FunctionClass, Naturals / Lambda, Naturals" if is_expr() => naturals_image(f, x),
        "FunctionClass, Reals / Lambda, Reals" if is_expr() => interval_image(f, &whole_interval()),
        _ => None, // `f.expr` is not an Expr
    }
}

/// `_set_function(Lambda, Interval)`.
fn interval_image(f: &Expr, x: &Expr) -> Option<Expr> {
    // TODO: handle functions with infinitely many solutions (eg, sin, tan)
    // TODO: handle multivariate functions
    let expr = lambda::expr(f);
    let vars = lambda::variables(f);
    let [var] = vars.as_slice() else {
        return None;
    };
    if expr.free_symbols().len() > 1 {
        return None;
    }
    if var.is_real() != Some(true)
        && expr.is_a(Tag::Expr)
        && expr
            .subs(var, &dummy(None, &[(Fact::Real, true)]))
            .is_real()
            == Some(false)
    {
        return None;
    }
    if expr.is_cls(C::Piecewise) {
        return Some(piecewise_image(&expr, var, x));
    }
    let (a, b) = (start(x), end(x));
    if !a.is_comparable() || !b.is_comparable() {
        return None;
    }
    // A polynomial has no singularities, and its limits are its values.
    let p = rational_coeffs(&expr, var);
    let float_end = |end: &Expr, open: bool| open && end.is_finite() == Some(true);
    if p.is_none()
        && let Some((lead, _)) = real_linear(&expr, var)
        // (limit rationalizes Floats)
        && !(expr.has_cls(C::Float)
            && (float_end(&a, left_open(x)) || float_end(&b, right_open(x))))
    {
        // the derivative has no zeros
        let value = |at: &Expr| match at.cls() {
            C::Infinity | C::NegativeInfinity => ops::mul(&lead, at),
            _ => call1(f, at),
        };
        return Some(monotonic_image(x, &value(&a), &value(&b), &[], vec![]));
    }
    let value = |p: &[Rational], at: &Expr| -> Option<Expr> {
        let lead = Expr::from_rational(p.last().expect("not a constant"));
        Some(match at.cls() {
            C::Infinity => ops::mul(&lead, at),
            C::NegativeInfinity if p.len() == 2 => ops::mul(&lead, at),
            C::NegativeInfinity => ops::mul(&lead, &s::infinity()),
            _ if at.is_Rational() => call1(f, at),
            _ => return None,
        })
    };
    match p.as_deref() {
        // the derivative is zero, solved by every number
        Some([] | [_]) => return None,
        Some(p @ ([_, _] | [_, _, _])) => {
            if let (Some(start_), Some(end_)) = (value(p, &a), value(p, &b)) {
                let solns = match p {
                    [_, p1, p2] => {
                        let two = Expr::integer(2);
                        let (p1, p2) = (Expr::from_rational(p1), Expr::from_rational(p2));
                        vec![ops::neg(&ops::div(&p1, &ops::mul(&two, &p2)))]
                    }
                    _ => vec![],
                };
                let inner = solns.iter().filter(|i| is_in(i, x));
                let inner = inner.map(|i| call1(f, i)).collect();
                return Some(monotonic_image(x, &start_, &end_, &solns, inner));
            }
        }
        _ => {}
    }

    let sing = catch_kind(ErrorKind::NotImplementedError, || {
        let sing = super::iter::list(&singularities(&expr, var, Some(x)));
        if sing.len() > 1 {
            polyhooks::nsort(&sing)
        } else {
            sing
        }
    })?;
    // (the values are asked for before `sing` is looked at)
    let side = |at: &Expr, open: bool, dir: &str| {
        if open {
            if !expr.is_a(Tag::Expr) {
                not_ported(format!("the limit of a {}", expr.class_name()));
            }
            Some(compute_limit(&expr, var, at, dir))
        } else if !sing.contains(at) {
            Some(call1(f, at))
        } else {
            None
        }
    };
    let start_ = side(&a, left_open(x), "+");
    let end_ = side(&b, right_open(x), "-");
    let part = |lo: &Expr, hi: &Expr, left: bool, right: bool| {
        imageset(f, vec![interval_with(lo, hi, left, right)])
    };
    if let (Some(first), Some(last)) = (sing.first(), sing.last()) {
        let between = sing.windows(2);
        return Some(union(vec![
            part(&a, first, left_open(x), true),
            union(between.map(|w| part(&w[0], &w[1], true, true)).collect()),
            part(last, &b, true, right_open(x)),
        ]));
    }
    let (Some(start_), Some(end_)) = (start_, end_) else {
        raise(ErrorKind::UnboundLocalError, "_start")
    };
    if !expr.is_a(Tag::Expr) {
        // diff(expr, var) stays a Derivative, which solveset makes a
        // ConditionSet of
        if expr.is_cls(C::Tuple) {
            return None;
        }
        not_ported(format!("the image under a {}", expr.class_name()));
    }
    let soln_expr = polyhooks::solveset(&expr.diff(var), Some(var), &super::complexes());
    if !matches!(soln_expr.cls(), C::FiniteSet | C::EmptySet) {
        return None;
    }
    let solns = super::iter::list(&soln_expr);
    let inner = solns
        .iter()
        .filter(|i| i.is_real() == Some(true) && is_in(i, x))
        .map(|i| call1(f, i))
        .collect();
    Some(monotonic_image(x, &start_, &end_, &solns, inner))
}

/// The Interval that a function without singularities maps `x` to:
/// `start_` and `end_` are its values or limits at the ends, `solns` the
/// zeros of its derivative and `inner` its values at those in `x`.
fn monotonic_image(x: &Expr, start_: &Expr, end_: &Expr, solns: &[Expr], inner: Vec<Expr>) -> Expr {
    let mut extr = vec![start_.clone(), end_.clone()];
    extr.extend(inner);
    let (lo, hi) = (min_max(extr.clone(), false), min_max(extr, true));
    let (mut left, mut right) = (false, false);
    if ops::le(start_, end_).truthy() {
        // the minimum or maximum value can occur simultaneously
        // on both the edge of the interval and in some interior
        // point
        if py_eq(&lo, start_) && !solns.contains(&lo) {
            left = left_open(x);
        }
        if py_eq(&hi, end_) && !solns.contains(&hi) {
            right = right_open(x);
        }
    } else {
        if py_eq(&lo, end_) && !solns.contains(&lo) {
            left = right_open(x);
        }
        if py_eq(&hi, start_) && !solns.contains(&hi) {
            right = left_open(x);
        }
    }
    interval_with(&lo, &hi, left, right)
}

fn call1(f: &Expr, v: &Expr) -> Expr {
    lambda::call(f, std::slice::from_ref(v))
}

/// The Piecewise branch of `_set_function(Lambda, Interval)`.
fn piecewise_image(expr: &Expr, var: &Expr, x: &Expr) -> Expr {
    let mut result = s::empty_set();
    let mut domain = x.clone();
    for pair in expr.args() {
        let (p_expr, p_cond) = (pair.arg(0), pair.arg(1));
        let intrvl = if p_cond.is_cls(C::BooleanTrue) {
            domain.clone()
        } else {
            intersection(vec![domain.clone(), super::as_set::as_set(p_cond)])
        };
        let image = if p_expr.is_Number() {
            finite_set(vec![p_expr.clone()])
        } else {
            imageset(&lambda::lambda(var, p_expr), vec![intrvl.clone()])
        };
        result = union(vec![result, image]);
        // remove the part which has been `imaged`
        domain = super::complement(&domain, &intrvl);
        if domain.is_cls(C::EmptySet) {
            break;
        }
    }
    result
}

/// `_set_function(f, Range)`.
fn range_image(f: &Expr, slf: &Expr) -> Option<Expr> {
    if !slf.truthy() {
        return Some(s::empty_set());
    }
    let expr = lambda::expr(f);
    if !expr.is_a(Tag::Expr) {
        return None;
    }
    let size = range::size(slf);
    if size.is_cls(C::One) {
        return Some(finite_set(vec![call1(f, &range::item(slf, &0.into()))]));
    }
    if f.is_cls(C::IdentityFunction) {
        return Some(slf.clone());
    }
    let x = first_variable(f);
    // handle f that is linear in f's variable
    if !expr.free_symbols().contains(&x) || expr.diff(&x).free_symbols().contains(&x) {
        return None;
    }
    let step = slf.arg(2);
    let arg = if slf.arg(0).is_finite() == Some(true) {
        ops::add(&ops::mul(step, &x), slf.arg(0)) // for i in range(len(self))
    } else {
        ops::add(
            &ops::mul(&ops::neg(step), &x),
            &range::item(slf, &(-1).into()),
        )
    };
    let g = expand_mul(&call1(f, &arg), true);
    if g != expr {
        return Some(imageset(&lambda::lambda(&x, &g), vec![range::new(&[size])]));
    }
    None
}

/// `_set_function(f, Integers)`.
fn integers_image(f: &Expr) -> Option<Expr> {
    let body = lambda::expr(f);
    let mut expr = body.clone();
    let n = first_variable(f);
    if expr == ops::abs(&n) {
        return Some(super::naturals0());
    }
    // f(x) + c and f(-x) + c cover the same integers
    // so choose the form that has the fewest negatives
    let c = call1(f, &s::zero());
    let fx = ops::sub(&call1(f, &n), &c);
    let f_x = ops::sub(&call1(f, &ops::neg(&n)), &c);
    let neg_count = |e: &Expr| {
        e.add_args()
            .iter()
            .filter(|t| t.could_extract_minus_sign())
            .count()
    };
    if neg_count(&f_x) < neg_count(&fx) {
        expr = ops::add(&f_x, &c);
    }
    let w = |name: &str| wild_with(name, vec![Pattern::Expr(n.clone())], vec![], &[]);
    let (wa, wb) = (w("a"), w("b"));
    let get = |m: &crate::matching::Repl, w: &Expr| {
        m.get(w)
            .cloned()
            .unwrap_or_else(|| raise(ErrorKind::KeyError, w.to_string()))
    };
    let pattern = ops::add(&ops::mul(&wa, &n), &wb);
    if let Some(m) = expr.match_(&pattern)
        && !m.is_empty()
        && let (a, b) = (get(&m, &wa), get(&m, &wb))
        && a.truthy()
        && !a.has_cls(C::Float)
        && !b.has_cls(C::Float)
    {
        // canonical shift
        let mut b = b;
        let i = s::imaginary_unit();
        if a.is_cls(C::One) || a.is_cls(C::NegativeOne) {
            // drop integer addends in b
            b = add(b
                .add_args()
                .into_iter()
                .filter(|bi| bi.is_integer() != Some(true))
                .collect());
        }
        if b.is_number() && a.is_real() == Some(true) {
            // avoid Mod for complex numbers, #11391
            if let Some((br, bi)) = match_real_imag(&b)
                && br.truthy()
                && br.is_comparable()
                && a.is_comparable()
            {
                b = ops::add(&ops::rem(&br, &a), &ops::mul(&i, &bi));
            }
        } else if b.is_number() && a.is_imaginary() == Some(true) {
            let ai = ops::div(&a, &i);
            if let Some((br, bi)) = match_real_imag(&b)
                && bi.truthy()
                && bi.is_comparable()
                && ai.is_comparable()
            {
                b = ops::add(&br, &ops::mul(&i, &ops::rem(&bi, &ai)));
            }
        }
        expr = ops::add(&ops::mul(&a, &n), &b);
    }
    (expr != body).then(|| image_set(&lambda::lambda(&n, &expr), vec![super::integers()]))
}

/// `_set_function(f, Naturals)`, for `Naturals0` too.
fn naturals_image(f: &Expr, slf: &Expr) -> Option<Expr> {
    let expr = lambda::expr(f);
    let x = first_variable(f);
    if expr.free_symbols().iter().any(|v| *v != x) {
        return None;
    }
    let naturals = slf.is_cls(C::Naturals);
    if expr == ops::abs(&x) {
        return Some(if naturals {
            slf.clone()
        } else {
            super::naturals0()
        });
    }
    let step = expr.coeff(&x, 1, false);
    let mut c = expr.subs(&x, &s::zero());
    if !c.is_Integer() || !step.is_Integer() || expr != ops::add(&ops::mul(&step, &x), &c) {
        return None;
    }
    if naturals {
        c = ops::add(&c, &step);
    }
    if step.p().signum() > 0 {
        if step.is_cls(C::One) {
            if c.is_cls(C::Zero) {
                return Some(super::naturals0());
            } else if c.is_cls(C::One) {
                return Some(super::naturals());
            }
        }
        return Some(range::new(&[c, s::infinity(), step]));
    }
    Some(range::new(&[c, s::negative_infinity(), step]))
}

// ===========================================================================
// set_add, set_sub, set_mul, set_div, set_pow
// ===========================================================================

type Op = fn(&Expr, &Expr) -> Option<Expr>;

/// `set_add(x, y)`: the sums of an element of `x` and one of `y`.
pub fn set_add(x: &Expr, y: &Expr) -> Expr {
    apply(add_op, x, y, true)
}

/// `set_sub(x, y)`.
pub fn set_sub(x: &Expr, y: &Expr) -> Expr {
    apply(sub_op, x, y, false)
}

/// `set_mul(x, y)`.
pub fn set_mul(x: &Expr, y: &Expr) -> Expr {
    apply(mul_op, x, y, true)
}

/// `set_div(x, y)`.
pub fn set_div(x: &Expr, y: &Expr) -> Expr {
    apply(div_op, x, y, false)
}

/// `set_pow(x, y)`.
pub fn set_pow(x: &Expr, y: &Expr) -> Expr {
    apply(pow_op, x, y, false)
}

/// `_handle_finite_sets(op, x, y, commutative)`.
fn finite_sets(op: Op, x: &Expr, y: &Expr, commutative: bool) -> Option<Expr> {
    let (fx, fy) = (x.is_cls(C::FiniteSet), y.is_cls(C::FiniteSet));
    if fx && fy {
        let all = x.args().iter().flat_map(|i| {
            y.args().iter().map(move |j| {
                op(i, j).unwrap_or_else(|| {
                    not_ported("an operation on FiniteSets of sets (None as an element)")
                })
            })
        });
        return Some(finite_set(all.collect()));
    }
    if !fx && !fy {
        return None;
    }
    // (the other operand always goes first)
    let (fs, other) = if fx { (x, y) } else { (y, x) };
    Some(union(
        fs.args()
            .iter()
            .map(|i| apply(op, other, i, commutative))
            .collect(),
    ))
}

/// `_apply_operation(op, x, y, commutative)`.
fn apply(op: Op, x: &Expr, y: &Expr, commutative: bool) -> Expr {
    let out = finite_sets(op, x, y, commutative)
        .or_else(|| op(x, y))
        .or_else(|| if commutative { op(y, x) } else { None });
    if let Some(out) = out {
        return out;
    }
    let body = |a: &Expr, b: &Expr| {
        op(a, b).unwrap_or_else(|| not_ported("an operation of a set and a non-Expr"))
    };
    match (is_set(x), is_set(y)) {
        (true, false) => {
            let d = dummy(Some("d"), &[]);
            doit(&image_set(
                &lambda::lambda(&d, &body(&d, y)),
                vec![x.clone()],
            ))
        }
        (false, true) => {
            let d = dummy(Some("d"), &[]);
            doit(&image_set(
                &lambda::lambda(&d, &body(x, &d)),
                vec![y.clone()],
            ))
        }
        _ => {
            let (a, b) = (symbol("x"), symbol("y"));
            let sig = super::tuple(vec![a.clone(), b.clone()]);
            image_set(
                &lambda::lambda(&sig, &body(&a, &b)),
                vec![x.clone(), y.clone()],
            )
        }
    }
}

/// `ImageSet.doit()`.
pub fn doit(e: &Expr) -> Expr {
    if !e.is_cls(C::ImageSet) {
        // (the constructor gave the base set or a FiniteSet)
        return e.clone();
    }
    let f = e.arg(0);
    let sig = lambda::signature(f);
    if let [v] = sig.args()
        && v.is_symbol()
        && lambda::expr(f).is_a(Tag::Expr)
    {
        // SetExpr(base_set)._eval_func(f).set
        let base = e.arg(1);
        return set_function(f, base).unwrap_or_else(|| image_set(f, vec![base.clone()]));
    }
    let sets = &e.args()[1..];
    if sets.iter().all(super::is_finite_flag) {
        let mut rows: Vec<Vec<Expr>> = vec![vec![]];
        for x in sets {
            rows = rows
                .iter()
                .flat_map(|r| {
                    x.args().iter().map(move |a| {
                        let mut r = r.clone();
                        r.push(a.clone());
                        r
                    })
                })
                .collect();
        }
        return finite_set(rows.iter().map(|a| lambda::call(f, a)).collect());
    }
    e.clone()
}

/// `FiniteSet({x})`: a set of a set.
fn nested(x: Expr) -> Expr {
    finite_set(vec![finite_set(vec![x])])
}

/// `_set_add(x, y)`.
fn add_op(x: &Expr, y: &Expr) -> Option<Expr> {
    match dispatch(&SET_ADD, x, y) {
        "Expr, Expr" => Some(ops::add(x, y)),
        "Interval, Interval" => Some(interval_with(
            &ops::add(&start(x), &start(y)),
            &ops::add(&end(x), &end(y)),
            left_open(x) || left_open(y),
            right_open(x) || right_open(y),
        )),
        "Interval, Infinity" => Some(if start(x).is_cls(C::NegativeInfinity) {
            whole_interval()
        } else {
            nested(s::infinity())
        }),
        "Interval, NegativeInfinity" => Some(if end(x).is_cls(C::Infinity) {
            whole_interval()
        } else {
            nested(s::negative_infinity())
        }),
        _ => None,
    }
}

/// `_set_sub(x, y)`.
fn sub_op(x: &Expr, y: &Expr) -> Option<Expr> {
    match dispatch(&SET_SUB, x, y) {
        "Expr, Expr" => Some(ops::sub(x, y)),
        "Interval, Interval" => Some(interval_with(
            &ops::sub(&start(x), &end(y)),
            &ops::sub(&end(x), &start(y)),
            left_open(x) || right_open(y),
            right_open(x) || left_open(y),
        )),
        "Interval, Infinity" | "Interval, NegativeInfinity" => {
            Some(if start(x).is_cls(C::NegativeInfinity) {
                whole_interval()
            } else {
                finite_set(vec![s::negative_infinity()])
            })
        }
        _ => None,
    }
}

/// `_set_mul(x, y)`.
fn mul_op(x: &Expr, y: &Expr) -> Option<Expr> {
    match dispatch(&SET_MUL, x, y) {
        "Expr, Expr" => Some(ops::mul(x, y)),
        "Interval, Interval" => {
            // TODO: some intervals containing 0 and oo will fail as 0*oo
            // returns nan.
            let ends = |i: &Expr| [(start(i), left_open(i)), (end(i), right_open(i))];
            let mut vals = Vec::new();
            for (a, ao) in &ends(x) {
                for (b, bo) in &ends(y) {
                    vals.push((ops::mul(a, b), *ao || *bo));
                }
            }
            // Python's min and max of the pairs
            let less = |a: &(Expr, bool), b: &(Expr, bool)| {
                if py_eq(&a.0, &b.0) {
                    !a.1 && b.1
                } else {
                    ops::lt(&a.0, &b.0).truthy()
                }
            };
            let greater = |a: &(Expr, bool), b: &(Expr, bool)| {
                if py_eq(&a.0, &b.0) {
                    a.1 && !b.1
                } else {
                    ops::gt(&a.0, &b.0).truthy()
                }
            };
            let (mut lo, mut hi) = (&vals[0], &vals[0]);
            for v in &vals[1..] {
                if less(v, lo) {
                    lo = v;
                }
            }
            for v in &vals[1..] {
                if greater(v, hi) {
                    hi = v;
                }
            }
            Some(interval_with(&lo.0, &hi.0, lo.1, hi.1))
        }
        _ => None,
    }
}

/// `_set_div(x, y)`.
fn div_op(x: &Expr, y: &Expr) -> Option<Expr> {
    match dispatch(&SET_DIV, x, y) {
        "Expr, Expr" => Some(ops::div(x, y)),
        "Interval, Interval" => {
            let (y0, y1) = (start(y), end(y));
            if ops::mul(&y0, &y1).is_negative() == Some(true) {
                return Some(whole_interval());
            }
            let inverse = |v: &Expr, zero: Expr| {
                if py_eq(v, &s::zero()) {
                    zero
                } else {
                    ops::div(&s::one(), v)
                }
            };
            let s2 = inverse(&y0, s::infinity());
            let s1 = inverse(&y1, s::negative_infinity());
            Some(set_mul(
                x,
                &interval_with(&s1, &s2, right_open(y), left_open(y)),
            ))
        }
        _ => None,
    }
}

/// `_set_pow(x, y)`.
fn pow_op(x: &Expr, y: &Expr) -> Option<Expr> {
    match dispatch(&SET_POW, x, y) {
        "Set, Set" => {
            let (a, b) = (symbol("x"), symbol("y"));
            let sig = super::tuple(vec![a.clone(), b.clone()]);
            Some(image_set(
                &lambda::lambda(&sig, &ops::pow(&a, &b)),
                vec![x.clone(), y.clone()],
            ))
        }
        "Expr, Expr" => Some(ops::pow(x, y)),
        "Interval, Zero" => Some(finite_set(vec![s::one()])),
        "Interval, Integer" => interval_power(x, y),
        "Interval, Infinity" => Some(interval_to_oo(x)),
        "Interval, NegativeInfinity" => pow_op(&set_div(&s::one(), x), &s::infinity()),
        _ => None,
    }
}

/// `_set_pow(Interval, Integer)`.
fn interval_power(x: &Expr, exponent: &Expr) -> Option<Expr> {
    let (x0, x1) = (start(x), end(x));
    let (s1, s2) = (ops::pow(&x0, exponent), ops::pow(&x1, exponent));
    let positive = exponent.is_positive() == Some(true);
    let cond = if positive {
        ops::gt(&s2, &s1)
    } else {
        ops::gt(&x1, &ops::neg(&x0))
    };
    let (left, right, sleft) = if cond.is_cls(C::BooleanTrue) {
        (left_open(x), right_open(x), &s2) // TODO: handle unevaluated condition.
    } else {
        (right_open(x), left_open(x), &s1) // TODO: `s2 > s1` could be unevaluated.
    };
    if x0.is_positive() == Some(true) || x1.is_negative() == Some(true) {
        let both = || vec![s1.clone(), s2.clone()];
        return Some(interval_with(
            &min_max(both(), false),
            &min_max(both(), true),
            left,
            right,
        ));
    }
    // Case where x.start < 0 and x.end > 0:
    let (oo, noo) = (s::infinity(), s::negative_infinity());
    let upper = || interval_with(&s2, &oo, right_open(x), false);
    if exponent.is_odd() == Some(true) {
        if positive {
            return Some(interval_with(&s1, &s2, left_open(x), right_open(x)));
        }
        if x0.is_zero() == Some(true) {
            return Some(upper());
        }
        let lower = interval_with(&noo, &s1, true, left_open(x));
        if x1.is_zero() == Some(true) {
            return Some(lower);
        }
        return Some(union(vec![lower, upper()]));
    }
    if positive {
        return Some(interval_with(
            &s::zero(),
            sleft,
            !is_in(&s::zero(), x),
            left,
        ));
    }
    if x0.is_zero() == Some(true) {
        return Some(upper());
    }
    if x1.is_zero() == Some(true) {
        return Some(interval_with(&s1, &oo, left_open(x), false));
    }
    Some(interval_with(&s::zero(), &oo, false, false))
}

/// `_set_pow(Interval, Infinity)`.
fn interval_to_oo(b: &Expr) -> Expr {
    let (b0, b1) = (start(b), end(b));
    let (one, m1) = (s::one(), s::negative_one());
    let half_line = || interval_with(&s::zero(), &s::infinity(), false, false);
    let only = |x: Expr| finite_set(vec![x]);
    // TODO: add logic for open intervals?
    if b0.is_nonnegative() == Some(true) {
        if ops::lt(&b1, &one).truthy() {
            return only(s::zero());
        }
        if ops::gt(&b0, &one).truthy() {
            return only(s::infinity());
        }
        return half_line();
    } else if b1.is_negative() == Some(true) {
        if ops::gt(&b0, &m1).truthy() {
            return only(s::zero());
        }
        if ops::lt(&b1, &m1).truthy() {
            return finite_set(vec![s::negative_infinity(), s::infinity()]);
        }
        return whole_interval();
    }
    if ops::gt(&b0, &m1).truthy() {
        if ops::lt(&b1, &one).truthy() {
            return only(s::zero());
        }
        return half_line();
    }
    whole_interval()
}
