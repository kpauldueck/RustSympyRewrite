//! `_invert` and its helpers: `f(x) = y` reduced to `g(x) in {h1(y), ...}`.

use rsympy_core::basic::Pattern;
use rsympy_core::error::{ErrorKind, catch_kind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::facts::Fact;
use rsympy_core::functions::exponential::{exp_arg, is_exp};
use rsympy_core::functions::lambda::{self, lambda};
use rsympy_core::functions::misc::real_root;
use rsympy_core::functions::{self, FunctionClass, arg, call, call_undefined, call_with, head_of};
use rsympy_core::logic::boolalg::and;
use rsympy_core::matrices;
use rsympy_core::numbers::s;
use rsympy_core::ops;
use rsympy_core::relational::{equality, unequality};
use rsympy_core::sets::arith::imageset;
use rsympy_core::sets::{
    self, complement, contains, contains_new, finite_set, integers, intersection, interval,
    interval_with, is_subset, product_set, reals, union,
};
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, Tag};
use rsympy_num::Int;

/// `Lambda(n, body)` applied to a set.
pub(super) fn image(n: &Expr, body: &Expr, set: &Expr) -> Expr {
    imageset(&lambda(n, body), vec![set.clone()])
}

pub(super) fn int(i: i64) -> Expr {
    Expr::integer(i)
}

pub(super) fn is_empty_set(e: &Expr) -> bool {
    e.is_cls(C::EmptySet)
}

/// `Interval(a, b)` (closed where the end is finite).
fn closed(a: &Expr, b: &Expr) -> Expr {
    interval_with(a, b, false, false)
}

/// `domain.is_subset(S.Reals)`.
pub(super) fn in_reals(domain: &Expr) -> bool {
    is_subset(domain, &reals()) == Some(true)
}

/// `e.as_independent(symbol)` and, with `as_add`, its `as_Add`.
pub(super) fn independent(e: &Expr, symbol: &Expr, as_add: Option<bool>) -> (Expr, Expr) {
    e.as_independent(&[Pattern::Expr(symbol.clone())], as_add)
}

/// `e.args[0]`.
fn first_arg(e: &Expr) -> Expr {
    match e.args().first() {
        Some(a) => a.clone(),
        None => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

/// `f.inverse()` if `f` has that method. (`inverse` is defined by function
/// classes only.)
fn inverse(f: &Expr) -> Option<FunctionClass> {
    if f.is_cls(C::ImmutableDenseMatrix) {
        matrices::expressions::inverse(f);
        // (its args are the shape and the entries)
        raise(
            ErrorKind::ValueError,
            "Only functions with one argument are supported.",
        );
    }
    if !f.is_a(Tag::Function) && !f.is_a(Tag::ExpBase) {
        return None;
    }
    catch_kind(ErrorKind::AttributeError, || head_of(f).inverse(f, 1))
}

/// `cls(x)`.
fn apply(cls: &FunctionClass, x: &Expr) -> Expr {
    match cls {
        FunctionClass::Defined(c) => call(*c, vec![x.clone()]),
        FunctionClass::Undefined(f) => call_undefined(f, vec![x.clone()]),
        FunctionClass::Python(_) => cls.call(vec![x.clone()]),
    }
}

/// `_invert(f_x, y, x, domain)`, also called `invert_complex`.
pub fn invert(f_x: &Expr, y: &Expr, x: &Expr, domain: &Expr) -> (Expr, Expr) {
    if !x.is_Symbol() {
        raise(ErrorKind::ValueError, "x must be a symbol");
    }
    if !f_x.free_symbols().contains(x) {
        raise(
            ErrorKind::ValueError,
            "Inverse of constant function doesn't exist",
        );
    }
    if y.free_symbols().contains(x) {
        raise(ErrorKind::ValueError, "y should be independent of x ");
    }

    let y = finite_set(vec![y.clone()]);
    let (x1, s) = if in_reals(domain) {
        invert_real_(f_x, &y, x)
    } else {
        invert_complex_(f_x, &y, x)
    };

    // f couldn't be inverted completely; return unmodified.
    if x1 != *x {
        return (x1, s);
    }
    // Avoid adding gratuitous intersections with S.Complexes. Actual
    // conditions should be handled by the respective inverters.
    if domain.is_cls(C::Complexes) {
        return (x1, s);
    }
    if s.is_cls(C::FiniteSet) {
        return (x1, intersection(vec![s, domain.clone()]));
    }
    // "Fancier" solution sets already include general validity conditions,
    // but subsets of R (or C) must still be accounted for.
    if domain.is_cls(C::Reals) {
        (x1, s)
    } else {
        (x1, intersection(vec![s, domain.clone()]))
    }
}

/// `invert_real(f_x, y, x)`.
pub fn invert_real(f_x: &Expr, y: &Expr, x: &Expr) -> (Expr, Expr) {
    invert(f_x, y, x, &reals())
}

/// `invert_complex(f_x, y, x)`.
pub fn invert_complex(f_x: &Expr, y: &Expr, x: &Expr) -> (Expr, Expr) {
    invert(f_x, y, x, &sets::complexes())
}

fn is_trig(f: &Expr) -> bool {
    f.is_a(Tag::TrigonometricFunction)
}

fn is_hyp(f: &Expr) -> bool {
    f.is_a(Tag::HyperbolicFunction)
}

/// `e % 2 == n`.
fn mod2_is(e: &Expr, n: i64) -> bool {
    ops::rem(e, &int(2)) == int(n)
}

/// `_invert_real(f, g_ys, symbol)`.
pub fn invert_real_(f: &Expr, g_ys: &Expr, symbol: &Expr) -> (Expr, Expr) {
    if f == symbol || is_empty_set(g_ys) {
        return (symbol.clone(), g_ys.clone());
    }

    let n = dummy(Some("n"), &[(Fact::Real, true)]);

    if is_exp(f) {
        return invert_real_(exp_arg(f), &image(&n, &functions::log(&n), g_ys), symbol);
    }

    if !is_trig(f)
        && !is_hyp(f)
        && let Some(inv) = inverse(f)
    {
        if f.args().len() > 1 {
            raise(
                ErrorKind::ValueError,
                "Only functions with one argument are supported.",
            );
        }
        return invert_real_(f.arg(0), &image(&n, &apply(&inv, &n), g_ys), symbol);
    }

    if f.is_cls(C::Abs) {
        return invert_abs(f.arg(0), g_ys, symbol);
    }

    if f.is_Add() {
        // f = g + h
        let (g, h) = independent(f, symbol, None);
        if !g.is_cls(C::Zero) {
            return invert_real_(&h, &image(&n, &ops::sub(&n, &g), g_ys), symbol);
        }
    }

    if f.is_Mul() {
        // f = g*h
        let (g, h) = independent(f, symbol, None);
        if !g.is_cls(C::One) {
            return invert_real_(&h, &image(&n, &ops::div(&n, &g), g_ys), symbol);
        }
    }

    if f.is_Pow() {
        let (base, expo) = (f.arg(0), f.arg(1));
        let positive = || {
            let half_line = closed(&s::zero(), &s::infinity());
            intersection(vec![g_ys.clone(), half_line])
        };
        let root = || real_root(&n, Some(expo), None);

        if !expo.has(symbol) {
            if expo.is_rational() == Some(true) {
                let (num, den) = expo.as_numer_denom();
                if mod2_is(&den, 0) && mod2_is(&num, 1) && den.is_zero() == Some(false) {
                    // f(x)**(num/den) = y with den nonzero and even: only y
                    // that are positive matter, and then y**(den/num) is too
                    let root = root();
                    let res = image(&n, &root, &positive());
                    return invert_real_(base, &res, symbol);
                }
                if mod2_is(&den, 1) {
                    let res = image(&n, &root(), g_ys);
                    if mod2_is(&num, 0) {
                        let neg_res = image(&n, &ops::neg(&n), &res);
                        return invert_real_(base, &union(vec![res, neg_res]), symbol);
                    }
                    if mod2_is(&num, 1) {
                        return invert_real_(base, &res, symbol);
                    }
                }
            } else if expo.is_irrational() == Some(true) {
                let root = root();
                let res = image(&n, &root, &positive());
                return invert_real_(base, &res, symbol);
            }
            // indeterminate exponent, e.g. Float or parity of num, den of
            // rational could not be determined: use default return
        }

        if !base.has(symbol) {
            let rhs = first_arg(g_ys);
            if base.is_positive() == Some(true) {
                let log = call_with(C::Log, vec![n.clone(), base.clone()], Some(false));
                return invert_real_(expo, &image(&n, &log, g_ys), symbol);
            } else if base.is_negative() == Some(true) {
                let (s_, b) = integer_log(&rhs, base);
                return if b {
                    invert_real_(expo, &finite_set(vec![Expr::integer(s_)]), symbol)
                } else {
                    (expo.clone(), s::empty_set())
                };
            } else if base.is_zero() == Some(true) {
                let one = equality(&rhs, &s::one());
                if one.is_cls(C::BooleanTrue) {
                    // special case: 0**x - 1
                    return invert_real_(expo, &finite_set(vec![s::zero()]), symbol);
                } else if one.is_cls(C::BooleanFalse) {
                    return (expo.clone(), s::empty_set());
                }
            }
        }
    }

    if is_trig(f) || is_hyp(f) {
        return invert_trig_hyp_real(f, g_ys, symbol);
    }
    (f.clone(), g_ys.clone())
}

/// `sympy.core.intfunc.integer_log(n, b)` for expressions: `(e, exact)`.
fn integer_log(n: &Expr, b: &Expr) -> (Int, bool) {
    let as_int = |e: &Expr| -> Int {
        match e.as_int() {
            Some(i) => i.clone(),
            None if e.is_a(Tag::Number) || e.is_Symbol() => {
                raise(ErrorKind::ValueError, format!("{e} is not an integer"))
            }
            None => not_ported(format!("as_int of a {}", e.class_name())),
        }
    };
    integer_log_int(&as_int(n), &as_int(b))
}

fn integer_log_int(n: &Int, b: &Int) -> (Int, bool) {
    if b.is_negative() {
        let (e, t) = integer_log_int(&n.abs(), &b.abs());
        // (-2)**3 == -8, (-2)**2 = 4
        let exact = t && e.is_odd() == n.is_negative();
        return (e, exact);
    }
    if b.is_zero() || b.is_one() {
        raise(ErrorKind::ValueError, "base must be 2 or more");
    }
    if n.is_negative() {
        if *b != 2 {
            return (Int::from(0), false);
        }
        return (integer_log_int(&n.abs(), b).0, false);
    }
    if n.is_zero() {
        raise(ErrorKind::ValueError, "n cannot be 0");
    }
    // the largest e with b**e <= n, whichever way it is found
    let mut e = 0i64;
    let mut n_ = Int::from(1);
    loop {
        let next = &n_ * b;
        if next > *n {
            return (Int::from(e), n_ == *n);
        }
        n_ = next;
        e += 1;
    }
}

/// The main inverses of a trigonometric or hyperbolic function, applied to
/// `g`: `F(g)`, and the second one if there is one.
fn inverses_at(f: &Expr, g: &Expr) -> Vec<Expr> {
    let pi_ = s::pi();
    let ipi = || ops::mul(&s::imaginary_unit(), &s::pi());
    let one = |c: C| call(c, vec![g.clone()]);
    let minus = |c: C| ops::neg(&call(c, vec![g.clone()]));
    let from = |a: &Expr, c: C| ops::sub(a, &call(c, vec![g.clone()]));
    match f.cls() {
        C::Sin => vec![one(C::Asin), from(&pi_, C::Asin)],
        C::Cos => vec![one(C::Acos), minus(C::Acos)],
        C::Tan => vec![one(C::Atan)],
        C::Cot => vec![one(C::Acot)],
        C::Sec => vec![one(C::Asec), minus(C::Asec)],
        C::Csc => vec![one(C::Acsc), from(&pi_, C::Acsc)],
        C::Sinh => vec![one(C::Asinh), from(&ipi(), C::Asinh)],
        C::Cosh => vec![one(C::Acosh), minus(C::Acosh)],
        C::Tanh => vec![one(C::Atanh)],
        C::Coth => vec![one(C::Acoth)],
        C::Sech => vec![one(C::Asech), minus(C::Asech)],
        C::Csch => vec![one(C::Acsch), from(&ipi(), C::Acsch)],
        // `_trig_inverses[func]`
        _ => raise(ErrorKind::KeyError, f.class_name().to_string()),
    }
}

/// `_invert_trig_hyp_real(f, g_ys, symbol)`.
pub fn invert_trig_hyp_real(f: &Expr, g_ys: &Expr, symbol: &Expr) -> (Expr, Expr) {
    let unsolved = || (f.clone(), g_ys.clone());
    if is_hyp(f) {
        let n = dummy(Some("n"), &[(Fact::Real, true)]);
        let one = s::one();
        // the elements of g_ys in the range of f; None if f stays as it is
        let resolved = |dom: Expr, unresolved: C| -> Option<Expr> {
            if dom.is_cls(unresolved) {
                // could not properly resolve domain check. If g_ys is a
                // FiniteSet it is enough to let the calling `_invert_real`
                // add an intersection with S.Reals.
                g_ys.is_cls(C::FiniteSet).then(|| g_ys.clone())
            } else {
                Some(dom)
            }
        };
        let within = |i: Expr| resolved(intersection(vec![g_ys.clone(), i]), C::Intersection);
        let without = |i: Expr| resolved(complement(g_ys, &i), C::Complement);
        let inv = |c: C| call(c, vec![n.clone()]);
        let both = |c: C, dom: &Expr| {
            union(vec![
                image(&n, &inv(c), dom),
                image(&n, &ops::neg(&inv(c)), dom),
            ])
        };
        let dom = match f.cls() {
            // asinh is defined over R.
            C::Sinh => Some(g_ys.clone()),
            C::Cosh => within(closed(&one, &s::infinity())),
            C::Sech => within(interval_with(&s::zero(), &one, true, false)),
            C::Tanh => within(interval_with(&s::negative_one(), &one, true, true)),
            C::Coth => without(closed(&s::negative_one(), &one)),
            C::Csch => without(finite_set(vec![s::zero()])),
            _ => not_ported(format!("_invert_trig_hyp_real of a {}", f.class_name())),
        };
        let Some(dom) = dom else {
            return unsolved();
        };
        let set = match f.cls() {
            C::Sinh => image(&n, &inv(C::Asinh), &dom),
            C::Cosh => both(C::Acosh, &dom),
            C::Sech => both(C::Asech, &dom),
            C::Tanh => image(&n, &inv(C::Atanh), &dom),
            C::Coth => image(&n, &inv(C::Acoth), &dom),
            _ => image(&n, &inv(C::Acsch), &dom),
        };
        return invert_real_(f.arg(0), &set, symbol);
    }
    if !is_trig(f) || !g_ys.is_cls(C::FiniteSet) {
        return unsolved();
    }

    let (one, minus_one) = (s::one(), s::negative_one());
    let two_pi = ops::mul(&int(2), &s::pi());
    let outside = || {
        union(vec![
            closed(&s::negative_infinity(), &minus_one),
            closed(&one, &s::infinity()),
        ])
    };
    let (period, rng) = match f.cls() {
        C::Sin | C::Cos => (two_pi, closed(&minus_one, &one)),
        C::Tan | C::Cot => (s::pi(), reals()),
        C::Sec | C::Csc => (two_pi, outside()),
        _ => raise(ErrorKind::KeyError, f.class_name().to_string()),
    };
    let n = dummy(Some("n"), &[(Fact::Integer, true)]);
    // ConditionSet that will be part of the final (x, set) tuple
    let create_return_set = |g: &Expr| {
        let invsimg = periodic_images(f, g, &n, &period);
        let (inv_f, inv_g_ys) = invert_real_(f.arg(0), &invsimg, symbol);
        if inv_f == *symbol {
            // inversion successful
            sets::conditionset::new(symbol, &contains(&rng, g), &inv_g_ys)
        } else {
            sets::conditionset::new(symbol, &equality(f, g), &reals())
        }
    };
    let retset = union(g_ys.args().iter().map(create_return_set).collect());
    (symbol.clone(), retset)
}

/// `Union(*[imageset(n, period*n + inv(g), S.Integers) for inv in invs])`.
fn periodic_images(f: &Expr, g: &Expr, n: &Expr, period: &Expr) -> Expr {
    union(
        inverses_at(f, g)
            .iter()
            .map(|inv| image(n, &ops::add(&ops::mul(period, n), inv), &integers()))
            .collect(),
    )
}

/// `_invert_trig_hyp_complex(f, g_ys, symbol)`.
pub fn invert_trig_hyp_complex(f: &Expr, g_ys: &Expr, symbol: &Expr) -> (Expr, Expr) {
    if !g_ys.is_cls(C::FiniteSet) || !is_trig(f) && !is_hyp(f) {
        return (f.clone(), g_ys.clone());
    }
    let n = dummy(Some("n"), &[(Fact::Integer, true)]);
    let n_pi = ops::mul(&n, &s::pi());
    let two_n_pi = ops::mul(&ops::mul(&int(2), &n), &s::pi());
    if is_trig(f) {
        let (n_pi, two_n_pi) = (&n_pi, &two_n_pi);
        let call1 = |c: C, a: &Expr| call(c, vec![a.clone()]);
        type Inv<'a> = Box<dyn Fn(&Expr) -> Expr + 'a>;
        let plus = |c: C| -> Inv<'_> { Box::new(move |a| ops::add(two_n_pi, &call1(c, a))) };
        let minus = |c: C| -> Inv<'_> { Box::new(move |a| ops::sub(two_n_pi, &call1(c, a))) };
        let supplement = |c: C| -> Inv<'_> {
            Box::new(move |a| ops::sub(&ops::add(two_n_pi, &s::pi()), &call1(c, a)))
        };
        let once = |c: C| -> Inv<'_> { Box::new(move |a| ops::add(n_pi, &call1(c, a))) };
        let invs = match f.cls() {
            C::Sin => vec![plus(C::Asin), supplement(C::Asin)],
            C::Csc => vec![plus(C::Acsc), supplement(C::Acsc)],
            C::Cos => vec![plus(C::Acos), minus(C::Acos)],
            C::Sec => vec![plus(C::Asec), minus(C::Asec)],
            C::Tan => vec![once(C::Atan)],
            C::Cot => vec![once(C::Acot)],
            // for L in inv(f): inv returned None
            _ => raise(ErrorKind::TypeError, "'NoneType' object is not iterable"),
        };
        let mut set = s::empty_set();
        for l in invs {
            let images = g_ys
                .args()
                .iter()
                .map(|g| image(&n, &l(g), &integers()))
                .collect();
            set = union(vec![set, union(images)]);
        }
        return invert_complex_(f.arg(0), &set, symbol);
    }

    let ipi = ops::mul(&s::imaginary_unit(), &s::pi());
    let two_i_pi = ops::mul(&ops::mul(&int(2), &s::imaginary_unit()), &s::pi());
    // excl: iterable of singularities to be checked for.
    let (period, excl): (Expr, &[i64]) = match f.cls() {
        C::Sinh | C::Cosh => (two_i_pi, &[]),
        C::Tanh | C::Coth => (ipi, &[-1, 1]),
        _ => (two_i_pi, &[0]),
    };
    let create_return_set = |g: &Expr| {
        let invsimg = periodic_images(f, g, &n, &period);
        let (inv_f, inv_g_ys) = invert_complex_(f.arg(0), &invsimg, symbol);
        if inv_f == *symbol {
            // inversion successful
            let conds = and(excl.iter().map(|e| unequality(g, &int(*e))).collect());
            sets::conditionset::new(symbol, &conds, &inv_g_ys)
        } else {
            sets::conditionset::new(symbol, &equality(f, g), &sets::complexes())
        }
    };
    let retset = union(g_ys.args().iter().map(create_return_set).collect());
    (symbol.clone(), retset)
}

/// `_invert_complex(f, g_ys, symbol)`.
pub fn invert_complex_(f: &Expr, g_ys: &Expr, symbol: &Expr) -> (Expr, Expr) {
    if f == symbol || is_empty_set(g_ys) {
        return (symbol.clone(), g_ys.clone());
    }

    let n = dummy(Some("n"), &[]);

    if f.is_Add() {
        // f = g + h
        let (g, h) = independent(f, symbol, None);
        if !g.is_cls(C::Zero) {
            return invert_complex_(&h, &image(&n, &ops::sub(&n, &g), g_ys), symbol);
        }
    }

    if f.is_Mul() {
        // f = g*h
        let (g, h) = independent(f, symbol, None);
        if !g.is_cls(C::One) {
            if is_infinite_constant(&g) {
                return (h, s::empty_set());
            }
            return invert_complex_(&h, &image(&n, &ops::div(&n, &g), g_ys), symbol);
        }
    }

    if f.is_Pow() {
        let (base, expo) = (f.arg(0), f.arg(1));
        // special case: g**r = 0
        if expo.is_Rational()
            && *g_ys == finite_set(vec![s::zero()])
            && expo.is_positive() == Some(true)
        {
            return invert_complex_(base, g_ys, symbol);
        }
    }

    if !is_trig(f)
        && !is_hyp(f)
        && !is_exp(f)
        && let Some(inv) = inverse(f)
    {
        if f.args().len() > 1 {
            raise(
                ErrorKind::ValueError,
                "Only functions with one argument are supported.",
            );
        }
        return invert_complex_(f.arg(0), &image(&n, &apply(&inv, &n), g_ys), symbol);
    }

    if is_exp(f) {
        // I*(2*k*pi + arg(e)) + log(Abs(e))
        let branch = |k: &Expr, e: &Expr| {
            let turns = ops::mul(&ops::mul(&int(2), k), &s::pi());
            ops::add(
                &ops::mul(&s::imaginary_unit(), &ops::add(&turns, &arg(e))),
                &functions::log(&functions::abs(e)),
            )
        };
        if g_ys.is_cls(C::ImageSet) {
            // can solve up to `(d*exp(exp(...(exp(a*x + b))...) + c)` format.
            let g_ys_expr = lambda::expr(g_ys.arg(0));
            let mut vars = lambda::variables(g_ys.arg(0));
            let k = dummy(Some(&format!("k{}", vars.len())), &[]);
            vars.insert(0, k.clone());
            let count = vars.len();
            let body = branch(&k, &g_ys_expr);
            let sig = tuple(vec![tuple(vars)]);
            let space = product_set(vec![integers(); count]);
            let exp_invs = union(vec![imageset(&lambda(&sig, &body), vec![space])]);
            return invert_complex_(exp_arg(f), &exp_invs, symbol);
        } else if g_ys.is_cls(C::FiniteSet) {
            let exp_invs = union(
                g_ys.args()
                    .iter()
                    .filter(|g_y| !g_y.is_cls(C::Zero))
                    .map(|g_y| image(&n, &branch(&n, g_y), &integers()))
                    .collect(),
            );
            return invert_complex_(exp_arg(f), &exp_invs, symbol);
        }
    }

    if is_trig(f) || is_hyp(f) {
        return invert_trig_hyp_complex(f, g_ys, symbol);
    }
    (f.clone(), g_ys.clone())
}

/// `e in {zoo, oo, -oo}`.
pub(super) fn is_infinite_constant(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::Infinity | C::NegativeInfinity | C::ComplexInfinity
    )
}

/// `Tuple(*args)`.
pub(super) fn tuple(args: Vec<Expr>) -> Expr {
    rsympy_core::containers::tuple(args)
}

/// `_invert_abs(f, g_ys, symbol)`.
pub fn invert_abs(f: &Expr, g_ys: &Expr, symbol: &Expr) -> (Expr, Expr) {
    let half_line = || interval(&s::zero(), &s::infinity(), &s::false_(), &s::false_());
    if !g_ys.is_cls(C::FiniteSet) {
        let pos = intersection(vec![g_ys.clone(), half_line()]);
        let parg = invert_real_(f, &pos, symbol);
        let narg = invert_real_(&ops::neg(f), &pos, symbol);
        if parg.0 != narg.0 {
            raise(ErrorKind::NotImplementedError, "");
        }
        return (parg.0, union(vec![narg.1, parg.1]));
    }

    // check conditions: all these must be true. If any are unknown
    // then return them as conditions which must be satisfied
    let mut unknown = Vec::new();
    for a in g_ys.args() {
        let ok = if a.is_Number() {
            a.is_nonnegative()
        } else {
            a.is_positive()
        };
        match ok {
            None => unknown.push(a.clone()),
            Some(false) => return (symbol.clone(), s::empty_set()),
            Some(true) => {}
        }
    }
    let conditions = if unknown.is_empty() {
        s::true_()
    } else {
        and(unknown
            .iter()
            .map(|i| contains_new(i, &half_line(), None))
            .collect())
    };
    let n = dummy(Some("n"), &[(Fact::Real, true)]);
    // instead of solving +/-f on positive values, here we solve for f on
    // +/- g_ys
    let both = union(vec![image(&n, &n, g_ys), image(&n, &ops::neg(&n), g_ys)]);
    let (g_x, values) = invert_real_(f, &both, symbol);
    let set = sets::conditionset::new(&g_x, &conditions, &values);
    (g_x, set)
}
