//! `meijerint_indefinite`, `meijerint_definite`, `meijerint_inversion` and
//! the functions between them and the backbone ones.

use super::antecedents::{check_antecedents, check_antecedents_1, check_antecedents_inversion};
use super::condsimp::{Cond, condsimp, is_false, my_unpolarify};
use super::gfun::{G, meijerg};
use super::helpers::{
    DUMMIES, collect_exps, find_splitting_points, fresh_dummy, get_coeff_exp, has, has_free,
    is_analytic, rewrite_hyperbolics_as_exp, try_get_coeff_exp,
};
use super::rewrite::{
    int_inversion, int0oo, int0oo_1, rewrite_inversion, rewrite_saxena, rewrite_saxena_1, rewrite1,
    rewrite2, sorted_pairs,
};
use crate::add::{self, add};
use crate::basic::Pattern;
use crate::compare::{default_sort_key, key_lt, ordered, py_sort_by, py_sort_by_reverse};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_mul, expand_trig};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::piecewise::{piecewise, piecewise_fold, piecewise_with};
use crate::functions::{Hints, abs, arg, call, exp, im, log};
use crate::generated::{ClassId as C, Tag};
use crate::integrals::hooks;
use crate::integrals::transforms::inverse_laplace;
use crate::logic::boolalg::and;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::relational::equality;
use crate::simplify::hyperexpand::hyperexpand as hyperexpand_with;
use crate::symbol::dummy;

/// `hyperexpand(f)`.
fn hyperexpand(f: &Expr) -> Expr {
    hyperexpand_with(f, false, Some("default"), None)
}

fn heaviside(x: &Expr) -> Expr {
    call(C::Heaviside, vec![x.clone()])
}

fn by_default_key(a: &Expr, b: &Expr) -> bool {
    key_lt(&default_sort_key(a, None), &default_sort_key(b, None))
}

/// `meijerint_indefinite(f, x)`: computes an indefinite integral of `f` by
/// rewriting it as a G function.
pub fn meijerint_indefinite(f: &Expr, x: &Expr) -> Option<Expr> {
    let mut results = Vec::new();
    let mut points = find_splitting_points(f, x);
    if !points.contains(&s::zero()) {
        points.push(s::zero());
    }
    py_sort_by(&mut points, by_default_key);
    for a in points {
        let res = meijerint_indefinite_1(&f.subs(x, &(x + &a)), x);
        let Some(res) = res.filter(Expr::truthy) else {
            continue;
        };
        let res = res.subs(x, &(x - &a));
        if has(&res, &[C::Hyper, C::Meijerg]) {
            results.push(res);
        } else {
            return Some(res);
        }
    }
    if crate::basic::has(f, &[Pattern::Tag(Tag::HyperbolicFunction)]) {
        // Try rewriting hyperbolics in terms of exp.
        let rv = meijerint_indefinite(&rewrite_hyperbolics_as_exp(f), x);
        if let Some(rv) = rv.filter(Expr::truthy) {
            return Some(collect_exps(&rv));
        }
    }
    ordered(results).into_iter().next()
}

/// `_meijerint_indefinite_1(f, x)`: helper that does not attempt any
/// substitution.
pub fn meijerint_indefinite_1(f: &Expr, x: &Expr) -> Option<Expr> {
    // Note: on None, the code that calls us will do expand() and try again
    let (fac, po, gl, cond) = rewrite1(f, x, true)?;
    let mut res = s::zero();
    for term in &gl {
        let g = G::of(&term.g);
        let (a, b) = get_coeff_exp(&g.argument, x);
        let (_, c) = get_coeff_exp(&po, x);
        let c = c + &term.s;

        // we do a substitution t=a*x**b, get integrand fac*t**rho*g
        let fac_ = &fac * &term.c * x.pow(&ops::reflected::add(&s::one(), &c)) / &b;
        let rho = (c + 1) / &b;

        // we now use t**rho*G(params, t) = G(params + rho, t)
        // [L, page 150, equation (4)]
        // and integral G(params, t) dt = G(1, params+1, 0, t)
        //   (or a similar expression with 1 and 0 exchanged ... pick the one
        //    which yields a well-defined function)
        // [R, section 5]
        // (Note that this dummy will immediately go away again.)
        let t = DUMMIES.indefinite_t.clone();

        let tr = |p: &[Expr]| -> Vec<Expr> { p.iter().map(|a| a + &rho).collect() };
        let with = |p: Vec<Expr>, e: Expr| -> Vec<Expr> { p.into_iter().chain([e]).collect() };
        let (up, low) = (s::one() - &rho, ops::neg(&rho));
        // (the parameters are not shifted: hyperexpand gets the powers of t
        // from fac_)
        let singular = tr(&g.bm)
            .iter()
            .any(|b| b.is_integer() == Some(true) && ops::le(b, &s::zero()).is_cls(C::BooleanTrue));
        let r = if singular {
            -meijerg(
                g.an,
                with(g.aother, up),
                with(g.bm, low),
                g.bother,
                t.clone(),
            )
        } else {
            meijerg(
                with(g.an, up),
                g.aother,
                g.bm,
                with(g.bother, low),
                t.clone(),
            )
        };
        // The antiderivative is most often expected to be defined
        // in the neighborhood of  x = 0.
        let at_zero = || {
            let f0 = f.subs(x, &s::zero());
            !f0.has_cls(C::NaN) && !f0.has_cls(C::ComplexInfinity)
        };
        let place = (b.is_extended_nonnegative() == Some(true) && at_zero()).then(s::zero);
        let r = r.subs(&t, &(a * x.pow(&b)));
        let r = hyperexpand_with(&r, false, Some("default"), place.as_ref());

        // now substitute back
        // Note: we really do want the powers of x to combine.
        res = res + hooks::powdenest_polar(&(fac_ * r));
    }

    // _clean(res): multiplies out superfluous powers of x we created, and
    // chops off constants. cancel is used before mul_expand since it is
    // possible for an expression to have an additive constant that does not
    // become isolated with simple expansion.
    let clean = |res: &Expr| {
        let res = expand_mul(&hooks::cancel(res), false);
        let (_, terms) = res.as_coeff_add_deps(&[Pattern::Expr(x.clone())]);
        my_unpolarify(&add::from_args(terms, None))
    };

    let res = piecewise_fold(&res, None);
    let res = if res.is_Piecewise() {
        let pair = |p: &Expr| crate::containers::tuple(vec![clean(p.arg(0)), p.arg(1).clone()]);
        piecewise_with(res.args().iter().map(pair).collect(), Some(false))
    } else {
        clean(&res)
    };
    let integral = crate::concrete::integral(f, &[x.clone().into()]);
    Some(piecewise(vec![
        (res, cond.my_unpolarify().to_expr()),
        (integral, s::true_()),
    ]))
}

/// A value and the conditions under which it holds.
pub type Definite = (Expr, Cond);

/// Whether the value is `_has` a G-function.
fn unevaluated(r: &Definite) -> bool {
    has(&r.0, &[C::Meijerg])
}

/// `meijerint_definite(f, x, a, b)`: integrates `f` over the interval
/// [`a`, `b`], by rewriting it as a product of two G functions, or as a
/// single G function. Returns res, cond, where cond are convergence
/// conditions.
///
/// This consists of three steps: 1) change the integration limits to 0, oo;
/// 2) rewrite in terms of G functions; 3) evaluate the integral. There are
/// usually several ways of doing this, and we want to try all. This
/// function does (1), and calls [`meijerint_definite_2`] for step (2).
pub fn meijerint_definite(f: &Expr, x: &Expr, a: &Expr, b: &Expr) -> Option<Definite> {
    if f.has_cls(C::DiracDelta) || f.has_cls(C::SingularityFunction) {
        return None;
    }

    let (f_, x_) = (f, x);

    // Let's use a dummy in case any of the boundaries has x.
    let d = dummy(Some("x"), &[]);
    let mut f = f.subs(x, &d);
    let x = &d;

    if a == b {
        return Some((s::zero(), Cond::Py(true)));
    }

    let mut results: Vec<Definite> = Vec::new();
    let infinite_b = b.is_cls(C::Infinity);
    if a.is_cls(C::NegativeInfinity) && !infinite_b {
        return meijerint_definite(&f.subs(x, &-x), x, &-b, &-a);
    } else if a.is_cls(C::NegativeInfinity) {
        // Integrating -oo to oo. We need to find a place to split the
        // integral.
        let mut points = find_splitting_points(&f, x);
        py_sort_by_reverse(&mut points, by_default_key);
        points.push(s::zero());
        for c in points {
            if c.is_extended_real() != Some(true) {
                continue;
            }
            let Some((res1, cond1)) = meijerint_definite_2(&f.subs(x, &(x + &c)), x) else {
                continue;
            };
            let Some((res2, cond2)) = meijerint_definite_2(&f.subs(x, &(&c - x)), x) else {
                continue;
            };
            let cond = condsimp(&and(vec![cond1.to_expr(), cond2.to_expr()]));
            if is_false(&cond) {
                continue;
            }
            return Some((res1 + res2, Cond::Expr(cond)));
        }
    } else if a.is_cls(C::Infinity) {
        return match meijerint_definite(&f, x, b, &s::infinity()) {
            Some((res, cond)) => Some((-res, cond)),
            None => raise(
                ErrorKind::TypeError,
                "'NoneType' object is not subscriptable",
            ),
        };
    } else if a.is_cls(C::Zero) && infinite_b {
        // This is a common case - try it directly first.
        if let Some(res) = meijerint_definite_2(&f, x) {
            if !unevaluated(&res) {
                return Some(res);
            }
            results.push(res);
        }
    } else {
        if infinite_b {
            let mut done: Vec<Definite> = Vec::new();
            for split in find_splitting_points(&f, x) {
                if !ops::ge(&(a - &split), &s::zero()).is_cls(C::BooleanTrue) {
                    continue;
                }
                let g = f.subs(x, &(x + &split)) * heaviside(&(x + &split - a));
                if let Some(res) = meijerint_definite_2(&g, x) {
                    if unevaluated(&res) {
                        results.push(res);
                    } else if !done.contains(&res) {
                        done.push(res);
                    }
                }
            }
            // SymPy returns the first in the order of a set
            if done.len() > 1 {
                not_ported("meijerint_definite: a result that depends on the hash seed");
            }
            if let Some(res) = done.pop() {
                return Some(res);
            }
        }

        f = f.subs(x, &(x + a));
        let b = b - a;
        if !b.is_cls(C::Infinity) {
            let phi = exp(&(s::imaginary_unit() * arg(&b)));
            let b = abs(&b);
            f = f.subs(x, &(&phi * x));
            f = f * (heaviside(&(b - x)) * phi);
        }
        if let Some(res) = meijerint_definite_2(&f, x) {
            if !unevaluated(&res) {
                return Some(res);
            }
            results.push(res);
        }
    }
    if crate::basic::has(f_, &[Pattern::Tag(Tag::HyperbolicFunction)]) {
        // Try rewriting hyperbolics in terms of exp.
        let rv = meijerint_definite(&rewrite_hyperbolics_as_exp(f_), x_, a, b);
        if let Some((res, cond)) = rv {
            return Some((collect_exps(&res), cond));
        }
    }
    // next(ordered(results))
    let pairs = results
        .iter()
        .map(|(r, c)| (r.clone(), c.to_expr()))
        .collect();
    let first = sorted_pairs(pairs, |_| [0; 3]).into_iter().next()?;
    results
        .into_iter()
        .find(|(r, c)| *r == first.0 && c.to_expr() == first.1)
}

/// `_guess_expansion(f, x)`: tries to guess sensible rewritings for the
/// integrand f(x). One after the other, as they are needed: calls `each`
/// until it gives something.
fn guess_expansion<T>(orig: &Expr, each: &dyn Fn(&Expr) -> Option<T>) -> Option<T> {
    // (SymPy computes the whole list first; an exception of a later one
    // would come before the first is tried)
    let mut saw = vec![orig.clone()];
    let mut push = |e: Expr| {
        if !saw.contains(&e) {
            saw.push(e);
        }
    };
    push(expand_mul(orig, true));
    push(orig.expand(true, &Hints::default()));
    let trig = [
        Pattern::Tag(Tag::TrigonometricFunction),
        Pattern::Tag(Tag::HyperbolicFunction),
    ];
    if crate::basic::has(orig, &trig) {
        push(expand_mul(&expand_trig(orig, true), true));
    }
    for g in &saw {
        if let Some(r) = each(g) {
            return Some(r);
        }
    }
    if orig.has_cls(C::Cos) || orig.has_cls(C::Sin) {
        let reduced = crate::fu::sincos_to_sum(orig);
        if !saw.contains(&reduced) {
            return each(&reduced);
        }
    }
    None
}

/// `_meijerint_definite_2(f, x)`: tries to integrate f dx from zero to
/// infinity.
///
/// The body of this function computes various 'simplifications' f1, f2, ...
/// of f (see [`guess_expansion`]) and calls [`meijerint_definite_3`] with
/// each of these in succession. If it succeeds with any of the simplified
/// functions, returns this result.
pub fn meijerint_definite_2(f: &Expr, x: &Expr) -> Option<Definite> {
    // use a positive dummy - we integrate from 0 to oo
    // XXX if a nonnegative symbol is used there will be test failures
    let dummy = fresh_dummy(&DUMMIES.definite_x, f, &[(Fact::Positive, true)]);
    let f = f.subs(x, &dummy);
    if f.is_cls(C::Zero) {
        return Some((s::zero(), Cond::Py(true)));
    }
    guess_expansion(&f, &|g| meijerint_definite_3(g, &dummy))
}

/// `_meijerint_definite_3(f, x)`: tries to integrate f dx from zero to
/// infinity.
///
/// This function calls [`meijerint_definite_4`] to try to compute the
/// integral. If this fails, it tries using linearity.
pub fn meijerint_definite_3(f: &Expr, x: &Expr) -> Option<Definite> {
    let res = meijerint_definite_4(f, x, false);
    if let Some(res) = res.filter(|r| !r.1.is_false()) {
        return Some(res);
    }
    if f.is_Add() {
        // Expanding and evaluating all terms.
        // (every term is tried, also after one failed)
        let ress: Vec<_> = f
            .args()
            .iter()
            .map(|g| meijerint_definite_4(g, x, false))
            .collect();
        let ress: Vec<Definite> = ress.into_iter().collect::<Option<_>>()?;
        let mut res = s::zero();
        let mut conds = Vec::new();
        for (r, c) in ress {
            res = res + r;
            conds.push(c.to_expr());
        }
        let c = and(conds);
        if !is_false(&c) {
            return Some((res, Cond::Expr(c)));
        }
    }
    None
}

/// `_meijerint_definite_4(f, x, only_double)`: tries to integrate f dx from
/// zero to infinity.
///
/// This function tries to apply the integration theorems found in
/// literature, i.e. it tries to rewrite f as either one or a product of two
/// G-functions.
///
/// The parameter `only_double` is used internally in the recursive
/// algorithm to disable trying to rewrite f as a single G-function.
pub fn meijerint_definite_4(f: &Expr, x: &Expr, only_double: bool) -> Option<Definite> {
    // Try single G function.
    if !only_double && let Some((fac, po, g, cond)) = rewrite1(f, x, false) {
        let mut cond = cond;
        let mut res = s::zero();
        for t in &g {
            if t.c.is_cls(C::Zero) {
                continue;
            }
            let (c, f) = rewrite_saxena_1(&(&fac * &t.c), &(&po * x.pow(&t.s)), &t.g, x);
            res = res + c * int0oo_1(&f, x);
            cond = cond.and(&Cond::Expr(check_antecedents_1(&f, x, false)));
            if cond.is_false() {
                break;
            }
        }
        let cond = cond.my_unpolarify();
        if !cond.is_false() {
            return Some((my_unpolarify(&hyperexpand(&res)), cond));
        }
    }

    // Try two G functions.
    let (fac, po, g1, g2, cond_) = rewrite2(f, x)?;
    for full_pb in [false, true] {
        let mut cond = cond_.clone();
        let mut res = s::zero();
        'terms: for t1 in &g1 {
            for t2 in &g2 {
                let fac = &fac * &t1.c * &t2.c;
                let po = &po * x.pow(&(&t1.s + &t2.s));
                // (None: non-rational exponents)
                let (c, f1, f2) = rewrite_saxena(&fac, &po, &t1.g, &t2.g, x, full_pb)?;
                cond = cond.and(&Cond::Expr(check_antecedents(&f1, &f2, x)));
                if cond.is_false() {
                    break 'terms;
                }
                res = res + c * int0oo(&f1, &f2, x);
            }
        }
        let cond = cond.my_unpolarify();
        if !cond.is_false() {
            if only_double {
                return Some((res, cond));
            }
            return Some((my_unpolarify(&hyperexpand(&res)), cond));
        }
    }
    None
}

/// `meijerint_inversion(f, x, t)`: computes the inverse laplace transform
/// `Integral(f(x)*exp(t*x), (x, c - oo*I, c + oo*I))`, for real c larger
/// than the real part of all singularities of `f`.
///
/// Note that `t` is always assumed real and positive.
///
/// Returns `None` if the integral does not exist or could not be evaluated.
pub fn meijerint_inversion(f_: &Expr, x: &Expr, t_: &Expr) -> Option<Expr> {
    // We don't want sqrt(t**2) = abs(t) etc
    let t = &dummy(Some("t"), &[(Fact::Polar, true)]);
    let mut f = f_.subs(t_, t);
    if !is_analytic(&f, x) {
        return None;
    }
    // Exponentials correspond to shifts; we filter them out and then
    // shift the result later.  If we are given an Add this will not
    // work, but the calling code will take care of that.
    let mut shift = s::zero();

    let mut args = if f.is_Mul() {
        f.args().to_vec()
    } else if f.is_cls(C::Exp) {
        vec![f.clone()]
    } else {
        vec![]
    };
    if !args.is_empty() {
        // the coefficient of x, if e is linear in it
        let linear = |e: &Expr| match try_get_coeff_exp(e, x) {
            Ok((a, b)) if b.is_cls(C::One) => Some(a),
            _ => None,
        };
        let mut newargs = Vec::new();
        let mut exponentials = Vec::new();
        while let Some(arg) = args.pop() {
            let is_exp = arg.is_cls(C::Exp);
            if is_exp || arg.is_Pow() {
                let arg2 = arg.expand(true, &Hints::default());
                if arg2.is_Mul() {
                    args.extend_from_slice(arg2.args());
                    continue;
                }
            }
            if is_exp {
                match linear(arg.arg(0)) {
                    Some(a) => exponentials.push(a),
                    None => newargs.push(arg),
                }
                continue;
            }
            if arg.is_Pow()
                && !has_free(arg.arg(0), x)
                && let Some(a) = linear(arg.arg(1))
            {
                exponentials.push(a * log(arg.arg(0)));
            }
            newargs.push(arg);
        }
        shift = add(exponentials);
        f = mul(newargs);
    }

    if !has_free(&f, x) {
        // Expression consists of constant and exp shift
        let cond = equality(&im(&shift), &s::zero());
        if is_false(&cond) {
            // shift is nonreal, cannot be a Laplace transform
            return None;
        }
        let res = f * call(C::DiracDelta, vec![t + &shift]);
        // cond is True or Eq
        return Some(piecewise(vec![(res.subs(t, t_), cond)]));
    }

    let (fac, po, g, mut cond) = rewrite1(&f, x, true)?;
    let mut res = s::zero();
    for term in &g {
        let po = &po * x.pow(&term.s);
        let (c, f) = rewrite_inversion(&(&fac * &term.c), &po, &term.g, x);
        res = res + c * int_inversion(&f, x, t);
        cond = cond.and(&check_antecedents_inversion(&f, x));
        if cond.is_false() {
            break;
        }
    }
    let cond = cond.my_unpolarify();
    if cond.is_false() {
        return None;
    }
    let mut res = my_unpolarify(&hyperexpand(&res));
    if !res.has_cls(C::Heaviside) {
        res = res * heaviside(t);
    }
    let shifted = t + &shift;
    let res = res.subs(t, &shifted);
    let cond = match cond {
        Cond::Py(b) => super::condsimp::boolean(b),
        Cond::Expr(c) => c.subs(t, &shifted),
    };
    let mut pairs = vec![(res.subs(t, t_), cond.clone())];
    if !cond.is_cls(C::BooleanTrue) {
        let object = inverse_laplace(&f_.subs(t, t_), x, t_, None);
        pairs.push((object, s::true_()));
    }
    Some(piecewise(pairs))
}
