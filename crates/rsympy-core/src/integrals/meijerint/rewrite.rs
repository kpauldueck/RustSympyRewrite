//! The "backbone" functions: rewriting integrands as G-functions
//! (`_rewrite_single`, `_rewrite1`, `_rewrite2`), bringing products of them
//! to standard form (`_rewrite_saxena`, `_rewrite_inversion`) and
//! integrating those (`_int0oo_1`, `_int0oo`, `_int_inversion`).

use std::cell::RefCell;
use std::collections::VecDeque;

use super::Cond;
use super::condsimp::my_unpolarify;
use super::drive::meijerint_definite_4;
use super::gfun::{G, meijerg};
use super::helpers::{
    DUMMIES, exponents, find_splitting_points, flip_g, fresh_dummy, functions, get_coeff_exp,
    has_free, inflate_fox_h, inflate_g, is_analytic, mul_args, mul_as_two_parts, mytype, split_mul,
};
use super::table::{Z, lookup};
use crate::basic::{Pattern, SubsArgs};
use crate::compare::{SortKey, default_sort_key, key_eq, key_lt, nodes, py_sort_by};
use crate::error::{ErrorKind, catch, catch_kind, raise, reraise};
use crate::expr::Expr;
use crate::functions::complexes::{polarify, principal_branch, unpolarify};
use crate::functions::gamma::gamma;
use crate::functions::piecewise::piecewise;
use crate::functions::{Hints, abs};
use crate::generated::ClassId as C;
use crate::integrals::hooks;
use crate::integrals::transforms::{inverse_mellin_transform, mellin_transform};
use crate::matching::Repl;
use crate::memo::same;
use crate::numbers::s;
use crate::ops;
use crate::simplify::gammasimp::gammasimp;
use crate::simplify::replace_cls;

/// `_my_principal_branch(expr, period, full_pb)`: brings expr nearer to its
/// principal branch by removing superfluous factors. This function does
/// *not* guarantee to yield the principal branch, to avoid introducing
/// opaque principal_branch() objects, unless full_pb is true.
pub fn my_principal_branch(expr: &Expr, period: &Expr, full_pb: bool) -> Expr {
    let res = principal_branch(expr, period);
    if full_pb {
        return res;
    }
    replace_cls(&res, C::PrincipalBranch, &|args| args[0].clone())
}

/// `_rewrite_saxena_1(fac, po, g, x)`: rewrites the integral `fac*po*g dx`,
/// from zero to infinity, as integral `fac*G`, where G has argument `a*x`.
/// Note `po=x**s`. Returns fac, G.
pub fn rewrite_saxena_1(fac: &Expr, po: &Expr, g: &Expr, x: &Expr) -> (Expr, Expr) {
    let g = G::of(g);
    let (_, s) = get_coeff_exp(po, x);
    let (a, b) = get_coeff_exp(&g.argument, x);
    let period = g.get_period();
    let a = my_principal_branch(&a, &period, false);

    // We substitute t = x**b.
    let shift = (&s + 1) / &b;
    let c = fac / (abs(&b) * a.pow(&(&shift - 1)));
    // Absorb a factor of (at)**((1 + s)/b - 1).
    (c, g.map(|e| e + &shift - 1, a * x))
}

/// `_int0oo_1(g, x)`: evaluates `Integral(g, (x, 0, oo))` using G
/// functions, assuming the necessary conditions are fulfilled.
pub fn int0oo_1(g: &Expr, x: &Expr) -> Expr {
    let g = G::of(g);
    // See [L, section 5.6.1]. Note that s=1.
    let (eta, _) = get_coeff_exp(&g.argument, x);
    let mut res = ops::reflected::div(&s::one(), &eta);
    let one_less = |a: &Expr| gamma(&(s::one() - a - 1));
    // XXX TODO we should reduce order first
    for b in &g.bm {
        res = res * gamma(&(b + 1));
    }
    for a in &g.an {
        res = res * one_less(a);
    }
    for b in &g.bother {
        res = res / one_less(b);
    }
    for a in &g.aother {
        res = res / gamma(&(a + 1));
    }
    gammasimp(&unpolarify(&res, false))
}

/// `_rewrite_saxena(fac, po, g1, g2, x, full_pb)`: rewrites the integral
/// `fac*po*g1*g2` from 0 to oo in terms of G functions with argument
/// `c*x`.
///
/// Returns C, f1, f2 such that integral C f1 f2 from 0 to infinity equals
/// integral fac `po`, `g1`, `g2` from 0 to infinity.
pub fn rewrite_saxena(
    fac: &Expr,
    po: &Expr,
    g1: &Expr,
    g2: &Expr,
    x: &Expr,
    full_pb: bool,
) -> Option<(Expr, Expr, Expr)> {
    let pb = |g: &Expr| {
        let g = G::of(g);
        let (a, b) = get_coeff_exp(&g.argument, x);
        let per = g.get_period();
        let argument = my_principal_branch(&a, &per, full_pb) * x.pow(&b);
        G { argument, ..g }.build()
    };
    let argument = |g: &Expr| get_coeff_exp(&G::of(g).argument, x);

    let (_, s) = get_coeff_exp(po, x);
    let (_, mut b1) = argument(g1);
    let (_, mut b2) = argument(g2);
    let (mut g1, mut g2) = (g1.clone(), g2.clone());
    if ops::lt(&b1, &s::zero()).is_cls(C::BooleanTrue) {
        b1 = -b1;
        g1 = flip_g(&g1);
    }
    if ops::lt(&b2, &s::zero()).is_cls(C::BooleanTrue) {
        b2 = -b2;
        g2 = flip_g(&g2);
    }
    if !b1.is_Rational() || !b2.is_Rational() {
        return None;
    }
    let (m1, n1) = (b1.p(), b1.q());
    let (m2, n2) = (b2.p(), b2.q());
    let (d1, d2) = (&m1 * &n2, &m2 * &n1);
    // ilcm of two numbers, neither zero
    let tau = d1.lcm(&d2);
    let quo = |d: &rsympy_num::Int| match tau.floor_div(d) {
        Ok(r) => r,
        Err(_) => raise(ErrorKind::ZeroDivisionError, "integer division by zero"),
    };
    let (c1, g1) = inflate_g(&g1, &quo(&d1));
    let (c2, g2) = inflate_g(&g2, &quo(&d2));
    let g1 = pb(&g1);
    let g2 = pb(&g2);

    let fac = fac * (c1 * c2);
    let (a1, b) = argument(&g1);
    let (a2, _) = argument(&g2);

    // arbitrarily tack on the x**s part to g1
    // TODO should we try both?
    let exp = (s + 1) / &b - 1;
    let fac = fac / (abs(&b) * a1.pow(&exp));

    let g1 = G::of(&g1).map(|a| a + &exp, a1 * x);
    let g2 = G {
        argument: a2 * x,
        ..G::of(&g2)
    }
    .build();
    Some((hooks::powdenest_polar(&fac), g1, g2))
}

/// `_int0oo(g1, g2, x)`: expresses integral from zero to infinity g1*g2
/// using a G function, assuming the necessary conditions are fulfilled.
pub fn int0oo(g1: &Expr, g2: &Expr, x: &Expr) -> Expr {
    let (g1, g2) = (G::of(g1), G::of(g2));
    // See: [L, section 5.6.2, equation (1)]
    let (eta, _) = get_coeff_exp(&g1.argument, x);
    let (omega, _) = get_coeff_exp(&g2.argument, x);
    let neg = |l: &[Expr]| -> Vec<Expr> { l.iter().map(ops::neg).collect() };
    let a1 = [neg(&g1.bm), g2.an].concat();
    let a2 = [g2.aother, neg(&g1.bother)].concat();
    let b1 = [neg(&g1.an), g2.bm].concat();
    let b2 = [g2.bother, neg(&g1.aother)].concat();
    meijerg(a1, a2, b1, b2, omega / &eta) / &eta
}

/// `_rewrite_inversion(fac, po, g, x)`: absorbs `po == x**s` into g.
pub fn rewrite_inversion(fac: &Expr, po: &Expr, g: &Expr, x: &Expr) -> (Expr, Expr) {
    let g = G::of(g);
    let (_, s) = get_coeff_exp(po, x);
    let (a, b) = get_coeff_exp(&g.argument, x);
    let shift = s / b;
    (
        hooks::powdenest_polar(&(fac / a.pow(&shift))),
        g.map(|t| t + &shift, g.argument.clone()),
    )
}

/// `_int_inversion(g, x, t)`: computes the laplace inversion integral,
/// assuming the formula applies.
pub fn int_inversion(g: &Expr, x: &Expr, t: &Expr) -> Expr {
    let g = G::of(g);
    let (b, a) = get_coeff_exp(&g.argument, x);
    let argument = b / t.pow(&a);
    let (c, g) = inflate_fox_h(&G { argument, ..g }.build(), &-a);
    c / t * g
}

/// One term of a rewritten function: `C*x**s*G`.
#[derive(Clone, Debug, PartialEq)]
pub struct Term {
    pub c: Expr,
    pub s: Expr,
    pub g: Expr,
    /// Whether `C` and `s` are Python ints in SymPy.
    pub ints: (bool, bool),
}

/// What `_rewrite_single` returns: the terms and a condition.
pub type Single = (Vec<Term>, Cond);

/// `_rewrite_single(f, x, recursive)`: tries to rewrite f as a sum of
/// single G functions of the form `C*x**s*G(a*x**b)`, where b is a rational
/// number and C is independent of x. We guarantee that
/// `result.argument.as_coeff_mul(x)` returns `(a, (x**b,))` or `(a, ())`.
/// Returns a list of tuples (C, s, G) and a condition cond, or `None` on
/// failure.
pub fn rewrite_single(f: &Expr, x: &Expr, recursive: bool) -> Option<Single> {
    let deps = [Pattern::Expr(x.clone())];
    if f.is_cls(C::Meijerg) {
        let g = G::of(f);
        let (coeff, m) = hooks::factor_in(&g.argument, x).as_coeff_mul_deps(&deps);
        if m.len() > 1 {
            return None;
        }
        let Some(m) = m.first() else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        if m.is_Pow() {
            if m.arg(0) != x || !m.arg(1).is_Rational() {
                return None;
            }
        } else if m != x {
            return None;
        }
        let argument = coeff * m;
        let term = Term {
            c: s::one(),
            s: s::zero(),
            g: G { argument, ..g }.build(),
            ints: (true, true),
        };
        return Some((vec![term], Cond::Py(true)));
    }

    if let Some(found) = look_up(f, x) {
        return Some(found);
    }

    // try recursive mellin transform
    if !recursive {
        return None;
    }
    if crate::memo::paused() {
        return recursive_mellin(f, x);
    }
    // (`sin(x)**12` leads to every smaller power by many ways)
    let flags = crate::memo::flags();
    let known = REWRITTEN.with_borrow(|kept| {
        let this = |k: &&Rewritten| k.flags == flags && same(&k.f, f) && same(&k.x, x);
        kept.iter().find(this).map(|k| k.found.clone())
    });
    if let Some(found) = known {
        return found;
    }
    let found = recursive_mellin(f, x);
    if !crate::memo::paused() {
        REWRITTEN.with_borrow_mut(|kept| {
            if kept.len() == REWRITTEN_MOST {
                kept.pop_front();
            }
            kept.push_back(Rewritten {
                f: f.clone(),
                x: x.clone(),
                flags,
                found: found.clone(),
            });
        });
    }
    found
}

/// The most answers of the recursive way that are kept.
const REWRITTEN_MOST: usize = 128;

/// An answer of `recursive_mellin`, as SymPy's `@cacheit` keeps it.
struct Rewritten {
    f: Expr,
    x: Expr,
    flags: u32,
    found: Option<Single>,
}

thread_local! {
    /// The oldest first.
    static REWRITTEN: RefCell<VecDeque<Rewritten>> = const { RefCell::new(VecDeque::new()) };
}

/// Forgets them, as `clear_cache()` does.
pub(crate) fn clear() {
    let old = REWRITTEN.take();
    drop(old);
}

/// The part of `_rewrite_single` that uses the lookup table.
fn look_up(f: &Expr, x: &Expr) -> Option<Single> {
    let f = f.subs(x, &Z);
    let subs = |e: &Expr, m: &Repl| {
        let pairs = m.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        crate::basic::subs(e, SubsArgs::Unordered(pairs), false)
    };
    for row in lookup(&mytype(&f, &Z))?.iter() {
        let Some(m) = f.match_with(&row.formula, true).filter(|m| !m.is_empty()) else {
            continue;
        };
        let m: Repl = m
            .into_iter()
            .map(|(fro, to)| (fro, unpolarify(&polarify(&to, true, true).0, true)))
            .collect();
        if row.hint.is_false(&m) {
            continue;
        }
        let cond = match &row.cond {
            None => Cond::Py(true),
            Some(c) => Cond::Expr(unpolarify(&subs(c, &m), false)),
        };
        if cond.eval().is_false() {
            continue;
        }
        let mut res = Vec::new();
        for (fac, g) in row.terms(&m) {
            let fac = subs(&fac, &m).subs(&Z, x);
            let (c, s) = get_coeff_exp(&unpolarify(&fac, true), x);
            let g = match catch(|| subs(&g, &m).subs(&Z, x)) {
                Ok(g) => g,
                Err(e) if e.kind.is_subclass_of(ErrorKind::ValueError) => continue,
                Err(e) => reraise(e),
            };
            // NOTE these substitutions can in principle introduce oo,
            //      zoo and other absurdities. It shouldn't matter,
            //      but better be safe.
            let infinite = [C::Infinity, C::ComplexInfinity, C::NegativeInfinity];
            if [&c, &s, &g]
                .iter()
                .any(|e| infinite.iter().any(|i| e.has_cls(*i)))
            {
                continue;
            }
            let g = G::of(&g);
            let argument = unpolarify(&g.argument, true);
            res.push(Term {
                c,
                s,
                g: G { argument, ..g }.build(),
                ints: (false, false),
            });
        }
        if !res.is_empty() {
            return Some((res, cond));
        }
    }
    None
}

/// `my_imt(F, s, x, strip)`.
///
/// Calling simplify() all the time is slow and not helpful, since most of
/// the time it only factors things in a way that has to be un-done anyway.
/// But sometimes it can remove apparent poles.
fn my_imt(f: &Expr, s: &Expr, x: &Expr, strip: &(Expr, Expr)) -> Expr {
    // XXX should this be in inverse_mellin_transform?
    catch_kind(ErrorKind::MellinTransformStripError, || {
        inverse_mellin_transform(f, s, x, strip)
    })
    .unwrap_or_else(|| {
        let f = f.expand(true, &Hints::default());
        let f = hooks::simplify(&hooks::cancel(&f), true);
        inverse_mellin_transform(&f, s, x, strip)
    })
}

/// `my_integrator(f, x)`: to avoid infinite recursion, we have to force the
/// two g functions case.
fn my_integrator(f: &Expr, x: &Expr) -> Expr {
    let integral = || {
        let limits = crate::containers::tuple(vec![x.clone(), s::zero(), s::infinity()]);
        crate::concrete::with_limits(C::Integral, f, &[limits])
    };
    match meijerint_definite_4(f, x, true) {
        Some((res, cond)) => {
            let res =
                crate::simplify::hyperexpand::hyperexpand(&res, false, Some("nonrepsmall"), None);
            let res = my_unpolarify(&res);
            piecewise(vec![(res, cond.to_expr()), (integral(), s::true_())])
        }
        None => integral(),
    }
}

/// The recursive Mellin transform method of `_rewrite_single`.
fn recursive_mellin(f: &Expr, x: &Expr) -> Option<Single> {
    let s = fresh_dummy(&DUMMIES.rewrite_s, f, &[]);
    let transform = |f: &Expr| -> Option<Expr> {
        catch_kind(ErrorKind::IntegralTransformError, || {
            let (big_f, strip) = mellin_transform(f, x, &s, &my_integrator);
            my_imt(&big_f, &s, x, &strip)
        })
    };
    let mut g = transform(f);
    if g.is_none() {
        // We try to find an expression by analytic continuation.
        // (also if the dummy is already in the expression, there is no point in
        //  putting in another one)
        let a = &DUMMIES.rewrite_a;
        if !has_free(f, a) && is_analytic(f, x) {
            g = transform(&f.subs(x, &(a * x))).map(|g| g.subs(a, &s::one()));
        }
    }
    let g = g?;
    if [C::Infinity, C::NaN, C::ComplexInfinity]
        .iter()
        .any(|c| g.has_cls(*c))
    {
        return None;
    }
    let mut res = Vec::new();
    for f in g.add_args() {
        let (c, m) = f.as_coeff_mul_deps(&[Pattern::Expr(x.clone())]);
        if m.len() > 1 {
            raise(ErrorKind::NotImplementedError, "Unexpected form...");
        }
        let Some(g) = m.first() else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        if !g.is_cls(C::Meijerg) {
            raise(ErrorKind::AttributeError, "no attribute 'argument'");
        }
        let g = G::of(g);
        let (a, b) = get_coeff_exp(&g.argument, x);
        let argument = unpolarify(&polarify(&a, true, true).0, true) * x.pow(&b);
        res.push(Term {
            c,
            s: s::zero(),
            g: G { argument, ..g }.build(),
            ints: (false, true),
        });
    }
    Some((res, Cond::Py(true)))
}

/// `_rewrite1(f, x, recursive)`: tries to rewrite `f` using a (sum of)
/// single G functions with argument `a*x**b`. Returns fac, po, g such that
/// `f = fac*po*g`, fac is independent of `x`, and `po = x**s`. Here g is a
/// result from `_rewrite_single`. Returns `None` on failure.
pub fn rewrite1(f: &Expr, x: &Expr, recursive: bool) -> Option<(Expr, Expr, Vec<Term>, Cond)> {
    let (fac, po, g) = split_mul(f, x);
    let (terms, cond) = rewrite_single(&g, x, recursive)?;
    Some((fac, po, terms, cond))
}

/// What `_rewrite2` returns: fac, po, g1, g2, cond.
pub type Rewrite2 = (Expr, Expr, Vec<Term>, Vec<Term>, Cond);

/// `_rewrite2(f, x)`: tries to rewrite `f` as a product of two G functions
/// of arguments `a*x**b`. Returns fac, po, g1, g2 such that
/// `f = fac*po*g1*g2`, where fac is independent of x and po is `x**s`. Here
/// g1 and g2 are results of `_rewrite_single`. Returns `None` on failure.
pub fn rewrite2(f: &Expr, x: &Expr) -> Option<Rewrite2> {
    let (fac, po, g) = split_mul(f, x);
    if mul_args(&g)
        .iter()
        .any(|expr| rewrite_single(expr, x, false).is_none())
    {
        return None;
    }
    let l = mul_as_two_parts(&g)?;
    let larger = |p: &(Expr, Expr), f: &dyn Fn(&Expr) -> usize| f(&p.0).max(f(&p.1));
    let key = |p: &(Expr, Expr)| {
        [
            larger(p, &|e| exponents(e, x).len()),
            larger(p, &|e| functions(e, x).len()),
            larger(p, &|e| find_splitting_points(e, x).len()),
        ]
    };
    let l = sorted_pairs(l, key);

    for recursive in [false, true] {
        for (fac1, fac2) in &l {
            let g1 = rewrite_single(fac1, x, recursive);
            let g2 = rewrite_single(fac2, x, recursive);
            if let (Some(g1), Some(g2)) = (g1, g2) {
                let cond = g1.1.and(&g2.1);
                if !cond.is_false() {
                    return Some((fac, po, g1.0, g2.0, cond));
                }
            }
        }
    }
    None
}

/// `list(ordered(l, keys))` for a list of pairs: by the three keys, then
/// (the default keys of `ordered`) by `_nodes` and `default_sort_key`, then
/// input order.
pub(super) fn sorted_pairs(
    l: Vec<(Expr, Expr)>,
    keys: impl Fn(&(Expr, Expr)) -> [usize; 3],
) -> Vec<(Expr, Expr)> {
    if l.len() < 2 {
        return l;
    }
    let mut keyed: Vec<_> = l
        .into_iter()
        .map(|p| {
            // (_nodes of a tuple is one more)
            let n = nodes(&p.0) + nodes(&p.1);
            let key = SortKey::tuple(vec![
                default_sort_key(&p.0, None),
                default_sort_key(&p.1, None),
            ]);
            (keys(&p), n, key, p)
        })
        .collect();
    py_sort_by(&mut keyed, |a, b| {
        if a.0 != b.0 {
            a.0 < b.0
        } else if a.1 != b.1 {
            a.1 < b.1
        } else {
            !key_eq(&a.2, &b.2) && key_lt(&a.2, &b.2)
        }
    });
    keyed.into_iter().map(|k| k.3).collect()
}
