//! `sympy.polys.rootoftools`: roots of univariate polynomials that are named
//! by their place among all the roots ([`RootOf`], SymPy's `ComplexRootOf`),
//! and sums over all of them ([`RootSum`]).

use rsympy_num::{HashMap, HashSet};
use std::cell::RefCell;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

use rsympy_mpf::ctx;
use rsympy_mpf::pynum::{self, N};
use rsympy_mpf::{MpfError, dps_to_prec, prec_to_dps};
use rsympy_num::{Int, Rational};
use rsympy_poly::rootisolation::{self as iso, ComplexInterval, Isolate, RealInterval};
use rsympy_poly::{Dom, El};

use super::dmp::DMP;
use super::options::Options;
use super::poly::Poly;
use super::polyfuncs;
use super::polyroots::{self, preprocess_roots, roots_binomial, roots_linear, roots_quadratic};
use super::polytools::factor;
use super::polyutils::polynomial_error;
use super::rationaltools::together;
use crate::add::add;
use crate::basic::Pattern;
use crate::compare::ordered;
use crate::error::{ErrorKind, catch_any, raise};
use crate::expr::{Data, Expr};
use crate::functions::Hints;
use crate::functions::lambda::{call, expr as lambda_expr, lambda, variables};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::symbol::{dummy, symbol};

/// The attributes of a `ComplexRootOf`: an irreducible primitive polynomial
/// over ZZ (a `PurePoly`), and the root's place: the real roots come first,
/// in ascending order, then the pairs of complex ones.
///
/// Two are equal whatever the generators are called, as `PurePoly`s are.
#[derive(Clone, Debug)]
pub struct RootOf {
    pub poly: Poly,
    pub index: usize,
}

impl PartialEq for RootOf {
    fn eq(&self, o: &RootOf) -> bool {
        self.index == o.index && self.poly.rep == o.poly.rep
    }
}
impl Eq for RootOf {}
impl Hash for RootOf {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.poly.rep.hash(h);
        self.index.hash(h);
    }
}

/// The isolating intervals found so far, refined as far as something needed
/// them. SymPy's `clear_cache()` leaves these alone.
#[derive(Default)]
struct Cache {
    reals: HashMap<DMP, Vec<RealInterval>>,
    complexes: HashMap<DMP, Vec<ComplexInterval>>,
}

thread_local! {
    static CACHE: RefCell<Cache> = RefCell::default();
}

/// `CRootOf.clear_cache()`.
pub fn clear_cache() {
    CACHE.with_borrow_mut(|c| *c = Cache::default());
}

/// `p in _reals_cache`, whose keys are `PurePoly`s.
pub fn has_reals(p: &Poly) -> bool {
    p.pure && cached_reals(p).is_some()
}

fn cached_reals(p: &Poly) -> Option<Vec<RealInterval>> {
    CACHE.with_borrow(|c| c.reals.get(&p.rep).cloned())
}

fn cached_complexes(p: &Poly) -> Option<Vec<ComplexInterval>> {
    CACHE.with_borrow(|c| c.complexes.get(&p.rep).cloned())
}

/// The interval of one root.
#[derive(Clone, Debug)]
pub enum Interval {
    Real(RealInterval),
    Complex(ComplexInterval),
}

/// `PurePoly(p)`.
fn pure(p: &Poly) -> Poly {
    Poly {
        pure: true,
        ..p.clone()
    }
}

/// `_pure_factors(poly)`.
fn pure_factors(p: &Poly) -> Vec<(Poly, i64)> {
    let (_, factors) = p.factor_list();
    factors.iter().map(|(f, m)| (pure(f), *m)).collect()
}

/// `_imag_count_of_factor(f)`: the number of imaginary roots of an
/// irreducible polynomial.
pub fn imag_count_of_factor(f: &Poly) -> i64 {
    let terms = f.rep.terms(None);
    if terms.iter().any(|(m, _)| m[0] % 2 != 0) {
        return 0;
    }
    // update signs: I**i*j
    let k = f.dom();
    let even = terms.into_iter().map(|(m, c)| {
        let c = if m[0] % 4 == 2 { k.neg(&c) } else { c };
        (m, c)
    });
    let even = Poly::from_terms(even.collect(), k, &f.gens);
    even.count_roots(None, None)
}

/// A root's interval, the factor it belongs to and that factor's
/// multiplicity.
type Located<T> = (T, Poly, i64);

/// `_get_reals(factors, use_cache)`.
fn get_reals(factors: &[(Poly, i64)], use_cache: bool) -> Vec<Located<RealInterval>> {
    let mut reals = vec![];
    for (f, k) in factors {
        let part = cached_reals(f).filter(|_| use_cache).unwrap_or_else(|| {
            let v = iso::real_intervals(&f.rep.rep, f.dom(), &Isolate::default());
            CACHE.with_borrow_mut(|c| c.reals.insert(f.rep.clone(), v.clone()));
            v
        });
        reals.extend(part.into_iter().map(|r| (r, f.clone(), *k)));
    }
    reals_sorted(reals)
}

/// Adds each interval to its factor's list, in order.
fn collate<T: Clone>(located: &[Located<T>]) -> Vec<(DMP, Vec<T>)> {
    let mut out: Vec<(DMP, Vec<T>)> = vec![];
    for (r, f, _) in located {
        match out.iter_mut().find(|(g, _)| *g == f.rep) {
            Some((_, v)) => v.push(r.clone()),
            None => out.push((f.rep.clone(), vec![r.clone()])),
        }
    }
    out
}

/// `_reals_sorted(reals)`: makes the intervals disjoint and sorts them.
fn reals_sorted(mut reals: Vec<Located<RealInterval>>) -> Vec<Located<RealInterval>> {
    for i in 0..reals.len() {
        for j in i + 1..reals.len() {
            (reals[i].0, reals[j].0) = reals[i].0.refine_disjoint(&reals[j].0);
        }
    }
    reals.sort_by_cached_key(|r| r.0.a());
    CACHE.with_borrow_mut(|c| c.reals.extend(collate(&reals)));
    reals
}

/// `_get_complexes(factors, use_cache)`.
fn get_complexes(factors: &[(Poly, i64)], use_cache: bool) -> Vec<Located<ComplexInterval>> {
    let mut complexes = vec![];
    for f in ordered(factors.iter().map(|(f, _)| f.expr()).collect()) {
        let f = Poly::of(&f).expect("a PurePoly");
        let k = (factors.iter().find(|(g, _)| g == f))
            .expect("one of them")
            .1;
        let part = cached_complexes(f).filter(|_| use_cache);
        let part = part.unwrap_or_else(|| {
            let v = iso::dup_isolate_complex_roots_sqf(&f.rep.rep, f.dom(), None, None, None);
            CACHE.with_borrow_mut(|c| c.complexes.insert(f.rep.clone(), v.clone()));
            v
        });
        complexes.extend(part.into_iter().map(|r| (r, f.clone(), k)));
    }
    // (_complexes_sorted relies on the order this leaves them in)
    let complexes = refine_complexes(complexes);
    CACHE.with_borrow_mut(|c| c.complexes.extend(collate(&complexes)));
    complexes
}

/// `_refine_imaginary(complexes)`: refines until all but the imaginary
/// roots are off the imaginary axis.
fn refine_imaginary(complexes: Vec<Located<ComplexInterval>>) -> Vec<Located<ComplexInterval>> {
    let mut sifted: Vec<(Expr, Vec<Located<ComplexInterval>>)> = vec![];
    for c in complexes {
        let f = c.1.expr();
        match sifted.iter_mut().find(|(g, _)| *g == f) {
            Some((_, v)) => v.push(c),
            None => sifted.push((f, vec![c])),
        }
    }
    let mut complexes = vec![];
    for f in ordered(sifted.iter().map(|(f, _)| f.clone()).collect()) {
        let i = sifted.iter().position(|(g, _)| *g == f).expect("a key");
        let mut roots = std::mem::take(&mut sifted[i].1);
        let nimag = imag_count_of_factor(Poly::of(&f).expect("a PurePoly")) as usize;
        if nimag == 0 {
            // refine until xbounds are neg or pos
            for (u, _, _) in &mut roots {
                while !u.off_imaginary_axis() {
                    *u = u.refine();
                }
            }
        } else {
            // refine until all but nimag xbounds are neg or pos
            let mut potential: Vec<usize> = (0..roots.len()).collect();
            loop {
                potential.retain(|&i| {
                    let u = &mut roots[i].0;
                    if u.off_imaginary_axis() {
                        return false;
                    }
                    if !u.dx().is_zero() {
                        *u = u.refine();
                    }
                    true
                });
                if potential.len() == nimag {
                    break;
                }
            }
        }
        complexes.extend(roots);
    }
    complexes
}

/// `_refine_complexes(complexes)`: makes the rectangles disjoint, and clear
/// of both axes where the roots are.
fn refine_complexes(mut complexes: Vec<Located<ComplexInterval>>) -> Vec<Located<ComplexInterval>> {
    for i in 0..complexes.len() {
        for j in i + 1..complexes.len() {
            (complexes[i].0, complexes[j].0) = complexes[i].0.refine_disjoint(&complexes[j].0);
        }
    }
    let mut complexes = refine_imaginary(complexes);
    // make sure that all y bounds are off the real axis
    // and on the same side of the axis
    for (u, _, _) in &mut complexes {
        while !same_side(&u.as_tuple()) {
            *u = u.refine();
        }
    }
    complexes
}

/// `u.ay*u.by > 0`.
fn same_side(((_, ay), (_, by)): &(iso::Pair, iso::Pair)) -> bool {
    ay.signum() * by.signum() > 0
}

fn count_roots<T>(roots: &[Located<T>]) -> usize {
    roots.iter().map(|(_, _, k)| *k as usize).sum()
}

/// `_reals_index(reals, index)`: the factor that the root belongs to and its
/// place among that factor's roots of this kind.
fn local_index<T>(roots: &[Located<T>], index: usize) -> (Poly, usize) {
    let mut i = 0;
    for (j, (_, f, k)) in roots.iter().enumerate() {
        i += *k as usize;
        if index < i {
            let before = roots[..j].iter().filter(|(_, g, _)| g.rep == f.rep);
            return (f.clone(), before.count());
        }
    }
    unreachable!("the index is below the number of roots")
}

/// `_complexes_index(complexes, index)`.
fn complexes_index(complexes: &[Located<ComplexInterval>], index: usize) -> (Poly, usize) {
    let (f, i) = local_index(complexes, index);
    let reals = cached_reals(&f).expect("the real roots come first").len();
    (f, i + reals)
}

/// `_indexed_root(poly, index, lazy)`: the root as one of an irreducible
/// factor.
fn indexed_root(p: &Poly, index: usize, lazy: bool) -> (Poly, usize) {
    let factors = pure_factors(p);
    // If the given poly is already irreducible, then the index does not
    // need to be adjusted, and we can postpone the heavy lifting of
    // computing and refining isolating intervals until that is needed.
    if lazy && factors.len() == 1 && factors[0].1 == 1 {
        return (factors[0].0.clone(), index);
    }
    let reals = get_reals(&factors, true);
    let count = count_roots(&reals);
    if index < count {
        return local_index(&reals, index);
    }
    complexes_index(&get_complexes(&factors, true), index - count)
}

/// `_real_roots(poly)`.
fn located_reals(p: &Poly) -> Vec<(Poly, usize)> {
    let reals = get_reals(&pure_factors(p), true);
    (0..count_roots(&reals))
        .map(|i| local_index(&reals, i))
        .collect()
}

/// `_all_roots(poly, use_cache)`.
fn located_roots(p: &Poly, use_cache: bool) -> Vec<(Poly, usize)> {
    let factors = pure_factors(p);
    let reals = get_reals(&factors, use_cache);
    let mut roots: Vec<_> = (0..count_roots(&reals))
        .map(|i| local_index(&reals, i))
        .collect();
    let complexes = get_complexes(&factors, use_cache);
    roots.extend((0..count_roots(&complexes)).map(|i| complexes_index(&complexes, i)));
    roots
}

/// `_roots_trivial(poly, radicals)`.
fn roots_trivial(p: &Poly, radicals: bool) -> Option<Vec<Expr>> {
    let n = p.degree(0);
    if n == Some(1) {
        return Some(roots_linear(p));
    }
    if !radicals {
        return None;
    }
    if n == Some(2) {
        Some(roots_quadratic(p))
    } else if p.rep.terms(None).len() == 2 && p.tc().truthy() {
        Some(roots_binomial(p))
    } else {
        None
    }
}

/// `_postprocess_root(root, radicals)`.
fn postprocess_root((p, index): &(Poly, usize), radicals: bool) -> Expr {
    match roots_trivial(p, radicals) {
        Some(roots) => roots[*index].clone(),
        None => RootOf {
            poly: pure(p),
            index: *index,
        }
        .expr(),
    }
}

/// `_preprocess_roots(poly)`.
fn preprocess(p: &Poly) -> (Expr, Poly) {
    let p = if p.dom().is_exact() {
        p.clone()
    } else {
        p.to_exact()
    };
    let (coeff, p) = preprocess_roots(&p);
    if !matches!(p.dom(), Dom::ZZ) {
        raise(
            ErrorKind::NotImplementedError,
            format!(
                "sorted roots not supported over {}",
                super::domains::name(p.dom())
            ),
        );
    }
    (coeff, p)
}

/// The roots that `real_roots` and `all_roots` look for.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Which {
    Real,
    All,
}

/// `CRootOf._get_roots(method, poly, radicals)`: the roots with their
/// multiplicity, real ones first.
pub fn get_roots(which: Which, p: &Poly, radicals: bool) -> Vec<Expr> {
    if !p.is_univariate() {
        polynomial_error("only univariate polynomials are allowed");
    }
    // get rid of gen and it's free symbol
    let d = dummy(None, &[]);
    let mut p = p.replace(p.generator(), &d);
    // see what others are left and select x or a numbered x
    // that doesn't clash
    let free = p.free_symbols();
    let taken = |x: &str| free.iter().any(|a| a.to_string() == x);
    let names = std::iter::once("x".to_string()).chain((0..).map(|i| format!("x{i}")));
    let x = names.into_iter().find(|x| !taken(x)).expect("endless");
    p = p.replace(&d, &symbol(&x));
    if matches!(p.dom(), Dom::Alg(_) | Dom::ZZI | Dom::QQI) {
        return get_roots_alg(which, &p, radicals);
    }
    get_roots_qq(which, &p, radicals)
}

fn get_roots_qq(which: Which, p: &Poly, radicals: bool) -> Vec<Expr> {
    let (coeff, p) = preprocess(p);
    let roots = match which {
        Which::Real => located_reals(&p),
        Which::All => located_roots(&p, true),
    };
    roots
        .iter()
        .map(|r| &coeff * postprocess_root(r, radicals))
        .collect()
}

fn get_roots_alg(which: Which, p: &Poly, radicals: bool) -> Vec<Expr> {
    // Existing QQ code can find and sort the roots
    let roots = get_roots_qq(which, &p.per(p.rep.lift()), radicals);
    let mut subroots: HashMap<Expr, i64> = HashMap::default();
    for (f, m) in p.sqf_list(false).1 {
        let found = match which {
            Which::Real => f.which_real_roots(&roots),
            Which::All => f.which_all_roots(&roots),
        };
        subroots.extend(found.into_iter().map(|r| (r, m)));
    }
    let mut seen = HashSet::default();
    let mut flat = vec![];
    for r in roots {
        if let Some(m) = subroots.get(&r)
            && seen.insert(r.clone())
        {
            flat.extend(rsympy_num::limit::repeated(r, *m as usize));
        }
    }
    flat
}

/// The arguments of `rootof` after the polynomial.
#[derive(Clone, Copy, Debug)]
pub struct RootOfOptions {
    pub radicals: bool,
    pub expand: bool,
}

/// `CRootOf(f, x, index, radicals, expand)`; `x` is `None` to find the
/// generator.
pub fn rootof(f: &Expr, x: Option<&Expr>, index: &Expr, o: RootOfOptions) -> Expr {
    let Some(index) = index.as_int() else {
        raise(
            ErrorKind::ValueError,
            format!("expected an integer root index, got {index}"),
        );
    };
    let opt = Options {
        greedy: Some(false),
        expand: Some(o.expand),
        ..Options::with_gens(x.map_or(&[], std::slice::from_ref))
    };
    let mut p = pure(&Poly::from_basic(f, &opt));
    if !p.is_univariate() {
        polynomial_error("only univariate polynomials are allowed");
    }
    if !p.generator().is_Symbol() {
        // PurePoly(sin(x) + 1) == PurePoly(x + 1) but the roots of
        // x for each are not the same: issue 8617
        polynomial_error("generator must be a Symbol");
    }
    let degree = match p.degree(0) {
        Some(n) if n > 0 => n,
        _ => polynomial_error(format!("Cannot construct CRootOf object for {f}")),
    };
    let index = match index.as_i64() {
        Some(i) if -degree <= i && i < 0 => i + degree,
        Some(i) if 0 <= i && i < degree => i,
        _ => raise(
            ErrorKind::IndexError,
            format!(
                "root index out of [{}, {}] range, got {index}",
                -degree,
                degree - 1
            ),
        ),
    } as usize;
    if !p.dom().is_exact() {
        p = p.to_exact();
    }
    if let Some(roots) = roots_trivial(&p, o.radicals) {
        return roots[index].clone();
    }
    let (coeff, p) = preprocess_roots(&p);
    if !matches!(p.dom(), Dom::ZZ) {
        raise(
            ErrorKind::NotImplementedError,
            format!(
                "CRootOf is not supported over {}",
                super::domains::name(p.dom())
            ),
        );
    }
    coeff * postprocess_root(&indexed_root(&p, index, true), o.radicals)
}

impl RootOf {
    /// The object as an expression.
    pub fn expr(&self) -> Expr {
        let args = vec![self.poly.as_expr(), Expr::integer(self.index as i64)];
        Expr::make(C::ComplexRootOf, Data::Root(Arc::new(self.clone())), args)
    }

    /// The root an expression is.
    pub fn of(e: &Expr) -> Option<&RootOf> {
        match e.data() {
            Data::Root(r) => Some(r),
            _ => None,
        }
    }

    /// `ComplexRootOf(*args)`, for a node's own `args`.
    pub fn from_args(args: &[Expr]) -> Expr {
        let o = RootOfOptions {
            radicals: false,
            expand: true,
        };
        match args {
            [f, index] => rootof(f, None, index, o),
            [f, x, index] => rootof(f, Some(x), index, o),
            _ => raise(
                ErrorKind::TypeError,
                "ComplexRootOf takes from 2 to 3 arguments",
            ),
        }
    }

    /// `len(_reals_cache[self.poly])`, after `_ensure_reals_init`.
    fn reals(&self) -> Vec<RealInterval> {
        cached_reals(&self.poly).unwrap_or_else(|| {
            indexed_root(&self.poly, self.index, false);
            cached_reals(&self.poly).expect("just found")
        })
    }

    pub fn is_real(&self) -> bool {
        self.index < self.reals().len()
    }

    pub fn is_imaginary(&self) -> bool {
        match self.interval() {
            // all others are on one side or the other
            Interval::Complex(c) => !c.off_imaginary_axis(),
            Interval::Real(_) => false,
        }
    }

    /// `_reset()`.
    pub fn reset(&self) {
        located_roots(&self.poly, false);
    }

    /// `_get_interval()`.
    pub fn interval(&self) -> Interval {
        let reals = self.reals();
        if let Some(r) = reals.get(self.index) {
            return Interval::Real(r.clone());
        }
        let complexes = cached_complexes(&self.poly).unwrap_or_else(|| {
            indexed_root(&self.poly, self.index, false);
            cached_complexes(&self.poly).expect("just found")
        });
        Interval::Complex(complexes[self.index - reals.len()].clone())
    }

    /// `_set_interval(interval)`.
    fn set_interval(&self, interval: Interval) {
        let reals = self.reals().len();
        CACHE.with_borrow_mut(|c| {
            let rep = &self.poly.rep;
            match interval {
                Interval::Real(r) => {
                    c.reals.get_mut(rep).expect("known")[self.index] = r;
                }
                Interval::Complex(r) => {
                    c.complexes.get_mut(rep).expect("known")[self.index - reals] = r;
                }
            }
        });
    }

    /// `_eval_conjugate()`.
    pub fn conjugate(&self) -> Expr {
        let index = match self.interval() {
            Interval::Real(_) => return self.expr(),
            Interval::Complex(c) if c.conj => self.index + 1,
            Interval::Complex(_) => self.index - 1,
        };
        let e = self.expr();
        RootOf::from_args(&[e.arg(0).clone(), Expr::integer(index as i64)])
    }

    /// `_eval_evalf(prec)`.
    pub fn eval_evalf(&self, prec: i64) -> Expr {
        let r = self.eval_rational(None, prec_to_dps(prec));
        crate::evalf::evalf_prec(&r, prec)
    }

    /// `eval_rational(dx, dy, n)`: a rational approximation of the root, the
    /// distances of its parts below `dx` and `dy`, or relative to their size
    /// so that `n` digits are right.
    pub fn eval_rational(&self, size: Option<(Rational, Rational)>, n: i64) -> Expr {
        // 5 binary (or 2 decimal) digits are needed to ensure that
        // a given digit is correctly rounded
        let rtol = || {
            let ten = Rational::from_int(Int::from(10));
            ten.pow(-(n + 2)).expect("not zero")
        };
        let rtol = size.is_none().then(rtol);
        // (the size wanted at a center, whether `d` is small enough there)
        let want = |c: &Rational, fixed: &Rational| match &rtol {
            Some(t) => (c * t).abs(),
            None => fixed.clone(),
        };
        let done = |c: &Rational, d: &Rational| match &rtol {
            Some(t) => *d < (c * t).abs(),
            None => true,
        };
        let one = Rational::from_int(Int::ONE);
        let (dx, dy) = size.unwrap_or((one.clone(), one));
        match self.interval() {
            Interval::Real(mut r) => loop {
                r = r.refine_size(&want(&r.center(), &dx));
                let c = r.center();
                if done(&c, &r.dx()) {
                    self.set_interval(Interval::Real(r));
                    return Expr::from_rational(&c);
                }
            },
            Interval::Complex(mut r) => {
                let imaginary = !r.off_imaginary_axis();
                loop {
                    let (x, y) = r.center();
                    let dx = if imaginary { dx.clone() } else { want(&x, &dx) };
                    r = r.refine_size(&dx, &want(&y, &dy));
                    let (x, y) = r.center();
                    if done(&y, &r.dy()) && (imaginary || done(&x, &r.dx())) {
                        self.set_interval(Interval::Complex(r));
                        let im = Expr::from_rational(&y) * s::imaginary_unit();
                        return if imaginary {
                            im
                        } else {
                            Expr::from_rational(&x) + im
                        };
                    }
                }
            }
        }
    }

    /// The real and the imaginary part, each to within `size`.
    pub fn eval_rational_parts(&self, size: (Rational, Rational)) -> (Rational, Rational) {
        let of = |e: &Expr| e.as_rational();
        let zero = || Rational::from_int(Int::ZERO);
        let e = self.eval_rational(Some(size), 0);
        if let Some(r) = of(&e) {
            return (r, zero());
        }
        let i = s::imaginary_unit();
        let part = |e: &Expr| of(&(-(e * &i))).expect("a rational times I");
        match e.is_Add() {
            true => {
                let (re, im): (Vec<_>, Vec<_>) = e.args().iter().partition(|a| a.is_Rational());
                (
                    re.first().and_then(|a| of(a)).unwrap_or_else(zero),
                    part(im[0]),
                )
            }
            false => (zero(), part(&e)),
        }
    }

    /// `eval_approx(n)`: the root by the secant method, started from its
    /// interval.
    pub fn eval_approx(&self, n: i64) -> Expr {
        let prec = dps_to_prec(n);
        let root = ctx::workprec(prec, || pynum::attempt(|| self.find_root()));
        let root = root.unwrap_or_else(|e| crate::error::raise_ctx(e));
        let part = |x: N| crate::numbers::float_new(x.raw_mpf(), prec, false);
        part(root.re()) + s::imaginary_unit() * part(root.im())
    }

    /// `eval_approx(n, return_mpmath=True)`: the root as mpmath has it, an
    /// mpf or an mpc.
    pub fn eval_approx_mpmath(&self, n: i64) -> ctx::Value {
        let prec = dps_to_prec(n);
        let root = ctx::workprec(prec, || pynum::attempt(|| self.find_root().value()));
        root.unwrap_or_else(|e| crate::error::raise_ctx(e))
    }

    fn find_root(&self) -> N {
        // mpf(str(q))
        let mpf = |q: &Rational| pynum::nearest(q.numer(), q.denom());
        let mpc = |(x, y): &iso::Pair| mpf(x) + mpf(y) * pynum::j();
        let found = |f: &dyn Fn(&N) -> N, x0: &N, x1: &N| {
            use rsympy_mpf::ctx::CtxError;
            match pynum::attempt(|| rsympy_mpf::ctx_roots::findroot(f, x0, Some(x1))) {
                Ok(v) => Some(v),
                Err(CtxError::Mpf(MpfError::Value(_))) => None,
                Err(e) => pynum::raise(e),
            }
        };
        let terms = self.poly.rep.terms(None);
        // lambdify(g, expr), g perhaps times I
        let func = |x: &N, imaginary: bool| {
            let term = |(m, c): &(Vec<i64>, El)| {
                let El::Int(c) = c else {
                    unreachable!("over ZZ")
                };
                let mut c = c.clone();
                if imaginary && m[0] % 4 == 2 {
                    c = -c;
                }
                let p = match m[0] {
                    0 => return N::from(c),
                    1 => x.clone(),
                    k => x.pow(k),
                };
                if c == Int::ONE { p } else { N::from(c) * p }
            };
            terms.iter().map(term).reduce(|a, b| a + b).expect("not 0")
        };
        let (interval, root) = match self.interval() {
            Interval::Real(mut r) => loop {
                let (a, b) = (mpf(&r.a()), mpf(&r.b()));
                if a == b {
                    break (Interval::Real(r), a);
                }
                let x0 = mpf(&r.center());
                let x1 = &x0 + mpf(&r.dx()) / 4;
                match found(&|x| func(x, false), &x0, &x1) {
                    Some(root) if root.is_real() && a <= root && root <= b => {
                        break (Interval::Real(r), root);
                    }
                    _ => r = r.refine(),
                }
            },
            Interval::Complex(mut r) if !r.off_imaginary_axis() => loop {
                if terms.iter().any(|(m, _)| m[0] % 2 != 0) {
                    pynum::not_ported("eval_approx of an imaginary root of an odd polynomial");
                }
                let ((_, a), (_, b)) = r.as_tuple();
                let (a, b) = (mpf(&a), mpf(&b));
                if a == b {
                    break (Interval::Complex(r), a * pynum::j());
                }
                let x0 = mpf(&r.center().1);
                let x1 = &x0 + mpf(&r.dy()) / 4;
                match found(&|x| func(x, true), &x0, &x1) {
                    // (`not bool(root.imag) == self.is_real` is False here)
                    Some(root) if root.im().truthy() && a <= root && root <= b => {
                        break (Interval::Complex(r), root.re() * pynum::j());
                    }
                    _ => r = r.refine(),
                }
            },
            Interval::Complex(mut r) => loop {
                let (lo, hi) = r.as_tuple();
                if mpf(&lo.0) == mpf(&hi.0) && mpf(&lo.1) == mpf(&hi.1) {
                    break (Interval::Complex(r), mpc(&lo));
                }
                let x0 = mpc(&r.center());
                let x1 = &x0 + mpc(&(r.dx(), r.dy())) / 4;
                let within = |x: &N, a: &Rational, b: &Rational| mpf(a) <= *x && *x <= mpf(b);
                match found(&|x| func(x, false), &x0, &x1) {
                    Some(root)
                        if within(&root.re(), &lo.0, &hi.0) && within(&root.im(), &lo.1, &hi.1) =>
                    {
                        break (Interval::Complex(r), root);
                    }
                    _ => r = r.refine(),
                }
            },
        };
        self.set_interval(interval);
        root
    }
}

/// `_eval_is_eq(CRootOf, CRootOf)` and `_eval_is_eq(CRootOf, Basic)`.
pub fn eval_is_eq(lhs: &Expr, rhs: &Expr) -> Option<bool> {
    let root = RootOf::of(lhs).expect("a CRootOf");
    if RootOf::of(rhs).is_some() {
        return Some(lhs == rhs);
    }
    // CRootOf represents a Root, so if rhs is that root, it should set
    // the expression to zero *and* it should be in the interval of the
    // CRootOf instance. It must also be a number that agrees with the
    // is_real value of the CRootOf instance.
    if !rhs.is_number() {
        return None;
    }
    if !rhs.is_finite().unwrap_or(false) {
        return Some(false);
    }
    let z = root.poly.as_expr().subs(root.poly.generator(), rhs);
    // all roots will make z True but we don't know whether this is the
    // right root if z is True
    if z.is_zero() == Some(false) {
        return Some(false);
    }
    let kinds = |e: &Expr| (e.is_real(), e.is_imaginary());
    let o = kinds(rhs);
    if o.0.is_some() && o.1.is_some() && o != kinds(lhs) {
        return Some(false);
    }
    let (re, im) = rhs.as_real_imag();
    let q = |x: &Rational| Expr::from_rational(x);
    match root.interval() {
        Interval::Real(r) => {
            if im.truthy() {
                return Some(false);
            }
            let (a, b) = (q(&r.a()), q(&r.b()));
            Some(ops::le(&a, rhs).truthy() && ops::le(rhs, &b).truthy())
        }
        Interval::Complex(r) => {
            let ((x1, y1), (x2, y2)) = r.as_tuple();
            // is_le(r1, re) and is_le(re, r2) and is_le(i1, im) and is_le(im, i2)
            let tests = [
                (q(&x1), re.clone()),
                (re, q(&x2)),
                (q(&y1), im.clone()),
                (im, q(&y2)),
            ];
            for (a, b) in &tests {
                match crate::relational::is_le(a, b) {
                    Some(true) => (),
                    other => return other,
                }
            }
            Some(true)
        }
    }
}

// ---------------------------------------------------------------------------
// RootSum

/// The attributes of a `RootSum`: the sum of `fun` over the roots of an
/// irreducible polynomial. As for [`RootOf`], generators do not count in
/// comparisons, and neither does `auto`.
#[derive(Clone, Debug)]
pub struct RootSum {
    pub poly: Poly,
    pub fun: Expr,
    pub auto: bool,
}

impl PartialEq for RootSum {
    fn eq(&self, o: &RootSum) -> bool {
        self.poly.rep == o.poly.rep && self.fun == o.fun
    }
}
impl Eq for RootSum {}
impl Hash for RootSum {
    fn hash<H: Hasher>(&self, h: &mut H) {
        self.poly.rep.hash(h);
        self.fun.hash(h);
    }
}

/// `a == b` for unequal nodes with a `RootSum` in both: SymPy compares their
/// polynomials as `PurePoly`s, whatever domains these are over. (Their hashes
/// differ, so as keys and as terms of a sum they stay two.)
pub(crate) fn same_sums(a: &Expr, b: &Expr) -> bool {
    fn same(a: &Expr, b: &Expr) -> bool {
        if let (Some(x), Some(y)) = (RootSum::of(a), RootSum::of(b)) {
            return x.fun == y.fun && x.poly.py_eq(&y.poly.expr());
        }
        a == b
            || a.cls() == b.cls()
                && !a.args().is_empty()
                && a.args().len() == b.args().len()
                && a.args().iter().zip(b.args()).all(|(a, b)| same(a, b))
    }
    let has = |e: &Expr| e.has_cls(C::RootSum);
    a.cls() == b.cls() && a.args().len() == b.args().len() && has(a) && has(b) && same(a, b)
}

/// `RootSum(expr, func, x, auto, quadratic)`. `func` makes the `Lambda` to
/// sum from the generator; `None` sums the roots.
pub fn root_sum(
    e: &Expr,
    func: Option<&dyn Fn(&Expr) -> Expr>,
    x: Option<&Expr>,
    auto: bool,
    quadratic: bool,
) -> Expr {
    let opt = Options {
        greedy: Some(false),
        ..Options::with_gens(x.map_or(&[], std::slice::from_ref))
    };
    let p = pure(&Poly::from_basic(e, &opt));
    let (coeff, p) = preprocess_roots(&p);
    if !p.is_univariate() {
        raise(
            ErrorKind::MultivariatePolynomialError,
            "only univariate polynomials are allowed",
        );
    }
    let x = p.generator().clone();
    let func = match func {
        None => lambda(&x, &x),
        Some(f) => f(&x),
    };
    let (var, mut e) = parts(&func);
    if coeff != s::one() {
        e = e.subs(&var, &(coeff * &var));
    }
    let deg = Expr::integer(p.degree(0).unwrap_or(-1));
    let has = |e: &Expr| crate::basic::has(e, &[Pattern::Expr(var.clone())]);
    if !has(&e) {
        return deg * e;
    }
    let split = |e: &Expr| e.as_independent(&[Pattern::Expr(var.clone())], None);
    let (mut add_const, mut mul_const) = (s::zero(), s::one());
    if e.is_Add() {
        (add_const, e) = split(&e);
    }
    if e.is_Mul() {
        (mul_const, e) = split(&e);
    }
    let func = lambda(&var, &e);
    let rational = e.is_rational_function(std::slice::from_ref(&var)) == Some(true);
    let mut terms = vec![];
    for (p, k) in pure_factors(&p) {
        let term = match p.degree(0) {
            Some(1) => call(&func, &[roots_linear(&p)[0].clone()]),
            Some(2) if quadratic => (roots_quadratic(&p).into_iter())
                .map(|r| call(&func, &[r]))
                .fold(s::zero(), |a, b| a + b),
            _ if rational && auto => rational_case(&p, &func),
            _ => RootSum {
                poly: p,
                fun: func.clone(),
                auto,
            }
            .expr(),
        };
        terms.push(Expr::integer(k) * term);
    }
    mul_const * add(terms) + deg * add_const
}

/// `(func.variables[0], func.expr)`.
fn parts(func: &Expr) -> (Expr, Expr) {
    // (`Lambda(poly.gen, func(poly.gen))`, which works only for a class)
    if func.is_Function() && !func.is_cls(C::Lambda) && !func.is_cls(C::IdentityFunction) {
        raise(
            ErrorKind::TypeError,
            format!("'{}' object is not callable", func.class_name()),
        );
    }
    match &variables(func)[..] {
        [v] => (v.clone(), lambda_expr(func)),
        _ => raise(
            ErrorKind::ValueError,
            format!("expected a univariate function, got {func}"),
        ),
    }
}

/// `_rational_case(poly, func)`: a rational function of the roots, summed
/// over them, is one of the coefficients.
fn rational_case(p: &Poly, func: &Expr) -> Expr {
    let n = p.degree(0).expect("not constant");
    let roots: Vec<Expr> = (0..n).map(|i| symbol(&format!("r{i}"))).collect();
    let (var, e) = parts(func);
    let f = roots
        .iter()
        .map(|r| e.subs(&var, r))
        .fold(s::zero(), |a, b| a + b);
    let (num, den) = together(&f, false, true).as_numer_denom();
    let dom = super::domains::poly_ring(&Dom::QQ, &roots);
    // (the monomials and generators, the coefficients)
    let split = |e: &Expr| {
        let e = e.expand(true, &Hints::default());
        let opt = Options {
            domain: Some(dom.clone()),
            expand: Some(false),
            ..Options::default()
        };
        match catch_any(&[ErrorKind::GeneratorsNeeded], || {
            Poly::from_basic(&e, &opt)
        }) {
            Ok(p) => {
                let (monoms, coeffs): (Vec<_>, Vec<_>) = p.terms(None).into_iter().unzip();
                (Some((monoms, p.gens)), coeffs)
            }
            Err(_) => (None, vec![e]),
        }
    };
    let ((num, num_coeffs), (den, den_coeffs)) = (split(&num), split(&den));
    let all = [num_coeffs.clone(), den_coeffs].concat();
    let (coeffs, mapping) = polyfuncs::symmetrize(&all, &Options::default(), true, None);
    let formulas = polyfuncs::viete(p, Some(&roots));
    let values: Vec<(Expr, Expr)> = mapping
        .into_iter()
        .zip(formulas)
        .map(|((sym, _), (_, val))| (sym, val))
        .collect();
    let coeffs: Vec<Expr> = coeffs
        .iter()
        .map(|(c, _)| crate::exprtools::via::subs_list(c, &values))
        .collect();
    let (num_coeffs, den_coeffs) = coeffs.split_at(num_coeffs.len());
    let join = |shape: Option<(Vec<Vec<i64>>, Vec<Expr>)>, coeffs: &[Expr]| match shape {
        Some((monoms, gens)) => {
            let rep = monoms.into_iter().zip(coeffs.iter().cloned()).collect();
            Poly::from_rep(&rep, &Options::with_gens(&gens)).as_expr()
        }
        None => coeffs[0].clone(),
    };
    factor(&ops::div(&join(num, num_coeffs), &join(den, den_coeffs)))
}

impl RootSum {
    /// The object as an expression.
    pub fn expr(&self) -> Expr {
        let args = vec![
            self.poly.as_expr(),
            self.fun.clone(),
            self.poly.generator().clone(),
        ];
        Expr::make_commuting(C::RootSum, Data::RootSum(Arc::new(self.clone())), args)
    }

    /// The sum an expression is.
    pub fn of(e: &Expr) -> Option<&RootSum> {
        match e.data() {
            Data::RootSum(r) => Some(r),
            _ => None,
        }
    }

    /// `RootSum(*args)`, for a node's own `args`.
    pub fn from_args(args: &[Expr]) -> Expr {
        match args {
            [e, fun, x] => root_sum(e, Some(&|_| fun.clone()), Some(x), true, false),
            _ => raise(ErrorKind::TypeError, "RootSum takes from 1 to 5 arguments"),
        }
    }

    /// `RootSum.new(poly, func, auto)`.
    pub fn make(p: &Poly, func: Expr, auto: bool) -> Expr {
        let (var, e) = parts(&func);
        if !crate::basic::has(&e, &[Pattern::Expr(var.clone())]) {
            return e;
        }
        if auto && e.is_rational_function(&[var]) == Some(true) {
            return rational_case(p, &func);
        }
        RootSum {
            poly: p.clone(),
            fun: func,
            auto,
        }
        .expr()
    }

    /// `self.free_symbols`.
    pub fn free_symbols(&self) -> Vec<Expr> {
        let mut out = self.poly.free_symbols();
        for x in self.fun.free_symbols() {
            if !out.contains(&x) {
                out.push(x);
            }
        }
        out
    }

    fn sum(&self, roots: &[Expr]) -> Expr {
        add(roots
            .iter()
            .map(|r| call(&self.fun, std::slice::from_ref(r)))
            .collect())
    }

    /// `self.doit(roots=roots)`.
    pub fn doit(&self, roots: bool) -> Expr {
        if roots {
            let found = polyroots::roots(&self.poly.expr(), &[], &Default::default());
            let found = polyroots::multiple(&found);
            if found.len() as i64 >= self.poly.degree(0).unwrap_or(-1) {
                return self.sum(&found);
            }
        }
        self.expr()
    }

    /// `self._eval_evalf(prec)`.
    pub fn eval_evalf(&self, prec: i64) -> Expr {
        let kinds = [ErrorKind::DomainError, ErrorKind::PolynomialError];
        match catch_any(&kinds, || self.poly.nroots(prec_to_dps(prec), 50, true)) {
            Ok(roots) => self.sum(&roots),
            Err(_) => self.expr(),
        }
    }

    /// `self._eval_derivative(x)`.
    pub fn eval_derivative(&self, x: &Expr) -> Expr {
        let (var, e) = parts(&self.fun);
        let fun = lambda(&var, &e.diff(x));
        RootSum::make(&self.poly, fun, self.auto)
    }
}
