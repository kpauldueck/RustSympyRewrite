//! `sympy.series.gruntz`: the limit of a function by the algorithm of
//! Dominik Gruntz's thesis.
//!
//! [`mrv`] finds the most rapidly varying subexpressions of `e`,
//! [`rewrite`] writes `e` in terms of one of them, `w`, and
//! [`mrv_leadterm`] takes the leading term of the series in `w`;
//! [`limitinf`] repeats that until nothing depends on `x`.
//!
//! SymPy caches `sign`, `limitinf` and `mrv_leadterm`, without which the
//! recursion does the same work again and again; [`Cache`] is that cache.

use rsympy_num::HashMap;
use rsympy_num::InOrder;
use std::cell::{Cell, RefCell};
use std::rc::Rc;

use rsympy_num::Int;

use super::nested::{Nested, too_deep};
use crate::accumbounds;
use crate::basic::{Pattern, SubsArgs, subs};
use crate::error::{ErrorKind, SympyResult, catch, raise, reraise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{self, HintValue, Hints, exp, exponential::is_exp, log};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::powsimp::{powdenest, powsimp_deep_exp};
use crate::py::PyDict;
use crate::series::protocol;
use crate::symbol::{dummy, wild_with};

/// The results of the three functions SymPy decorates with `@cacheit`, by
/// their arguments `(e, x)`, and those of `Order.contains`.
#[derive(Default)]
struct Cache {
    sign: HashMap<(Expr, Expr), Sign>,
    limitinf: HashMap<(Expr, Expr), Expr>,
    mrv_leadterm: HashMap<(Expr, Expr), (Expr, Expr)>,
    contains: HashMap<(Expr, Expr), Option<bool>>,
}

/// How many results a map keeps (SymPy's `SYMPY_CACHE_SIZE`).
const CACHE_SIZE: usize = 1000;

thread_local! {
    static CACHE: RefCell<Cache> = RefCell::default();
}

/// Forgets the cached results (`clear_cache()`).
pub(crate) fn clear_cache() {
    CACHE.with(|c| *c.borrow_mut() = Cache::default());
}

/// `o.contains(e)`, which `f` works out.
pub(crate) fn cached_contains(
    o: &Expr,
    e: &Expr,
    f: impl FnOnce() -> Option<bool>,
) -> Option<bool> {
    cached(|c| &mut c.contains, o, e, f)
}

/// `f(e, x)` through one of the maps of [`Cache`]. The results depend on
/// the global parameters, so nothing is kept unless they are the defaults.
fn cached<T: Clone>(
    map: fn(&mut Cache) -> &mut HashMap<(Expr, Expr), T>,
    e: &Expr,
    x: &Expr,
    f: impl FnOnce() -> T,
) -> T {
    let f = || super::sequences::cacheit(f);
    if !crate::ctx::evaluate() || !crate::ctx::distribute() || crate::ctx::exp_is_pow() {
        return f();
    }
    let key = (e.clone(), x.clone());
    if let Some(v) = CACHE.with(|c| map(&mut c.borrow_mut()).get(&key).cloned()) {
        return v;
    }
    let v = f();
    CACHE.with(|c| {
        let mut c = c.borrow_mut();
        let known = map(&mut c);
        if known.len() >= CACHE_SIZE {
            known.clear();
        }
        known.insert(key, v.clone());
    });
    v
}

/// `e.exp` of an `exp(...)` or `E**(...)`.
fn exponent(e: &Expr) -> &Expr {
    e.args().last().expect("exp has an argument")
}

/// `{from: to}` for `xreplace`.
fn rule(from: &Expr, to: Expr) -> PyDict<Expr, Expr> {
    [(from.clone(), to)].into_iter().collect()
}

/// How fast two functions vary at infinity: the answer of [`compare`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Growth {
    Less,
    Same,
    Greater,
}

impl Growth {
    /// `"<"`, `"="` or `">"`.
    pub fn symbol(self) -> &'static str {
        match self {
            Growth::Less => "<",
            Growth::Same => "=",
            Growth::Greater => ">",
        }
    }
}

/// `compare(a, b, x)`: which of `a` and `b` varies faster for `x -> oo`.
pub fn compare(a: &Expr, b: &Expr, x: &Expr) -> Growth {
    // log(exp(...)) must always be simplified here for termination
    let (mut la, mut lb) = (log(a), log(b));
    if is_exp(a) {
        la = exponent(a).clone();
    }
    if is_exp(b) {
        lb = exponent(b).clone();
    }

    let c = limitinf(&ops::div(&la, &lb), x);
    if c == s::zero() {
        Growth::Less
    } else if c.is_infinite() == Some(true) {
        Growth::Greater
    } else {
        Growth::Same
    }
}

/// `SubsSet`: the mrv set as `(expression, dummy)` pairs, and `rewrites`,
/// which says how a dummy's expression is written with the other dummies.
#[derive(Clone, Debug, Default)]
pub struct SubsSet {
    pub vars: PyDict<Expr, Expr>,
    pub rewrites: PyDict<Expr, Expr>,
}

impl SubsSet {
    pub fn new() -> SubsSet {
        SubsSet::default()
    }

    pub fn is_empty(&self) -> bool {
        self.vars.is_empty()
    }

    /// The dict that it is, and `self.rewrites`.
    pub(crate) fn dicts(&self) -> [Obj; 2] {
        [&self.vars, &self.rewrites].map(|d| {
            let pair = |(k, v): (&Expr, &Expr)| (Obj::Expr(k.clone()), Obj::Expr(v.clone()));
            let pairs: Vec<_> = d.iter().map(pair).collect();
            Obj::Dict(Rc::new(RefCell::new(pairs.into())))
        })
    }

    /// `self[key]`: the dummy for `key`, a new one if it has none.
    pub fn var(&mut self, key: &Expr) -> Expr {
        self.vars
            .setdefault_with(key.clone(), || dummy(None, &[]))
            .clone()
    }

    /// `self.do_subs(e)`: puts the expressions back for their dummies.
    pub fn do_subs(&self, e: &Expr) -> Expr {
        let mut e = e.clone();
        for (expr, var) in self.vars.iter() {
            e = e.xreplace(&rule(var, expr.clone()));
        }
        e
    }

    /// `self.meets(s2)`: whether they share an expression.
    pub fn meets(&self, s2: &SubsSet) -> bool {
        s2.vars.keys().any(|k| self.vars.contains_key(k))
    }

    /// `self.union(s2, exps)`: both sets, and `exps` with the dummies of
    /// `s2` that `self` has under another name replaced.
    pub fn union(&self, s2: &SubsSet, exps: Option<&Expr>) -> (SubsSet, Option<Expr>) {
        let mut res = self.clone();
        let mut exps = exps.cloned();
        let mut tr: PyDict<Expr, Expr> = PyDict::new();
        for (expr, var) in s2.vars.iter() {
            if let Some(own) = self.vars.get(expr) {
                exps = exps.map(|e| {
                    if e.truthy() {
                        e.xreplace(&rule(var, own.clone()))
                    } else {
                        e
                    }
                });
                tr.insert(var.clone(), own.clone());
            } else {
                res.vars.insert(expr.clone(), var.clone());
            }
        }
        for (var, rewr) in s2.rewrites.iter() {
            res.rewrites.insert(var.clone(), rewr.xreplace(&tr));
        }
        (res, exps)
    }

    fn first(&self) -> &Expr {
        self.vars.keys().next().expect("not empty")
    }
}

/// `mrv(e, x)`: the most rapidly varying subexpressions of `e`, and `e`
/// written in terms of them.
pub fn mrv(e: &Expr, x: &Expr) -> (SubsSet, Expr) {
    let e = powsimp_deep_exp(e);
    if !e.has(x) {
        return (SubsSet::new(), e);
    }
    if e == *x {
        let mut s = SubsSet::new();
        let var = s.var(x);
        return (s, var);
    }
    if e.is_Mul() || e.is_Add() {
        // throw away x-independent terms
        let (i, d) = e.as_independent(&[Pattern::Expr(x.clone())], None);
        if d.cls() != e.cls() {
            let (s, expr) = mrv(&d, x);
            return (s, e.func(vec![i, expr]));
        }
        let (a, b) = crate::mul::as_two_terms(&d);
        let (s1, e1) = mrv(&a, x);
        let (s2, e2) = mrv(&b, x);
        return mrv_max1(&s1, &s2, &e.func(vec![i, e1, e2]), x);
    }
    if e.is_Pow() && !e.arg(0).is_cls(C::Exp1) {
        let mut e1 = s::one();
        let mut b1 = e;
        while b1.is_Pow() {
            e1 = ops::mul(&e1, b1.arg(1));
            b1 = b1.arg(0).clone();
        }
        if b1 == s::one() {
            return (SubsSet::new(), b1);
        }
        if e1.has(x) {
            return mrv(&exp(&ops::mul(&e1, &log(&b1))), x);
        }
        let (s, expr) = mrv(&b1, x);
        return (s, ops::pow(&expr, &e1));
    }
    if e.is_cls(C::Log) {
        let (s, expr) = mrv(e.arg(0), x);
        return (s, log(&expr));
    }
    if is_exp(&e) {
        // We know from the theory of this algorithm that exp(log(...)) may
        // always be simplified here, and doing so is vital for termination.
        let arg = exponent(&e);
        if arg.is_cls(C::Log) {
            return mrv(arg.arg(0), x);
        }
        // if a product has an infinite factor the result will be
        // infinite if there is no zero, otherwise NaN; here, we
        // consider the result infinite if any factor is infinite
        let li = limitinf(arg, x);
        if li.mul_args().iter().any(|f| f.is_infinite() == Some(true)) {
            let mut s1 = SubsSet::new();
            let e1 = s1.var(&e);
            let (s2, e2) = mrv(arg, x);
            let mut su = s1.union(&s2, None).0;
            let exp_e2 = exp(&e2);
            su.rewrites.insert(e1.clone(), exp_e2.clone());
            return mrv_max3((&s1, &e1), (&s2, &exp_e2), (&su, &e1), x);
        }
        let (s, expr) = mrv(arg, x);
        return (s, exp(&expr));
    }
    if e.is_a(Tag::AppliedUndef) {
        raise(
            ErrorKind::ValueError,
            "MRV set computation for UndefinedFunction is not allowed",
        );
    }
    if e.is_Function() {
        let l: Vec<(SubsSet, Expr)> = e.args().iter().map(|a| mrv(a, x)).collect();
        let mut sets = l.iter().filter(|(s, _)| !s.is_empty());
        let (Some((s, _)), None) = (sets.next(), sets.next()) else {
            // e.g. something like BesselJ(x, x)
            raise(
                ErrorKind::NotImplementedError,
                "MRV set computation for functions in several variables not implemented.",
            )
        };
        let args = l.iter().map(|(_, a)| a.clone()).collect();
        return (s.clone(), e.func(args));
    }
    if e.is_Derivative() {
        raise(
            ErrorKind::NotImplementedError,
            "MRV set computation for derivatives not implemented yet.",
        );
    }
    raise(
        ErrorKind::NotImplementedError,
        format!("Don't know how to calculate the mrv of '{e}'"),
    )
}

/// `mrv_max3(f, expsf, g, expsg, union, expsboth, x)`: the faster varying
/// of the sets `f` and `g`, or `union` if they are of the same class.
pub fn mrv_max3(
    (f, expsf): (&SubsSet, &Expr),
    (g, expsg): (&SubsSet, &Expr),
    (union, expsboth): (&SubsSet, &Expr),
    x: &Expr,
) -> (SubsSet, Expr) {
    if f.is_empty() {
        return (g.clone(), expsg.clone());
    }
    if g.is_empty() {
        return (f.clone(), expsf.clone());
    }
    if f.meets(g) {
        return (union.clone(), expsboth.clone());
    }
    match compare(f.first(), g.first(), x) {
        Growth::Greater => (f.clone(), expsf.clone()),
        Growth::Less => (g.clone(), expsg.clone()),
        Growth::Same => (union.clone(), expsboth.clone()),
    }
}

/// `mrv_max1(f, g, exps, x)`: [`mrv_max3`] of `f`, `g` and their union,
/// with `exps` rewritten to match.
pub fn mrv_max1(f: &SubsSet, g: &SubsSet, exps: &Expr, x: &Expr) -> (SubsSet, Expr) {
    let (u, b) = f.union(g, Some(exps));
    let b = b.expect("given an expression");
    mrv_max3((f, &g.do_subs(exps)), (g, &f.do_subs(exps)), (&u, &b), x)
}

/// What [`sign`] returns: mostly a Python `int`, but `sign(e)` for an `e`
/// that does not depend on `x` and has no known sign.
#[derive(Clone, Debug, PartialEq)]
pub enum Sign {
    Int(i64),
    Expr(Expr),
}

impl Sign {
    pub fn to_expr(&self) -> Expr {
        match self {
            Sign::Int(i) => Expr::integer(*i),
            Sign::Expr(e) => e.clone(),
        }
    }

    /// `self == i`.
    fn is(&self, i: i64) -> bool {
        match self {
            Sign::Int(j) => i == *j,
            Sign::Expr(e) => *e == Expr::integer(i),
        }
    }
}

/// `sign(e, x)`: the sign of `e(x)` for large `x`; 0 only if `e` is
/// constantly zero there.
pub fn sign(e: &Expr, x: &Expr) -> Sign {
    cached(|c| &mut c.sign, e, x, || sign_uncached(e, x))
}

fn sign_uncached(e: &Expr, x: &Expr) -> Sign {
    if e.is_positive() == Some(true) {
        return Sign::Int(1);
    }
    if e.is_negative() == Some(true) {
        return Sign::Int(-1);
    }
    if e.is_zero() == Some(true) {
        return Sign::Int(0);
    }

    if !e.has(x) {
        let e = crate::simplify::logcombine(e, false);
        return Sign::Expr(functions::sign(&e));
    }
    if e == x {
        return Sign::Int(1);
    }
    if e.is_Mul() {
        let (a, b) = crate::mul::as_two_terms(e);
        let sa = sign(&a, x);
        if sa.is(0) {
            return Sign::Int(0);
        }
        return match (sa, sign(&b, x)) {
            (Sign::Int(i), Sign::Int(j)) => Sign::Int(i * j),
            (sa, sb) => Sign::Expr(ops::mul(&sa.to_expr(), &sb.to_expr())),
        };
    }
    if is_exp(e) {
        return Sign::Int(1);
    }
    if e.is_Pow() {
        let s = sign(e.arg(0), x);
        if s.is(1) {
            return Sign::Int(1);
        }
        if e.arg(1).is_Integer() {
            return Sign::Expr(ops::pow(&s.to_expr(), e.arg(1)));
        }
    } else if e.is_cls(C::Log) && e.arg(0).is_positive() == Some(true) {
        return sign(&(e.arg(0) - 1), x);
    }

    // if all else fails, do it the hard way
    let (c0, _) = mrv_leadterm(e, x);
    sign(&c0, x)
}

/// `limitinf(e, x)`: the limit of `e(x)` for `x -> oo`.
pub fn limitinf(e: &Expr, x: &Expr) -> Expr {
    cached(|c| &mut c.limitinf, e, x, || limitinf_uncached(e, x))
}

fn limitinf_uncached(old: &Expr, x: &Expr) -> Expr {
    // rewrite e in terms of tractable functions only
    if !old.has(x) {
        return old.clone(); // e is a constant
    }
    let mut e = old.clone();
    let mut x = x.clone();
    if e.has_cls(C::Order) {
        e = protocol::remove_o(&e.expand(true, &Hints::default()));
    }
    let x_is_new = x.is_positive() != Some(true) || x.is_integer() == Some(true);
    if x_is_new {
        // We make sure that x.is_positive is True and x.is_integer is None
        // so we get all the correct mathematical behavior from the
        // expression. We need a fresh variable.
        let p = dummy(Some("p"), &[(Fact::Positive, true)]);
        e = e.subs(&x, &p);
        x = p;
    }
    let mut hints = Hints::default();
    hints.set("limitvar", HintValue::Expr(x.clone()));
    e = crate::rewrite::rewrite(&e, &[], "tractable", true, &hints);
    e = powdenest(&e);
    let (mut c0, e0) = if accumbounds::is_bounds(&e) {
        let lead = mrv_leadterm(e.arg(0), &x);
        if lead != mrv_leadterm(e.arg(1), &x) {
            raise(ErrorKind::NotImplementedError, "");
        }
        lead
    } else {
        mrv_leadterm(&e, &x)
    };
    let sig = sign(&e0, &x);
    if sig.is(1) {
        return s::zero(); // e0>0: lim f = 0
    }
    if sig.is(-1) {
        // e0<0: lim f = +-oo (the sign depends on the sign of c0)
        let i = s::imaginary_unit();
        let a = wild_with("a", vec![Pattern::Expr(i.clone())], vec![], &[]);
        if c0.match_(&ops::mul(&i, &a)).is_some() {
            return ops::mul(&c0, &s::infinity());
        }
        let sg = sign(&c0, &x);
        // the leading term shouldn't be 0:
        if sg.is(0) {
            raise(ErrorKind::ValueError, "Leading term should not be 0");
        }
        return ops::mul(&sg.to_expr(), &s::infinity());
    }
    if sig.is(0) {
        if c0 == *old {
            c0 = crate::polyhooks::cancel(&c0);
            if c0 == *old && !x_is_new {
                // the same question again, until Python gives up
                too_deep();
            }
        }
        return limitinf(&c0, &x); // e0=0: lim f = lim c0
    }
    raise(
        ErrorKind::ValueError,
        format!("{} could not be evaluated", sig.to_expr()),
    )
}

/// `moveup([e], x)[0]`: `x -> exp(x)`.
pub fn moveup(e: &Expr, x: &Expr) -> Expr {
    e.xreplace(&rule(x, exp(x)))
}

/// `moveup2(s, x)`: `x -> exp(x)` in a set.
pub fn moveup2(s: &SubsSet, x: &Expr) -> SubsSet {
    let up = rule(x, exp(x));
    SubsSet {
        vars: s
            .vars
            .iter()
            .map(|(expr, var)| (expr.xreplace(&up), var.clone()))
            .collect(),
        rewrites: s
            .rewrites
            .iter()
            .map(|(var, expr)| (var.clone(), expr.xreplace(&up)))
            .collect(),
    }
}

/// `try: f() except (NotImplementedError, PoleError, ValueError)`.
pub(crate) fn series_error<T>(f: impl FnOnce() -> T) -> Option<T> {
    let r: SympyResult<T> = catch(f);
    match r {
        Ok(v) => Some(v),
        Err(e)
            if [
                ErrorKind::NotImplementedError,
                ErrorKind::PoleError,
                ErrorKind::ValueError,
            ]
            .iter()
            .any(|k| e.kind.is_subclass_of(*k)) =>
        {
            None
        }
        Err(e) => reraise(e),
    }
}

/// `mrv_leadterm(e, x)`: `(c0, e0)`, the leading term `c0*w**e0` of `e` in
/// its most rapidly varying subexpression `w`.
pub fn mrv_leadterm(e: &Expr, x: &Expr) -> (Expr, Expr) {
    cached(
        |c| &mut c.mrv_leadterm,
        e,
        x,
        || mrv_leadterm_uncached(e, x),
    )
}

fn mrv_leadterm_uncached(e: &Expr, x: &Expr) -> (Expr, Expr) {
    if !e.has(x) {
        return (e.clone(), s::zero());
    }
    let (mut omega, mut exps) = mrv(e, x);
    if omega.is_empty() {
        // e really does not depend on x after simplification
        return (exps, s::zero());
    }
    if omega.vars.contains_key(x) {
        // move the whole omega up (exponentiate each term):
        omega = moveup2(&omega, x);
        exps = exps.xreplace(&rule(x, exp(x)));
        // NOTE: there is no need to move this down!
    }
    // The positive dummy, w, is used here so log(w*2) etc. will expand;
    // a unique dummy is needed in this algorithm
    //
    // For limits of complex functions, the algorithm would have to be
    // improved, or just find limits of Re and Im components separately.
    let w = dummy(Some("w"), &[(Fact::Positive, true)]);
    let (f, logw) = rewrite(&exps, &omega, x, &w);

    // Ensure expressions of the form exp(log(...)) don't get simplified
    // automatically in the previous steps.
    // see: https://github.com/sympy/sympy/issues/15323#issuecomment-478639399
    let f = crate::matching::replace_where(&f, &|f| f.is_Pow() && f.has(x), &|f| {
        exp(&ops::mul(&log(f.arg(0)), f.arg(1)))
    });

    let zero = s::zero();
    let leadterm = |f: &Expr| series_error(|| protocol::leadterm(f, &w, Some(&logw), &zero));
    let lt = leadterm(&f).unwrap_or_else(|| {
        let n0 = 1;
        let mut incr = 1;
        let series = loop {
            let series = protocol::eval_nseries_without_cdir(&f, &w, n0 + incr, Some(&logw));
            incr *= 2;
            if !series.is_Order() {
                break series;
            }
        };
        let series = protocol::remove_o(&series.expand(true, &Hints::default()));
        leadterm(&series).unwrap_or_else(|| {
            let lt = f.as_coeff_exponent(&w);
            if !lt.0.has(&w) {
                return lt;
            }
            let (base, ex) = f.as_base_exp();
            let base = base.as_coeff_exponent(&w);
            (ops::pow(&base.0, &ex), ops::mul(&base.1, &ex))
        })
    });
    (lt.0.subs(&log(&w), &logw), lt.1)
}

/// `build_expression_tree(Omega, rewrites)` and `Node.ht()`: for each
/// item of the mrv set, the height that sorts it before the items it is
/// rewritten with.
fn heights(omega: &[(Expr, Expr)], rewrites: &PyDict<Expr, Expr>) -> Vec<Int> {
    let before: Vec<Vec<usize>> = omega
        .iter()
        .map(|(_, v)| match rewrites.get(v) {
            Some(r) => (0..omega.len()).filter(|&j| r.has(&omega[j].1)).collect(),
            None => vec![],
        })
        .collect();
    fn height(i: usize, before: &[Vec<usize>], known: &mut [Option<Int>]) -> Int {
        if let Some(h) = &known[i] {
            return h.clone();
        }
        let h = before[i]
            .iter()
            .fold(Int::from(1), |h, &j| &h + &height(j, before, known));
        known[i] = Some(h.clone());
        h
    }
    let mut known = vec![None; omega.len()];
    (0..omega.len())
        .map(|i| height(i, &before, &mut known))
        .collect()
}

/// `rewrite(e, Omega, x, wsym)`: `e` in terms of `w`, and `log(w)`.
pub fn rewrite(e: &Expr, omega: &SubsSet, x: &Expr, wsym: &Expr) -> (Expr, Expr) {
    if omega.is_empty() {
        raise(ErrorKind::ValueError, "Length cannot be 0");
    }
    // all items in Omega must be exponentials
    if !omega.vars.keys().all(is_exp) {
        raise(ErrorKind::ValueError, "Value should be exp");
    }
    let rewrites = &omega.rewrites;
    let items: Vec<(Expr, Expr)> = omega
        .vars
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    let mut keyed: Vec<_> = heights(&items, rewrites).into_iter().zip(items).collect();
    // sort(key=ht, reverse=True) keeps the order of equal items
    keyed.in_order_by(|a, b| b.0.cmp(&a.0));
    let omega: Vec<(Expr, Expr)> = keyed.into_iter().map(|(_, item)| item).collect();

    // make sure we know the sign of each exp() term; after the loop,
    // g is going to be the "w" - the simplest one in the mrv set
    let mut sig = Sign::Int(0);
    for (g, _) in &omega {
        sig = sign(exponent(g), x);
        if sig.is(1) || sig.is(-1) {
            continue;
        }
        match &sig {
            Sign::Int(_) => raise(
                ErrorKind::AttributeError,
                "'int' object has no attribute 'has'",
            ),
            Sign::Expr(e) if e.has_cls(C::AccumulationBounds) => {}
            Sign::Expr(e) => raise(
                ErrorKind::NotImplementedError,
                format!("Result depends on the sign of {e}"),
            ),
        }
    }
    let g_exp = exponent(&omega.last().expect("not empty").0).clone();
    let mut wsym = wsym.clone();
    if sig.is(1) {
        wsym = ops::div(&s::one(), &wsym); // if g goes to oo, substitute 1/w
    }
    // O2 is a list, which results by rewriting each item in Omega using "w"
    let mut o2: Vec<(Expr, Expr)> = Vec::new();
    let mut lcm = Int::from(1);
    for (f, var) in &omega {
        let c = limitinf(&ops::div(exponent(f), &g_exp), x);
        if c.is_Rational() {
            lcm = lcm.lcm(&c.q());
        }
        let arg = match rewrites.get(var) {
            Some(r) if !is_exp(r) => raise(ErrorKind::ValueError, "Value should be exp"),
            Some(r) => r.arg(0).clone(),
            None => exponent(f).clone(),
        };
        let rest = exp(&ops::sub(&arg, &ops::mul(&c, &g_exp)));
        o2.push((var.clone(), ops::mul(&rest, &ops::pow(&wsym, &c))));
    }

    // Remember that Omega contains subexpressions of "e". So now we find
    // them in "e" and substitute them for our rewriting, stored in O2

    // the following powsimp is necessary to automatically combine
    // exponentials, so that the .xreplace() below succeeds:
    let mut f = powsimp_deep_exp(e);
    for (a, b) in o2 {
        f = f.xreplace(&rule(&a, b));
    }

    if omega.iter().any(|(_, var)| f.has(var)) {
        raise(ErrorKind::AssertionError, "");
    }

    // finally compute the logarithm of w (logw).
    let mut logw = g_exp;
    if sig.is(1) {
        logw = ops::neg(&logw); // log(w)->log(1/w)=-log(w)
    }

    // Some parts of SymPy have difficulty computing series expansions with
    // non-integral exponents. The following heuristic improves the situation:
    let exponent = Expr::integer(lcm);
    let power = ops::pow(&wsym, &exponent);
    f = subs(&f, SubsArgs::Unordered(vec![(wsym, power)]), false);
    logw = ops::div(&logw, &exponent);

    // bottom_up function is required for a specific case - when f is
    // -exp(p/(p + 1)) + exp(-p**2/(p + 1) + p). No current simplification
    // methods reduce this to 0 while not expanding polynomials.
    f = crate::traversal::bottom_up(
        &f,
        &|w| {
            if w.is_a(Tag::Expr) {
                normal(w)
            } else {
                w.clone()
            }
        },
        false,
    );
    (f, logw)
}

/// `e.normal()`: `e` as a fraction `a/b`.
pub fn normal(e: &Expr) -> Expr {
    let (n, d) = e.as_numer_denom();
    if d.is_cls(C::One) {
        n
    } else if d.is_Number() {
        crate::mul::unevaluated_mul(vec![n, ops::div(&s::one(), &d)])
    } else {
        ops::div(&n, &d)
    }
}

/// How many calls of [`gruntz`] may be open at once. Some limits, such as
/// that of `Ei(csc(x))` at infinity, ask for ever new limits; Python reaches
/// its recursion limit after about 40 of them.
const MAX_NESTED: usize = 40;

thread_local! {
    static OPEN: Cell<usize> = const { Cell::new(0) };
}

/// `gruntz(e, z, z0, dir)`: the limit of `e(z)` at `z0` by the Gruntz
/// algorithm, from the side `dir` (`"+"` or `"-"`) when `z0` is finite.
pub fn gruntz(e: &Expr, z: &Expr, z0: &Expr, dir: &str) -> Expr {
    if !z.is_symbol() {
        raise(
            ErrorKind::NotImplementedError,
            "Second argument must be a Symbol",
        );
    }

    // convert all limits to the limit z->oo; sign of z is handled in limitinf
    let times_i = |x: &Expr| ops::mul(&s::imaginary_unit(), x);
    let (oo, noo) = (s::infinity(), s::negative_infinity());
    let e0 = if *z0 == oo || *z0 == times_i(&oo) {
        e.clone()
    } else if *z0 == noo || *z0 == times_i(&noo) {
        e.subs(z, &ops::neg(z))
    } else {
        let step = ops::div(&s::one(), z);
        match dir {
            "-" => e.subs(z, &ops::sub(z0, &step)),
            "+" => e.subs(z, &ops::add(z0, &step)),
            _ => raise(ErrorKind::NotImplementedError, "dir must be '+' or '-'"),
        }
    };

    let r = {
        let _nested = Nested::enter(&OPEN, MAX_NESTED);
        limitinf(&e0, z)
    };

    // This is a bit of a heuristic for nice results... we always rewrite
    // tractable functions in terms of familiar intractable ones.
    // It might be nicer to rewrite the exactly to what they were initially,
    // but that would take some work to implement.
    r.rewrite("intractable")
}
