//! `sympy.integrals.heurisch`: Bronstein's "Poor Man's Integrator".
//!
//! The kernels of the integrand are a Python `set` in SymPy, and the order
//! it happens to have names the variables that stand for them. For a few
//! integrands (`sin(x)*cos(x)`) the antiderivative depends on it.
//! [`heurisch_with`] solves the problem with the kernels in `ordered`'s
//! order and in the reverse of it, and raises `NotPortedYet` when the two
//! answers differ.

use rsympy_num::HashSet;
use std::cell::RefCell;
use std::rc::Rc;
use std::sync::Arc;

use rsympy_num::Int;
use rsympy_poly::rings::PolyElem;
use rsympy_poly::{Dom, El, Order, PolyRing};

use crate::add::add;
use crate::basic::{Pattern, SubsArgs, has, has_free, subs};
use crate::compare::ordered;
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions::piecewise::piecewise;
use crate::functions::{Hints, call, log};
use crate::generated::ClassId as C;
use crate::logic::boolalg::{and, or};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::polys::Poly;
use crate::polys::constructor::construct_domain;
use crate::polys::domains::{
    convert_expr, generators, poly_as_expr, ring_from_expr_with, to_sympy, unwrap_all, wrap_all,
};
use crate::polys::options::Options;
use crate::polys::polyroots;
use crate::polys::polytools::{self, Method, cancel, generic_factor_list, pair_from_expr};
use crate::polys::solvers::{Row, Value, solve_lin_rows, solve_lin_sys};
use crate::py::PyDict;
use crate::relational::{equality, unequality};
use crate::simplify::constant::denoms;
use crate::symbol::{dummy, wild_with};
use crate::traversal::iterfreeargs;

use super::rationaltools::collect_i;

mod linear;
pub(crate) mod modular;
mod sparse;

/// Expressions that stand for others, in the order `subs` takes them.
pub type Mapping = Vec<(Expr, Expr)>;

/// The keyword arguments of `heurisch` and `heurisch_wrapper`.
#[derive(Clone)]
pub struct HeurischOptions {
    pub rewrite: bool,
    /// `None`: no suggestions; an empty list: try to figure out.
    pub hints: Option<Vec<Expr>>,
    pub mappings: Option<Vec<Mapping>>,
    pub retries: i64,
    pub degree_offset: i64,
    pub unnecessary_permutations: Option<Mapping>,
    /// `_try_heurisch=True`.
    pub try_heurisch: bool,
}

impl Default for HeurischOptions {
    fn default() -> Self {
        HeurischOptions {
            rewrite: false,
            hints: None,
            mappings: None,
            retries: 3,
            degree_offset: 0,
            unnecessary_permutations: None,
            try_heurisch: false,
        }
    }
}

fn insert(set: &mut Vec<Expr>, e: Expr) {
    if !set.contains(&e) {
        set.push(e);
    }
}

fn unite(set: &mut Vec<Expr>, more: Vec<Expr>) {
    for e in more {
        insert(set, e);
    }
}

fn is_free_of(e: &Expr, x: &Expr) -> bool {
    !has_free(e, &[Pattern::Expr(x.clone())])
}

/// `components(f, x)`: the kernels of `f` (a set; here without an order
/// that means anything).
pub fn components(f: &Expr, x: &Expr) -> Vec<Expr> {
    let mut result = Vec::new();
    if is_free_of(f, x) {
        return result;
    }
    if f.is_symbol() && f.is_commutative() == Some(true) {
        insert(&mut result, f.clone());
    } else if f.is_Function() || f.is_Derivative() {
        for g in f.args() {
            unite(&mut result, components(g, x));
        }
        insert(&mut result, f.clone());
    } else if f.is_Pow() {
        let (base, exp) = (f.arg(0), f.arg(1));
        unite(&mut result, components(base, x));
        if exp.is_Integer() {
        } else if exp.is_Rational() {
            let q = ops::div(&s::one(), &Expr::integer(exp.q()));
            insert(&mut result, crate::power::pow(base, &q));
        } else {
            unite(&mut result, components(exp, x));
            insert(&mut result, f.clone());
        }
    } else {
        for g in f.args() {
            unite(&mut result, components(g, x));
        }
    }
    result
}

thread_local! {
    /// `_symbols_cache`.
    static SYMBOLS: RefCell<PyDict<String, Vec<Expr>>> = RefCell::new(PyDict::new());
}

/// `_symbols(name, n)`: a vector of symbols local to this module.
pub fn module_symbols(name: &str, n: usize) -> Vec<Expr> {
    SYMBOLS.with_borrow_mut(|cache| {
        let known = cache.setdefault_with(name.to_string(), Vec::new);
        while known.len() < n {
            known.push(dummy(Some(&format!("{name}{}", known.len())), &[]));
        }
        known[..n].to_vec()
    })
}

/// `BesselTable().diffs(f, n, z)`: the derivatives of the Bessel functions
/// of orders n and n-1 in terms of each other.
pub fn bessel_diffs(f: C, n: &Expr, z: &Expr) -> Option<(Expr, Expr)> {
    if !in_bessel_table(f) {
        return None;
    }
    let (tn, tz) = (dummy(Some("n"), &[]), dummy(Some("z"), &[]));
    let below = ops::sub(&tn, &s::one());
    let f0 = call(f, vec![tn.clone(), tz.clone()]);
    let f1 = call(f, vec![below.clone(), tz.clone()]);
    let k = if matches!(f, C::Jn | C::Yn) {
        ops::add(&tn, &s::one())
    } else {
        tn.clone()
    };
    let lead = if f == C::Besselk {
        ops::neg(&f1)
    } else {
        f1.clone()
    };
    let diff0 = ops::sub(&lead, &ops::div(&ops::mul(&k, &f0), &tz));
    let second = ops::div(&ops::mul(&below, &f1), &tz);
    let diff1 = if f == C::Besseli {
        ops::add(&second, &f0)
    } else {
        ops::sub(&second, &f0)
    };
    let repl = vec![(tn, n.clone()), (tz, z.clone())];
    let at = |d: &Expr| subs(d, SubsArgs::Sequence(repl.clone()), false);
    Some((at(&diff0), at(&diff1)))
}

/// `BesselTable().has(f)`.
pub fn in_bessel_table(f: C) -> bool {
    matches!(
        f,
        C::Besselj | C::Bessely | C::Hankel1 | C::Hankel2 | C::Besseli | C::Besselk | C::Jn | C::Yn
    )
}

/// `DiffCache(x)`: derivatives by `x`, those of Bessel functions in terms
/// of two of them.
pub struct DiffCache {
    cache: PyDict<Expr, Expr>,
    x: Expr,
}

impl DiffCache {
    pub fn new(x: &Expr) -> DiffCache {
        DiffCache {
            cache: PyDict::new(),
            x: x.clone(),
        }
    }

    /// `get_diff(f)`.
    pub fn get_diff(&mut self, f: &Expr) -> Expr {
        if let Some(d) = self.cache.get(f) {
            return d.clone();
        }
        if !in_bessel_table(f.cls()) {
            let d = cancel(&f.diff(&self.x));
            self.cache.insert(f.clone(), d.clone());
            return d;
        }
        let (n, z) = (f.arg(0).clone(), f.arg(1).clone());
        let (d0, d1) = bessel_diffs(f.cls(), &n, &z).expect("in the table");
        let dz = self.get_diff(&z);
        let d = ops::mul(&d0, &dz);
        self.cache.insert(f.clone(), d.clone());
        let below = f.func(vec![ops::sub(&n, &s::one()), z]);
        self.cache.insert(below, ops::mul(&d1, &dz));
        self.cache.get(f).expect("just stored").clone()
    }
}

// ---------------------------------------------------------------------------
// heurisch_wrapper

/// `heurisch(f, x)` with its default options.
pub fn heurisch(f: &Expr, x: &Expr) -> Option<Expr> {
    heurisch_with(f, x, &HeurischOptions::default())
}

/// `heurisch_wrapper(f, x)` with its default options.
pub fn heurisch_wrapper(f: &Expr, x: &Expr) -> Option<Expr> {
    heurisch_wrapper_with(f, x, &HeurischOptions::default())
}

/// `solve(eqs, dict=True, exclude=(x,))`.
fn solve_without(eqs: &[Expr], x: &Expr) -> Vec<PyDict<Expr, Expr>> {
    let found = crate::solver_calls::solve_dicts_without(eqs, x);
    found.into_iter().map(|d| d.into_iter().collect()).collect()
}

/// `heurisch_wrapper(f, x, **options)`: `heurisch`, and a `Piecewise` where
/// a denominator of the result can be zero.
pub fn heurisch_wrapper_with(f: &Expr, x: &Expr, o: &HeurischOptions) -> Option<Expr> {
    if is_free_of(f, x) {
        return Some(ops::mul(f, x));
    }
    let res = heurisch_with(f, x, o)?;

    // We consider each denominator in the expression, and try to find cases
    // where one or more symbolic denominator might be zero. The conditions
    // for these cases are stored in the list slns.
    let solutions = |dens: Vec<Expr>| {
        let mut slns: Vec<PyDict<Expr, Expr>> = Vec::new();
        for d in dens {
            let found = catch_any(&[ErrorKind::NotImplementedError], || solve_without(&[d], x));
            slns.extend(found.unwrap_or_default());
        }
        slns
    };
    let mut slns: Vec<PyDict<Expr, Expr>> = Vec::new();
    for sln in solutions(ordered(denoms(&res))) {
        if !slns.iter().any(|t| same_dict(t, &sln)) {
            slns.push(sln);
        }
    }
    if slns.is_empty() {
        return Some(res);
    }
    // Remove the solutions corresponding to poles in the original expression.
    let slns0 = solutions(denoms(f));
    slns.retain(|t| !slns0.iter().any(|u| same_dict(t, u)));
    if slns.is_empty() {
        return Some(res);
    }
    if slns.len() > 1 {
        let eqs: Vec<Expr> = slns
            .iter()
            .flat_map(|d| d.iter().map(|(k, v)| equality(k, v)))
            .collect();
        let mut all = solve_without(&eqs, x);
        all.extend(slns);
        slns = all;
    }
    // For each case listed in the list slns, we reevaluate the integral.
    let mut pairs: Vec<(Expr, Expr)> = Vec::new();
    let mut generic = s::true_();
    for sub_dict in &slns {
        let items: Vec<(Expr, Expr)> = sub_dict
            .iter()
            .map(|(k, v)| (k.clone(), v.clone()))
            .collect();
        let at = subs(f, SubsArgs::Unordered(items.clone()), false);
        let expr = heurisch_with(&at, x, o);
        let cond = and(items.iter().map(|(k, v)| equality(k, v)).collect());
        generic = or(items.iter().map(|(k, v)| unequality(k, v)).collect());
        let expr = expr.unwrap_or_else(|| {
            super::engine::integrate_1(&at, x, &super::engine::IntegrateHints::default())
        });
        pairs.push((expr, cond));
    }
    // (heurisch(f, x, ...) once more, which is res)
    if let [(expr, _)] = pairs.as_slice() {
        // If there is one condition, put the generic case first. Otherwise,
        // doing so may lead to longer Piecewise formulas
        pairs = vec![(res, generic), (expr.clone(), s::true_())];
    } else {
        pairs.push((res, s::true_()));
    }
    Some(piecewise(pairs))
}

fn same_dict(a: &PyDict<Expr, Expr>, b: &PyDict<Expr, Expr>) -> bool {
    a.len() == b.len() && a.iter().all(|(k, v)| b.get(k) == Some(v))
}

// ---------------------------------------------------------------------------
// heurisch

/// The mappings still to try. The retries go on with the iterator of the
/// first call; a list the caller gave starts again each time.
#[derive(Clone)]
enum Mappings {
    Given(Rc<Vec<Mapping>>),
    Rest(Rc<RefCell<Permutations>>),
}

/// `_iter_mappings()`: `permutations(groups)`, each group in order.
struct Permutations {
    groups: Vec<Mapping>,
    next: Option<Vec<usize>>,
}

impl Iterator for Permutations {
    type Item = Mapping;

    fn next(&mut self) -> Option<Mapping> {
        let now = self.next.take()?;
        let out = now.iter().flat_map(|i| self.groups[*i].clone()).collect();
        // the next permutation in lexicographic order
        let mut p = now;
        if let Some(i) = (1..p.len()).rev().find(|i| p[i - 1] < p[*i]) {
            let j = (i..p.len()).rev().find(|j| p[*j] > p[i - 1]);
            p.swap(i - 1, j.expect("a greater one"));
            p[i..].reverse();
            self.next = Some(p);
        }
        Some(out)
    }
}

/// What the retries and the second try with `rewrite` pass on.
#[derive(Clone)]
struct Call {
    rewrite: bool,
    hints: Option<Vec<Expr>>,
    mappings: Option<Mappings>,
    retries: i64,
    degree_offset: i64,
    unnecessary: Option<Mapping>,
    try_heurisch: bool,
    /// Take the kernels in the reverse order.
    reversed: bool,
}

/// `heurisch(f, x, **options)`: an antiderivative, `None` if none is found.
pub fn heurisch_with(f: &Expr, x: &Expr, o: &HeurischOptions) -> Option<Expr> {
    // (all tries need the same derivatives)
    let mut dcache = DiffCache::new(x);
    let mut run = |reversed| {
        run(
            f,
            &mut dcache,
            Call {
                rewrite: o.rewrite,
                hints: o.hints.clone(),
                mappings: o.mappings.clone().map(|m| Mappings::Given(Rc::new(m))),
                retries: o.retries,
                degree_offset: o.degree_offset,
                unnecessary: o.unnecessary_permutations.clone(),
                try_heurisch: o.try_heurisch,
                reversed,
            },
        )
    };
    let (result, choice) = run(false);
    if choice && !crate::ctx::any_set_order() {
        let other = run(true).0;
        if other != result && super::set_order::take_reversed("heurisch") {
            return other;
        }
    }
    result
}

fn rewritables() -> [(Vec<Pattern>, &'static str); 2] {
    let classes = |v: [C; 3]| v.map(Pattern::Class).to_vec();
    [
        (classes([C::Sin, C::Cos, C::Cot]), "tan"),
        (classes([C::Sinh, C::Cosh, C::Coth]), "tanh"),
    ]
}

/// One call of `heurisch`: its result, and whether the order of the kernels
/// was used.
fn run(f: &Expr, dcache: &mut DiffCache, mut call: Call) -> (Option<Expr>, bool) {
    let x = &dcache.x.clone();
    // There are some functions that Heurisch cannot currently handle, so do
    // not even try.
    if !call.try_heurisch {
        let classes = [
            C::Abs,
            C::Re,
            C::Im,
            C::Sign,
            C::Heaviside,
            C::DiracDelta,
            C::Floor,
            C::Ceiling,
            C::Arg,
        ];
        if has(f, &classes.map(Pattern::Class)) {
            return (None, false);
        }
    }
    if is_free_of(f, x) {
        return (Some(ops::mul(f, x)), false);
    }
    let dep = [Pattern::Expr(x.clone())];
    let (indep, mut f) = if f.is_Add() {
        (s::one(), f.clone())
    } else {
        f.as_independent(&dep, None)
    };
    if call.rewrite {
        for (candidates, rule) in rewritables() {
            f = crate::rewrite::rewrite(&f, &candidates, rule, true, &Hints::default());
        }
    } else if !rewritables().iter().any(|(c, _)| has(&f, c)) {
        call.rewrite = true;
    }

    let mut terms = components(&f, x);
    if let Some(hints) = &call.hints {
        if hints.is_empty() {
            for g in terms.clone() {
                hint(&g, x, &mut terms, dcache);
            }
        } else {
            unite(&mut terms, hints.clone());
        }
    }
    for g in terms.clone() {
        let d = dcache.get_diff(&g);
        unite(&mut terms, components(&d, x));
    }
    let mut terms = ordered(terms);
    if call.reversed {
        terms.reverse();
    }
    let choice = terms.len() > 1;
    let v = module_symbols("x", terms.len());

    // sort mapping expressions from largest to smallest (last is always x)
    let tuple = |v: Vec<Expr>| Expr::make(C::Tuple, Data::None, v);
    let mut full: Mapping = ordered(
        terms
            .iter()
            .zip(&v)
            .map(|(t, v)| {
                let key = t.as_independent(&dep, None).1;
                tuple(vec![key, tuple(vec![t.clone(), v.clone()])])
            })
            .collect(),
    )
    .into_iter()
    .rev()
    .map(|t| (t.arg(1).arg(0).clone(), t.arg(1).arg(1).clone()))
    .collect();
    let rev_mapping: Mapping = full.iter().map(|(k, v)| (v.clone(), k.clone())).collect();

    let mappings = match call.mappings.take() {
        Some(m) => {
            call.unnecessary.get_or_insert_default();
            m
        }
        None => {
            // optimizing the number of permutations of mapping
            let last = full.pop();
            let Some(last) = last.filter(|(k, _)| k == x) else {
                raise(ErrorKind::AssertionError, "mapping[-1][0] == x")
            };
            call.unnecessary = Some(vec![last]);
            // permute types of objects
            let mut types: Vec<(Pattern, Vec<Expr>)> = Vec::new();
            for (e, v) in full {
                let class = Pattern::type_of(&e);
                let item = tuple(vec![e, v]);
                match types.iter_mut().find(|(c, _)| *c == class) {
                    Some((_, items)) => items.push(item),
                    None => types.push((class, vec![item])),
                }
            }
            let groups: Vec<Mapping> = types
                .into_iter()
                .map(|(_, items)| {
                    ordered(items)
                        .into_iter()
                        .map(|t| (t.arg(0).clone(), t.arg(1).clone()))
                        .collect()
                })
                .collect();
            let next = Some((0..groups.len()).collect());
            Mappings::Rest(Rc::new(RefCell::new(Permutations { groups, next })))
        }
    };
    let unnecessary = call.unnecessary.clone().unwrap_or_default();
    call.mappings = Some(mappings.clone());

    let gens = Options::with_gens(&v);
    let attempt = |mut mapping: Mapping, dcache: &mut DiffCache| {
        mapping.extend(unnecessary.iter().cloned());
        let substitute = |e: &Expr| subs(e, SubsArgs::Sequence(mapping.clone()), false);
        let diffs: Vec<Expr> = terms
            .iter()
            .map(|g| substitute(&dcache.get_diff(g)))
            .collect();
        let denoms: Vec<Expr> = diffs.iter().map(|g| g.as_numer_denom().1).collect();
        if !denoms.iter().all(|h| h.is_polynomial(&v) == Some(true))
            || substitute(&f).is_rational_function(&v) != Some(true)
        {
            return None;
        }
        let mut denoms = denoms.into_iter();
        let first = denoms.next().expect("a kernel");
        let denom = denoms.fold(first, |p, q| polytools::lcm(&p, &q, &gens).0.as_expr());
        Some((mapping, diffs, denom))
    };
    let found = match &mappings {
        Mappings::Given(list) => list.iter().find_map(|m| attempt(m.clone(), dcache)),
        Mappings::Rest(rest) => loop {
            // (the borrow ends before the attempt)
            let next = rest.borrow_mut().next();
            match next {
                None => break None,
                Some(m) => {
                    if let Some(found) = attempt(m, dcache) {
                        break Some(found);
                    }
                }
            }
        },
    };
    let Some((mapping, diffs, denom)) = found else {
        if call.rewrite {
            return (None, choice);
        }
        let (result, _) = run(
            &f,
            dcache,
            Call {
                rewrite: true,
                hints: call.hints.clone(),
                mappings: None,
                retries: 3,
                degree_offset: 0,
                unnecessary: call.unnecessary.clone(),
                try_heurisch: false,
                reversed: call.reversed,
            },
        );
        return (result.map(|r| ops::mul(&indep, &r)), true);
    };

    let substitute = |e: &Expr| subs(e, SubsArgs::Sequence(mapping.clone()), false);
    let problem = Problem {
        numers: diffs.iter().map(|g| cancel(&ops::mul(&denom, g))).collect(),
        denom,
        f: substitute(&f),
        v,
    };
    let mut special: PyDict<Expr, bool> = PyDict::new();
    for term in terms.iter().filter(|t| t.is_Function()) {
        let one = s::one();
        match term.cls() {
            C::Tan => {
                let t = substitute(term).powi(2);
                special.insert(ops::add(&one, &t), false);
            }
            C::Tanh => {
                let t = substitute(term);
                special.insert(ops::add(&one, &t), false);
                special.insert(ops::sub(&one, &t), false);
            }
            C::LambertW => {
                special.insert(substitute(term), true);
            }
            _ => {}
        }
    }
    let Some(solution) = problem.solve(&f, &special, call.degree_offset) else {
        return (None, choice);
    };
    if let Some(solution) = solution {
        let antideriv = subs(&solution, SubsArgs::Unordered(rev_mapping), false);
        let mut antideriv = cancel(&antideriv).expand(true, &Hints::default());
        if antideriv.is_Add() {
            antideriv = antideriv.as_independent(&dep, None).1;
        }
        return (Some(ops::mul(&indep, &antideriv)), choice);
    }
    if call.retries < 0 {
        return (None, choice);
    }
    call.retries -= 1;
    call.degree_offset = 0;
    call.try_heurisch = false;
    let (result, _) = run(&f, dcache, call);
    (result.map(|r| ops::mul(&indep, &r)), choice)
}

/// `m[w]` of a match.
fn at(m: &PyDict<Expr, Expr>, w: &Expr) -> Expr {
    m.get(w).expect("a wild of the pattern").clone()
}

/// The kernels that `hints=[]` adds for the kernel `g`.
fn hint(g: &Expr, x: &Expr, terms: &mut Vec<Expr>, dcache: &mut DiffCache) {
    let w = |name| wild_with(name, vec![Pattern::Expr(x.clone())], vec![], &[]);
    let (a, b, c) = (w("a"), w("b"), w("c"));
    let two = Expr::integer(2);
    let half = |e: &Expr| ops::div(e, &two);
    let sqrt = |e: &Expr| crate::functions::misc::sqrt(e, None);
    let neg = ops::neg;
    let inv = |e: &Expr| ops::div(&s::one(), e);
    let positive = |e: &Expr| e.is_positive() == Some(true);
    let negative = |e: &Expr| e.is_negative() == Some(true);
    let x2 = x.powi(2);
    if g.is_Function() {
        let arg = g.arg(0);
        if g.is_cls(C::Li) {
            if let Some(m) = arg.match_(&ops::mul(&a, &crate::power::pow(x, &b))) {
                let (a, b) = (&at(&m, &a), &at(&m, &b));
                // x*(li(u) - u**(-1/b)*Ei((b + 1)*log(u)/b)), u = a*x**b
                let u = ops::mul(a, &crate::power::pow(x, b));
                let ei = ops::div(&ops::mul(&ops::add(b, &s::one()), &log(&u)), b);
                let scale = crate::power::pow(&u, &ops::div(&s::negative_one(), b));
                let term = ops::sub(
                    &call(C::Li, vec![u]),
                    &ops::mul(&scale, &call(C::Ei, vec![ei])),
                );
                insert(terms, ops::mul(x, &term));
            }
        } else if g.is_cls(C::Exp) {
            if let Some(m) = arg.match_(&ops::mul(&a, &x2)) {
                let a = &at(&m, &a);
                insert(
                    terms,
                    if positive(a) {
                        call(C::Erfi, vec![ops::mul(&sqrt(a), x)])
                    } else {
                        // M[a].is_negative or unknown
                        call(C::Erf, vec![ops::mul(&sqrt(&neg(a)), x)])
                    },
                );
            }
            let quadratic = ops::add(&ops::add(&ops::mul(&a, &x2), &ops::mul(&b, x)), &c);
            if let Some(m) = arg.match_(&quadratic) {
                let (a, b, c) = (&at(&m, &a), &at(&m, &b), &at(&m, &c));
                if positive(a) || negative(a) {
                    let quarter_pi = ops::div(&s::pi(), &Expr::integer(4));
                    let scale = sqrt(&ops::mul(&quarter_pi, &neg(a)));
                    let shift = ops::div(&b.powi(2), &ops::mul(&Expr::integer(4), a));
                    let e = crate::functions::exp(&ops::sub(c, &shift));
                    let error = if positive(a) {
                        let r = sqrt(a);
                        let arg = ops::add(&ops::mul(&r, x), &ops::div(b, &ops::mul(&two, &r)));
                        call(C::Erfi, vec![arg])
                    } else {
                        let r = sqrt(&neg(a));
                        let arg = ops::sub(&ops::mul(&r, x), &ops::div(b, &ops::mul(&two, &r)));
                        call(C::Erf, vec![arg])
                    };
                    insert(terms, ops::mul(&ops::mul(&scale, &e), &error));
                }
            }
            if let Some(m) = arg.match_(&ops::mul(&a, &log(x).powi(2))) {
                let a = &at(&m, &a);
                if positive(a) {
                    let r = sqrt(a);
                    let arg = ops::add(&ops::mul(&r, &log(x)), &inv(&ops::mul(&two, &r)));
                    insert(terms, call(C::Erfi, vec![arg]));
                }
                if negative(a) {
                    let r = sqrt(&neg(a));
                    let arg = ops::sub(&ops::mul(&r, &log(x)), &inv(&ops::mul(&two, &r)));
                    insert(terms, call(C::Erf, vec![arg]));
                }
            }
        }
    } else if g.is_Pow() && g.arg(1).is_Rational() && g.arg(1).q() == 2 {
        let base = g.arg(0);
        if let Some(m) = base.match_(&ops::add(&ops::mul(&a, &x2), &b))
            && positive(&at(&m, &b))
        {
            let (a, b) = (&at(&m, &a), &at(&m, &b));
            if positive(a) {
                let r = sqrt(&ops::div(a, b));
                insert(terms, call(C::Asinh, vec![ops::mul(&r, x)]));
            } else if negative(a) {
                let r = sqrt(&ops::div(&neg(a), b));
                insert(terms, call(C::Asin, vec![ops::mul(&r, x)]));
            }
        }
        if let Some(m) = base.match_(&ops::sub(&ops::mul(&a, &x2), &b))
            && positive(&at(&m, &b))
        {
            let (a, b) = (&at(&m, &a), &at(&m, &b));
            let root = sqrt(&ops::sub(&ops::mul(a, &x2), b));
            if positive(a) {
                let r = sqrt(a);
                let inside = ops::add(
                    &ops::mul(&ops::mul(&two, &r), &root),
                    &ops::mul(&ops::mul(&two, a), x),
                );
                let big_f = ops::div(&log(&inside), &r);
                // hack: F.diff(x) doesn't automatically simplify to f
                dcache.cache.insert(big_f.clone(), inv(&root));
                insert(terms, big_f);
            } else if negative(a) {
                let r = sqrt(&neg(a));
                let angle = ops::div(&ops::mul(&r, x), &root);
                let scale = ops::mul(&half(&neg(b)), &r);
                insert(terms, ops::mul(&scale, &call(C::Atan, vec![angle])));
            }
        }
    }
}

fn as_poly(p: &Expr, y: &[Expr]) -> Option<Poly> {
    catch_any(&[ErrorKind::PolynomialError], || Poly::with_gens(p, y)).ok()
}

/// `p.as_poly(y)`, which the code goes on to use as a `Poly`.
fn poly_of(p: &Expr, y: &Expr) -> Poly {
    as_poly(p, std::slice::from_ref(y)).unwrap_or_else(|| {
        raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute",
        )
    })
}

/// `_exponent(g)`.
fn exponent(g: &Expr) -> i64 {
    if g.is_Pow() {
        let e = g.arg(1);
        if e.is_Rational() && !e.is_Integer() {
            let small = |i: rsympy_num::Int| {
                i.as_i64()
                    .filter(|i| i.abs() < 1 << 30)
                    .unwrap_or_else(|| not_ported("heurisch: a huge exponent"))
            };
            let (p, q) = (small(e.p()), small(e.q()));
            return if p > 0 { p + q - 1 } else { (p + q).abs() };
        }
        1
    } else if !g.is_Atom() && !g.args().is_empty() {
        g.args().iter().map(exponent).max().expect("args")
    } else {
        1
    }
}

/// `set(itermonomials(variables, max_degree))`.
fn monomials(variables: &[Expr], max_degree: i64) -> Vec<Expr> {
    if max_degree < 0 {
        raise(ErrorKind::ValueError, "max_degrees cannot be negative");
    }
    let mut out = vec![(s::one(), max_degree)];
    for x in variables {
        out = out
            .into_iter()
            .flat_map(|(m, left)| (0..=left).map(move |k| (ops::mul(&m, &x.powi(k)), left - k)))
            .collect();
        if out.len() > 100_000 {
            not_ported("heurisch with this many monomials");
        }
    }
    out.into_iter().map(|(m, _)| m).collect()
}

/// Variables, a degree, and their monomials in order.
type Monomials = (Vec<Expr>, i64, Vec<Expr>);

/// How many lists of monomials are kept, and how long they may be.
const MAX_LISTS: usize = 16;
const MAX_LISTED: usize = 2_000;

thread_local! {
    /// The last lists: the variables are always the same symbols, in the
    /// order that is tried, which makes no difference here.
    static MONOMIALS: RefCell<Vec<Monomials>> = const { RefCell::new(Vec::new()) };
}

/// `ordered(itermonomials(variables, max_degree))`.
fn ordered_monomials(variables: &[Expr], max_degree: i64) -> Vec<Expr> {
    let known = MONOMIALS.with_borrow(|lists| {
        let same =
            |v: &[Expr]| v.len() == variables.len() && v.iter().all(|x| variables.contains(x));
        let list = lists.iter().find(|(v, d, _)| *d == max_degree && same(v));
        list.map(|(_, _, monoms)| monoms.clone())
    });
    known.unwrap_or_else(|| {
        let monoms = ordered(monomials(variables, max_degree));
        if monoms.len() <= MAX_LISTED {
            MONOMIALS.with_borrow_mut(|lists| {
                if lists.len() >= MAX_LISTS {
                    lists.remove(0);
                }
                lists.push((variables.to_vec(), max_degree, monoms.clone()));
            });
        }
        monoms
    })
}

/// The rational part of the antiderivative that is tried.
struct Head {
    monoms: Vec<Expr>,
    denom: Expr,
}

impl Head {
    /// `sum(coeffs[i]*monoms[i])/denom`.
    fn with(&self, coeffs: &[Expr]) -> Expr {
        let terms = coeffs.iter().zip(&self.monoms);
        let terms = terms.filter(|(c, _)| !c.is_cls(C::Zero));
        ops::div(
            &add(terms.map(|(c, m)| ops::mul(c, m)).collect()),
            &self.denom,
        )
    }
}

/// The integration problem in the variables `v` that stand for the kernels:
/// the integrand, and the derivation `sum(numers[i]*d/dv[i])/denom`.
struct Problem {
    v: Vec<Expr>,
    f: Expr,
    numers: Vec<Expr>,
    denom: Expr,
}

impl Problem {
    /// `_derivation(h)`.
    fn derivation(&self, h: &Expr) -> Expr {
        let terms = self.numers.iter().zip(&self.v);
        add(terms.map(|(d, v)| ops::mul(d, &h.diff(v))).collect())
    }

    /// `_deflation(p)`.
    fn deflation(&self, p: &Expr) -> Expr {
        for y in &self.v {
            if !p.has(y) {
                continue;
            }
            if !self.derivation(p).is_cls(C::Zero) {
                let (c, q) = poly_of(p, y).primitive();
                let g = polytools::gcd_expr(&q.expr(), &q.diff(&[]).into_expr());
                return ops::mul(&self.deflation(&c), &g);
            }
        }
        p.clone()
    }

    /// `_splitter(p)`.
    fn splitter(&self, p: &Expr) -> (Expr, Expr) {
        for y in &self.v {
            if !p.has(y) {
                continue;
            }
            if !self.derivation(y).is_cls(C::Zero) {
                let (c, q) = poly_of(p, y).primitive();
                let q = q.as_expr();
                let opt = Options::with_gens(std::slice::from_ref(y));
                let gcd = |a: &Expr, b: &Expr| polytools::gcd(a, b, &opt).0.as_expr();
                let h = gcd(&q, &self.derivation(&q));
                let s = match pair_from_expr(&h, &gcd(&q, &q.diff(y)), &opt) {
                    Ok((f, g, opt)) => f.quo(&g, opt.auto()).as_expr(),
                    Err(e) => e.computation_failed("quo"),
                };
                let c_split = self.splitter(&c);
                if poly_of(&s, y).degree(0) == Some(0) {
                    return (c_split.0, ops::mul(&q, &c_split.1));
                }
                let q_split = self.splitter(&cancel(&ops::div(&q, &s)));
                return (
                    ops::mul(&ops::mul(&c_split.0, &q_split.0), &s),
                    ops::mul(&c_split.1, &q_split.1),
                );
            }
        }
        (s::one(), p.clone())
    }

    /// The rest of `heurisch`: the antiderivative in the variables, `None`
    /// inside if there is none of the form tried, `None` if the parts are no
    /// polynomials.
    fn solve(
        &self,
        f: &Expr,
        special: &PyDict<Expr, bool>,
        degree_offset: i64,
    ) -> Option<Option<Expr>> {
        let v = &self.v;
        let (p, q) = self.f.as_numer_denom();
        let u_split = self.splitter(&self.denom);
        let v_split = self.splitter(&q);
        let mut polys = Vec::new();
        for e in [&v_split.0, &v_split.1, &u_split.0]
            .into_iter()
            .chain(special.keys())
        {
            insert(&mut polys, e.clone());
        }
        let s = special
            .iter()
            .filter(|(_, v)| **v)
            .map(|(k, _)| k.clone())
            .collect();
        let s = ops::mul(&u_split.0, &mul(s));
        // (all three are made before the test for None)
        let polified = [&s, &p, &q].map(|p| as_poly(p, v));
        let [Some(a), Some(b), Some(c)] = polified else {
            return None;
        };
        let [a, b, c] = [a, b, c].map(|p| p.rep.total_degree());
        let poly_denom = ops::mul(&ops::mul(&s, &v_split.0), &self.deflation(&v_split.1));

        let (a, b) = (exponent(f), a + b.max(c));
        let degree = if a > 1 && b > 1 { a + b - 1 } else { a + b };
        let monoms = ordered_monomials(v, degree + degree_offset);
        let mut poly_coeffs = module_symbols("A", monoms.len());
        let head = Head {
            monoms,
            denom: poly_denom,
        };

        let mut reducibles = Vec::new();
        for poly in ordered(polys) {
            let found = generic_factor_list(&poly, &Options::with_gens(v), Method::Factor);
            insert(&mut reducibles, found.coeff);
            unite(
                &mut reducibles,
                found.numer.iter().map(|(f, _)| f.as_expr()).collect(),
            );
        }

        let more_free = self.f.free_symbols().iter().any(|x| !v.contains(x));
        if !more_free {
            // all free generators are identified in V
            let irreducibles = reducibles.clone();
            let solution = self.integrate(irreducibles, &mut poly_coeffs, &head);
            if solution.is_some() {
                return Some(solution);
            }
        }
        let mut irreducibles = Vec::new();
        for poly in ordered(reducibles) {
            let mut z: Vec<Expr> = Vec::new();
            unite(
                &mut z,
                iterfreeargs(&poly).filter(|e| v.contains(e)).collect(),
            );
            if let Some(z) = ordered(z).first() {
                let f = Poly::with_gens(&poly, std::slice::from_ref(z));
                unite(
                    &mut irreducibles,
                    polyroots::root_factors(&f, None)
                        .iter()
                        .map(Poly::as_expr)
                        .collect(),
                );
            }
        }
        Some(self.integrate(irreducibles, &mut poly_coeffs, &head))
    }

    /// `_integrate(field)` from the irreducibles on.
    fn integrate(
        &self,
        mut irreducibles: Vec<Expr>,
        poly_coeffs: &mut Vec<Expr>,
        head: &Head,
    ) -> Option<Expr> {
        let i = s::imaginary_unit();
        let mut atans: Vec<Expr> = Vec::new();
        let mut pairs: Vec<(Expr, Expr)> = Vec::new();
        for poly in ordered(irreducibles.clone()) {
            let m = collect_i(&poly);
            let part = |k: &Expr| m.get(k).cloned().unwrap_or_else(s::zero);
            let y = part(&i);
            if y.truthy() {
                let x = part(&s::one());
                if x.has(&i) || y.has(&i) {
                    continue; // nontrivial x + I*y
                }
                if !pairs.contains(&(x.clone(), y.clone())) {
                    pairs.push((x, y));
                }
                irreducibles.retain(|p| *p != poly);
            }
        }
        // (the order in which SymPy pops these from a set does not matter)
        while let Some((x, mut y)) = pairs.pop() {
            let conjugate = (x.clone(), ops::neg(&y));
            if let Some(at) = pairs.iter().position(|p| *p == conjugate) {
                pairs.remove(at);
                // Choosing b with no minus sign
                if y.could_extract_minus_sign() {
                    y = ops::neg(&y);
                }
                let norm = ops::add(&ops::mul(&x, &x), &ops::mul(&y, &y));
                insert(&mut irreducibles, norm);
                insert(&mut atans, call(C::Atan, vec![ops::div(&x, &y)]));
            } else {
                insert(&mut irreducibles, ops::add(&x, &ops::mul(&i, &y)));
            }
        }

        let v: Vec<Pattern> = self.v.iter().cloned().map(Pattern::Expr).collect();
        let b = module_symbols("B", irreducibles.len());
        let c = module_symbols("C", atans.len());
        // Note: the ordering matters here
        let mut logs = Vec::new();
        for (poly, b) in ordered(irreducibles).iter().zip(&b).rev() {
            if has(poly, &v) {
                poly_coeffs.push(b.clone());
                logs.push(poly.clone());
            }
        }
        let mut angles = Vec::new();
        for (poly, c) in ordered(atans).iter().zip(&c).rev() {
            if has(poly, &v) {
                poly_coeffs.push(c.clone());
                angles.push(poly.clone());
            }
        }
        let candidate = |coeffs: &[Expr]| {
            let (first, rest) = coeffs.split_at(head.monoms.len());
            // (those of an earlier call are not in use)
            let rest = &rest[rest.len() - logs.len() - angles.len()..];
            let (b, c) = rest.split_at(logs.len());
            let logs = b.iter().zip(&logs).map(|(b, p)| ops::mul(b, &log(p)));
            let atans = c.iter().zip(&angles).map(|(c, a)| ops::mul(c, a));
            let head = ops::add(&head.with(first), &add(logs.collect()));
            ops::add(&head, &add(atans.collect()))
        };

        // (a function of a variable in a derivative stays in the numerator,
        // where `find_non_syms` refuses it below)
        let syms: HashSet<Expr> = self.v.iter().cloned().collect();
        let lost = self.v.iter().zip(&self.numers).any(|(v, n)| {
            !find_non_syms(n, &syms, &mut Vec::new()) && head.monoms.iter().any(|m| m.has(v))
        });
        if lost {
            return None;
        }

        let tangents: Vec<Expr> = angles.iter().map(|a| a.arg(0).clone()).collect();
        if angles.iter().all(|a| a.is_cls(C::Atan))
            && let Some(d) = linear::Derivation::new(&self.v, &self.numers, &self.denom)
            && let Some(found) = linear::solve(
                &d,
                &linear::Candidate {
                    monoms: &head.monoms,
                    denom: &head.denom,
                    logs: &logs,
                    atans: &tangents,
                },
                &self.f,
            )
        {
            return Some(candidate(&found?));
        }
        if angles.iter().all(|a| a.is_cls(C::Atan))
            && modular::unsolvable(&modular::System {
                v: &self.v,
                f: &self.f,
                numers: &self.numers,
                denom: &self.denom,
                monoms: &head.monoms,
                head: &head.denom,
                logs: &logs,
                atans: &tangents,
            })
        {
            return None;
        }

        let candidate = candidate(poly_coeffs);
        let h = ops::sub(
            &self.f,
            &ops::div(&self.derivation(&candidate), &self.denom),
        );
        let raw_numer = h.as_numer_denom().0;

        // Rewrite raw_numer as a polynomial in K[coeffs][V] where K is a
        // field that we have to determine.
        let mut syms = poly_coeffs.clone();
        syms.extend(self.v.iter().cloned());
        let syms: HashSet<Expr> = syms.into_iter().collect();
        let mut non_syms = Vec::new();
        if !find_non_syms(&raw_numer, &syms, &mut non_syms) {
            return None;
        }
        let field = Options {
            field: Some(true),
            ..Options::default()
        };
        let (ground, _) = construct_domain(&non_syms, &field);
        let coeff_ring = PolyRing::new(wrap_all(poly_coeffs), ground, Order::Lex);
        let solution = match Linear::equations(&raw_numer, &self.v, &coeff_ring) {
            Some(rows) => solve_lin_rows(rows, &coeff_ring)?,
            None => self.solve_numerator(&raw_numer, &coeff_ring)?,
        };
        let solution = solution_exprs(&coeff_ring, solution);
        let zeros = poly_coeffs.iter().map(|c| (c.clone(), s::zero()));
        Some(candidate.xreplace(&solution).xreplace(&zeros.collect()))
    }

    /// Solves for the coefficients that make every term of `raw_numer` zero.
    fn solve_numerator(
        &self,
        raw_numer: &Expr,
        coeff_ring: &Arc<PolyRing>,
    ) -> Option<Vec<(usize, Value)>> {
        let ring = PolyRing::new(wrap_all(&self.v), Dom::Poly(coeff_ring.clone()), Order::Lex);
        let numer = catch_any(&[ErrorKind::ValueError], || {
            CoeffRebuild::new(&ring, coeff_ring).rebuild(raw_numer)
        })
        .unwrap_or_else(|_| raise(ErrorKind::PolynomialError, ""));
        let eqs: Vec<_> = numer
            .terms(None)
            .into_iter()
            .map(|(_, c)| c.as_poly().clone())
            .collect();
        solve_lin_sys(&eqs, coeff_ring)
    }
}

/// The dict that `solve_lin_sys(eqs, ring, _raw=False)` makes of its
/// solution.
fn solution_exprs(ring: &Arc<PolyRing>, found: Vec<(usize, Value)>) -> PyDict<Expr, Expr> {
    let mut out = PyDict::new();
    for (i, v) in found {
        let k = poly_as_expr(&ring.gen_at(i), None);
        let v = match v {
            Value::Ground(c) => to_sympy(&ring.domain, &c),
            Value::Poly(p) => to_sympy(&Dom::Poly(ring.clone()), &El::Poly(Box::new(p))),
        };
        // Remove 1.0x
        if k.is_Mul() {
            let (c, k) = k.as_coeff_Mul(false);
            out.insert(k, ops::div(&v, &c));
        } else {
            out.insert(k, v);
        }
    }
    out
}

/// A polynomial in the variables whose coefficients are linear in the
/// unknown ones: these by number, and the constant part behind the last.
type LinearPoly = PyDict<Vec<i64>, Row>;

/// The numerator as a polynomial in the variables with the equations for
/// the unknown coefficients as its coefficients. They are linear, and there
/// are hundreds of unknowns: what [`CoeffRebuild`] does with polynomials in
/// all of them, a sum by number does at once.
struct Linear<'a> {
    unknowns: PyDict<Expr, usize>,
    /// The number of unknowns, and so the place of the constant part. (The
    /// second try lists some symbols twice, of which only the last counts.)
    n: usize,
    variables: &'a [Expr],
    ground: &'a Dom,
    constants: PyDict<Expr, El>,
}

impl Linear<'_> {
    /// The rows for [`solve_lin_rows`]; `None` where it is not that simple.
    fn equations(e: &Expr, variables: &[Expr], coeffs: &PolyRing) -> Option<Vec<Row>> {
        let ground = &coeffs.domain;
        // (sums of floats depend on their order)
        if matches!(ground, Dom::RR(_) | Dom::CC(_)) || ground.is_ex() {
            return None;
        }
        let mut linear = Linear {
            unknowns: generators(coeffs),
            n: coeffs.ngens(),
            variables,
            ground,
            constants: PyDict::new(),
        };
        let all = linear.of(e)?;
        let n = coeffs.ngens();
        let rows = all.iter().map(|(_, row)| {
            let mut row = row.clone();
            if let Some(c) = row.get_mut(&n) {
                *c = ground.neg(c);
            }
            row
        });
        Some(rows.collect())
    }

    fn of(&mut self, e: &Expr) -> Option<LinearPoly> {
        let one = |m: Vec<i64>, i: usize, c: El| {
            let mut p = LinearPoly::new();
            if c.truthy() {
                p.insert(m, Row::from([(i, c)]));
            }
            Some(p)
        };
        let mut m = vec![0; self.variables.len()];
        if let Some(i) = self.variables.iter().position(|v| v == e) {
            m[i] = 1;
            return one(m, self.n, self.ground.one());
        }
        if let Some(i) = self.unknowns.get(e) {
            return one(m, *i, self.ground.one());
        }
        if e.is_Add() {
            let mut sum = LinearPoly::new();
            for a in e.args() {
                for (m, row) in self.of(a)?.iter() {
                    self.add_row(&mut sum, m, row, None);
                }
            }
            return Some(sum);
        }
        if e.is_Mul() {
            // one term of what is no sum
            let (mut unknown, mut by) = (self.n, None);
            let mut sums = Vec::new();
            for a in e.args() {
                if let Some(i) = self.variables.iter().position(|v| v == a) {
                    m[i] += 1;
                    continue;
                }
                let (b, x) = a.as_base_exp();
                let variable = self.variables.iter().position(|v| *v == b);
                if let (Some(i), true) = (variable, x.is_Integer() && x.p() > Int::ZERO) {
                    m[i] += x.p().as_i64()?;
                } else if let Some(i) = self.unknowns.get(a) {
                    if unknown != self.n {
                        return None;
                    }
                    unknown = *i;
                } else if b.is_Add() && x.is_Integer() && x.p() > Int::ZERO {
                    sums.push(a);
                } else {
                    let c = self.constant(a)?;
                    by = Some(match by {
                        None => c,
                        Some(by) => self.ground.mul(&by, &c),
                    });
                }
            }
            let c = by.unwrap_or_else(|| self.ground.one());
            let mut product = one(m, unknown, c)?;
            for a in sums {
                let sum = self.of(a)?;
                product = self.product(&sum, &product)?;
            }
            return Some(product);
        }
        let (b, x) = e.as_base_exp();
        if x.is_Integer() && x.p() > Int::ONE {
            let base = self.of(&b)?;
            let mut power = base.clone();
            for _ in 1..x.p().as_i64().filter(|n| *n < 100)? {
                power = self.product(&power, &base)?;
            }
            return Some(power);
        }
        let c = self.constant(e)?;
        one(m, self.n, c)
    }

    fn constant(&mut self, e: &Expr) -> Option<El> {
        if let Some(c) = self.constants.get(e) {
            return Some(c.clone());
        }
        let c = catch_any(&[ErrorKind::CoercionFailed], || {
            convert_expr(self.ground, e)
        });
        let c = c.ok()?;
        self.constants.insert(e.clone(), c.clone());
        Some(c)
    }

    fn product(&self, a: &LinearPoly, b: &LinearPoly) -> Option<LinearPoly> {
        let n = self.n;
        let known = |p: &LinearPoly| p.values().all(|row| row.keys().all(|i| *i == n));
        let (a, b) = match (known(a), known(b)) {
            (_, true) => (a, b),
            (true, false) => (b, a),
            (false, false) => return None,
        };
        let mut product = LinearPoly::new();
        for (m, row) in a.iter() {
            for (k, by) in b.iter() {
                let m: Vec<i64> = m.iter().zip(k).map(|(i, j)| i + j).collect();
                self.add_row(&mut product, &m, row, by.get(&n));
            }
        }
        Some(product)
    }

    /// Adds `row`, or `by*row`, to the coefficient of `m`.
    fn add_row(&self, sum: &mut LinearPoly, m: &Vec<i64>, row: &Row, by: Option<&El>) {
        if sum.get(m).is_none() {
            sum.insert(m.clone(), Row::new());
        }
        let own = sum.get_mut(m).expect("the row put there");
        let by = by.filter(|by| !self.ground.is_one(by));
        for (i, c) in row {
            let c = by.map_or_else(|| c.clone(), |by| self.ground.mul(by, c));
            match own.get_mut(i) {
                None => {
                    own.insert(*i, c);
                }
                Some(old) => {
                    *old = self.ground.add(old, &c);
                    if !old.truthy() {
                        own.remove(i);
                    }
                }
            }
        }
        if own.is_empty() {
            sum.remove(m);
        }
    }
}

/// `ring.from_expr(e)` for a polynomial ring over a polynomial ring in
/// hundreds of unknown coefficients: what `polys::domains::ring_from_expr`
/// does, with the generators made once and the sums added up in place.
struct CoeffRebuild<'a> {
    ring: &'a Arc<PolyRing>,
    coeffs: &'a Arc<PolyRing>,
    known: PyDict<Expr, PolyElem>,
    /// The generators of `coeffs`.
    generators: PyDict<Expr, usize>,
}

impl<'a> CoeffRebuild<'a> {
    fn new(ring: &'a Arc<PolyRing>, coeffs: &'a Arc<PolyRing>) -> Self {
        let mut known = PyDict::new();
        for (g, p) in unwrap_all(&coeffs.symbols).into_iter().zip(coeffs.gens()) {
            known.insert(g, ring.ground_new(El::Poly(Box::new(p))));
        }
        for (g, p) in unwrap_all(&ring.symbols).into_iter().zip(ring.gens()) {
            known.insert(g, p);
        }
        CoeffRebuild {
            ring,
            coeffs,
            known,
            generators: generators(coeffs),
        }
    }

    fn rebuild(&mut self, e: &Expr) -> PolyElem {
        if let Some(p) = self.known.get(e) {
            return p.clone();
        }
        if e.is_Add() {
            let mut sum = self.ring.zero();
            for a in e.args() {
                let term = self.rebuild(a);
                add_in_place(&mut sum, &term);
            }
            return sum;
        }
        if e.is_Mul() {
            let args = e.args().iter().map(|a| self.rebuild(a));
            return args.reduce(|a, b| a.mul(&b)).expect("args");
        }
        let (b, x) = e.as_base_exp();
        if x.is_Integer() && x.p() > Int::ONE {
            let n = x.p().as_i64();
            let n = n.unwrap_or_else(|| not_ported("an exponent past 64 bits"));
            return self.rebuild(&b).pow(n);
        }
        let c = El::Poly(Box::new(ring_from_expr_with(
            self.coeffs,
            e,
            &self.generators,
        )));
        let p = self.ring.ground_new(c);
        self.known.insert(e.clone(), p.clone());
        p
    }
}

/// `sum += p` in a ring over a polynomial ring.
fn add_in_place(sum: &mut PolyElem, p: &PolyElem) {
    for (m, c) in p.d.iter() {
        let zero = match sum.d.get_mut(m) {
            None => {
                sum.d.insert(m.clone(), c.clone());
                false
            }
            Some(El::Poly(old)) => {
                let k = old.ring.clone();
                for (m, c) in c.as_poly().d.iter() {
                    let zero = match old.d.get_mut(m) {
                        None => {
                            old.d.insert(m.clone(), c.clone());
                            false
                        }
                        Some(v) => {
                            *v = k.domain.add(v, c);
                            !v.truthy()
                        }
                    };
                    if zero {
                        old.d.remove(m);
                    }
                }
                old.is_zero()
            }
            Some(_) => unreachable!("a coefficient outside the coefficient ring"),
        };
        if zero {
            sum.d.remove(m);
        }
    }
}

/// `find_non_syms(expr)`: false for a `PolynomialError`.
fn find_non_syms(e: &Expr, syms: &HashSet<Expr>, out: &mut Vec<Expr>) -> bool {
    if e.is_Integer() || e.is_Rational() {
        true // ignore trivial numbers
    } else if syms.contains(e) {
        true // ignore variables
    } else if !iterfreeargs(e).any(|a| syms.contains(&a)) {
        insert(out, e.clone());
        true
    } else if e.is_Add() || e.is_Mul() || e.is_Pow() {
        e.args().iter().all(|a| find_non_syms(a, syms, out))
    } else {
        // TODO: Non-polynomial expression. This should have been filtered
        // out at an earlier stage.
        false
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    pub(crate) fn second_try_with_the_symbols_of_the_first() {
        for s in ["integrate(cos(x)/x, x)", "integrate(tan(1/x), x)"] {
            let e = crate::sympify::sympify_str(s, true);
            assert!(!e.is_zero().unwrap_or(false), "{s}");
        }
    }
}
