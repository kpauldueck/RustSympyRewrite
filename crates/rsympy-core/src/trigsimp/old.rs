//! `trigsimp_old`: the pattern-matching `trigsimp` that `old=True` runs.

use std::sync::LazyLock;

use crate::add::add;
use crate::basic::{Pattern, SubsArgs, atoms, has, subs};
use crate::cse::cse;
use crate::ctx;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::fu;
use crate::functions::{Hints, call, cos, cosh, cot, coth, sin, sinh, tan, tanh};
use crate::generated::ClassId as C;
use crate::matching::Repl;
use crate::mul::{self, mul};
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::factor;
use crate::py::PyDict;
use crate::rewrite::rewrite;
use crate::simptools::count_ops;
use crate::symbol::{wild, wild_with};

use super::groebner::{GroebnerOptions, traverse, trigsimp_groebner};
use super::{HYPER, TRIG, TRIGS, TrigsimpMethod, TrigsimpOptions, futrig, trigsimp_with};

/// The keyword arguments of [`trigsimp_old`]. `None` is an option that was
/// not given (they are passed on to `trigsimp`).
#[derive(Clone, Debug)]
pub struct OldOptions {
    /// Whether to separate the variables first.
    pub first: bool,
    /// `'matching'` (the default), `'groebner'` or `'combined'`.
    pub method: Option<TrigsimpMethod>,
    /// Apply it inside all objects with arguments.
    pub deep: Option<bool>,
    /// Use common subexpression elimination.
    pub recursive: Option<bool>,
    /// Print the result of [`futrig`] when it is different.
    pub compare: Option<bool>,
    /// The options for `'groebner'`.
    pub groebner: GroebnerOptions,
}

impl Default for OldOptions {
    fn default() -> Self {
        OldOptions {
            first: true,
            method: None,
            deep: None,
            recursive: None,
            compare: None,
            groebner: GroebnerOptions::default(),
        }
    }
}

impl OldOptions {
    /// These options with `first=False`, as `trigsimp_old` passes them to
    /// `trigsimp`. (Not to itself: `old=True` is no longer among them.)
    fn for_trigsimp(&self) -> TrigsimpOptions {
        TrigsimpOptions {
            method: self.method,
            deep: self.deep,
            recursive: self.recursive,
            compare: self.compare,
            first: Some(false),
            groebner: self.groebner.clone(),
            ..TrigsimpOptions::default()
        }
    }
}

/// `trigsimp_old(expr, first=True, **opts)`: reduces `expr` by using known
/// trig identities.
pub fn trigsimp_old(expr: &Expr, options: &OldOptions) -> Expr {
    let mut expr = expr.clone();
    let mut old = expr.clone();
    if options.first {
        if !has(&expr, &TRIGS) {
            return expr;
        }
        let mut trigsyms: Vec<Expr> = Vec::new();
        for t in atoms(&expr, &TRIGS) {
            for x in t.free_symbols() {
                if !trigsyms.contains(&x) {
                    trigsyms.push(x);
                }
            }
        }
        if trigsyms.len() > 1 {
            let d = separatevars(&expr);
            let parts = if d.is_Mul() {
                separatevars_dict(&d)
            } else {
                None
            };
            if let Some(parts) = parts {
                expr = s::one();
                for (_, was) in parts {
                    // remove hollow factoring
                    let v = expand_mul(&was, true);
                    let vnew = trigsimp_with(&v, &options.for_trigsimp());
                    expr = expr * if vnew == v { was } else { vnew };
                }
                old = expr.clone();
            } else if d.is_Add() {
                expr = separate_terms(&expr, &trigsyms, &options.for_trigsimp());
                old = expr.clone();
            }
        }
    }

    let deep = options.deep.unwrap_or(false);
    let simplify = |x: &Expr| match options.method.unwrap_or(TrigsimpMethod::Matching) {
        TrigsimpMethod::Matching => trigsimp_node(x, deep),
        TrigsimpMethod::Groebner => {
            super::reject("trigsimp_groebner", "compare", options.compare.is_some());
            groebnersimp(x, deep, &options.groebner)
        }
        TrigsimpMethod::Combined => {
            trigsimp_node(&groebnersimp(x, deep, &GroebnerOptions::combined()), deep)
        }
        m @ (TrigsimpMethod::Fu | TrigsimpMethod::Old) => {
            raise(ErrorKind::KeyError, format!("{m:?}"))
        }
    };
    let result = if options.recursive.unwrap_or(false) {
        let (w, g) = cse(&[expr], Default::default());
        w.iter()
            .rev()
            .fold(simplify(&g[0]), |g, (x, e)| simplify(&g.subs(x, e)))
    } else {
        simplify(&expr)
    };

    if options.compare.unwrap_or(false) {
        let f = futrig(&old, true);
        if f != result {
            println!("\tfutrig: {f}");
        }
    }
    result
}

/// `for s in trigsyms: ...`: `expr` simplified apart from its terms without
/// `s`. The order of the set is Python's, so every order has to agree.
fn separate_terms(expr: &Expr, trigsyms: &[Expr], options: &TrigsimpOptions) -> Expr {
    if trigsyms.len() > 4 {
        not_ported("trigsimp_old: the order of a set of more than 4 symbols");
    }
    let in_order = |order: &[Expr]| {
        let mut expr = expr.clone();
        for x in order {
            let (r, e) = expr.as_independent(&[Pattern::Expr(x.clone())], None);
            if r.truthy() {
                expr = r + trigsimp_with(&e, options);
                if !expr.is_Add() {
                    break;
                }
            }
        }
        expr
    };
    let mut results = permutations(trigsyms).into_iter().map(|p| in_order(&p));
    let first = results.next().expect("an order");
    if results.any(|r| r != first) {
        not_ported("trigsimp_old: a result that depends on the hash seed");
    }
    first
}

/// Every order of `items`.
fn permutations(items: &[Expr]) -> Vec<Vec<Expr>> {
    if items.is_empty() {
        return vec![vec![]];
    }
    let mut out = Vec::new();
    for i in 0..items.len() {
        let mut rest = items.to_vec();
        let first = rest.remove(i);
        for mut p in permutations(&rest) {
            p.insert(0, first.clone());
            out.push(p);
        }
    }
    out
}

/// `groebnersimp(ex, deep, **opts)` in `trigsimp_old`.
fn groebnersimp(ex: &Expr, deep: bool, options: &GroebnerOptions) -> Expr {
    if deep {
        trigsimp_groebner(&traverse(ex, options), options)
    } else {
        trigsimp_groebner(ex, options)
    }
}

// ---------------------------------------------------------------------------
// the patterns

/// What `_trigpats()` returns.
struct TrigPatterns {
    a: Expr,
    b: Expr,
    c: Expr,
    d: Expr,
    division: Vec<Division>,
    /// `(pattern, result)`.
    add: Vec<(Expr, Expr)>,
    /// `(pattern, result)`.
    identity: Vec<(Expr, Expr)>,
    /// `(pattern, result, function)`.
    artifacts: Vec<(Expr, Expr, C)>,
}

/// `(pattern, simp, ok1, ok2)`: `pattern` becomes `simp` if the exponent is
/// an integer or `ok1` and `ok2` are positive.
struct Division {
    pattern: Expr,
    simp: Expr,
    ok1: Expr,
    ok2: Expr,
}

static PATTERNS: LazyLock<TrigPatterns> =
    LazyLock::new(|| ctx::with_evaluate(true, || ctx::with_distribute(true, trig_patterns)));

fn division_patterns(a: &Expr, b: &Expr, c: &Expr) -> Vec<Division> {
    let one = s::one;
    let p = |f: fn(&Expr) -> Expr| f(b).pow(c);
    // a*f(b)**c*g(b)**c and a*f(b)**c/g(b)**c
    let product = |f, g| a * p(f) * p(g);
    let quotient = |f, g| a * p(f) / p(g);
    let circular = |pattern, simp| (pattern, simp, sin(b), cos(b));
    let hyperbolic = |pattern, simp| (pattern, simp, one(), one());
    // DO NOT REORDER THE FIRST 14 since these are assumed to be in this
    // order in match_div_rewrite.
    let all = [
        circular(quotient(sin, cos), a * p(tan)),
        circular(product(tan, cos), a * p(sin)),
        circular(product(cot, sin), a * p(cos)),
        circular(quotient(tan, sin), a / p(cos)),
        circular(quotient(cot, cos), a / p(sin)),
        circular(product(cot, tan), a.clone()),
        (
            a * (cos(b) + 1).pow(c) * (cos(b) - 1).pow(c),
            a * (-sin(b).powi(2)).pow(c),
            cos(b) + 1,
            cos(b) - 1,
        ),
        (
            a * (sin(b) + 1).pow(c) * (sin(b) - 1).pow(c),
            a * (-cos(b).powi(2)).pow(c),
            sin(b) + 1,
            sin(b) - 1,
        ),
        hyperbolic(quotient(sinh, cosh), a * p(tanh)),
        hyperbolic(product(tanh, cosh), a * p(sinh)),
        hyperbolic(product(coth, sinh), a * p(cosh)),
        hyperbolic(quotient(tanh, sinh), a / p(cosh)),
        hyperbolic(quotient(coth, cosh), a / p(sinh)),
        hyperbolic(product(coth, tanh), a.clone()),
        hyperbolic(
            c * (tanh(a) + tanh(b)) / (one() + tanh(a) * tanh(b)),
            tanh(&(a + b)) * c,
        ),
    ];
    all.into_iter()
        .map(|(pattern, simp, ok1, ok2)| Division {
            pattern,
            simp,
            ok1,
            ok2,
        })
        .collect()
}

/// `_trigpats()`.
fn trig_patterns() -> TrigPatterns {
    let [a, b, c] = &["a", "b", "c"].map(|n| wild(n, &[]));
    let d = &wild("d", &[(crate::facts::Fact::Commutative, false)]);
    let one = s::one;

    let add = vec![
        (
            c * sin(a) * cos(b) + c * cos(a) * sin(b) + d,
            sin(&(a + b)) * c + d,
        ),
        (
            c * cos(a) * cos(b) - c * sin(a) * sin(b) + d,
            cos(&(a + b)) * c + d,
        ),
        (
            c * sin(a) * cos(b) - c * cos(a) * sin(b) + d,
            sin(&(a - b)) * c + d,
        ),
        (
            c * cos(a) * cos(b) + c * sin(a) * sin(b) + d,
            cos(&(a - b)) * c + d,
        ),
        (
            c * sinh(a) * cosh(b) + c * sinh(b) * cosh(a) + d,
            sinh(&(a + b)) * c + d,
        ),
        (
            c * cosh(a) * cosh(b) + c * sinh(a) * sinh(b) + d,
            cosh(&(a + b)) * c + d,
        ),
    ];

    // for cos(x)**2 + sin(x)**2 -> 1
    let bc = &(b + c);
    let sq = |x: Expr| x.powi(2);
    // (1/f(b))**2
    let inverse_sq = |f: fn(&Expr) -> Expr| (one() / f(b)).powi(2);
    let identity = vec![
        (a * sq(sin(b)), a - a * sq(cos(b))),
        (a * sq(tan(b)), a * inverse_sq(cos) - a),
        (a * sq(cot(b)), a * inverse_sq(sin) - a),
        (a * sin(bc), a * (sin(b) * cos(c) + sin(c) * cos(b))),
        (a * cos(bc), a * (cos(b) * cos(c) - sin(b) * sin(c))),
        (
            a * tan(bc),
            a * ((tan(b) + tan(c)) / (one() - tan(b) * tan(c))),
        ),
        (a * sq(sinh(b)), a * sq(cosh(b)) - a),
        (a * sq(tanh(b)), a - a * inverse_sq(cosh)),
        (a * sq(coth(b)), a + a * inverse_sq(sinh)),
        (a * sinh(bc), a * (sinh(b) * cosh(c) + sinh(c) * cosh(b))),
        (a * cosh(bc), a * (cosh(b) * cosh(c) + sinh(b) * sinh(c))),
        (
            a * tanh(bc),
            a * ((tanh(b) + tanh(c)) / (one() + tanh(b) * tanh(c))),
        ),
    ];

    // Reduce any lingering artifacts, such as sin(x)**2 changing
    // to 1-cos(x)**2 when sin(x)**2 was "simpler"
    let reduce = |k: &Expr| {
        [
            (k - k * sq(cos(b)) + c, k * sq(sin(b)) + c, C::Cos),
            (k - k * inverse_sq(cos) + c, -k * sq(tan(b)) + c, C::Cos),
            (k - k * inverse_sq(sin) + c, -k * sq(cot(b)) + c, C::Sin),
            (k - k * sq(cosh(b)) + c, -k * sq(sinh(b)) + c, C::Cosh),
            (k - k * inverse_sq(cosh) + c, k * sq(tanh(b)) + c, C::Cosh),
            (k + k * inverse_sq(sinh) + c, k * sq(coth(b)) + c, C::Sinh),
        ]
    };
    // the second time with a noncommutative prefactor
    let artifacts = reduce(a).into_iter().chain(reduce(&(a * d))).collect();

    TrigPatterns {
        a: a.clone(),
        b: b.clone(),
        c: c.clone(),
        d: d.clone(),
        division: division_patterns(a, b, c),
        add,
        identity,
        artifacts,
    }
}

/// `_dotrig(a, b)`: whether `a` and `b` have the same sorts of functions in
/// them (no need to test hyperbolic patterns against expressions that have
/// no hyperbolics in them).
fn dotrig(a: &Expr, b: &Expr) -> bool {
    Pattern::type_of(a) == Pattern::type_of(b)
        && [TRIG, HYPER]
            .iter()
            .any(|p| has(a, std::slice::from_ref(p)) && has(b, std::slice::from_ref(p)))
}

/// `res[w]`.
fn matched<'a>(res: &'a Repl, w: &Expr) -> &'a Expr {
    res.get(w)
        .unwrap_or_else(|| raise(ErrorKind::KeyError, w.to_string()))
}

/// `e.subs(res)`.
fn substitute(e: &Expr, res: &Repl) -> Expr {
    let pairs = res.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    subs(e, SubsArgs::Unordered(pairs), false)
}

// ---------------------------------------------------------------------------
// rewriting products

/// An exponent function: `_idn` or `_midn`.
type OfExponent = fn(&Expr) -> Expr;

fn same(x: &Expr) -> Expr {
    x.clone()
}

/// `_one(x)`.
fn one_of(_x: &Expr) -> Expr {
    s::one()
}

/// `_replace_mul_fpowxgpow(expr, f, g, rexp, h, rexph)`: replaces
/// `f(b)**c*g(b)**rexp(c)` with `h(b)**rexph(c)` if `f(b)` and `g(b)` are
/// both positive or if `c` is an integer.
fn replace_mul_fpowxgpow(
    expr: &Expr,
    [f, g]: [C; 2],
    rexp: OfExponent,
    h: OfExponent,
    rexph: OfExponent,
) -> Expr {
    let mut fargs: PyDict<Expr, Expr> = PyDict::new();
    let mut gargs: PyDict<Expr, Expr> = PyDict::new();
    let mut args = Vec::new();
    for x in expr.args() {
        if x.is_Pow() || x.is_cls(f) || x.is_cls(g) {
            let (b, e) = x.as_base_exp();
            if b.is_positive() == Some(true) || e.is_integer() == Some(true) {
                let powers = if b.is_cls(f) {
                    Some(&mut fargs)
                } else if b.is_cls(g) {
                    Some(&mut gargs)
                } else {
                    None
                };
                if let Some(powers) = powers {
                    let sum = powers.setdefault_with(b.arg(0).clone(), s::zero);
                    *sum = ops::add(sum, &e);
                    continue;
                }
            }
        }
        args.push(x.clone());
    }
    // (SymPy goes through the common arguments in the order of a set, but
    // the factors it makes of them are all commutative)
    let common: Vec<Expr> = fargs
        .keys()
        .filter(|k| gargs.contains_key(*k))
        .cloned()
        .collect();
    let mut hit = false;
    for key in common {
        let fe = &fargs.get(&key).expect("a common key").clone();
        if *fe == rexp(gargs.get(&key).expect("a common key")) {
            args.push(h(&key).pow(&rexph(fe)));
            fargs.remove(&key);
            gargs.remove(&key);
            hit = true;
        }
    }
    if !hit {
        return expr.clone();
    }
    for (function, mut powers) in [(f, fargs), (g, gargs)] {
        while let Some((key, e)) = powers.popitem() {
            args.push(call(function, vec![key]).pow(&e));
        }
    }
    mul(args)
}

/// `_match_div_rewrite(expr, i)`: the `i`-th division pattern without the
/// matcher; `None` for those that need it.
fn match_div_rewrite(expr: &Expr, i: usize) -> Option<Expr> {
    let (fg, rexp, h, rexph): ([C; 2], OfExponent, OfExponent, OfExponent) = match i {
        0 => ([C::Sin, C::Cos], ops::neg, tan, same),
        1 => ([C::Tan, C::Cos], same, sin, same),
        2 => ([C::Cot, C::Sin], same, cos, same),
        3 => ([C::Tan, C::Sin], ops::neg, cos, ops::neg),
        4 => ([C::Cot, C::Cos], ops::neg, sin, ops::neg),
        5 => ([C::Cot, C::Tan], same, one_of, same),
        8 => ([C::Sinh, C::Cosh], ops::neg, tanh, same),
        9 => ([C::Tanh, C::Cosh], same, sinh, same),
        10 => ([C::Coth, C::Sinh], same, cosh, same),
        11 => ([C::Tanh, C::Sinh], ops::neg, cosh, ops::neg),
        12 => ([C::Coth, C::Cosh], ops::neg, sinh, ops::neg),
        13 => ([C::Coth, C::Tanh], same, one_of, same),
        _ => return None,
    };
    Some(replace_mul_fpowxgpow(expr, fg, rexp, h, rexph))
}

// ---------------------------------------------------------------------------
// the recursive simplification

/// `_trigsimp(expr, deep)`.
fn trigsimp_node(expr: &Expr, deep: bool) -> Expr {
    if !has(expr, &TRIGS) {
        return expr.clone();
    }
    // __trigsimp(expr, deep)
    let mut expr = expr.clone();
    if expr.is_Mul() {
        expr = simplify_product(&expr, deep);
    }
    if expr.is_Add() {
        expr = simplify_sum(&expr, deep);
    } else if expr.is_Mul() || expr.is_Pow() || deep && !expr.args().is_empty() {
        expr = expr.func(expr.args().iter().map(|a| trigsimp_node(a, deep)).collect());
    }
    // (SymPy also raises TypeError itself, to leave the `try`)
    catch_kind(ErrorKind::TypeError, || through_exp(&expr, deep))
        .flatten()
        .unwrap_or(expr)
}

/// `expr` rewritten with exp and factored, if all exponentials that were
/// introduced disappear again.
fn through_exp(expr: &Expr, deep: bool) -> Option<Expr> {
    if !has(expr, &TRIGS) {
        return None;
    }
    let exp = [Pattern::Class(C::Exp)];
    let e = atoms(expr, &exp);
    let mut new = rewrite(expr, &[], "exp", deep, &Hints::default());
    // (`if new == e: raise TypeError` compares an expression with a set)
    let fnew = factor(&new);
    if fnew != new && count_ops(&fnew) < count_ops(&new) {
        new = fnew;
    }
    atoms(&new, &exp)
        .iter()
        .all(|x| e.contains(x))
        .then_some(new)
}

/// The branch of `__trigsimp` for a Mul: simplifications like
/// `sin/cos -> tan`.
fn simplify_product(expr: &Expr, deep: bool) -> Expr {
    if expr.is_commutative() != Some(true) {
        let (com, nc) = expr.args_cnc(true);
        let com = mul::from_args(com, None);
        return trigsimp_node(&com, deep) * mul::from_args(nc, None);
    }
    let TrigPatterns {
        a, b, c, division, ..
    } = &*PATTERNS;
    for (i, division) in division.iter().enumerate() {
        if !dotrig(expr, &division.pattern) {
            continue;
        }
        if let Some(newexpr) = match_div_rewrite(expr, i) {
            if newexpr != *expr {
                return newexpr;
            }
            continue;
        }

        // use SymPy matching instead
        let Some(res) = expr.match_(&division.pattern) else {
            continue;
        };
        let Some(exponent) = res.get(c).filter(|e| e.truthy()) else {
            continue;
        };
        if exponent.is_integer() != Some(true) {
            let positive = |ok: &Expr| substitute(ok, &res).is_positive() == Some(true);
            if !positive(&division.ok1) || !positive(&division.ok2) {
                continue;
            }
        }
        // if "a" contains any of trig or hyperbolic funcs with
        // argument "b" then skip the simplification
        let angle = matched(&res, b);
        if atoms(matched(&res, a), &TRIGS)
            .iter()
            .any(|w| w.arg(0) == angle)
        {
            continue;
        }
        // simplify and finish:
        return substitute(&division.simp, &res);
    }
    expr.clone()
}

/// The branch of `__trigsimp` for an Add.
fn simplify_sum(expr: &Expr, deep: bool) -> Expr {
    let patterns = &*PATTERNS;
    let mut args = Vec::with_capacity(expr.args().len());
    for term in expr.args() {
        let (term, nc) = if term.is_commutative() == Some(true) {
            (term.clone(), s::one())
        } else {
            let (com, nc) = term.args_cnc(true);
            (mul::from_args(com, None), mul::from_args(nc, None))
        };
        let mut term = trigsimp_node(&term, deep);
        for (pattern, result) in &patterns.identity {
            if let Some(res) = term.match_(pattern) {
                term = substitute(result, &res);
                break;
            }
        }
        args.push(term * nc);
    }
    // (`if args != expr.args` compares a list with a tuple: always true)
    let mut expr = add(args);
    let expanded = expr.expand(true, &Hints::default());
    if count_ops(&expanded) < count_ops(&expr) {
        expr = expanded;
    }
    if expr.is_Add() {
        expr = collect_sum_of_angles(expr, patterns);
    }
    for (pattern, result, function) in &patterns.artifacts {
        if dotrig(&expr, pattern) {
            expr = reduce_artifacts(expr, pattern, result, *function, patterns);
        }
    }
    expr
}

/// The loop over `matchers_add`: `sin(a)*cos(b) + cos(a)*sin(b) ->
/// sin(a + b)` and the like.
fn collect_sum_of_angles(mut expr: Expr, patterns: &TrigPatterns) -> Expr {
    for (pattern, result) in &patterns.add {
        if !dotrig(&expr, pattern) {
            continue;
        }
        expr = fu::tr10i(&expr);
        if !has(&expr, &[HYPER]) {
            continue;
        }
        // if "d" contains any trig or hyperbolic funcs with
        // argument "a" or "b" then skip the simplification;
        // this isn't perfect -- see tests
        let Some(res) = expr.match_(pattern) else {
            continue;
        };
        let (Some(a), Some(b)) = (res.get(&patterns.a), res.get(&patterns.b)) else {
            continue;
        };
        if atoms(matched(&res, &patterns.d), &TRIGS)
            .iter()
            .any(|w| w.arg(0) == a || w.arg(0) == b)
        {
            continue;
        }
        return substitute(result, &res);
    }
    expr
}

/// Reduces lingering artifacts, such as `sin(x)**2` changing to
/// `1 - cos(x)**2` when `sin(x)**2` was "simpler".
fn reduce_artifacts(
    mut expr: Expr,
    pattern: &Expr,
    result: &Expr,
    function: C,
    TrigPatterns { a, c, d, .. }: &TrigPatterns,
) -> Expr {
    // Substitute a new wild that excludes some function(s)
    // to help influence a better match. This is because
    // sometimes, for example, 'a' would match sec(x)**2
    let a_t = wild_with("a", vec![Pattern::Class(function)], vec![], &[]);
    let pattern = pattern.subs(a, &a_t);
    let result = result.subs(a, &a_t);

    let mut m = expr.match_(&pattern);
    let mut was: Option<Expr> = None;
    while let Some(found) = m.as_ref().filter(|m| !m.is_empty())
        && was.as_ref() != Some(&expr)
    {
        was = Some(expr.clone());
        let ma = matched(found, &a_t);
        if *ma == s::zero() {
            break;
        }
        let mc = matched(found, c);
        if mc.args().contains(&ops::neg(ma)) || ma + mc == s::zero() {
            break;
        }
        if let Some(md) = found.get(d)
            && ma * md + mc == s::zero()
        {
            break;
        }
        expr = substitute(&result, found);
        let Some(mut next) = expr.match_(&pattern) else {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'setdefault'",
            );
        };
        next.setdefault_with(c.clone(), s::zero);
        m = Some(next);
    }
    expr
}

/// `separatevars(expr)`.
fn separatevars(_expr: &Expr) -> Expr {
    not_ported("separatevars")
}

/// `separatevars(expr, dict=True)`.
fn separatevars_dict(_expr: &Expr) -> Option<PyDict<Expr, Expr>> {
    not_ported("separatevars")
}
