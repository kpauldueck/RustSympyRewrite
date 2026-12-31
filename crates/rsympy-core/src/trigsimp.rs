//! Simplification of trigonometric and hyperbolic expressions, ported from
//! `sympy/simplify/trigsimp.py`.
//!
//! | Rust | Python |
//! |---|---|
//! | [`trigsimp`], [`trigsimp_with`] | `trigsimp(expr, inverse=False, **opts)` |
//! | [`exptrigsimp`] | `exptrigsimp(expr)` |
//! | [`futrig`] | `futrig(e, hyper=True)` |
//! | [`trigsimp_old`] | `trigsimp_old(expr, first=True, **opts)`, in `old` |
//! | [`trigsimp_groebner`] | `trigsimp_groebner(expr, hints, ...)`, in `groebner` |
//!
//! # Results that depend on the hash seed
//!
//! `trigsimp_groebner` keeps its functions, generators and ideal in Python
//! sets, and hands their order on to `groebner`. The functions are classes,
//! which Python hashes by address, so SymPy does not repeat that order from
//! one run to the next; the port uses the order of insertion.
//! `trigsimp_old` walks a set of symbols: there the port tries every order
//! and raises `NotPortedYet` when they disagree.

mod groebner;
mod old;

pub use groebner::{GroebnerOptions, Hint, trigsimp_groebner};
pub use old::{OldOptions, trigsimp_old};

use std::sync::LazyLock;

use crate::basic::{Pattern, has};
use crate::compare::nodes;
use crate::error::{ErrorKind, raise};
use crate::expand::{expand_mul, mexpand};
use crate::expr::Expr;
use crate::exprtools::{Exponent, factor_terms};
use crate::fu;
use crate::functions::application::FunctionClass;
use crate::functions::{call, cosh, head_of, hook_owner, sinh, tanh};
use crate::generated::{ClassId as C, Tag};
use crate::generated_function::Hook;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::polyhooks::factor;
use crate::py::PyDict;
use crate::simptools::{coeff_isneg, count_ops};
use crate::strategies::fixed::{Tree, greedy, identity, min_by_key};
use crate::traversal::bottom_up;

const TRIG: Pattern = Pattern::Tag(Tag::TrigonometricFunction);
const HYPER: Pattern = Pattern::Tag(Tag::HyperbolicFunction);
/// `_trigs`.
const TRIGS: [Pattern; 2] = [TRIG, HYPER];

// ---------------------------------------------------------------------------
// trigsimp

/// The `method` option of [`trigsimp_with`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TrigsimpMethod {
    /// `'matching'`: [`futrig`]. (Under `old=True`: the pattern matcher.)
    Matching,
    /// `'groebner'`.
    Groebner,
    /// `'combined'`: `'groebner'` with small parameters, then `'matching'`.
    Combined,
    /// `'fu'`.
    Fu,
    /// `'old'`: [`trigsimp_old`].
    Old,
}

/// The keyword arguments of `trigsimp`. `None` is an option that was not
/// given: the methods raise `TypeError` for options they do not know.
#[derive(Clone, Default)]
pub struct TrigsimpOptions {
    /// Cancel compositions such as `asin(sin(x))`.
    pub inverse: bool,
    /// Use [`trigsimp_old`]; `method` is then its method.
    pub old: bool,
    pub method: Option<TrigsimpMethod>,
    /// The options of [`trigsimp_old`].
    pub deep: Option<bool>,
    pub recursive: Option<bool>,
    pub compare: Option<bool>,
    pub first: Option<bool>,
    /// `measure`, which `fu` takes.
    pub measure: Option<crate::simplify::Measure>,
    /// The options of [`trigsimp_groebner`].
    pub groebner: GroebnerOptions,
}

/// `trigsimp(expr)`.
pub fn trigsimp(expr: &Expr) -> Expr {
    trigsimp_with(expr, &TrigsimpOptions::default())
}

/// `trigsimp(expr, **options)`: `expr` reduced with the known trigonometric
/// identities.
pub fn trigsimp_with(expr: &Expr, options: &TrigsimpOptions) -> Expr {
    if expr.is_a(Tag::Relational) {
        // Relational._eval_trigsimp(**opts): `inverse` is not passed on
        let options = TrigsimpOptions {
            inverse: false,
            ..options.clone()
        };
        let sides = expr.args().iter().map(|a| trigsimp_with(a, &options));
        return expr.func(sides.collect());
    }
    if let Some(m) = expr.as_mat() {
        // MatrixBase._eval_trigsimp(**opts)
        let options = TrigsimpOptions {
            inverse: false,
            ..options.clone()
        };
        return m.applyfunc(&mut |a| trigsimp_with(a, &options)).to_expr();
    }

    if expr.is_a(Tag::Vector) || expr.is_a(Tag::Dyadic) {
        // BasisDependent.trigsimp(**opts)
        let f = |v: &Expr| trigsimp_with(v, options);
        return crate::vector::basisdependent::map_components(expr, f);
    }

    let method = if options.old {
        TrigsimpMethod::Old
    } else {
        options.method.unwrap_or(TrigsimpMethod::Matching)
    };
    if options.measure.is_some() && !matches!(method, TrigsimpMethod::Fu | TrigsimpMethod::Matching)
    {
        crate::error::not_ported("this method of trigsimp with a measure");
    }
    let simplified = match method {
        TrigsimpMethod::Fu => {
            options.reject_old_options("fu");
            options.groebner.reject_all("fu");
            match &options.measure {
                Some(f) => fu::fu_with(expr, &**f),
                None => fu::fu(expr),
            }
        }
        TrigsimpMethod::Matching => futrig(expr, true),
        TrigsimpMethod::Groebner => {
            options.reject_old_options("trigsimp_groebner");
            groebner::groebnersimp(expr, &options.groebner)
        }
        TrigsimpMethod::Combined => futrig(
            &groebner::groebnersimp(expr, &GroebnerOptions::combined()),
            true,
        ),
        TrigsimpMethod::Old => trigsimp_old(expr, &options.for_old()),
    };
    if options.inverse {
        return trigsimp_inverse(&simplified);
    }
    simplified
}

impl TrigsimpOptions {
    /// The options that reach [`trigsimp_old`]: without `old=True`,
    /// `trigsimp` has taken `method`, `deep` and `recursive` out.
    fn for_old(&self) -> OldOptions {
        let taken = !self.old;
        OldOptions {
            first: self.first.unwrap_or(true),
            method: self.method.filter(|_| !taken),
            deep: self.deep.filter(|_| !taken),
            recursive: self.recursive.filter(|_| !taken),
            compare: self.compare,
            groebner: self.groebner.clone(),
        }
    }

    /// `TypeError` for the options of `trigsimp_old` that are left when
    /// another method gets them (`deep` and `recursive` are taken out).
    fn reject_old_options(&self, function: &str) {
        reject(function, "compare", self.compare.is_some());
        reject(function, "first", self.first.is_some());
    }
}

/// Python's `TypeError` when `function` gets a keyword it does not have.
fn reject(function: &str, name: &str, given: bool) {
    if given {
        raise(
            ErrorKind::TypeError,
            format!("{function}() got an unexpected keyword argument '{name}'"),
        );
    }
}

/// `_trigsimp_inverse(rv)`.
fn trigsimp_inverse(rv: &Expr) -> Expr {
    bottom_up(rv, &trigsimp_inverse_node, false)
}

/// `f(rv)` in `_trigsimp_inverse`.
fn trigsimp_inverse_node(rv: &Expr) -> Expr {
    // for simple functions
    if rv.is_a(Tag::Application)
        && !hook_owner(head_of(rv), Hook::Inverse).is_empty()
        && let FunctionClass::Defined(g) = head_of(rv).inverse(rv, 1)
        && Pattern::Class(g).isinstance(rv.arg(0))
        && call(g, vec![s::one()]).is_a(Tag::TrigonometricFunction)
    {
        return rv.arg(0).arg(0).clone();
    }

    // for atan2 simplifications, harder because atan2 has 2 args
    if rv.is_cls(C::Atan2) {
        let (y, x) = (rv.arg(0), rv.arg(1));
        let atan2 = |y: &Expr, x: &Expr| call(C::Atan2, vec![y.clone(), x.clone()]);
        if coeff_isneg(y) {
            return -trigsimp_inverse_node(&atan2(&ops::neg(y), x));
        } else if coeff_isneg(x) {
            return s::pi() - trigsimp_inverse_node(&atan2(y, &ops::neg(x)));
        }
        // check_args(x, y)
        if let (Some(a), Some(b)) = (x.args().first(), y.args().first())
            && a == b
        {
            if y.is_cls(C::Sin) && x.is_cls(C::Cos) {
                return a.clone();
            }
            if y.is_cls(C::Cos) && x.is_cls(C::Sin) {
                return s::pi() / 2 - a;
            }
        }
    }
    rv.clone()
}

// ---------------------------------------------------------------------------
// exptrigsimp

/// `exptrigsimp(expr)`: simplifies exponential, trigonometric and
/// hyperbolic functions together.
pub fn exptrigsimp(expr: &Expr) -> Expr {
    let newexpr = bottom_up(expr, &exp_trig, false);
    let mut newexpr = bottom_up(&newexpr, &exp_to_hyperbolic, false);

    // sin/cos and sinh/cosh ratios to tan and tanh, respectively
    if has(&newexpr, &[HYPER]) {
        let (e, back) = fu::hyper_as_trig(&newexpr);
        newexpr = back.apply(&fu::tr2i(&e));
    }
    if has(&newexpr, &[TRIG]) {
        newexpr = fu::tr2i(&newexpr);
    }

    // can we ever generate an I where there was none previously?
    let i = s::imaginary_unit();
    if !(newexpr.has(&i) && !expr.has(&i)) {
        return newexpr;
    }
    expr.clone()
}

/// `exp_trig(e)`: the better of `e`, and `e` rewritten in terms of exp or
/// trig functions.
fn exp_trig(e: &Expr) -> Expr {
    let mut choices = vec![e.clone()];
    if has(e, &TRIGS) {
        choices.push(e.rewrite("exp"));
    }
    choices.push(e.rewrite("cos"));
    min_count_ops(choices)
}

/// `min(*choices, key=count_ops)`.
fn min_count_ops(choices: Vec<Expr>) -> Expr {
    choices.into_iter().min_by_key(count_ops).expect("a choice")
}

/// `signlog(expr)`: the sign and the exponent `x` of `±E**x`.
fn signlog(expr: &Expr) -> Option<(Expr, Expr)> {
    let exponent = |e: &Expr| {
        if e.is_cls(C::Exp1) {
            Some(s::one())
        } else if e.is_cls(C::Exp) {
            Some(e.arg(0).clone())
        } else if e.is_Pow() && e.arg(0).is_cls(C::Exp1) {
            Some(e.arg(1).clone())
        } else {
            None
        }
    };
    exponent(expr)
        .map(|x| (s::one(), x))
        .or_else(|| exponent(&ops::neg(expr)).map(|x| (s::negative_one(), x)))
}

/// `f(rv)` in `exptrigsimp`: sums `c*(1 ± E**x)` among the factors of `rv`
/// to hyperbolic functions.
fn exp_to_hyperbolic(rv: &Expr) -> Expr {
    if !rv.is_Mul() {
        return rv.clone();
    }
    let (commutative_part, noncommutative_part) = rv.args_cnc(true);
    // Since as_powers_dict loses order information,
    // if there is more than one noncommutative factor,
    // it should only be used to simplify the commutative part.
    if noncommutative_part.len() > 1 {
        return exp_to_hyperbolic(&mul(commutative_part)) * mul(noncommutative_part);
    }
    let zero = || Exponent::int(0);
    let rvd = rv.as_powers_dict();
    let mut newd = rvd.clone();
    // `newd[key] += m` of a defaultdict(int)
    let increase = |newd: &mut PyDict<Expr, Exponent>, key: Expr, m: &Exponent| {
        let v = newd.setdefault_with(key, zero);
        *v = v.add(m);
    };

    let mut ee = rvd.get(&s::exp1()).cloned().unwrap_or_else(zero);
    for (k, m) in rvd.iter() {
        if !(k.is_Add() && k.args().len() == 2) {
            continue;
        }
        // k == c*(1 + sign*E**x)
        let c = k.arg(0);
        let Some((sign, x)) = signlog(&(k.arg(1) / c)) else {
            continue;
        };
        if !x.truthy() {
            continue;
        }
        let positive = sign.is_cls(C::One);
        let half = &x / 2;
        // sign*E**x
        let term = &sign * s::exp1().pow(&x);
        increase(&mut newd, k.clone(), &m.neg());
        let minus = s::one() - &term;
        if ee.py_eq(&Exponent::Expr(-&x * m.to_expr() / 2)) {
            // sinh and cosh
            increase(&mut newd, s::exp1(), &ee.neg());
            ee = zero();
            let key = if positive {
                c * 2 * cosh(&half)
            } else {
                c * -2 * sinh(&half)
            };
            increase(&mut newd, key, m);
        } else if newd.setdefault_with(minus.clone(), zero).py_eq(&m.neg()) {
            // tanh
            newd.remove(&minus);
            let key = if positive {
                -c / tanh(&half)
            } else {
                -c * tanh(&half)
            };
            increase(&mut newd, key, m);
        } else {
            increase(&mut newd, s::one() + &term, m);
            increase(&mut newd, c.clone(), m);
        }
    }
    mul(newd.iter().map(|(k, x)| k.pow(&x.to_expr())).collect())
}

// ---------------------------------------------------------------------------
// futrig

/// `futrig(e, hyper=hyper)`: `e` simplified using Fu-like transformations.
/// This is not the "Fu" algorithm; it is what `trigsimp` does by default.
pub fn futrig(e: &Expr, hyper: bool) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    let old = e;
    let mut e = bottom_up(e, &futrig_node, false);
    if hyper && has(&e, &[HYPER]) {
        let (t, back) = fu::hyper_as_trig(&e);
        e = back.apply(&bottom_up(&t, &futrig_node, false));
    }
    if e != *old && e.is_Mul() && e.arg(0).is_Rational() {
        // redistribute leading coeff on 2-arg Add
        let (c, m) = e.as_coeff_Mul(false);
        e = mul(vec![c, m]);
    }
    e
}

/// `_futrig(e)`.
fn futrig_node(e: &Expr) -> Expr {
    if !has(e, &[TRIG]) {
        return e.clone();
    }
    if e.is_Mul() {
        let (coeff, e) = e.as_independent(&[TRIG], None);
        return coeff * greedy_futrig(&e);
    }
    greedy_futrig(e)
}

/// The `tree` of `_futrig`: `[identity, (TR3, TR1, ...)]`.
static FUTRIG_RULES: LazyLock<Vec<Tree>> = LazyLock::new(|| {
    use Tree::{Choice, Rule};
    let or_not = |f: fn(&Expr) -> Expr| Choice(vec![Rule(identity), Rule(f)]);
    vec![
        Rule(fu::tr3),  // canonical angles
        Rule(fu::tr1),  // sec-csc -> cos-sin
        Rule(fu::tr12), // expand tan of sum
        Rule(|x| on_trigs(factor, x)),
        Rule(fu::tr2), // tan-cot -> sin-cos
        or_not(|x| on_trigs(mexpand, x)),
        Rule(fu::tr2i), // sin-cos ratio -> tan
        Rule(|x| on_trigs(|i| factor(&i.normal()), x)),
        Rule(fu::tr14), // factored identities
        Rule(fu::tr5),  // sin-pow -> cos_pow
        Rule(fu::tr10), // sin-cos of sums -> sin-cos prod
        // reduce double angles and rewrite cos pows
        Rule(fu::tr11),
        Rule(fu::tr11_half),
        Rule(fu::tr6),
        Rule(|x| on_trigs(factor, x)),
        Rule(fu::tr14), // factored powers of identities
        or_not(|x| on_trigs(mexpand, x)),
        Rule(fu::tr10i), // sin-cos products > sin-cos of sums
        Rule(fu::tr_morrie),
        or_not(fu::tr8),                   // sin-cos products -> sin-cos of sums
        or_not(|x| fu::tr2i(&fu::tr2(x))), // tan -> sin-cos -> tan
        // pos/neg powers of sin
        Choice(vec![
            Rule(|x| on_trigs(expand_mul_deep, &fu::tr5(x))),
            Rule(|x| on_trigs(expand_mul_deep, &fu::tr15(x))),
        ]),
        // pos/neg powers of cos
        Choice(vec![
            Rule(|x| on_trigs(expand_mul_deep, &fu::tr6(x))),
            Rule(|x| on_trigs(expand_mul_deep, &fu::tr16(x))),
        ]),
        Rule(fu::tr111),  // tan, sin, cos to neg power -> cot, csc, sec
        or_not(fu::tr2i), // sin-cos ratio to tan
        // tan-cot to sec-csc
        or_not(|x| on_trigs(expand_mul_deep, &fu::tr22(x))),
        Rule(fu::tr1),
        Rule(fu::tr2),
        Rule(fu::tr2i),
        // expand tan of sum
        or_not(|x| on_trigs(|i| factor_terms(i, false, false, false, true), &fu::tr12(x))),
    ]
});

/// How many times larger an expression may get on the way through the rules
/// of `_futrig`, and the number of nodes below which that does not matter.
const SWELL: usize = 64;
const LARGE: usize = 10_000;

/// The number of nodes of `e`, or `limit` if there are as many or more.
fn nodes_up_to(e: &Expr, limit: usize) -> usize {
    let (mut n, mut left) = (0, vec![e]);
    while let Some(e) = left.pop() {
        n += 1;
        if n == limit {
            break;
        }
        left.extend(e.args());
    }
    n
}

/// Whether `e` is `f(n*x)` or a positive power of it: no equal expression has
/// a smaller `Lops`, so that the identity wins in `_futrig`.
fn is_least(e: &Expr) -> bool {
    let f = match e.is_Pow() && e.arg(1).is_Integer() && e.arg(1).is_positive() == Some(true) {
        true => e.arg(0),
        false => e,
    };
    if !f.is_a(Tag::TrigonometricFunction) {
        return false;
    }
    let x = f.arg(0);
    let n = x.is_Mul() && x.args().len() == 2 && x.arg(0).is_Integer();
    if n { x.arg(1) } else { x }.is_Symbol()
}

/// `greedy(tree, objective=Lops)(e)`.
fn greedy_futrig(e: &Expr) -> Expr {
    if is_least(e) {
        return e.clone();
    }
    crate::memo::of_one(crate::memo::Call::Futrig, e, run_futrig)
}

fn run_futrig(e: &Expr) -> Expr {
    let lops = |x: &Expr| {
        (
            fu::l(x).p(),
            count_ops(x),
            nodes(x),
            x.args().len(),
            x.is_Add(),
        )
    };
    // Some expressions swell to millions of nodes on the way through the
    // chain, and SymPy needs hours for them. Among 21,000 random ones the
    // chain has never won over the identity once its expression was 6 times
    // larger than the first one, so one that is SWELL times larger is given up.
    let limit = LARGE.max(nodes_up_to(e, usize::MAX / SWELL) * SWELL);
    let mut best = e.clone();
    for rule in FUTRIG_RULES.iter() {
        best = greedy(rule, &lops, &best);
        if nodes_up_to(&best, limit) == limit {
            return e.clone();
        }
    }
    min_by_key(vec![e.clone(), best], &lops)
}

/// `expand_mul(e)`.
fn expand_mul_deep(e: &Expr) -> Expr {
    expand_mul(e, true)
}

/// `_eapply(func, e, trigs)`.
fn on_trigs(func: fn(&Expr) -> Expr, e: &Expr) -> Expr {
    eapply(func, e, true)
}

/// `_is_Expr(e)`: whether `e` and all its args are Exprs.
fn is_expr_tree(e: &Expr) -> bool {
    if e.is_Derivative() {
        return is_expr_tree(e.arg(0));
    }
    e.is_a(Tag::Expr) && e.args().iter().all(is_expr_tree)
}

/// `_eapply(func, e, cond)`: applies `func` to `e` if all args are Exprs,
/// else only to those args that *are* Exprs (and, with `only_trigs`,
/// contain trigonometric functions).
fn eapply(func: fn(&Expr) -> Expr, e: &Expr, only_trigs: bool) -> Expr {
    if !e.is_a(Tag::Expr) {
        return e.clone();
    }
    if is_expr_tree(e) || e.args().is_empty() {
        return func(e);
    }
    let apply = |ei: &Expr| {
        if !only_trigs || has(ei, &[TRIG]) {
            eapply(func, ei, false)
        } else {
            ei.clone()
        }
    };
    if let (C::BaseScalar, [index, system]) = (e.cls(), e.args()) {
        // The rebuilt one loses its names.
        return crate::vector::scalar::base_scalar(index, system, None, None);
    }
    e.func(e.args().iter().map(apply).collect())
}
