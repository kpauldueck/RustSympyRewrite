//! Expansion: `Expr.expand` and `Expr._expand_hint` (`core.expr`), the
//! single-hint wrappers of `core.function` (`expand_mul`, `expand_log`,
//! `expand_multinomial`, `expand_complex`, ...), the `_eval_expand_<hint>`
//! methods of `Expr`, `Mul` and `Pow`, and `ntheory.multinomial`'s
//! coefficient dictionaries, which `Pow._eval_expand_multinomial` uses.
//!
//! The `_eval_expand_<hint>` methods are reached through the registry in
//! [`crate::functions`] (`BUILTIN_EXPANDS`), so the ones of classes that
//! are not ported raise `NotPortedYet`.

use std::cmp::Ordering;

use rsympy_num::InOrder;
use rsympy_num::{Int, PyDict};

use crate::add::add;
use crate::basic::Pattern;
use crate::compare::compare;
use crate::error::{ErrorKind, Rounds, not_ported, raise};
use crate::expand_poly::Powers;
use crate::expr::Expr;
use crate::exprtools::fraction;
use crate::functions::{HintValue, Hints, eval_expand_of};
use crate::generated::{ClassId as C, Tag};
use crate::memo;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::power::pow;

impl Hints {
    /// `{name: value, ...}` for boolean hints.
    pub fn flags(flags: &[(&str, bool)]) -> Hints {
        Hints(
            flags
                .iter()
                .map(|&(k, v)| (k.to_string(), HintValue::Bool(v)))
                .collect(),
        )
    }

    /// `bool(hints.get(key, False))`.
    pub fn is_set(&self, key: &str) -> bool {
        match self.get(key) {
            None | Some(HintValue::None) => false,
            Some(HintValue::Bool(b)) => *b,
            Some(HintValue::Int(i)) => !i.is_zero(),
            Some(HintValue::Expr(e)) => e.truthy(),
            Some(HintValue::Str(t)) => !t.is_empty(),
        }
    }

    /// `hints.pop(key, False)`, as a bool.
    fn pop_flag(&mut self, key: &str) -> bool {
        let v = self.is_set(key);
        self.pop(key);
        v
    }
}

/// Whether the hints expand a polynomial in symbols completely, whichever
/// of those that only concern other objects are on.
fn polynomial_hints(hints: &Hints) -> Option<Powers> {
    const OTHERS: [&str; 6] = ["power_base", "power_exp", "log", "basic", "func", "trig"];
    let known = |k: &str| k == "mul" || k == "multinomial" || OTHERS.contains(&k);
    if !hints.is_set("mul") || !hints.0.iter().all(|(k, _)| known(k)) {
        return None;
    }
    Some(if hints.is_set("multinomial") {
        Powers::Expand
    } else {
        Powers::Refuse
    })
}

/// `Expr._expand_hint(expr, '_eval_expand_' + hint, deep=deep, **hints)`:
/// the (possibly) expanded expression, and whether it changed.
fn expand_hint(expr: &Expr, hint: &str, deep: bool, hints: &Hints) -> (Expr, bool) {
    expand_nodes(expr, hint, deep, hints, &mut Shared::default())
}

/// What a walk through an expression made of the nodes that stand in more
/// than one place, by their addresses. (The expression holds the nodes.) The
/// roots of a cubic in the entries of a matrix are written dozens of times.
type Shared = rsympy_num::HashMap<usize, (Expr, bool)>;

fn expand_nodes(
    expr: &Expr,
    hint: &str,
    deep: bool,
    hints: &Hints,
    shared: &mut Shared,
) -> (Expr, bool) {
    if !deep || expr.holders() < 2 || !crate::memo::is_deep(expr) || crate::memo::paused() {
        return expand_node(expr, hint, deep, hints, shared);
    }
    if let Some(known) = shared.get(&expr.address()) {
        return known.clone();
    }
    let dummies = crate::ctx::dummy_count();
    let found = expand_node(expr, hint, deep, hints, shared);
    if dummies == crate::ctx::dummy_count() {
        shared.insert(expr.address(), found.clone());
    }
    found
}

fn expand_node(
    expr: &Expr,
    hint: &str,
    deep: bool,
    hints: &Hints,
    shared: &mut Shared,
) -> (Expr, bool) {
    let mut hit = false;
    let mut expr = expr.clone();
    if deep && !expr.args().is_empty() && !expr.is_Atom() {
        // (no list of the args as long as they stay as they are)
        let mut sargs = Vec::new();
        for (i, old) in expr.args().iter().enumerate() {
            let (arg, arghit) = expand_nodes(old, hint, true, hints, shared);
            if arghit && !hit {
                hit = true;
                sargs.reserve_exact(expr.args().len());
                sargs.extend_from_slice(&expr.args()[..i]);
            }
            if hit {
                sargs.push(arg);
            }
        }
        if hit {
            expr = expr.func(sargs);
        }
    }
    if let Some(newexpr) = eval_expand_of(&expr, hint, hints)
        && newexpr != expr
    {
        return (newexpr, true);
    }
    (expr, hit)
}

/// Whether `e` is a sum of products that `e.expand()` surely leaves as they
/// are: of rational numbers, symbols, their rational powers, and functions
/// of such sums without any expansion of their own.
fn is_expanded(e: &Expr) -> bool {
    e.add_args().iter().all(is_expanded_term)
}

fn is_expanded_term(e: &Expr) -> bool {
    e.is_Rational() || is_product_of(e, &is_expanded_power)
}

/// Whether `e` is a rational number times rational powers of commutative
/// symbols, evaluated.
pub(crate) fn is_monomial(e: &Expr) -> bool {
    is_product_of(e, &|p| {
        is_plain_symbol(p) || p.is_Pow() && is_plain_symbol(p.arg(0)) && is_expanded_power(p)
    })
}

/// Whether `e` is an evaluated product of a rational number and powers for
/// which `is_factor` holds.
fn is_product_of(e: &Expr, is_factor: &dyn Fn(&Expr) -> bool) -> bool {
    if !e.is_Mul() {
        return is_factor(e);
    }
    let args = e.args();
    let powers = if args[0].is_Rational() {
        if args[0] == s::zero() || args[0] == s::one() || args.len() == 1 {
            return false;
        }
        &args[1..]
    } else {
        args
    };
    let base = |e: &Expr| {
        if e.is_Pow() {
            e.arg(0).clone()
        } else {
            e.clone()
        }
    };
    // (a product that was not evaluated may repeat a base or have another
    // order)
    powers.iter().all(is_factor)
        && powers.iter().enumerate().all(|(i, p)| {
            let b = base(p);
            powers[..i].iter().all(|q| base(q) != b)
        })
        && powers.iter().filter(|p| p.is_cls(C::Exp)).count() <= 1
        && powers
            .windows(2)
            .all(|w| crate::compare::compare(&w[0], &w[1]).is_lt())
}

fn is_expanded_power(e: &Expr) -> bool {
    if e.has_hooks() {
        return false;
    }
    if e.is_Pow() {
        let (b, x) = (e.arg(0), e.arg(1));
        return x.is_Rational()
            && *x != s::zero()
            && *x != s::one()
            && (is_plain_symbol(b)
                || x.is_Integer() && !b.is_cls(C::Exp) && is_expanded_function(b));
    }
    is_plain_symbol(e) || is_expanded_function(e)
}

fn is_plain_symbol(e: &Expr) -> bool {
    (e.is_cls(C::Symbol) || e.is_cls(C::Dummy))
        && !e.has_hooks()
        && e.is_commutative() == Some(true)
}

fn is_expanded_function(e: &Expr) -> bool {
    let plain = |x: &Expr| !x.has_hooks() && !x.is_Rational() && is_expanded(x);
    match e.cls() {
        C::Sin
        | C::Cos
        | C::Tan
        | C::Cot
        | C::Sec
        | C::Csc
        | C::Sinh
        | C::Cosh
        | C::Tanh
        | C::Asin
        | C::Acos
        | C::Atan => !e.has_hooks() && plain(e.arg(0)),
        // (an exp of a logarithm was left unevaluated, and expand evaluates it)
        C::Exp => {
            let log_factor = |x: &Expr| {
                x.is_cls(C::Log) || x.is_Mul() && x.args().iter().any(|a| a.is_cls(C::Log))
            };
            e.args().len() == 1 && !e.arg(0).is_Add() && !log_factor(e.arg(0)) && plain(e.arg(0))
        }
        C::Log => e.args().len() == 1 && is_plain_symbol(e.arg(0)),
        _ => false,
    }
}

#[doc(hidden)]
impl Expr {
    /// `self.expand(deep, **hints)`. The hints `power_base`, `power_exp`,
    /// `mul`, `log`, `multinomial` and `basic` are on unless `hints` turns
    /// them off. (`modulus` is not ported.)
    pub fn expand(&self, deep: bool, hints: &Hints) -> Expr {
        if deep && hints.0.is_empty() {
            return memo::of_one(memo::Call::Expand, self, |e| e.expand_with(deep, hints));
        }
        self.expand_with(deep, hints)
    }

    fn expand_with(&self, deep: bool, hints: &Hints) -> Expr {
        if self.is_a(Tag::Relational) {
            // Relational.expand
            let args = self.args().iter().map(|a| a.expand(deep, hints));
            return self.func(args.collect());
        }
        if self.is_a(Tag::BooleanAtom) {
            return self.clone();
        }
        if !self.is_a(Tag::Expr) {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'expand'", self.class_name()),
            );
        }
        if hints.0.is_empty() && deep && is_expanded(self) {
            return self.clone();
        }
        let mut hints = hints.clone();
        for h in [
            "power_base",
            "power_exp",
            "mul",
            "log",
            "multinomial",
            "basic",
        ] {
            if hints.get(h).is_none() {
                hints.set(h, HintValue::Bool(true));
            }
        }
        if hints.get("modulus").is_some() {
            not_ported("Expr.expand: modulus");
        }

        // (MatAdd.expand and MatMul.expand canonicalize what Expr.expand gives)
        let done = |expr: Expr| match self.cls() {
            C::MatAdd => crate::matrices::expressions::matadd::canonicalize(&expr),
            C::MatMul => crate::matrices::expressions::matmul::canonicalize(&expr),
            _ => expr,
        };
        if deep
            && let Some(powers) = polynomial_hints(&hints)
            && let Some(expanded) = crate::expand_poly::expand(self, powers)
        {
            return expanded;
        }
        let mut expr = self.clone();
        // default matches fraction's default
        let exact = hints.is_set("exact");
        if hints.pop_flag("frac") {
            let (n, d) = fraction(self, exact);
            return done(ops::div(&n.expand(deep, &hints), &d.expand(deep, &hints)));
        } else if hints.pop_flag("denom") {
            let (n, d) = fraction(self, exact);
            return done(ops::div(&n, &d.expand(deep, &hints)));
        } else if hints.pop_flag("numer") {
            let (n, d) = fraction(self, exact);
            return done(ops::div(&n.expand(deep, &hints), &d));
        }

        // Make multinomial come before mul
        let mut names: Vec<&str> = hints.0.iter().map(|(k, _)| &**k).collect();
        names.in_order_by_key(|h| if *h == "mul" { "mulz" } else { h });
        for hint in names {
            if hints.is_set(hint) {
                expr = expand_hint(&expr, hint, deep, &hints).0;
            }
        }

        let mut rounds = Rounds::default();
        loop {
            rounds.next();
            let was = expr.clone();
            for hint in ["multinomial", "mul", "log"] {
                if hints.is_set(hint) {
                    expr = expand_hint(&expr, hint, deep, &hints).0;
                }
            }
            if expr == was {
                break;
            }
        }
        done(expr)
    }
}

/// Every default hint off.
const OFF: [(&str, bool); 6] = [
    ("mul", false),
    ("power_exp", false),
    ("power_base", false),
    ("basic", false),
    ("multinomial", false),
    ("log", false),
];

/// `expr.expand(deep, <hint>=True)` with every default hint off.
fn only(expr: &Expr, deep: bool, hint: &str) -> Expr {
    let mut h = Hints::flags(&OFF);
    h.set(hint, HintValue::Bool(true));
    expr.expand(deep, &h)
}

/// `_pemexpand(expr)` in `factor_nc`: the minimal set of hints.
pub(crate) fn pemexpand(expr: &Expr) -> Expr {
    let mut h = Hints::flags(&OFF);
    for hint in ["mul", "power_exp", "multinomial"] {
        h.set(hint, HintValue::Bool(true));
    }
    expr.expand(true, &h)
}

/// `expand_mul(expr, deep)`.
pub fn expand_mul(expr: &Expr, deep: bool) -> Expr {
    if !deep {
        return only(expr, deep, "mul");
    }
    memo::of_one(memo::Call::ExpandMul, expr, |e| only(e, true, "mul"))
}

/// `expand_multinomial(expr, deep)`.
pub fn expand_multinomial(expr: &Expr, deep: bool) -> Expr {
    only(expr, deep, "multinomial")
}

/// `expand_complex(expr, deep)`.
pub fn expand_complex(expr: &Expr, deep: bool) -> Expr {
    only(expr, deep, "complex")
}

/// `expand_func(expr, deep)`.
pub fn expand_func(expr: &Expr, deep: bool) -> Expr {
    only(expr, deep, "func")
}

/// `expand_trig(expr, deep)`.
pub fn expand_trig(expr: &Expr, deep: bool) -> Expr {
    only(expr, deep, "trig")
}

/// `expand_power_exp(expr, deep)`.
pub fn expand_power_exp(expr: &Expr, deep: bool) -> Expr {
    only(expr, deep, "power_exp")
}

/// `expand_power_base(expr, deep, force)`.
pub fn expand_power_base(expr: &Expr, deep: bool, force: bool) -> Expr {
    let mut h = Hints::flags(&OFF);
    h.set("power_base", HintValue::Bool(true));
    h.set("force", HintValue::Bool(force));
    expr.expand(deep, &h)
}

/// `expand_log(expr, deep, force, factor)`.
pub fn expand_log(expr: &Expr, deep: bool, force: bool, factor: bool) -> Expr {
    let mut expr = expr.clone();
    if !factor {
        let is_log = |e: &Expr| e.is_cls(C::Log);
        let query = |x: &Expr| -> bool {
            x.is_Mul() && {
                let (n, d) = x.as_numer_denom();
                [n, d].iter().all(|j| {
                    j.mul_args()
                        .iter()
                        .any(|i| is_log(i) && i.arg(0).is_Rational())
                })
            }
        };
        let handle_mul = |x: &Expr| -> Expr {
            // look for the simple case of expanded log(b**a)/log(b) -> a in args
            let mut x = x.clone();
            let (n, d) = fraction(&x, false);
            let int_logs = |e: &Expr| -> Vec<Expr> {
                crate::basic::atoms(e, &[Pattern::Class(C::Log)])
                    .into_iter()
                    .filter(|i| i.arg(0).is_Integer())
                    .collect()
            };
            let (n, d) = (int_logs(&n), int_logs(&d));
            if let ([n], [d]) = (n.as_slice(), d.as_slice()) {
                let m = crate::functions::exponential::multiplicity(d.arg(0), n.arg(0));
                if !m.is_zero() {
                    let m = Expr::integer(m);
                    let q = ops::floordiv(n.arg(0), &pow(d.arg(0), &m));
                    let r = ops::add(&m, &ops::div(&crate::functions::log(&q), d));
                    x = x.subs(n, &ops::mul(d, &r));
                }
            }
            let x1 = expand_mul(&expand_log(&x, deep, force, true), true);
            let count = |e: &Expr| e.preorder().iter().filter(|i| is_log(i)).count();
            if count(&x1) <= count(&x) { x1 } else { x }
        };
        expr = crate::matching::replace_where(&expr, &query, &handle_mul);
    }
    let mut h = Hints::flags(&OFF);
    h.set("log", HintValue::Bool(true));
    h.set("force", HintValue::Bool(force));
    h.set("factor", HintValue::Bool(factor));
    expr.expand(deep, &h)
}

// ---------------------------------------------------------------------------
// the _eval_expand_<hint> methods

/// `Expr._eval_expand_complex(**hints)`.
pub(crate) fn expr_eval_expand_complex(e: &Expr, hints: &Hints) -> Expr {
    let (real, imag) = e
        .as_real_imag_with(
            !hints.get("deep").is_some_and(|_| !hints.is_set("deep")),
            hints,
        )
        .unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "cannot unpack non-iterable NoneType object",
            )
        });
    ops::add(&real, &ops::mul(&s::imaginary_unit(), &imag))
}

/// `Mul._expandsums(sums)`: `sums` holds the `args` of each factor (a sum,
/// or the one-element wrapper of a non-commutative factor).
fn expandsums(sums: &[Vec<Expr>]) -> Vec<Expr> {
    if let [one] = sums {
        return one.clone();
    }
    let half = sums.len() / 2;
    let left = expandsums(&sums[..half]);
    let right = expandsums(&sums[half..]);
    let terms = left
        .iter()
        .flat_map(|a| right.iter().map(move |b| mul(vec![a.clone(), b.clone()])))
        .collect();
    // it may have collapsed down to one term
    add(terms).add_args()
}

/// Whether `e` is a product that `_eval_expand_mul` takes apart and puts
/// together again as it was: a number, then symbols, `sin`, `cos` and whole
/// powers of these, all different and in the order of a product. (Most of the
/// products that `TR8` and `TR10` multiply out are.)
fn is_plain_product(e: &Expr) -> bool {
    if !e.is_cls(C::Mul) || e.args().len() < 2 || !crate::ctx::evaluate() {
        return false;
    }
    let args = e.args();
    let first = &args[0];
    let rest = match first.is_Rational() {
        true if first.p().is_zero() || first.is_cls(C::One) => return false,
        true => &args[1..],
        false => args,
    };
    let is_base = |x: &Expr| {
        matches!(x.cls(), C::Symbol | C::Dummy | C::Sin | C::Cos)
            && !x.has_hooks()
            && x.is_commutative() == Some(true)
    };
    let is_power = |x: &Expr| x.is_Pow() && x.arg(1).is_Integer() && x.arg(1).p() > Int::from(1);
    let mut bases: Vec<&Expr> = Vec::with_capacity(rest.len());
    for (i, x) in rest.iter().enumerate() {
        let b = if is_power(x) { x.arg(0) } else { x };
        if x.has_hooks()
            || !is_base(b)
            || i > 0 && compare(&rest[i - 1], x) != Ordering::Less
            || bases.contains(&b)
        {
            return false;
        }
        bases.push(b);
    }
    true
}

/// `Mul._eval_expand_mul(**hints)`.
pub(crate) fn mul_eval_expand_mul(e: &Expr, hints: &Hints) -> Expr {
    if is_plain_product(e) {
        return e.clone();
    }
    // Handle things like 1/(x*(x + 1)), which are automatically converted
    // to 1/x*1/(x + 1)
    // default matches fraction's default
    let (mut n, mut d) = fraction(e, hints.is_set("exact"));
    if d.is_Mul() {
        [n, d] = [n, d].map(|i| {
            if i.is_Mul() {
                mul_eval_expand_mul(&i, hints)
            } else {
                i
            }
        });
    }
    let expr = ops::div(&n, &d);
    if !expr.is_Mul() {
        return expr;
    }

    let mut plain = Vec::new();
    let mut sums: Vec<Vec<Expr>> = Vec::new();
    let mut rewrite = false;
    for factor in expr.args() {
        if factor.is_Add() {
            sums.push(factor.args().to_vec());
            rewrite = true;
        } else if factor.is_commutative() == Some(true) {
            plain.push(factor.clone());
        } else {
            sums.push(vec![factor.clone()]); // Wrapper
        }
    }

    if !rewrite {
        return expr;
    }
    // self.func
    let func = |v| match e.cls() {
        C::MatMul => crate::matrices::expressions::mat_mul(v),
        _ => mul(v),
    };
    let plain = func(plain);
    // (sums is not empty: rewrite is set)
    let deep = hints.is_set("deep");
    let args = expandsums(&sums)
        .into_iter()
        .map(|term| {
            let t = func(vec![plain.clone(), term]);
            if deep && t.is_Mul() && t.args().iter().any(Expr::is_Add) {
                mul_eval_expand_mul(&t, &Hints::default())
            } else {
                t
            }
        })
        .collect();
    add(args)
}

/// `Add._all_nonneg_or_nonppos()`.
fn all_nonneg_or_nonppos(e: &Expr) -> bool {
    let (mut nn, mut np) = (false, false);
    for a in e.args() {
        if a.is_nonnegative() == Some(true) {
            if np {
                return false;
            }
            nn = true;
        } else if a.is_nonpositive() == Some(true) {
            if nn {
                return false;
            }
            np = true;
        } else {
            return false;
        }
    }
    true
}

/// `e.expand(deep=deep, modulus=modulus, **hints)`.
pub fn expand_modulus(e: &Expr, deep: bool, hints: &Hints, modulus: &Expr) -> Expr {
    if hints.is_set("frac") || hints.is_set("numer") || hints.is_set("denom") {
        not_ported("expand of a fraction with a modulus");
    }
    let expanded = e.expand(deep, hints);
    if !modulus.is_Integer() || modulus.is_positive() != Some(true) {
        crate::error::raise(
            crate::error::ErrorKind::ValueError,
            format!("modulus must be a positive integer, got {modulus}"),
        );
    }
    let mut terms = Vec::new();
    for term in expanded.add_args() {
        let (coeff, tail) = term.as_coeff_Mul(true);
        let coeff = ops::rem(&coeff, modulus);
        if coeff.truthy() {
            terms.push(ops::mul(&coeff, &tail));
        }
    }
    crate::add::add(terms)
}

/// `Pow._eval_expand_power_exp(**hints)`: `a**(n + m) -> a**n*a**m`.
pub(crate) fn pow_eval_expand_power_exp(p: &Expr, hints: &Hints) -> Expr {
    let (b, e) = (p.arg(0), p.arg(1));
    if b == &s::exp1() && e.is_cls(C::Sum) && e.is_commutative() == Some(true) {
        return crate::rewrite_sums::exp_of_sum(e, |x| pow(b, x));
    }
    if e.is_Add()
        && (hints.is_set("force") || b.is_zero() == Some(false) || all_nonneg_or_nonppos(e))
    {
        if e.is_commutative() == Some(true) {
            return mul(e.args().iter().map(|x| pow(b, x)).collect());
        }
        if b.is_commutative() == Some(true) {
            let (c, nc): (Vec<Expr>, Vec<Expr>) = e
                .args()
                .iter()
                .cloned()
                .partition(|x| x.is_commutative() == Some(true));
            if !c.is_empty() {
                return ops::mul(
                    &mul(c.iter().map(|x| pow(b, x)).collect()),
                    &ops::pow(b, &crate::add::from_args(nc, None)),
                );
            }
        }
    }
    p.clone()
}

/// `Pow._eval_expand_power_base(**hints)`.
pub(crate) fn pow_eval_expand_power_base(p: &Expr, hints: &Hints) -> Expr {
    crate::power::expand_power_base_with(p, hints.is_set("force"))
}

/// `Pow._eval_expand_multinomial(**hints)`:
/// `(a + b + ..)**n -> a**n + n*a**(n-1)*b + ..` for a nonzero integer `n`.
pub(crate) fn pow_eval_expand_multinomial(p: &Expr, hints: &Hints) -> Expr {
    let (base, exp) = (p.arg(0), p.arg(1));
    if exp.is_Rational() && exp.p().is_positive() && base.is_Add() {
        if !exp.is_Integer() {
            let n = exp.p().floor_div(&exp.q()).expect("q > 0");
            if n.is_zero() {
                return p.clone();
            }
            let n = Expr::integer(n);
            let radical = pow(base, &ops::sub(exp, &n));
            let mut expanded_base_n = pow(base, &n);
            if expanded_base_n.is_Pow() {
                expanded_base_n = pow_eval_expand_multinomial(&expanded_base_n, &Hints::default());
            }
            return add(expanded_base_n
                .add_args()
                .iter()
                .map(|term| ops::mul(term, &radical))
                .collect());
        }
        let n = exp.p();
        if base.is_commutative() == Some(true) {
            let (order_terms, other_terms): (Vec<Expr>, Vec<Expr>) =
                base.args().iter().cloned().partition(Expr::is_Order);
            if !order_terms.is_empty() {
                // (f(x) + O(x^n))^m -> f(x)^m + m*f(x)^{m-1} *O(x^n)
                let (f, o) = (add(other_terms), add(order_terms));
                let times_o = |g: &Expr| ops::mul(&ops::mul(exp, g), &o);
                if n == Int::small(2) {
                    let square = expand_multinomial(&pow(&f, exp), false);
                    return ops::add(&square, &times_o(&f));
                }
                let power = pow(&f, &ops::sub(exp, &s::one()));
                let g = expand_multinomial(&power, false);
                return ops::add(&expand_mul(&ops::mul(&f, &g), false), &times_o(&g));
            }
            if base.is_number() {
                // Efficiently expand expressions of the form (a + b*I)**n
                // where 'a' and 'b' are real numbers and 'n' is integer.
                let (a, b) = base.as_real_imag();
                if a.is_Rational() && b.is_Rational() {
                    return complex_int_power(&a, &b, &n);
                }
            }
            // (x + y)**3 -> x**3 + 3*x**2*y + 3*x*y**2 + y**3
            let n = n
                .as_i64()
                .filter(|&n| n < 1 << 24)
                .unwrap_or_else(|| not_ported("multinomial expansion with a huge exponent"));
            let gens = base.args();
            return add(multinomial_coefficients(gens.len(), n)
                .iter()
                .map(|(monom, coeff)| {
                    // basic_from_dict
                    let mut term = vec![Expr::integer(coeff.clone())];
                    for (g, &m) in gens.iter().zip(monom) {
                        if m != 0 {
                            term.push(pow(g, &Expr::integer(m)));
                        }
                    }
                    mul(term)
                })
                .collect());
        }
        let cross = |other: &[Expr]| {
            add(base
                .args()
                .iter()
                .flat_map(|f| other.iter().map(move |g| ops::mul(f, g)))
                .collect())
        };
        if n == Int::small(2) {
            return cross(base.args());
        }
        let pw = pow(base, &Expr::integer(n - 1));
        let multi = match pw.cls() {
            C::Pow => pow_eval_expand_multinomial(&pw, &Hints::default()),
            _ => raise(
                ErrorKind::AttributeError,
                "no attribute '_eval_expand_multinomial'",
            ),
        };
        if multi.is_Add() {
            return cross(multi.args());
        }
        return cross(&[multi]);
    } else if exp.is_Rational() && exp.p().is_negative() && base.is_Add() && exp.p().abs() > exp.q()
    {
        let pw = pow(base, &ops::neg(exp));
        let ex = match pw.cls() {
            C::Pow => pow_eval_expand_multinomial(&pw, &Hints::default()),
            _ => raise(
                ErrorKind::AttributeError,
                "no attribute '_eval_expand_multinomial'",
            ),
        };
        return ops::reflected::div(&s::one(), &ex);
    } else if exp.is_Add()
        && base.is_Number()
        && (hints.is_set("force") || base.is_zero() == Some(false) || all_nonneg_or_nonppos(exp))
    {
        //  a + b      a  b
        //  n      --> n  n, where n, a, b are Numbers
        let mut coeff = Vec::new();
        let mut tail = Vec::new();
        for term in exp.args() {
            if term.is_Number() {
                coeff.push(pow(base, term));
            } else {
                tail.push(term.clone());
            }
        }
        coeff.push(pow(base, &crate::add::from_args(tail, None)));
        return mul(coeff);
    }
    p.clone()
}

/// The `(a + b*I)**n` loop of `Pow._eval_expand_multinomial`, for
/// Rationals `a` and `b`.
fn complex_int_power(a: &Expr, b: &Expr, n: &Int) -> Expr {
    let en = Expr::integer(n.clone());
    let kpow = |q: Int| pow(&Expr::integer(q), &en);
    let (k, mut a, mut b) = if !a.is_Integer() {
        if !b.is_Integer() {
            (
                Some(kpow(&a.q() * &b.q())),
                &a.p() * &b.q(),
                &a.q() * &b.p(),
            )
        } else {
            (Some(kpow(a.q())), a.p(), &a.q() * &b.p())
        }
    } else if !b.is_Integer() {
        (Some(kpow(b.q())), &a.p() * &b.q(), b.p())
    } else {
        (None, a.p(), b.p())
    };
    let (mut c, mut d) = (Int::ONE, Int::ZERO);
    let mut n = n.clone();
    while !n.is_zero() {
        if n.is_odd() {
            (c, d) = (&(&a * &c) - &(&b * &d), &(&b * &c) + &(&a * &d));
            n = n - 1;
        }
        (a, b) = (&(&a * &a) - &(&b * &b), &(&a * &b) * &Int::small(2));
        n = n.floor_div(&Int::small(2)).expect("2 != 0");
    }
    let i = ops::mul(&s::imaginary_unit(), &Expr::integer(d));
    match k {
        Some(k) if k != s::one() => ops::add(&ops::div(&Expr::integer(c), &k), &ops::div(&i, &k)),
        _ => ops::reflected::add(&Expr::integer(c), &i),
    }
}

// ---------------------------------------------------------------------------
// ntheory.multinomial

/// `binomial_coefficients(n)`: `{(k1, k2): C(n, k1)}` with `k1 + k2 = n`,
/// in the dict's insertion order.
pub fn binomial_coefficients(n: i64) -> PyDict<Vec<i64>, Int> {
    rsympy_ntheory::binomial_coefficients(n)
        .into_iter()
        .collect()
}

/// `multinomial_coefficients(m, n)`, in the dict's insertion order.
pub fn multinomial_coefficients(m: usize, n: i64) -> PyDict<Vec<i64>, Int> {
    rsympy_ntheory::multinomial_coefficients(m, n)
        .into_iter()
        .collect()
}

/// `_mexpand(expr)`: multinomials expanded, and then products.
pub fn mexpand(expr: &Expr) -> Expr {
    mexpand_with(expr, false)
}

/// `_mexpand(expr, recursive)` (`sympy.core.function`): multinomials, then
/// products; with `recursive` until nothing changes.
pub fn mexpand_with(expr: &Expr, recursive: bool) -> Expr {
    let mut expr = expr.clone();
    loop {
        let was = expr;
        expr = expand_mul(&expand_multinomial(&was, true), true);
        if !recursive || crate::numbers::py_eq(&was, &expr) {
            return expr;
        }
    }
}
