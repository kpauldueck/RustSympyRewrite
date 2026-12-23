//! `Expr.expand` (`sympy.core.expr`) and the `_eval_expand_*` methods of
//! `core`: `Mul._eval_expand_mul`, `Pow._eval_expand_multinomial`,
//! `Pow._eval_expand_power_exp` (`Pow._eval_expand_power_base` lives in
//! [`crate::power`]). Function classes' methods are found through the
//! registry of [`crate::functions`].

use std::collections::HashMap;

use rsympy_num::Int;

use crate::add::{add, add_with};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::power::pow;
use crate::py::PyDict;

/// The hints `Expr.expand` turns on by default.
const DEFAULT_HINTS: [&str; 6] = [
    "power_base",
    "power_exp",
    "mul",
    "log",
    "multinomial",
    "basic",
];

/// `hints.get(name, False)` as a truth value.
fn hint(hints: &Hints, name: &str) -> bool {
    match hints.get(name) {
        None | Some(HintValue::None) => false,
        Some(HintValue::Bool(b)) => *b,
        Some(HintValue::Int(i)) => !i.is_zero(),
        Some(HintValue::Expr(e)) => e.truthy(),
    }
}

impl Expr {
    /// `self.expand()`.
    pub fn expand(&self) -> Expr {
        expand(self, true, &Hints::default())
    }
}

/// `expr.expand(deep, **hints)`: the hints not given keep their defaults
/// (`power_base`, `power_exp`, `mul`, `log`, `multinomial` and `basic` are
/// on). `modulus`, `frac`, `numer` and `denom` are not ported.
pub fn expand(expr: &Expr, deep: bool, given: &Hints) -> Expr {
    let mut hints = given.clone();
    for name in DEFAULT_HINTS {
        if hints.get(name).is_none() {
            hints.set(name, HintValue::Bool(true));
        }
    }
    for name in ["modulus", "frac", "numer", "denom"] {
        if hint(&hints, name) {
            not_ported(format!("expand({name}=...)"));
        }
    }

    // Make multinomial come before mul
    let key = |h: &str| -> String {
        if h == "mul" {
            "mulz".to_string()
        } else {
            h.to_string()
        }
    };
    let mut names: Vec<String> = hints.0.iter().map(|(k, _)| k.clone()).collect();
    names.sort_by_key(|h| key(h));

    let mut expr = expr.clone();
    for name in &names {
        if hint(&hints, name) {
            expr = expand_hint(&expr, name, deep, &hints).0;
        }
    }
    loop {
        let was = expr.clone();
        for name in ["multinomial", "mul", "log"] {
            if hint(&hints, name) {
                expr = expand_hint(&expr, name, deep, &hints).0;
            }
        }
        if expr == was {
            return expr;
        }
    }
}

/// The one-hint wrappers of `core.function`: every default hint off but
/// `name`.
fn expand_only(expr: &Expr, name: &str, deep: bool) -> Expr {
    let hints = Hints(
        DEFAULT_HINTS
            .iter()
            .map(|h| (h.to_string(), HintValue::Bool(*h == name)))
            .collect(),
    );
    expand(expr, deep, &hints)
}

/// `expand_mul(expr, deep)`.
pub fn expand_mul(expr: &Expr, deep: bool) -> Expr {
    expand_only(expr, "mul", deep)
}

/// `expand_multinomial(expr, deep)`.
pub fn expand_multinomial(expr: &Expr, deep: bool) -> Expr {
    expand_only(expr, "multinomial", deep)
}

/// `Expr._expand_hint(expr, '_eval_expand_' + hint, deep, **hints)`: the
/// expanded expression, and whether anything was expanded.
fn expand_hint(expr: &Expr, name: &str, deep: bool, hints: &Hints) -> (Expr, bool) {
    let mut expr = expr.clone();
    let mut hit = false;
    if deep && !expr.args().is_empty() && !expr.is_Atom() {
        let mut sargs = Vec::with_capacity(expr.args().len());
        for arg in expr.args() {
            let (arg, arghit) = expand_hint(arg, name, true, hints);
            hit |= arghit;
            sargs.push(arg);
        }
        if hit {
            expr = expr.func(sargs);
        }
    }
    if let Some(new) = eval_expand(&expr, name, hints)
        && new != expr
    {
        return (new, true);
    }
    (expr, hit)
}

/// `expr._eval_expand_<name>(**hints)`: `None` when the class has no such
/// method.
fn eval_expand(e: &Expr, name: &str, hints: &Hints) -> Option<Expr> {
    match (e.cls(), name) {
        (C::Mul, "mul") => Some(eval_expand_mul(e, hint(hints, "exact"))),
        (C::Pow, "multinomial") => Some(eval_expand_multinomial(e, hint(hints, "force"))),
        (C::Pow, "power_exp") => Some(eval_expand_power_exp(e, hint(hints, "force"))),
        (C::Pow, "power_base") => Some(crate::power::expand_power_base_with(
            e,
            hint(hints, "force"),
        )),
        _ => crate::functions::default_eval_expand(e, name, hints),
    }
}

/// `Add.make_args(e)`.
pub(crate) fn add_make_args(e: &Expr) -> Vec<Expr> {
    if e.is_Add() {
        e.args().to_vec()
    } else {
        vec![e.clone()]
    }
}

/// `Mul._expandsums(sums)`; each entry holds the args of one sum (or the
/// single factor SymPy wraps in a `Basic`).
fn expandsums(sums: &[Vec<Expr>]) -> Vec<Expr> {
    let l = sums.len();
    if l == 1 {
        return sums[0].clone();
    }
    let left = expandsums(&sums[..l / 2]);
    let right = expandsums(&sums[l / 2..]);
    let mut terms = Vec::with_capacity(left.len() * right.len());
    for a in &left {
        for b in &right {
            terms.push(mul(vec![a.clone(), b.clone()]));
        }
    }
    // it may have collapsed down to one term
    add_make_args(&add(terms))
}

/// `Mul._eval_expand_mul(exact=exact)`. Its `deep` hint is never set:
/// `Expr._expand_hint` keeps `deep` for itself.
pub fn eval_expand_mul(e: &Expr, exact: bool) -> Expr {
    // Handle things like 1/(x*(x + 1)), which are automatically converted
    // to 1/x*1/(x + 1)
    let (mut n, mut d) = crate::exprtools::fraction(e, exact);
    if d.is_Mul() {
        let sub = |i: &Expr| {
            if i.is_Mul() {
                eval_expand_mul(i, exact)
            } else {
                i.clone()
            }
        };
        (n, d) = (sub(&n), sub(&d));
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
            sums.push(vec![factor.clone()]);
        }
    }
    if !rewrite {
        return expr;
    }
    let plain = mul(plain);
    add(expandsums(&sums)
        .into_iter()
        .map(|term| mul(vec![plain.clone(), term]))
        .collect())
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

/// `Pow._eval_expand_power_exp(force=force)`: `a**(n + m) -> a**n*a**m`.
pub fn eval_expand_power_exp(p: &Expr, force: bool) -> Expr {
    let (b, e) = (p.arg(0), p.arg(1));
    if b.is_cls(C::Exp1) && e.is_cls(C::Sum) {
        not_ported("Pow._eval_expand_power_exp of E**Sum (needs Product)");
    }
    if e.is_Add() && (force || b.is_zero() == Some(false) || all_nonneg_or_nonppos(e)) {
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
                let c = mul(c.iter().map(|x| pow(b, x)).collect());
                return ops::mul(&c, &ops::pow(b, &crate::add::from_args(nc, None)));
            }
        }
    }
    p.clone()
}

/// `Pow._eval_expand_multinomial(force=force)`:
/// `(a + b + ..)**n -> a**n + n*a**(n-1)*b + ..`, `n` a nonzero integer.
pub fn eval_expand_multinomial(p: &Expr, force: bool) -> Expr {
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
                expanded_base_n = eval_expand_multinomial(&expanded_base_n, false);
            }
            return add(add_make_args(&expanded_base_n)
                .iter()
                .map(|term| ops::mul(term, &radical))
                .collect());
        }

        let n = exp.p();
        if base.is_commutative() == Some(true) {
            if base.args().iter().any(Expr::is_Order) {
                not_ported("Pow._eval_expand_multinomial with Order terms");
            }
            if base.is_number()
                && let Some(r) = expand_complex_power(base, &n)
            {
                return r;
            }
            let gens = base.args();
            let n = n
                .as_i64()
                .filter(|&n| n < 1 << 24)
                .unwrap_or_else(|| not_ported("multinomial expansion of a huge power"));
            // basic_from_dict(multinomial_coefficients(len(p), n), *p)
            let terms = multinomial_coefficients(gens.len(), n)
                .into_iter()
                .map(|(monom, coeff)| {
                    let mut term = vec![Expr::integer(coeff)];
                    for (g, &m) in gens.iter().zip(&monom) {
                        if m != 0 {
                            term.push(pow(g, &Expr::integer(m)));
                        }
                    }
                    mul(term)
                })
                .collect();
            return add(terms);
        }
        let products = |right: &[Expr]| -> Expr {
            let mut terms = Vec::new();
            for f in base.args() {
                for g in right {
                    terms.push(ops::mul(f, g));
                }
            }
            add(terms)
        };
        if n == 2 {
            return products(base.args());
        }
        let multi = ops::pow(base, &Expr::integer(&n - 1));
        // (base**(n - 1) is a Pow: base is a non-commutative Add)
        let multi = eval_expand_multinomial(&multi, false);
        return products(&add_make_args(&multi));
    }
    if exp.is_Rational() && exp.p().is_negative() && base.is_Add() && exp.p().abs() > exp.q() {
        let inv = pow(base, &ops::neg(exp));
        if !inv.is_Pow() {
            crate::error::raise(
                crate::error::ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute '_eval_expand_multinomial'",
                    inv.class_name()
                ),
            );
        }
        return ops::div(&s::one(), &eval_expand_multinomial(&inv, false));
    }
    if exp.is_Add()
        && base.is_Number()
        && (force || base.is_zero() == Some(false) || all_nonneg_or_nonppos(exp))
    {
        //  a + b      a  b
        //  n      --> n  n, where n, a, b are Numbers
        // XXX should be in expand_power_exp?
        let (mut coeff, mut tail) = (Vec::new(), Vec::new());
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

/// The `(a + b*I)**n` branch of `Pow._eval_expand_multinomial`, with
/// rational `a` and `b` and a positive integer `n` (`None` for any other
/// number `base`).
fn expand_complex_power(base: &Expr, n: &Int) -> Option<Expr> {
    let (a, b) = base.as_real_imag();
    if !a.is_Rational() || !b.is_Rational() {
        return None;
    }
    let n_expr = Expr::integer(n.clone());
    // k = None stands for the int 1
    let (mut a, mut b, k) = if !a.is_Integer() {
        if !b.is_Integer() {
            let k = pow(&Expr::integer(&a.q() * &b.q()), &n_expr);
            (&a.p() * &b.q(), &a.q() * &b.p(), Some(k))
        } else {
            let k = pow(&Expr::integer(a.q()), &n_expr);
            (a.p(), &a.q() * &b.p(), Some(k))
        }
    } else if !b.is_Integer() {
        let k = pow(&Expr::integer(b.q()), &n_expr);
        (&a.p() * &b.q(), b.p(), Some(k))
    } else {
        (a.p(), b.p(), None)
    };
    let (mut c, mut d) = (Int::ONE, Int::ZERO);
    let mut n = n
        .as_u64()
        .unwrap_or_else(|| not_ported("expansion of a huge complex power"));
    while n != 0 {
        if n & 1 == 1 {
            (c, d) = (&(&a * &c) - &(&b * &d), &(&b * &c) + &(&a * &d));
            n -= 1;
        }
        (a, b) = (&(&a * &a) - &(&b * &b), &(&Int::small(2) * &a) * &b);
        n /= 2;
    }
    let i = s::imaginary_unit();
    let id = ops::mul(&i, &Expr::integer(d));
    let c = Expr::integer(c);
    Some(match k {
        // c + I*d with an int c: I*d's __radd__, Add(c, I*d)
        None => add(vec![c, id]),
        Some(k) if k.is_cls(C::One) => add(vec![c, id]),
        Some(k) => ops::add(&ops::div(&c, &k), &ops::div(&id, &k)),
    })
}

/// `multinomial_coefficients(m, n)` (`sympy.ntheory.multinomial`), in the
/// order of SymPy's dict.
pub fn multinomial_coefficients(m: usize, n: i64) -> Vec<(Vec<i64>, Int)> {
    if m == 0 {
        return if n != 0 {
            vec![]
        } else {
            vec![(vec![], Int::ONE)]
        };
    }
    if m == 2 {
        return binomial_coefficients(n);
    }
    if m as i64 >= 2 * n && n > 1 {
        return multinomial_iterator(m, n);
    }
    let mut t = vec![0i64; m];
    t[0] = n;
    let mut r: PyDict<Vec<i64>, Int> = PyDict::new();
    r.insert(t.clone(), Int::ONE);
    // j will be the leftmost nonzero position
    let mut j = if n != 0 { 0 } else { m };
    // enumerate tuples in co-lex order
    while j < m - 1 {
        // compute next tuple
        let tj = t[j];
        if j != 0 {
            t[j] = 0;
            t[0] = tj;
        }
        let (start, mut v);
        if tj > 1 {
            t[j + 1] += 1;
            j = 0;
            start = 1;
            v = Int::ZERO;
        } else {
            j += 1;
            start = j + 1;
            v = r.get(&t).expect("an earlier tuple").clone();
            t[j] += 1;
        }
        // compute the value
        // NB: the initialization of v was done above
        for k in start..m {
            if t[k] != 0 {
                t[k] -= 1;
                v = &v + r.get(&t).expect("an earlier tuple");
                t[k] += 1;
            }
        }
        t[0] -= 1;
        let c = (&v * &Int::from(tj))
            .floor_div(&Int::from(n - t[0]))
            .expect("n > t[0]");
        r.insert(t.clone(), c);
    }
    r.into_iter().collect()
}

/// `binomial_coefficients(n)`, in the order of SymPy's dict.
fn binomial_coefficients(n: i64) -> Vec<(Vec<i64>, Int)> {
    let mut d: PyDict<Vec<i64>, Int> = PyDict::new();
    d.insert(vec![0, n], Int::ONE);
    d.insert(vec![n, 0], Int::ONE);
    let mut a = Int::ONE;
    for k in 1..=n / 2 {
        a = (&a * &Int::from(n - k + 1))
            .floor_div(&Int::from(k))
            .expect("k > 0");
        // d[k, n - k] = d[n - k, k] = a assigns left to right
        d.insert(vec![k, n - k], a.clone());
        d.insert(vec![n - k, k], a.clone());
    }
    d.into_iter().collect()
}

/// `multinomial_coefficients_iterator(m, n)` for `m >= 2*n`, `n > 1`.
fn multinomial_iterator(m: usize, n: i64) -> Vec<(Vec<i64>, Int)> {
    let strip = |t: &[i64]| -> Vec<i64> { t.iter().copied().filter(|&x| x != 0).collect() };
    let mc: HashMap<Vec<i64>, Int> = multinomial_coefficients(n as usize, n)
        .into_iter()
        .map(|(k, v)| (strip(&k), v))
        .collect();
    let mut t = vec![0i64; m];
    t[0] = n;
    let mut out = vec![(t.clone(), mc[&strip(&t)].clone())];
    let mut j = 0; // j will be the leftmost nonzero position
    // enumerate tuples in co-lex order
    while j < m - 1 {
        // compute next tuple
        let tj = t[j];
        if j != 0 {
            t[j] = 0;
            t[0] = tj;
        }
        if tj > 1 {
            t[j + 1] += 1;
            j = 0;
        } else {
            j += 1;
            t[j] += 1;
        }
        t[0] -= 1;
        out.push((t.clone(), mc[&strip(&t)].clone()));
    }
    out
}

/// `Add(x, y, evaluate=False)`.
pub(crate) fn add_unevaluated(x: Expr, y: Expr) -> Expr {
    add_with(vec![x, y], false)
}
