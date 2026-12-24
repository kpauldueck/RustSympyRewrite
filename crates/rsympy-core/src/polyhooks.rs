//! The calls of `simplify`, `series` and `calculus` into code that is not
//! in this crate yet (`sympy.polys`, solvers, integrals). Each is one
//! function with SymPy's name, so connecting the real one changes one line.
//!
//! Until then the code around the calls is tested with SymPy's own answers:
//! `oracle/polyrec.py` records what each call gave while a vector ran, and
//! [`with_answers`] makes the hooks give the same (and `NotPortedYet` for a
//! question SymPy did not ask, so a wrong intermediate result shows). Once a
//! hook calls the real function, the recording is simply not read.

use std::cell::RefCell;
use std::collections::HashMap;
use std::rc::Rc;

use crate::add::add;
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::{factor_terms, gcd_terms_seq};
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::simplify::signsimp;
use crate::testing;

// ---------------------------------------------------------------------------
// recorded answers

/// Recorded answers: `(function, arguments)` to a list of encoded values.
/// The arguments are joined by `" | "`, and their Dummies are numbered in
/// order of appearance (see `number_dummies`), as are the answer's. A
/// single `"!TypeError"` is an exception.
pub type Answers = HashMap<(String, String), Vec<String>>;

thread_local! {
    static ANSWERS: RefCell<Option<Rc<Answers>>> = const { RefCell::new(None) };
}

/// Runs `f` with the hooks answering from `answers`.
pub fn with_answers<T>(answers: Rc<Answers>, f: impl FnOnce() -> T) -> T {
    struct Restore(Option<Rc<Answers>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            let old = self.0.take();
            ANSWERS.with(|a| *a.borrow_mut() = old);
        }
    }
    let _restore = Restore(ANSWERS.with(|a| a.borrow_mut().replace(answers)));
    f()
}

/// `text` with the n-th distinct Dummy number it mentions replaced by
/// `replace(n, number)`. The numbers are those in `dummy_index=<number>` and
/// in the automatic names `'Dummy_<number>'`.
fn map_dummies(text: &str, mut replace: impl FnMut(usize, &str) -> String) -> String {
    const PREFIXES: [&str; 2] = ["dummy_index=", "'Dummy_"];
    let next = |t: &str| {
        let ends = PREFIXES.iter().filter_map(|p| Some(t.find(p)? + p.len()));
        ends.min()
    };
    let mut seen: Vec<&str> = Vec::new();
    let mut out = String::new();
    let mut rest = text;
    while let Some(start) = next(rest) {
        let digits = rest[start..].bytes().take_while(u8::is_ascii_digit).count();
        out.push_str(&rest[..start]);
        if digits > 0 {
            let number = &rest[start..start + digits];
            let n = seen.iter().position(|s| *s == number).unwrap_or_else(|| {
                seen.push(number);
                seen.len() - 1
            });
            out.push_str(&replace(n, number));
        }
        rest = &rest[start + digits..];
    }
    out.push_str(rest);
    out
}

/// `text` with its Dummies numbered 0, 1, ... in order of appearance, and
/// the numbers they had.
fn number_dummies(text: &str) -> (String, Vec<String>) {
    let mut indices: Vec<String> = Vec::new();
    let text = map_dummies(text, |n, index| {
        if n == indices.len() {
            indices.push(index.to_string());
        }
        n.to_string()
    });
    (text, indices)
}

/// The recorded answer to `name(args)`, if answers are installed. The
/// arguments that are not expressions are in `extra`, as text.
fn recorded(name: &str, args: &[Expr], extra: &[&str]) -> Option<Vec<String>> {
    let answers = ANSWERS.with(|a| a.borrow().clone())?;
    let mut texts: Vec<String> = args.iter().map(testing::encode).collect();
    texts.extend(extra.iter().map(|t| t.to_string()));
    let (key, indices) = number_dummies(&texts.join(" | "));
    let Some(answer) = answers.get(&(name.to_string(), key.clone())) else {
        not_ported(format!("no recorded answer for {name}({key})"));
    };
    if let [one] = answer.as_slice()
        && let Some(error) = one.strip_prefix('!')
    {
        let kinds = [
            ErrorKind::PolynomialError,
            ErrorKind::PolificationFailed,
            ErrorKind::TypeError,
            ErrorKind::ValueError,
            ErrorKind::AttributeError,
            ErrorKind::ZeroDivisionError,
            ErrorKind::NotImplementedError,
        ];
        match kinds.iter().find(|k| k.python_name() == error) {
            Some(k) => raise(*k, format!("{name}: as recorded")),
            None => not_ported(format!("a recorded {error} of {name}")),
        }
    }
    let restore = |t: &String| {
        map_dummies(t, |_, n| {
            let n: usize = n.parse().expect("a Dummy's number");
            indices[n].clone()
        })
    };
    Some(answer.iter().map(restore).collect())
}

/// A hook of `sympy.polys` that takes expressions and gives one.
fn hook(name: &str, args: &[Expr]) -> Expr {
    hook_of("sympy.polys", name, args)
}

/// A hook of `module` that takes expressions and gives one.
fn hook_of(module: &str, name: &str, args: &[Expr]) -> Expr {
    match recorded(name, args, &[]).as_deref() {
        Some([one]) => testing::parse(one),
        Some(_) => panic!("the recorded answer of {name} is no expression"),
        None => not_ported(format!("{name} ({module})")),
    }
}

// ---------------------------------------------------------------------------
// the hooks

/// `cancel(e)`.
pub fn cancel(e: &Expr) -> Expr {
    known_cancel(e).unwrap_or_else(|| hook("cancel", std::slice::from_ref(e)))
}

/// `cancel(e)` where it takes no gcd.
fn known_cancel(original: &Expr) -> Option<Expr> {
    let e = &signsimp(original, None);
    // built with evaluate=False: 1 + I*I
    if e.is_Add() && e.args().iter().all(is_gaussian) {
        let terms = e.args().iter().map(|t| match t.is_Mul() {
            true => crate::mul::mul(t.args().to_vec()),
            false => t.clone(),
        });
        return Some(crate::add::add(terms.collect()));
    }
    if e.is_Number()
        || e.is_Relational()
        || !e.is_a(Tag::Expr)
        || !e.has_cls(C::Piecewise) && is_cancelled(e)
    {
        return Some(e.clone());
    }
    // SymPy factors, then the Poly expands: also inside of the generators
    if e.is_commutative() == Some(true) && !e.has_cls(C::Piecewise) {
        let f = factor_terms(e, true, false, false, true).expand(true, &Hints::default());
        let is_polynomial = |t: &Expr| {
            is_term_of(t, !f.is_Add(), &|_| true)
                && !(f.is_Add() && t.mul_args().iter().any(|f| f.is_cls(C::ImaginaryUnit)))
        };
        if f.add_args().iter().all(is_polynomial) && f.expand(true, &Hints::default()) == f {
            return Some(f);
        }
    }
    if e.has_cls(C::Piecewise) {
        return None;
    }
    let made = !e.mul_args().iter().any(Expr::is_Add);
    let e = expand_generators(e);
    if is_quotient(&e, made) {
        return Some(e);
    }
    linear_quotient(&e)
}

/// `e` with the functions among its factors as `cancel` has them in a Poly:
/// after `signsimp`, `factor_terms` and `expand`. `log(4)/x` is
/// `2*log(2)/x` there.
fn expand_generators(e: &Expr) -> Expr {
    let expands = |f: &Expr| f.is_Function() && !f.is_a(Tag::ExpBase);
    let expand = |f: &Expr| {
        if expands(f) {
            f.expand(true, &Hints::default())
        } else if f.is_Pow() && expands(f.arg(0)) {
            crate::power::pow(&f.arg(0).expand(true, &Hints::default()), f.arg(1))
        } else {
            f.clone()
        }
    };
    let term = |t: &Expr| {
        let has_function = |f: &Expr| expands(f) || f.is_Pow() && expands(f.arg(0));
        if !t.mul_args().iter().any(has_function) {
            return t.clone();
        }
        let t = factor_terms(&signsimp(t, None), true, false, false, true);
        let old = t.mul_args().to_vec();
        let factors: Vec<Expr> = old.iter().map(expand).collect();
        match factors == old {
            true => t,
            false => crate::mul::mul(factors),
        }
    };
    if !e.is_Add() {
        return term(e);
    }
    let terms: Vec<Expr> = e.args().iter().map(term).collect();
    match terms == e.args() {
        true => e.clone(),
        false => crate::add::add(terms),
    }
}

/// Whether `e` is `S/(g*h**2*..)` for a sum `S` with integer coefficients
/// and generators `g`, `h` that are not in `S`: that has no common factor.
/// `made` says that the sum comes from `expand`, after the denominators of
/// `e` were taken apart: `1/log(5)` is a generator like another in it.
fn is_quotient(e: &Expr, made: bool) -> bool {
    let factors = e.mul_args().to_vec();
    let (sums, others): (Vec<&Expr>, Vec<&Expr>) = factors.iter().partition(|f| f.is_Add());
    let [sum] = sums[..] else {
        return false;
    };
    let term = |t: &Expr| {
        t.mul_args().iter().all(|f| {
            let base =
                if f.is_Pow() && f.arg(1).is_Integer() && (made || f.arg(1).p().is_positive()) {
                    f.arg(0)
                } else {
                    f
                };
            f.is_Integer() || is_generator(base)
        })
    };
    let denominator = |f: &&Expr| {
        f.is_Pow()
            && f.arg(1).is_Integer()
            && f.arg(1).p().is_negative()
            && is_generator(f.arg(0))
            && !sum.has(f.arg(0))
    };
    !others.is_empty() && others.iter().all(denominator) && sum.args().iter().all(term)
}

/// `cancel(p/q)` for sums `p` and `q` of functions with integer
/// coefficients, not all the same functions: linear polynomials, so without
/// a common factor. The leading coefficient of `q` becomes positive; its
/// leading generator is the first by name, as `_sort_gens` has them.
fn linear_quotient(e: &Expr) -> Option<Expr> {
    if e.is_Add() {
        // a/q + b/q
        let below = |f: &&Expr| f.is_Pow() && f.arg(0).is_Add() && *f.arg(1) == s::negative_one();
        let q = e.arg(0).mul_args().iter().find(below)?.clone();
        let above = |t: &Expr| {
            let (q, rest): (Vec<Expr>, Vec<Expr>) =
                t.mul_args().iter().cloned().partition(|f| *f == q);
            (q.len() == 1).then(|| crate::mul::mul(rest))
        };
        let p: Option<Vec<Expr>> = e.args().iter().map(above).collect();
        return linear_quotient(&ops::mul(&crate::add::add(p?), &q));
    }
    let factors = e.mul_args().to_vec();
    let is_denominator = |f: &&Expr| f.is_Pow() && *f.arg(1) == s::negative_one();
    let (below, above): (Vec<&Expr>, Vec<&Expr>) = factors.iter().partition(is_denominator);
    let ([p], [q]) = (&above[..], &below[..]) else {
        return None;
    };
    let linear = |p: &Expr| -> Option<Vec<(Expr, Expr)>> {
        let term = |t: &Expr| {
            let (c, g) = t.as_coeff_Mul(false);
            let name = g.to_string();
            let known = c.is_Integer()
                && (g == s::one() || g.is_Function() && is_generator(&g) && name.ends_with(')'));
            known.then_some((g, c))
        };
        p.is_Add().then(|| p.args().iter().map(term).collect())?
    };
    let (ps, qs) = (linear(p)?, linear(q.arg(0))?);
    let has = |terms: &[(Expr, Expr)], g: &Expr| terms.iter().any(|(h, _)| h == g);
    let same = ps.len() == qs.len() && ps.iter().all(|(g, _)| has(&qs, g));
    let unit = |(_, c): &(Expr, Expr)| *c == s::one() || *c == s::negative_one();
    if same || !ps.iter().chain(&qs).any(unit) {
        return None;
    }
    let generators = qs.iter().filter(|(g, _)| *g != s::one());
    let (_, leading) = generators.min_by_key(|(g, _)| g.to_string())?;
    if leading.p().is_positive() {
        return Some(e.clone());
    }
    let negated = |terms: &[(Expr, Expr)]| {
        crate::add::add(
            terms
                .iter()
                .map(|(g, c)| ops::mul(&ops::neg(c), g))
                .collect(),
        )
    };
    Some(ops::div(&negated(&ps), &negated(&qs)))
}

/// What a Poly has as a generator, if it has no `expand` hint left to follow.
fn is_generator(g: &Expr) -> bool {
    g.is_commutative() == Some(true)
        && !g.is_Number()
        && !g.is_cls(C::ImaginaryUnit)
        && (g.is_Atom()
            || g.is_Function()
                && !g.is_a(Tag::ExpBase)
                && !g.is_Piecewise()
                && g.expand(true, &Hints::default()) == *g)
}

/// `factor(e)`. A Rational multiple of a NumberSymbol is its own
/// factorization.
pub fn factor(e: &Expr) -> Expr {
    if e.is_a(Tag::Expr) {
        let (c, g) = e.as_coeff_Mul(true);
        if c.is_Rational() && g.is_NumberSymbol() {
            return e.clone();
        }
    }
    hook("factor", std::slice::from_ref(e))
}

/// Whether `cancel(e)` is known to be `e`: a term, or a sum of terms with
/// nothing in a denominator but integers.
fn is_cancelled(e: &Expr) -> bool {
    // a sum or product built with evaluate=False is worked out
    let evaluated = |e: &Expr| !(e.is_Add() || e.is_Mul()) || e.func(e.args().to_vec()) == *e;
    if !evaluated(e) || e.is_Add() && !e.args().iter().all(evaluated) {
        return false;
    }
    if !e.is_Add() {
        return is_term(e, true);
    }
    e.args()
        .iter()
        .all(|t| is_term(t, false) && !t.mul_args().iter().any(|f| f.is_cls(C::ImaginaryUnit)))
}

/// A product of Rationals and `I`.
fn is_gaussian(t: &Expr) -> bool {
    let known = |f: &Expr| f.is_Rational() || f.is_cls(C::ImaginaryUnit);
    t.mul_args().iter().all(known)
}

/// A rational times a product of rational powers of atoms and functions,
/// each a polynomial generator.
fn is_term(e: &Expr, denominators: bool) -> bool {
    is_term_of(e, denominators, &|g| {
        // a Poly expands its expression: log(4) is 2*log(2) there
        g.expand(true, &Hints::default()) == *g
            && g.args()
                .iter()
                .all(|a| a.is_a(Tag::Expr) && factor_terms(a, true, false, false, true) == *a)
    })
}

/// [`is_term`] with a condition on the functions among the generators.
fn is_term_of(e: &Expr, denominators: bool, stable: &dyn Fn(&Expr) -> bool) -> bool {
    let generator = |g: &Expr| {
        g.is_commutative() == Some(true)
            && !g.is_Number()
            && (g.is_Atom()
                || g.is_Function() && !g.is_a(Tag::ExpBase) && !g.is_Piecewise() && stable(g))
    };
    e.mul_args().iter().all(|f| {
        let power = f.is_Pow()
            && f.arg(1).is_Rational()
            && (denominators || f.arg(1).p().is_positive())
            && (f.arg(0).is_Integer() || generator(f.arg(0)));
        f.is_Rational() || generator(f) || power
    })
}

/// `together(e)` with its defaults (`sympy.polys.rationaltools`).
pub fn together(e: &Expr) -> Expr {
    together_with(e, false)
}

/// `together(e, deep=True)`.
pub fn together_deep(e: &Expr) -> Expr {
    together_with(e, true)
}

/// `together(e, deep=deep)`.
fn together_with(e: &Expr, deep: bool) -> Expr {
    let together = |e: &Expr| together_with(e, deep);
    if e.is_Atom() || e.is_Function() && !deep {
        e.clone()
    } else if e.is_Add() {
        let terms: Vec<Expr> = e.args().iter().map(together).collect();
        gcd_terms_seq(&terms, false, true, true)
    } else if e.is_Pow() {
        let exp = if deep {
            together(e.arg(1))
        } else {
            e.arg(1).clone()
        };
        e.func(vec![together(e.arg(0)), exp])
    } else {
        e.func(e.args().iter().map(together).collect())
    }
}

/// `gcd(a, b)` of two expressions.
pub fn gcd(a: &Expr, b: &Expr) -> Expr {
    if let (Some((p, a)), Some((q, b))) = (monomial(a), monomial(b)) {
        // ZZ.gcd, and the smaller exponent of each generator
        let mut factors = vec![Expr::integer(p.gcd(&q))];
        for (base, m) in &a {
            if let Some((_, n)) = b.iter().find(|(other, _)| other == base) {
                factors.push(crate::ops::pow(base, &Expr::integer(m.min(n).clone())));
            }
        }
        return crate::mul::mul(factors);
    }
    hook("gcd", &[a.clone(), b.clone()])
}

/// The coefficient and the generators with their exponents of an integer
/// times positive powers of Symbols.
fn monomial(e: &Expr) -> Option<(rsympy_num::Int, Vec<(Expr, rsympy_num::Int)>)> {
    let (c, rest) = e.as_coeff_Mul(false);
    if !c.is_Integer() || c.is_cls(C::Zero) {
        return None;
    }
    let mut powers = Vec::new();
    for f in rest.mul_args() {
        let (base, exp) = f.as_base_exp();
        if f.is_cls(C::One) {
            continue;
        }
        let symbol = base.is_symbol() && base.is_commutative() == Some(true);
        if !symbol || !exp.is_Integer() || !exp.p().is_positive() {
            return None;
        }
        powers.push((base, exp.p()));
    }
    Some((c.p(), powers))
}

/// `gcd(seq)` of a list. Rational numbers have the gcd of their domain, ZZ or
/// QQ; with a Float among them it is `RR.gcd`, 1.
pub fn gcd_list(seq: &[Expr]) -> Expr {
    if let [one] = seq
        && (one.is_Rational() || one.is_Float())
    {
        return one.clone();
    }
    if !seq.is_empty() && seq.iter().all(Expr::is_Rational) {
        // Field.gcd: ZZ.gcd(a.p, b.p)/ZZ.lcm(a.q, b.q)
        return seq[1..].iter().fold(seq[0].clone(), |a, b| {
            Expr::rational(a.p().gcd(&b.p()), a.q().lcm(&b.q()))
        });
    }
    if !seq.is_empty() && seq.iter().all(|c| c.is_Rational() || c.is_Float()) {
        let precisions = seq.iter().filter_map(|c| Some(c.as_float()?.1));
        let prec = precisions.max().expect("a Float");
        return crate::numbers::float_of_number(&crate::s::one(), prec);
    }
    hook("gcd", seq)
}

/// `lcm(a, b)` of two expressions.
pub fn lcm(a: &Expr, b: &Expr) -> Expr {
    hook("lcm", &[a.clone(), b.clone()])
}

/// `integrate(f, limits)` with `limits` a symbol or `Tuple(x, a, b)`.
pub fn integrate(f: &Expr, _limits: &Expr) -> Expr {
    if f.is_cls(C::Zero) {
        return f.clone();
    }
    not_ported("integrate (sympy.integrals)")
}

/// `apart(e, x)`.
pub fn apart(e: &Expr, x: Option<&Expr>) -> Expr {
    let args: Vec<Expr> = std::iter::once(e).chain(x).cloned().collect();
    hook("apart", &args)
}

/// `parallel_poly_from_expr(exprs)[1].gens`: the generators `polys` picks
/// for `exprs`; `None` for `PolificationFailed`.
pub fn parallel_poly_gens(exprs: &[Expr]) -> Option<Vec<Expr>> {
    catch_kind(ErrorKind::PolificationFailed, || {
        match recorded("parallel_poly_gens", exprs, &[]) {
            Some(v) => v.iter().map(|t| testing::parse(t)).collect(),
            None => not_ported("parallel_poly_from_expr (sympy.polys)"),
        }
    })
}

/// The generators with a positive exponent in some term of
/// `Poly(e, *gens)`. `Poly.has_only_gens(*s)` is whether `s` has all of
/// them; for a polynomial that is not constant they are
/// `Poly.exclude().gens`.
pub fn poly_occurring_gens(e: &Expr, gens: &[Expr]) -> Vec<Expr> {
    let args: Vec<Expr> = std::iter::once(e).chain(gens).cloned().collect();
    match recorded("poly_occurring_gens", &args, &[]) {
        Some(v) => v.iter().map(|t| testing::parse(t)).collect(),
        None => not_ported("Poly (sympy.polys)"),
    }
}

/// `Poly(e, gens=eject + keep).eject(*eject).terms()`: the exponents of
/// `keep` in each term, and its coefficient, an expression in `eject`.
pub fn poly_eject_terms(e: &Expr, eject: &[Expr], keep: &[Expr]) -> Vec<(Vec<i64>, Expr)> {
    let args: Vec<Expr> = std::iter::once(e)
        .chain(eject)
        .chain(keep)
        .cloned()
        .collect();
    match recorded("poly_eject_terms", &args, &[&eject.len().to_string()]) {
        Some(v) => v
            .iter()
            .map(|t| {
                // "1,0,2;<coefficient>"
                let (monom, coeff) = t.split_once(';').expect("a term");
                let monom = monom.split(',').filter(|i| !i.is_empty());
                let monom = monom.map(|i| i.parse().expect("an exponent")).collect();
                (monom, testing::parse(coeff))
            })
            .collect(),
        None => not_ported("Poly.eject (sympy.polys)"),
    }
}

/// `list(groebner(ideal, order=order, gens=gens, domain=ZZ))`.
pub fn groebner_zz(ideal: &[Expr], gens: &[Expr], order: &str) -> Vec<Expr> {
    let args: Vec<Expr> = ideal.iter().chain(gens).cloned().collect();
    match recorded("groebner_zz", &args, &[&gens.len().to_string(), order]) {
        Some(v) => v.iter().map(|t| testing::parse(t)).collect(),
        None => not_ported("groebner (sympy.polys)"),
    }
}

/// `ratsimpmodprime(e, basis, order=order, gens=gens, quick=quick,
/// domain=ZZ, polynomial=polynomial)` of `simplify.ratsimp`.
pub fn ratsimpmodprime_zz(
    e: &Expr,
    basis: &[Expr],
    gens: &[Expr],
    order: &str,
    quick: bool,
    polynomial: bool,
) -> Expr {
    let args: Vec<Expr> = std::iter::once(e)
        .chain(basis)
        .chain(gens)
        .cloned()
        .collect();
    let flags = format!("{} {order} {quick} {polynomial}", gens.len());
    match recorded("ratsimpmodprime_zz", &args, &[&flags]).as_deref() {
        Some([one]) => testing::parse(one),
        Some(_) => panic!("the recorded answer of ratsimpmodprime is no expression"),
        None => not_ported("ratsimpmodprime (sympy.simplify.ratsimp)"),
    }
}

/// `apart(e, x, full=full)`.
pub fn apart_with(e: &Expr, x: Option<&Expr>, full: bool) -> Expr {
    if full {
        not_ported("apart(full=True) (sympy.polys)");
    }
    apart(e, x)
}

/// `roots(p, k)`: each root and its multiplicity, as an Integer.
pub fn roots(_p: &Expr, _k: &Expr) -> PyDict<Expr, Expr> {
    not_ported("roots (sympy.polys)")
}

/// The solution in `linsolve(eqs, syms)`, a Tuple, or `None` for an empty set.
pub fn linsolve(_eqs: &[Expr], _syms: &[Expr]) -> Option<Expr> {
    not_ported("linsolve (sympy.solvers)")
}

/// `rsolve(f, y, init)` with the initial values as `(y(i), value)`.
pub fn rsolve(_f: &Expr, _y: &Expr, _init: &[(Expr, Expr)]) -> Option<Expr> {
    not_ported("rsolve (sympy.solvers)")
}

/// `Poly(e, gen).all_coeffs()`; `None` when `Poly` raises
/// `PolynomialError`.
pub fn poly_all_coeffs(e: &Expr, generator: &Expr) -> Option<Vec<Expr>> {
    catch_kind(ErrorKind::PolynomialError, || {
        match recorded("poly_all_coeffs", &[e.clone(), generator.clone()], &[]) {
            Some(v) => v.iter().map(|t| testing::parse(t)).collect(),
            None => not_ported("Poly.all_coeffs (sympy.polys)"),
        }
    })
}

/// `hyperexpand(e)` for an expression with a `hyper` or `meijerg` in it.
pub fn hyperexpand(e: &Expr) -> Expr {
    hook_of(
        "sympy.simplify.hyperexpand",
        "hyperexpand",
        std::slice::from_ref(e),
    )
}

/// `gammasimp(e)`.
pub fn gammasimp(e: &Expr) -> Expr {
    hook_of(
        "sympy.simplify.gammasimp",
        "gammasimp",
        std::slice::from_ref(e),
    )
}

/// `_gammasimp(e, as_comb=True)`.
pub fn gammasimp_as_comb(e: &Expr) -> Expr {
    hook_of(
        "sympy.simplify.gammasimp",
        "_gammasimp",
        std::slice::from_ref(e),
    )
}

/// `reduced(f, [g], field=True, expand=False)`: the quotients and the
/// remainder; `None` for `ComputationFailed`.
pub fn reduced(f: &Expr, g: &Expr) -> Option<(Vec<Expr>, Expr)> {
    match recorded("reduced", &[f.clone(), g.clone()], &[]) {
        Some(v) => {
            let mut v: Vec<Expr> = v.iter().map(|t| testing::parse(t)).collect();
            let r = v.pop()?;
            Some((v, r))
        }
        None => not_ported("reduced (sympy.polys)"),
    }
}

/// `minimal_polynomial(e).is_Symbol`, so `e` is 0; `None` for
/// `NotAlgebraic` and `NotImplementedError`.
pub fn minimal_polynomial_is_symbol(e: &Expr) -> Option<bool> {
    match recorded("minimal_polynomial_is_symbol", std::slice::from_ref(e), &[]) {
        Some(v) => match v.as_slice() {
            [t] => Some(t == "True"),
            _ => None,
        },
        None => not_ported("minimal_polynomial (sympy.polys)"),
    }
}

/// `solve(e, x)`: the solutions as a list of expressions.
pub fn solve(e: &Expr, x: &Expr) -> Vec<Expr> {
    match recorded("solve_default", &[e.clone(), x.clone()], &[]) {
        Some(v) => v.iter().map(|t| testing::parse(t)).collect(),
        None => not_ported("solve (sympy.solvers)"),
    }
}

/// `_minimal_polynomial_sq(p, n, x)` of `sympy.polys.numberfields.minpoly`.
pub fn minimal_polynomial_sq(p: &Expr, n: &Expr, x: &Expr) -> Option<Expr> {
    match recorded(
        "minimal_polynomial_sq",
        &[p.clone(), n.clone(), x.clone()],
        &[],
    ) {
        Some(v) => v.first().map(|t| testing::parse(t)),
        None => not_ported("_minimal_polynomial_sq (sympy.polys)"),
    }
}

/// `solve(e, surd, simplify=False)`; `None` for `NotImplementedError`.
pub fn solve_unsimplified(e: &Expr, surd: &Expr) -> Option<Vec<Expr>> {
    catch_kind(ErrorKind::NotImplementedError, || {
        match recorded("solve", &[e.clone(), surd.clone()], &[]) {
            Some(v) => v.iter().map(|t| testing::parse(t)).collect(),
            None => not_ported("solve (sympy.solvers)"),
        }
    })
}

/// `degree(f, gen)` for an integer degree.
pub fn degree(f: &Expr, x: &Expr) -> usize {
    match crate::univariate::coeffs(f, x) {
        Some(c) if !c.is_empty() => c.len() - 1,
        _ => not_ported("degree (sympy.polys)"),
    }
}

/// `lcm_list(seq)`: of Rationals, `QQ.lcm` one after the other.
pub fn lcm_list(seq: &[Expr]) -> Expr {
    if seq.is_empty() || !seq.iter().all(Expr::is_Rational) {
        not_ported("lcm_list (sympy.polys)");
    }
    // Field.lcm: ZZ.lcm(a.p*b.q, b.p*a.q)/(a.q*b.q)
    seq[1..].iter().fold(seq[0].clone(), |a, b| {
        let p = (&a.p() * &b.q()).lcm(&(&b.p() * &a.q()));
        Expr::rational(p, &a.q() * &b.q())
    })
}

/// `nsimplify(e)` with its defaults.
pub fn nsimplify(e: &Expr) -> Expr {
    crate::nsimplify::nsimplify(e, &Default::default())
}

/// `ratsimp(e)`; raises `PolynomialError`.
pub fn ratsimp(e: &Expr) -> Expr {
    crate::simplify::ratsimp::ratsimp(e)
}

/// `e.simplify()` with its defaults.
pub fn simplify(e: &Expr) -> Expr {
    crate::simplify::simplify(e)
}

/// `a.equals(b)`.
pub fn equals(a: &Expr, b: &Expr) -> Option<bool> {
    crate::relational::equals(a, b)
}

/// `solveset(f, symbol, domain)`.
pub fn solveset(f: &Expr, symbol: Option<&Expr>, domain: &Expr) -> Expr {
    let args: Vec<Expr> = [Some(f), symbol, Some(domain)]
        .into_iter()
        .flatten()
        .cloned()
        .collect();
    hook_of("sympy.solvers", "solveset", &args)
}

/// `solveset(f, symbol, S.Reals)`.
pub fn solveset_real(f: &Expr, symbol: &Expr) -> Expr {
    solveset(f, Some(symbol), &crate::sets::reals())
}

/// `solve_univariate_inequality(expr, gen, relational, domain)`.
pub fn solve_univariate_inequality(
    expr: &Expr,
    generator: &Expr,
    relational: bool,
    domain: &Expr,
) -> Expr {
    let name = "solve_univariate_inequality";
    let args = [expr.clone(), generator.clone(), domain.clone()];
    let relational = if relational { "True" } else { "False" };
    match recorded(name, &args, &[relational]).as_deref() {
        Some([one]) => testing::parse(one),
        Some(_) => panic!("the recorded answer of {name} is no expression"),
        None => not_ported(format!("{name} (sympy.solvers)")),
    }
}

/// `decompogen(f, symbol)`.
pub fn decompogen(f: &Expr, symbol: &Expr) -> Vec<Expr> {
    match recorded("decompogen", &[f.clone(), symbol.clone()], &[]) {
        Some(v) => v.iter().map(|t| testing::parse(t)).collect(),
        None => not_ported("decompogen (sympy.solvers)"),
    }
}

/// `compogen(g_s, symbol)`.
pub fn compogen(g_s: &[Expr], symbol: &Expr) -> Expr {
    let args: Vec<Expr> = g_s.iter().chain([symbol]).cloned().collect();
    hook_of("sympy.solvers", "compogen", &args)
}

/// The solution of `e` for `x` where `solveset(e, x)` has one and it is
/// plain to see. Of `c + x` or `c - x` with a finite `c`, and
/// of `c + a/x` with a Symbol `c` and a Rational or imaginary `a`, there is
/// just one.
pub fn only_solution(e: &Expr, x: &Expr) -> Option<Expr> {
    let (with_x, rest): (Vec<Expr>, Vec<Expr>) = e
        .add_args()
        .into_iter()
        .partition(|t| t.free_symbols().contains(x));
    let [term] = with_x.as_slice() else {
        return None;
    };
    let (rest, one) = (add(rest), s::one());
    let (a, power) = term.as_coeff_Mul(false);
    if power == *x && (a == one || a == s::negative_one()) && rest.is_infinite() != Some(true) {
        return Some(ops::mul(&ops::neg(&a), &rest));
    }
    let a = ops::mul(term, x);
    if is_gaussian(&a) && rest.is_Symbol() {
        return Some(ops::div(&ops::neg(&a), &rest));
    }
    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::symbol::{dummy, symbol};

    #[test]
    fn recorded_answers_keep_the_dummies_of_the_question() {
        crate::ctx::reset();
        let key = "Add(Symbol('x'), Dummy('Dummy_0', dummy_index=1))";
        let answers = HashMap::from([(
            ("factor".to_string(), key.to_string()),
            vec!["Dummy('Dummy_0', dummy_index=1)".to_string()],
        )]);
        let d = dummy(None, &[]);
        let e = crate::add::from_args(vec![symbol("x"), d.clone()], None);
        with_answers(Rc::new(answers), || {
            assert_eq!(factor(&e), d);
            let unknown = crate::catch(|| factor(&d)).unwrap_err();
            assert_eq!(unknown.kind, ErrorKind::NotPortedYet);
        });
        assert!(crate::catch(|| factor(&e)).is_err());
    }
}
