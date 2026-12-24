//! `Sum.doit` and `Product.doit` (`sympy/concrete/summations.py` and
//! `products.py`), and the methods of `ExprWithIntLimits`.
//!
//! Summing term by term, polynomials (Faulhaber's formula) and geometric
//! terms work; `gosper_sum`, hypergeometric sums and residues need polys,
//! and `apart` is only what leaves a polynomial or `1/(i + k)**n` alone.

use rsympy_num::Int;

use crate::add::add;
use crate::basic::Pattern;
use crate::concrete::{self, Limit};
use crate::delta::{self, Range};
use crate::derivative::is_deep;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::py_gt;
use crate::facts::Fact;
use crate::functions::{Hints, call, piecewise};
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::powsimp::{Combine, powsimp};
use crate::py::PyDict;
use crate::univariate::{coeffs, rational_roots, symbolic_coeffs};

fn yes(b: Option<bool>) -> bool {
    b == Some(true)
}

fn has(e: &Expr, x: &Expr) -> bool {
    crate::basic::has(e, &[Pattern::Expr(x.clone())])
}

fn has_infinity(e: &Expr) -> bool {
    has(e, &s::infinity()) || has(e, &s::negative_infinity())
}

/// `summation(f, *symbols)`.
pub fn summation(f: &Expr, symbols: &[Limit]) -> Expr {
    let sum = concrete::sum(f, symbols);
    doit_shallow(&sum)
}

/// `product(f, *symbols)`.
pub fn product(f: &Expr, symbols: &[Limit]) -> Expr {
    doit_shallow(&concrete::product(f, symbols))
}

/// `e.doit(deep=False)`.
fn doit_shallow(e: &Expr) -> Expr {
    e.doit(&Hints::flags(&[("deep", false)]))
}

/// `_dummy_with_inherited_properties_concrete(limits)`: a Dummy that
/// inherits as many assumptions as possible from the symbol and the limits,
/// if the symbol does not have them all.
fn dummy_with_inherited_properties(limit: &Expr) -> Option<Expr> {
    use Fact as F;
    let facts = [
        F::ExtendedNonnegative,
        F::Nonnegative,
        F::ExtendedNonpositive,
        F::Nonpositive,
        F::ExtendedPositive,
        F::Positive,
        F::ExtendedNegative,
        F::Negative,
        F::Integer,
        F::Rational,
        F::Finite,
        F::Zero,
        F::Real,
        F::ExtendedReal,
    ];
    let (x, a, b) = (limit.arg(0), limit.arg(1), limit.arg(2));
    let known = x.assumptions_kb().items(false);
    let (mut keep, mut new) = (Vec::new(), Vec::new());
    for f in facts {
        if known.contains(&(f, Some(true))) {
            keep.push((f, true));
        } else if yes(a.is(f)) && yes(b.is(f)) {
            new.push((f, true));
        }
    }
    if new.is_empty() {
        return None;
    }
    keep.extend(new);
    Some(crate::symbol::dummy(Some("d"), &keep))
}

/// `self.doit()` with matching assumptions of the variables, if some of
/// them need it.
fn doit_with_dummies(e: &Expr, hints: &Hints) -> Option<Expr> {
    let (mut reps, mut undo) = (PyDict::new(), PyDict::new());
    for limit in concrete::limits(e) {
        if let Some(d) = dummy_with_inherited_properties(limit) {
            undo.insert(d.clone(), limit.arg(0).clone());
            reps.insert(limit.arg(0).clone(), d);
        }
    }
    if reps.is_empty() {
        return None;
    }
    let new = e.xreplace(&reps);
    if new.is_cls(C::Sum) && crate::matrices::expressions::is_matrix(new.arg(0)) {
        return Some(match matrix_sum_doit(&new) {
            Some(did) => did.xreplace(&undo),
            None => e.clone(),
        });
    }
    Some(new.doit(hints).xreplace(&undo))
}

/// `Sum.doit()` of matrices, `None` where SymPy's gives `None`.
fn matrix_sum_doit(e: &Expr) -> Option<Expr> {
    let expanded = e.expand(true, &Hints::default());
    if *e != expanded {
        return Some(expanded.doit(&Hints::default()));
    }
    // _eval_matrix_sum(self)
    let mut f = e.arg(0).clone();
    for limit in concrete::limits(e) {
        let mut r = Range::new(limit.arg(0), limit.arg(1), limit.arg(2));
        let dif = ops::sub(&r.b, &r.a);
        let Some(mut n) = dif.as_int().and_then(|i| i.as_i64()) else {
            continue;
        };
        if n < 0 {
            r = reversed(&r);
            f = ops::neg(&f);
            n = -n - 2;
        }
        return Some(eval_sum_direct(&f, &r, n).doit(&Hints::default()));
    }
    None
}

fn is_negative_integer(e: &Expr) -> bool {
    yes(e.is_integer()) && yes(e.is_negative())
}

/// `Sum.doit(**hints)`.
pub(crate) fn sum_doit(e: &Expr, hints: &Hints) -> Expr {
    let mut f = if is_deep(hints) {
        e.arg(0).doit(hints)
    } else {
        e.arg(0).clone()
    };
    // first make sure any definite limits have summation
    // variables with matching assumptions
    if let Some(v) = doit_with_dummies(e, hints) {
        return v;
    }
    if crate::matrices::expressions::is_matrix(e.arg(0)) {
        return matrix_sum_doit(e)
            .unwrap_or_else(|| not_ported("Sum.doit() of matrices that gives None"));
    }
    for (n, limit) in concrete::limits(e).iter().enumerate() {
        let mut r = Range::new(limit.arg(0), limit.arg(1), limit.arg(2));
        let dif = ops::sub(&r.b, &r.a);
        if dif == s::negative_one() {
            // Any summation over an empty set is zero
            return s::zero();
        }
        if is_negative_integer(&dif) {
            r = reversed(&r);
            f = ops::neg(&f);
        }
        match eval_sum(&f, &r) {
            Some(new) => f = new,
            None if f == *e.arg(0) => not_ported("Sum.eval_zeta_function"),
            None => return concrete::with_limits(C::Sum, &f, &concrete::limits(e)[n..]),
        }
    }
    // eval_sum could return partially unevaluated
    // result with Piecewise.  In this case we won't
    // doit() recursively.
    if is_deep(hints) && !f.is_cls(C::Piecewise) {
        return f.doit(hints);
    }
    f
}

/// The limits `(i, b + 1, a - 1)`.
fn reversed(r: &Range) -> Range {
    let one = s::one();
    Range::new(&r.k, &ops::add(&r.b, &one), &ops::sub(&r.a, &one))
}

/// `b - a + 1`.
fn count(r: &Range) -> Expr {
    ops::add(&ops::sub(&r.b, &r.a), &s::one())
}

/// `eval_sum(f, limits)`.
fn eval_sum(f: &Expr, r: &Range) -> Option<Expr> {
    let i = &r.k;
    if yes(f.is_zero()) {
        return Some(s::zero());
    }
    if !f.free_symbols().contains(i) {
        return Some(ops::mul(f, &count(r)));
    }
    if r.a == r.b {
        return Some(f.subs(i, &r.a));
    }
    if r.a.is_comparable() && r.b.is_comparable() && py_gt(&r.a, &r.b) {
        return eval_sum(f, &reversed(r));
    }
    let is_piecewise = f.is_cls(C::Piecewise);
    if is_piecewise && !f.args().iter().any(|a| a.arg(1).free_symbols().contains(i)) {
        // Piecewise conditions do not depend on the dummy summation variable,
        // therefore we can fold:     Sum(Piecewise((e, c), ...), limits)
        //                        --> Piecewise((Sum(e, limits), c), ...)
        let args = f.args().iter();
        let args = args.map(|a| Some((eval_sum(a.arg(0), r)?, a.arg(1).clone())));
        return Some(piecewise::piecewise(args.collect::<Option<_>>()?));
    }
    if delta::has_delta(f) {
        if crate::basic::has(f, &[Pattern::Class(C::Sum)]) {
            not_ported("eval_sum: Sum.factor");
        }
        if delta::has_simple_delta(f, i) {
            return Some(delta::deltasummation(f, r, false));
        }
    }
    let dif = ops::sub(&r.b, &r.a);
    // Doing it directly may be faster if there are very few terms.
    if dif.is_Integer() && dif.p() < Int::from(100) {
        return Some(eval_sum_direct(f, r, dif.p().as_i64().unwrap_or(-1)));
    }
    if is_piecewise {
        return None;
    }
    // Try to do it symbolically. Even when the number of terms is
    // known, this can save time when b-a is big.
    Some(eval_sum_symbolic(&f.expand(true, &Hints::default()), r))
}

/// `a op b` unless that is nan.
fn unless_nan(e: Expr) -> Option<Expr> {
    (!e.is_cls(C::NaN)).then_some(e)
}

/// The factors or terms of `e` without and with `i`.
fn independent(e: &Expr, i: &Expr) -> (Expr, Expr) {
    e.as_independent(&[Pattern::Expr(i.clone())], None)
}

fn two_terms(e: &Expr) -> (Expr, Expr) {
    let args = e.args();
    let rest = args[1..].to_vec();
    let rest = if e.is_Add() {
        crate::add::new_rawargs(e, rest)
    } else {
        crate::mul::new_rawargs(e, rest)
    };
    (args[0].clone(), rest)
}

/// Linearity of a Mul: what `eval` gives for the part with `i`, times the
/// rest.
fn linear_product(e: &Expr, i: &Expr, eval: &dyn Fn(&Expr) -> Expr) -> Option<Expr> {
    // Try factor out everything not including i
    let (without, with) = independent(e, i);
    if without != s::one() {
        let sum = eval(&with);
        if sum.truthy() {
            return unless_nan(ops::mul(&without, &sum));
        }
        return None;
    }
    // Try term by term
    let (l, r) = two_terms(e);
    if !has(&l, i) {
        let sum = eval(&r);
        if sum.truthy() {
            return Some(ops::mul(&l, &sum));
        }
    }
    if !has(&r, i) {
        let sum = eval(&l);
        if sum.truthy() {
            return Some(ops::mul(&sum, &r));
        }
    }
    None
}

/// Linearity of an Add.
fn linear_sum(e: &Expr, i: &Expr, count: &Expr, eval: &dyn Fn(&Expr) -> Expr) -> Option<Expr> {
    // Try factor out everything not including i
    let (without, with) = independent(e, i);
    if without != s::zero() {
        let sum = eval(&with);
        if sum.truthy() {
            return unless_nan(ops::add(&ops::mul(&without, count), &sum));
        }
        return None;
    }
    // Try term by term
    let (l, r) = two_terms(e);
    unless_nan(ops::add(&eval(&l), &eval(&r)))
}

/// `eval_sum_direct(expr, limits)`: the sum of all terms.
fn eval_sum_direct(e: &Expr, r: &Range, dif: i64) -> Expr {
    let i = &r.k;
    let again = |e: &Expr| eval_sum_direct(e, r, dif);
    // Linearity
    if e.is_Mul()
        && let Some(v) = linear_product(e, i, &again)
    {
        return v;
    }
    // do this whether its an Add or Mul
    let e = apart(e, i).unwrap_or_else(|| e.clone());
    if e.is_Add()
        && let Some(v) = linear_sum(&e, i, &Expr::integer(dif + 1), &again)
    {
        return v;
    }
    let at = |j: i64| e.subs(i, &ops::add(&r.a, &Expr::integer(j)));
    add((0..=dif).map(at).collect())
}

/// `apart(f, i)`, or `None` for a `PolynomialError`.
fn apart(f: &Expr, i: &Expr) -> Option<Expr> {
    if f.is_Atom() {
        return Some(f.clone());
    }
    let (n, d) = f.as_numer_denom();
    let no_poly = |e: &Expr| {
        // a factor with `i` that is no power of it
        let factors = |t: &Expr| t.mul_args();
        let foreign = |x: &Expr| {
            let (b, p) = x.as_base_exp();
            let plain = b == *i && p.is_Integer();
            has(x, i) && !plain
        };
        let e = e.expand(true, &Hints::default());
        e.add_args().iter().flat_map(factors).any(|x| foreign(&x))
    };
    if f.is_commutative() == Some(false) || no_poly(&n) || no_poly(&d) {
        if !yes(f.is_commutative()) {
            // non-commutative
            if f.is_Mul() {
                let (c, nc) = f.args_cnc(false);
                let nc = mul(nc);
                if c.is_empty() {
                    return Some(nc);
                }
                let c = apart(&crate::mul::from_args(c, None), i)?;
                return Some(ops::mul(&c, &nc));
            }
            if f.is_Add() {
                let (c, nc): (Vec<_>, Vec<_>) =
                    f.args().iter().partition(|x| yes(x.is_commutative()));
                let nc = nc.into_iter().map(|x| apart(x, i));
                let nc = add(nc.collect::<Option<_>>()?);
                let c = apart(&add(c.into_iter().cloned().collect()), i)?;
                return Some(ops::add(&c, &nc));
            }
            let mut reps = vec![];
            for e in f.args() {
                if !e.is_a(Tag::Expr) {
                    not_ported("apart of a noncommutative expression");
                }
                reps.push((e.clone(), apart(e, i)?));
            }
            return Some(f.xreplace(&reps.into_iter().collect()));
        }
        return None;
    }
    let numbers = |e: &Expr| {
        let atoms = crate::basic::atoms(e, &[]);
        atoms.iter().all(|a| !a.is_number() || a.is_Rational())
    };
    if !yes(f.is_commutative()) || !numbers(f) {
        not_ported("apart: coefficients that are not rational");
    }
    if d.is_Integer() {
        let coeffs = symbolic_coeffs(f, i)?;
        // coefficients in a polynomial ring come back expanded
        let plain = |x: &Expr| {
            x.is_Rational() || !x.is_Pow() || (x.arg(1).is_Integer() && yes(x.arg(1).is_positive()))
        };
        let factors = coeffs.iter().flat_map(Expr::add_args);
        if !factors.flat_map(|t| t.mul_args()).all(|x| plain(&x)) {
            not_ported("apart: coefficients in a field of fractions");
        }
        let term =
            |(n, c): (usize, &Expr)| mul(vec![c.clone(), ops::pow(i, &Expr::integer(n as i64))]);
        return Some(add(coeffs.iter().enumerate().map(term).collect()));
    }
    // 1/(i + k)**n has nothing to take apart
    let (b, p) = d.as_base_exp();
    let simple = b == *i || (b.is_Add() && independent(&b, i).1 == *i);
    if n == s::one() && p.is_Integer() && simple {
        return Some(f.clone());
    }
    not_ported("apart (needs polys)")
}

/// `eval_sum_symbolic(f, limits)`.
fn eval_sum_symbolic(f: &Expr, r: &Range) -> Expr {
    let (i, a, b) = (&r.k, &r.a, &r.b);
    if !has(f, i) {
        return ops::mul(f, &count(r));
    }
    let again = |e: &Expr| eval_sum_symbolic(e, r);
    // Linearity
    if f.is_Mul()
        && let Some(v) = linear_product(f, i, &again)
    {
        return v;
    }
    let polynomial = apart(f, i);
    let f = polynomial.clone().unwrap_or_else(|| f.clone());
    if f.is_Add() {
        // (powers of i do not telescope: `L(i + m) = -R(i)` has no
        // solution m for two different ones)
        if polynomial.is_none() || symbolic_coeffs(&f, i).is_none() {
            not_ported("telescopic (needs solve)");
        }
        if let Some(v) = linear_sum(&f, i, &count(r), &again) {
            return v;
        }
    }
    // Polynomial terms with Faulhaber's formula
    let (base, n) = f.as_base_exp();
    if base == *i && n.is_Integer() {
        let one = s::one();
        if !yes(n.is_negative()) {
            if (b.is_cls(C::Infinity) && !a.is_cls(C::NegativeInfinity))
                || (a.is_cls(C::NegativeInfinity) && !b.is_cls(C::Infinity))
            {
                return s::infinity();
            }
            let m = ops::add(&n, &one);
            let bernoulli = |x: &Expr| call(C::Bernoulli, vec![m.clone(), x.clone()]);
            let sum = ops::sub(&bernoulli(&ops::add(b, &one)), &bernoulli(a));
            return ops::div(&sum, &m).expand(true, &Hints::default());
        } else if a.is_Integer() && a.p() >= Int::ONE {
            let below = ops::sub(a, &one);
            let harmonic = |x: &Expr| {
                let mut args = vec![x.clone()];
                if n != s::negative_one() {
                    args.push(ops::neg(&n));
                }
                call(C::Harmonic, args)
            };
            return ops::sub(&harmonic(b), &harmonic(&below));
        }
    }
    if !(has_infinity(a) || has_infinity(b))
        && let Some(v) = geometric(&f, r)
    {
        return v;
    }
    not_ported("eval_sum_symbolic: gosper_sum or eval_sum_hyper (needs polys)")
}

/// The sum of geometric terms `c1**(c2*i + c3)`.
fn geometric(f: &Expr, r: &Range) -> Option<Expr> {
    let (i, a, b) = (&r.k, &r.a, &r.b);
    let wild =
        |name: &str| crate::symbol::wild_with(name, vec![Pattern::Expr(i.clone())], vec![], &[]);
    let (c1, c2, c3) = (wild("c1"), wild("c2"), wild("c3"));
    let wexp = crate::symbol::wild("wexp", &[]);
    // Here we first attempt powsimp on f for easier matching with the
    // exponential pattern, and attempt expansion on the exponent for easier
    // matching with the linear pattern.
    let e = powsimp(f, Combine::All).match_(&ops::pow(&c1, &wexp))?;
    let exponent = e.get(&wexp)?.expand(true, &Hints::default());
    let linear = ops::add(&ops::mul(&c2, i), &c3);
    let m = exponent.match_(&linear)?;
    let base = e.get(&c1)?;
    let p = ops::pow(base, m.get(&c3)?);
    let q = ops::pow(base, m.get(&c2)?);
    let one = s::one();
    let powers = ops::sub(&ops::pow(&q, a), &ops::pow(&q, &ops::add(b, &one)));
    let sum = ops::div(&ops::mul(&p, &powers), &ops::sub(&one, &q));
    let flat = ops::mul(&p, &count(r));
    let equal = crate::relational::new_rel(C::Equality, &q, &one);
    Some(piecewise::piecewise(vec![(flat, equal), (sum, s::true_())]))
}

/// `Product.doit(**hints)`.
pub(crate) fn product_doit(e: &Expr, hints: &Hints) -> Expr {
    // first make sure any definite limits have product
    // variables with matching assumptions
    if let Some(v) = doit_with_dummies(e, hints) {
        return v;
    }
    let mut f = e.arg(0).clone();
    for (n, limit) in concrete::limits(e).iter().enumerate() {
        let mut r = Range::new(limit.arg(0), limit.arg(1), limit.arg(2));
        if is_negative_integer(&ops::sub(&r.b, &r.a)) {
            r = reversed(&r);
            f = ops::div(&s::one(), &f);
        }
        match eval_product(&f, &r).and_then(unless_nan) {
            Some(g) => f = g,
            None => {
                let f = powsimp(&f, Combine::All);
                return concrete::with_limits(C::Product, &f, &concrete::limits(e)[n..]);
            }
        }
    }
    if is_deep(hints) {
        f.doit(hints)
    } else {
        powsimp(&f, Combine::All)
    }
}

/// `Product(f, limits).doit()`.
fn product_of(f: &Expr, r: &Range) -> Expr {
    concrete::product(f, &[r.limit()]).doit(&Hints::default())
}

/// `Product._eval_product(term, limits)`.
fn eval_product(term: &Expr, r: &Range) -> Option<Expr> {
    let (k, a, n) = (&r.k, &r.a, &r.b);
    if !term.free_symbols().contains(k) {
        if yes(ops::sub(term, &s::one()).is_zero()) {
            return Some(s::one());
        }
        return Some(ops::pow(term, &count(r)));
    }
    if a == n {
        return Some(term.subs(k, a));
    }
    if delta::has_delta(term) && delta::has_simple_delta(term, k) {
        return Some(delta::deltaproduct(term, r));
    }
    let dif = ops::sub(n, a);
    let definite = dif.is_Integer();
    let direct = || {
        let dif = dif.p().as_i64().filter(|n| *n < 1_000_000);
        let Some(dif) = dif else {
            not_ported("Product with more than a million factors");
        };
        let at = |j: i64| term.subs(k, &ops::add(a, &Expr::integer(j)));
        mul((0..=dif).map(at).collect())
    };
    if definite && dif.p() < Int::from(100) {
        return Some(direct());
    } else if yes(term.is_polynomial(std::slice::from_ref(k))) {
        return Some(polynomial_product(term, r));
    } else if term.is_Add() {
        let factored = crate::exprtools::factor_terms(term, false, false, true, true);
        if factored.is_Mul() {
            return eval_product(&factored, r);
        }
    } else if term.is_Mul() {
        // Factor in part without the summation variable and part with
        let (without, with) = term.as_coeff_mul_deps(&[Pattern::Expr(k.clone())]);
        let power = ops::pow(&without, &count(r));
        if with.len() < 2 {
            // Just a single term
            let p = eval_product(&with[0], r).unwrap_or_else(|| product_of(&with[0], r));
            return Some(ops::mul(&power, &p));
        }
        // More than one term including k, so still a multiplication
        let (mut exclude, mut include) = (Vec::new(), Vec::new());
        for t in with {
            match eval_product(&t, r) {
                Some(p) => exclude.push(p),
                None => include.push(t),
            }
        }
        if exclude.is_empty() {
            return None;
        }
        let rest = product_of(&crate::mul::new_rawargs(term, include), r);
        return Some(ops::mul(&ops::mul(&power, &mul(exclude)), &rest));
    } else if term.is_Pow() {
        if !has(term.arg(0), k) {
            let sum = summation(term.arg(1), &[r.limit()]);
            return Some(ops::pow(term.arg(0), &sum));
        } else if !has(term.arg(1), k)
            && let Some(p) = eval_product(term.arg(0), r)
        {
            return Some(ops::pow(&p, term.arg(1)));
        }
    } else if term.is_cls(C::Product) {
        let evaluated = term.doit(&Hints::default());
        let f = eval_product(&evaluated, r);
        return Some(f.unwrap_or_else(|| concrete::product(&evaluated, &[r.limit()])));
    }
    definite.then(direct)
}

/// The product of a polynomial's values, from its roots.
fn polynomial_product(term: &Expr, r: &Range) -> Expr {
    let (k, a) = (&r.k, &r.a);
    let Some(c) = symbolic_coeffs(term, k) else {
        not_ported("Product: as_poly of a term that is_polynomial");
    };
    let rational = coeffs(&term.expand(true, &Hints::default()), k);
    let roots: Vec<(Expr, i64)> = if let Some(p) = rational {
        let Some(roots) = rational_roots(&p) else {
            not_ported("Product: roots of a polynomial (needs polys)");
        };
        let expr = |r: &rsympy_num::Rational| Expr::rational(r.numer().clone(), r.denom().clone());
        roots.iter().map(|(r, m)| (expr(r), *m as i64)).collect()
    } else if let [c0, c1] = &c[..]
        && c1 == &s::one()
        && !c0.is_Add()
    {
        vec![(ops::neg(c0), 1)]
    } else {
        not_ported("Product: roots of a polynomial (needs polys)")
    };
    let mut out = s::one();
    for (root, m) in roots {
        let rf = call(C::RisingFactorial, vec![ops::sub(a, &root), count(r)]);
        out = ops::mul(&out, &ops::pow(&rf, &Expr::integer(m)));
    }
    ops::mul(&ops::pow(c.last().expect("not 0"), &count(r)), &out)
}

// ---------------------------------------------------------------------------
// ExprWithIntLimits

/// `expr.index(x)`: the index of a dummy variable in the list of limits.
pub fn index(e: &Expr, x: &Expr) -> usize {
    let variables = concrete::variables(e);
    if variables.iter().filter(|v| *v == x).count() != 1 {
        raise(
            ErrorKind::ValueError,
            "Number of instances of variable not equal to one",
        );
    }
    variables.iter().position(|v| v == x).expect("counted")
}

/// `expr.reverse_order(*indices)`.
pub fn reverse_order(e: &Expr, indices: &[i64]) -> Expr {
    let one = s::one();
    let mut sign = 1;
    let mut limits = Vec::new();
    for (i, l) in concrete::limits(e).iter().enumerate() {
        if indices.contains(&(i as i64)) {
            sign = -sign;
            limits.push(crate::containers::tuple(vec![
                l.arg(0).clone(),
                ops::add(l.arg(2), &one),
                ops::sub(l.arg(1), &one),
            ]));
        } else {
            limits.push(l.clone());
        }
    }
    let sign = Expr::integer(sign);
    let f = if e.is_cls(C::Product) {
        ops::pow(e.arg(0), &sign)
    } else {
        ops::mul(&sign, e.arg(0))
    };
    concrete::with_limits(e.cls(), &f, &limits)
}

/// `expr.reorder_limit(x, y)`: interchange two limit tuples.
pub fn reorder_limit(e: &Expr, x: usize, y: usize) -> Expr {
    let variables = concrete::variables(e);
    let mut limits = concrete::limits(e).to_vec();
    let fixed = |l: &Expr| {
        let mut free = l.arg(1).free_symbols();
        free.extend(l.arg(2).free_symbols());
        !free.iter().any(|v| variables.contains(v))
    };
    if x >= limits.len() || y >= limits.len() {
        raise(ErrorKind::IndexError, "tuple index out of range");
    }
    if !(fixed(&limits[x]) && fixed(&limits[y])) {
        raise(
            ErrorKind::ReorderError,
            "could not interchange the two limits specified",
        );
    }
    limits.swap(x, y);
    concrete::with_limits(e.cls(), e.arg(0), &limits)
}

/// `self.change_index(var, trafo, newvar)`: a linear change of an index.
pub fn change_index(e: &Expr, var: &Expr, trafo: &Expr, newvar: &Expr) -> Expr {
    let one = s::one();
    let mut limits = Vec::new();
    let mut linear: Option<(Expr, Expr)> = None;
    for l in concrete::limits(e) {
        if l.arg(0) != var {
            limits.push(l.clone());
            continue;
        }
        let Some(c) = symbolic_coeffs(trafo, var) else {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'degree'",
            );
        };
        let [beta, alpha] = &c[..] else {
            raise(ErrorKind::ValueError, "Index transformation is not linear");
        };
        let at = |x: &Expr| ops::add(&ops::mul(alpha, x), beta);
        let (low, high) = (at(l.arg(1)), at(l.arg(2)));
        let forward = alpha.is_number() && *alpha == one;
        if alpha.is_number() && !forward && *alpha != s::negative_one() {
            raise(
                ErrorKind::ValueError,
                "Linear transformation results in non-linear summation stepsize",
            );
        }
        // Note that the case of alpha being symbolic can give issues if alpha < 0.
        let (low, high) = if forward { (low, high) } else { (high, low) };
        limits.push(crate::containers::tuple(vec![newvar.clone(), low, high]));
        linear = Some((alpha.clone(), beta.clone()));
    }
    let Some((alpha, beta)) = linear else {
        raise(
            ErrorKind::UnboundLocalError,
            "cannot access local variable 'beta' where it is not associated with a value",
        );
    };
    let inverse = ops::div(&ops::sub(var, &beta), &alpha);
    let f = e.arg(0).subs(var, &inverse).subs(var, newvar);
    concrete::with_limits(e.cls(), &f, &limits)
}
