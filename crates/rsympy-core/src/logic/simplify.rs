//! `simplify` for Booleans: the `_eval_simplify` methods of the Relationals
//! (`sympy/core/relational.py`) and of the Boolean functions, with the
//! relational patterns they apply (`sympy/logic/boolalg.py`).
//!
//! `simplify()` of an expression that is not an atom is not ported, so a
//! relational is simplified as far as its sides are atoms. `measure` is
//! `count_ops` and `ratio` 1.7, the defaults of `simplify`.

use std::sync::LazyLock;

use crate::basic::SubsArgs;
use crate::compare::ordered;
use crate::construct::raw;
use crate::error::{ErrorKind, catch_any, not_ported};
use crate::evalf::{EvalfOptions, n_with};
use crate::expr::Expr;
use crate::functions::piecewise::{intervals, piecewise_with};
use crate::generated::{ClassId as C, Tag};
use crate::generated_boolalg::{PATTERNS_AND, PATTERNS_AND3, PATTERNS_OR, PATTERNS_XOR};
use crate::linear::linear_coeffs;
use crate::logic::boolalg::{
    and, eq_py_bool, new_boolfunc, not, or, simplify_logic, to_anf_method,
};
use crate::numbers::{num_prec, s};
use crate::ops;
use crate::parsing::eval::sympify_expr;
use crate::parsing::{Obj, dispatch};
use crate::polys::options::Options;
use crate::polys::poly::Poly;
use crate::polys::{PolyOr, polytools};
use crate::py::PyDict;
use crate::relational::{canonical, equality, eval_relation, negated, new_rel, reversed, strict};
use crate::simptools::count_ops;

const RATIO: f64 = 1.7;

thread_local! {
    /// Whether `ratio` is 2 and `measure` is `lambda x: 1`.
    static UNMEASURED: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// `e._eval_simplify(ratio=2, measure=lambda x: 1)` of a Relational or a
/// Boolean function.
pub fn simplify_unmeasured(e: &Expr) -> Expr {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            UNMEASURED.set(self.0);
        }
    }
    let _restore = Restore(UNMEASURED.replace(true));
    simplify(e)
}

/// `measure(e)`.
fn measure(e: &Expr) -> i64 {
    if UNMEASURED.get() { 1 } else { count_ops(e) }
}

/// `measure(new) < ratio*measure(old)`.
fn is_simpler(new: &Expr, old: &Expr) -> bool {
    if UNMEASURED.get() {
        return true; // 1 < 2
    }
    (count_ops(new) as f64) < RATIO * count_ops(old) as f64
}

/// `measure(new) <= ratio*measure(old)`.
fn is_no_worse(new: &Expr, old: &Expr) -> bool {
    if UNMEASURED.get() {
        return true;
    }
    count_ops(new) as f64 <= RATIO * count_ops(old) as f64
}

/// `simplify(e)`: atoms, Relationals and Boolean functions.
pub fn simplify(e: &Expr) -> Expr {
    // no routine for Expr needs to check for is_zero
    if e.is_a(Tag::Expr) && e.is_zero() == Some(true) {
        return if e.is_Number() { e.clone() } else { s::zero() };
    }
    if e.is_Atom() {
        return e.clone();
    }
    match e.cls() {
        C::Equality => equality_simplify(e),
        C::Unequality => {
            // simplify as an equality
            let eq = equality(e.arg(0), e.arg(1));
            let eq = if eq.is_cls(C::Equality) {
                equality_simplify(&eq)
            } else {
                eq
            };
            if eq.is_cls(C::Equality) {
                // send back Ne with the new args
                return e.func(eq.args().to_vec());
            }
            negated(&eq) // result of Ne is the negated Eq
        }
        _ if e.is_a(Tag::Relational) => relational_simplify(e),
        C::And => and_simplify(e),
        C::Or => or_simplify(e),
        C::Xor => xor_simplify(e),
        _ if e.is_a(Tag::BooleanFunction) => boolean_function_simplify(e),
        // ExprCondPair._eval_simplify
        C::ExprCondPair => e.func(e.args().iter().map(simplify).collect()),
        _ if e.is_a(Tag::Expr) => by_name(e, vec![]),
        _ => not_ported(format!("simplify of a {}", e.class_name())),
    }
}

/// `sympy.simplify.simplify.simplify(e, **kw)`, from the crate that has it.
pub(crate) fn by_name(e: &Expr, kw: Vec<(String, Obj)>) -> Expr {
    let simplify = dispatch::object("sympy.simplify.simplify.simplify", false);
    sympify_expr(&dispatch::call(&simplify, vec![Obj::Expr(e.clone())], kw))
}

/// `_canonical(cond)`: `cond` with every relational in it canonical.
pub(crate) fn canonical_relationals(cond: &Expr) -> Expr {
    let reps: PyDict<Expr, Expr> = cond
        .atoms_where(|e| e.is_a(Tag::Relational))
        .into_iter()
        .map(|r| (r.clone(), canonical(&r)))
        .collect();
    cond.xreplace(&reps)
}

// ===========================================================================
// Relationals
// ===========================================================================

/// `bool(dif.equals(0))`: a sum of symbols with rational coefficients is
/// not zero; anything else is left to `Expr.equals`.
fn equals_zero(dif: &Expr) -> bool {
    if dif.is_zero() == Some(true) {
        return true;
    }
    let free = dif.free_symbols();
    if !free.is_empty()
        && let Some(coeffs) = linear_coeffs(dif, &free)
        && coeffs.iter().all(Expr::is_Rational)
        && coeffs[..free.len()].iter().any(Expr::truthy)
    {
        return false;
    }
    crate::relational::equals(dif, &s::zero()) == Some(true)
}

/// `gcd(numbers)`.
fn gcd_list(numbers: &[Expr]) -> Expr {
    let opt = Options::default();
    match polytools::gcd_or_lcm_list(numbers, &opt, true, true).0 {
        PolyOr::Expr(e) => e,
        PolyOr::Poly(p) => p.as_expr(),
    }
}

/// `Relational._eval_simplify` where `dif` is not linear in `x`.
fn simplify_poly(r: &Expr, dif: &Expr, x: &Expr) -> Expr {
    let opt = Options {
        expand: Some(false),
        ..Options::with_gens(std::slice::from_ref(x))
    };
    let tried = catch_any(&[ErrorKind::PolynomialError], || {
        let mut c = polytools::poly(dif, &opt).all_coeffs();
        let constant = std::mem::replace(c.last_mut().expect("a coefficient"), s::zero());
        let scale = gcd_list(&c);
        let n = c.len() - 1;
        let terms = c.iter().enumerate().map(|(i, a)| {
            let power = ops::pow(x, &Expr::integer((n - i) as i64));
            ops::mul(&ops::div(a, &scale), &power)
        });
        let e = Poly::with_gens(&crate::add::add(terms.collect()), std::slice::from_ref(x));
        let rhs = ops::div(&ops::neg(&constant), &scale);
        new_rel(r.cls(), &e.as_expr(), &rhs)
    });
    tried.unwrap_or_else(|_| r.clone())
}

/// `Relational._eval_simplify()`.
fn relational_simplify(e: &Expr) -> Expr {
    let mut r = e.func(e.args().iter().map(simplify).collect());
    if r.is_Relational() {
        if !r.arg(0).is_a(Tag::Expr) || !r.arg(1).is_a(Tag::Expr) {
            return r;
        }
        let dif = ops::sub(r.arg(0), r.arg(1));
        // replace dif with a valid Number that will
        // allow a definitive comparison with 0
        let mut v = None;
        if dif.is_comparable() {
            let n2 = |x: &Expr| n_with(x, 2, &EvalfOptions::default());
            let mut value = n2(&dif);
            let (re, im) = value.as_real_imag();
            if num_prec(&re) == 1 || num_prec(&im) == 1 {
                let (re, im) = dif.as_real_imag();
                value = ops::add(&n2(&re), &ops::mul(&s::imaginary_unit(), &n2(&im)));
            }
            v = Some(value);
        } else if equals_zero(&dif) {
            v = Some(s::zero());
        }
        if let Some(v) = v {
            r = eval_relation(r.cls(), &v, &s::zero());
        }
        r = canonical(&r);
        // If there is only one symbol in the expression,
        // try to write it on a simplified form
        let mut free = r.free_symbols();
        free.retain(|x| x.is_real() != Some(false));
        if free.len() == 1 {
            let x = &free[0];
            let dif = ops::sub(r.arg(0), r.arg(1));
            let mb = linear_coeffs(&dif, &free);
            let (m, b) = match mb.as_deref() {
                Some([m, b]) => (m, b),
                _ => (&s::zero(), &s::zero()),
            };
            if mb.is_none() {
                r = simplify_poly(&r, &dif, x);
            } else if m.is_zero() == Some(false) {
                let value = ops::div(&ops::neg(b), m);
                r = if m.is_negative() == Some(true) {
                    // Dividing with a negative number, so change order of arguments
                    // canonical will put the symbol back on the lhs later
                    new_rel(r.cls(), &value, x)
                } else {
                    new_rel(r.cls(), x, &value)
                };
            } else {
                r = new_rel(r.cls(), b, &s::zero());
            }
        } else if free.len() >= 2 {
            r = simplify_linear(&r, ordered(free));
        }
    }
    // Did we get a simplified result?
    let r = canonical(&r);
    if is_simpler(&r, e) { r } else { e.clone() }
}

/// The part of `Relational._eval_simplify` for two or more symbols.
fn simplify_linear(r: &Expr, free: Vec<Expr>) -> Expr {
    let dif = ops::sub(r.arg(0), r.arg(1));
    let Some(mut m) = linear_coeffs(&dif, &free) else {
        return r.clone(); // ValueError
    };
    let constant = m.pop().expect("the constant");
    let scale = gcd_list(&m);
    let mut nzm: Vec<Expr> = Vec::new(); // the products i*j
    for (mtmp, f) in m.iter().zip(&free) {
        let i = ops::div(mtmp, &scale);
        if i != s::zero() {
            nzm.push(ops::mul(&i, f));
        }
    }
    if scale.is_zero() != Some(false) {
        return new_rel(r.cls(), &constant, &s::zero());
    }
    if constant != s::zero() {
        // lhs: expression, rhs: constant
        let rhs = ops::div(&ops::neg(&constant), &scale);
        return new_rel(r.cls(), &crate::add::add(nzm), &rhs);
    }
    // keep first term on lhs
    let lhsterm = nzm.remove(0);
    new_rel(r.cls(), &lhsterm, &ops::neg(&crate::add::add(nzm)))
}

/// `Add(e.lhs, -e.rhs, evaluate=False)`.
fn unevaluated_difference(e: &Expr) -> Expr {
    crate::add::add_with(vec![e.arg(0).clone(), ops::neg(e.arg(1))], false)
}

/// `Equality._eval_simplify()`.
fn equality_simplify(eq: &Expr) -> Expr {
    // standard simplify
    let mut e = relational_simplify(eq);
    if !e.is_cls(C::Equality) {
        return e;
    }
    if !e.arg(0).is_a(Tag::Expr) || !e.arg(1).is_a(Tag::Expr) {
        return e;
    }
    let free = eq.free_symbols();
    if free.len() == 1
        && let Some(mb) = linear_coeffs(&unevaluated_difference(&e), &free)
    {
        let (x, m, b) = (&free[0], &mb[0], &mb[1]);
        let enew = if m.is_zero() == Some(false) {
            equality(x, &ops::div(&ops::neg(b), m))
        } else {
            equality(&ops::mul(m, x), &ops::neg(b))
        };
        if is_no_worse(&enew, &e) {
            e = enew;
        }
    }
    canonical(&e)
}

// ===========================================================================
// Boolean functions
// ===========================================================================

/// `simplify_univariate(expr)`: `expr` in one symbol as the intervals it
/// holds in, or `expr` itself.
fn simplify_univariate(expr: &Expr) -> Expr {
    if !expr.is_a(Tag::BooleanFunction) {
        return expr.clone();
    }
    if expr.has_cls(C::Equality) || expr.has_cls(C::Unequality) {
        return expr.clone();
    }
    let mut c = expr.clone();
    let free = c.free_symbols();
    let [x] = free.as_slice() else {
        return c;
    };
    let p = piecewise_with(vec![raw(C::Tuple, vec![s::zero(), c.clone()])], Some(false));
    let Some(i) = intervals(&p, x, true) else {
        return c;
    };
    if i.is_empty() {
        return s::false_();
    }
    let mut args = Vec::new();
    // (`c` is the condition made for the interval before, once there is one:
    // SymPy reuses the name)
    for (a, b, _, _) in &i {
        let holds_at = |c: &Expr, v: &Expr| eq_py_bool(&c.subs(x, v), true);
        c = if a.is_cls(C::NegativeInfinity) {
            if b.is_cls(C::Infinity) {
                s::true_()
            } else if holds_at(&c, b) {
                ops::le(x, b)
            } else {
                ops::lt(x, b)
            }
        } else {
            let incl_a = holds_at(&c, a);
            let incl_b = holds_at(&c, b);
            let infinite = || b.is_infinite() == Some(true);
            if incl_a && incl_b {
                if infinite() {
                    ops::ge(x, a)
                } else {
                    and(vec![ops::le(a, x), ops::le(x, b)])
                }
            } else if incl_a {
                and(vec![ops::le(a, x), ops::lt(x, b)])
            } else if incl_b {
                if infinite() {
                    ops::gt(x, a)
                } else {
                    and(vec![ops::lt(a, x), ops::le(x, b)])
                }
            } else {
                and(vec![ops::lt(a, x), ops::lt(x, b)])
            }
        };
        args.push(c.clone());
    }
    or(args)
}

/// `BooleanFunction._eval_simplify()`.
fn boolean_function_simplify(e: &Expr) -> Expr {
    let rv = simplify_univariate(e);
    if !rv.is_a(Tag::BooleanFunction) {
        return simplify(&rv);
    }
    let rv = rv.func(rv.args().iter().map(simplify).collect());
    simplify_logic(&rv, None, true, false)
}

/// `And._eval_simplify()`.
fn and_simplify(e: &Expr) -> Expr {
    // standard simplify
    let mut rv = boolean_function_simplify(e);
    if !rv.is_cls(C::And) {
        return rv;
    }
    // simplify args that are equalities involving
    // symbols so x == 0 & x == y -> x==0 & y == 0
    let (rel, non_rel): (Vec<Expr>, Vec<Expr>) = rv
        .args()
        .iter()
        .cloned()
        .partition(|i| i.is_a(Tag::Relational));
    if rel.is_empty() {
        return rv;
    }
    let (eqs, other): (Vec<Expr>, Vec<Expr>) = rel.into_iter().partition(|i| i.is_cls(C::Equality));
    if !eqs.is_empty() {
        let mut args = substitute_equalities(eqs, other);
        args.extend(non_rel);
        rv = and(args);
    }
    apply_patterns(&rv, &AND, Some(false), Some(&AND3))
}

/// The part of `And._eval_simplify` that puts the value an equality gives
/// a symbol into the other relationals.
fn substitute_equalities(eqs: Vec<Expr>, other: Vec<Expr>) -> Vec<Expr> {
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    // group by length of free symbols
    // (`ordered` on pairs of a set of symbols and an equality)
    let pairs = eqs
        .into_iter()
        .map(|i| {
            let mut free = i.free_symbols();
            crate::compare::sorted_default(&mut free);
            raw(C::Tuple, vec![raw(C::Tuple, free), i])
        })
        .collect();
    let mut sifted: PyDict<usize, Vec<Expr>> = PyDict::new();
    for p in ordered(pairs) {
        sifted
            .setdefault_with(p.arg(0).args().len(), Vec::new)
            .push(p.arg(1).clone());
    }
    let mut eqs = Vec::new();
    let mut nonlineqs = Vec::new();
    while let Some(single) = sifted.remove(&1) {
        for mut e in single {
            let free = e.free_symbols();
            let x = &free[0];
            let solved = |e: &Expr| e.arg(0) == x && !e.arg(1).free_symbols().contains(x);
            if !solved(&e)
                && !reps.contains_key(x)
                && let Some(mb) = linear_coeffs(&unevaluated_difference(&e), &free)
            {
                let enew = equality(x, &ops::div(&ops::neg(&mb[1]), &mb[0]));
                if is_no_worse(&enew, &e) {
                    e = enew;
                } else {
                    eqs.push(e);
                    continue;
                }
            }
            if let Some(v) = reps.get(x) {
                eqs.push(e.subs(x, v));
            } else if solved(&e) {
                reps.insert(x.clone(), e.arg(1).clone());
                eqs.push(e);
            } else {
                // x is not yet identified, but may be later
                nonlineqs.push(e);
            }
        }
        let mut resifted: PyDict<usize, Vec<Expr>> = PyDict::new();
        for e in sifted.into_iter().flat_map(|(_, v)| v) {
            let e = e.xreplace(&reps);
            resifted
                .setdefault_with(e.free_symbols().len(), Vec::new)
                .push(e);
        }
        sifted = resifted;
    }
    eqs.extend(sifted.into_iter().flat_map(|(_, v)| v));
    let subs = |ei: Expr| {
        let pairs = reps.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
        crate::basic::subs(&ei, SubsArgs::Unordered(pairs), false)
    };
    eqs.extend(nonlineqs.into_iter().map(subs));
    eqs.extend(other.into_iter().map(subs));
    eqs.iter().map(canonical).collect()
}

/// `Or._eval_simplify()`.
fn or_simplify(e: &Expr) -> Expr {
    let lege = e.atoms_where(|i| matches!(i.cls(), C::LessThan | C::GreaterThan));
    if !lege.is_empty() {
        let reps: PyDict<Expr, Expr> = lege
            .into_iter()
            .map(|i| {
                let split = or(vec![equality(i.arg(0), i.arg(1)), strict(&i)]);
                (i, split)
            })
            .collect();
        return simplify(&e.xreplace(&reps));
    }
    // standard simplify
    let rv = boolean_function_simplify(e);
    if !rv.is_cls(C::Or) {
        return rv;
    }
    apply_patterns(&rv, &OR, Some(true), None)
}

/// `Xor._eval_simplify()`.
fn xor_simplify(e: &Expr) -> Expr {
    // as standard simplify uses simplify_logic which writes things as
    // And and Or, we only simplify the partial expressions before using
    // patterns
    let rv = e.func(e.args().iter().map(simplify).collect());
    let rv = to_anf_method(&rv, true);
    if !rv.is_cls(C::Xor) {
        return rv; // This shouldn't really happen here
    }
    apply_patterns(&rv, &XOR, None, None)
}

// ===========================================================================
// Patterns
// ===========================================================================

type Patterns = LazyLock<Vec<(Expr, Expr)>>;

fn parse_patterns(table: &[(&str, &str)]) -> Vec<(Expr, Expr)> {
    let parse = crate::testing::parse;
    table.iter().map(|(p, s_)| (parse(p), parse(s_))).collect()
}

/// `_simplify_patterns_and()`.
static AND: Patterns = LazyLock::new(|| parse_patterns(PATTERNS_AND));
/// `_simplify_patterns_and3()`.
static AND3: Patterns = LazyLock::new(|| parse_patterns(PATTERNS_AND3));
/// `_simplify_patterns_or()`.
static OR: Patterns = LazyLock::new(|| parse_patterns(PATTERNS_OR));
/// `_simplify_patterns_xor()`.
static XOR: Patterns = LazyLock::new(|| parse_patterns(PATTERNS_XOR));

fn is_inequality(r: &Expr) -> bool {
    r.is_a(Tag::Relational) && !matches!(r.cls(), C::Equality | C::Unequality)
}

/// `_apply_patternbased_simplification(rv, patterns, measure,
/// dominatingvalue, threeterm_patterns=threeterm)`.
fn apply_patterns(
    rv: &Expr,
    patterns: &[(Expr, Expr)],
    dominating: Option<bool>,
    threeterm: Option<&[(Expr, Expr)]>,
) -> Expr {
    // Use replacement patterns for Relationals
    let (rel, non_rel): (Vec<Expr>, Vec<Expr>) = rv
        .args()
        .iter()
        .cloned()
        .partition(|i| i.is_a(Tag::Relational));
    if rel.len() <= 1 {
        return rv.clone();
    }
    let (rel, non_real_rel): (Vec<Expr>, Vec<Expr>) = rel
        .into_iter()
        .partition(|i| !i.free_symbols().iter().any(|v| v.is_real() == Some(false)));
    let mut rel: Vec<Expr> = rel.iter().map(canonical).collect();
    if let Some(threeterm) = threeterm
        && rel.len() >= 3
    {
        // Use only > or >=
        rel = apply_n_term(rel, threeterm, rv.cls(), dominating, 3);
    }
    // Use only < or <=
    rel = apply_n_term(rel, patterns, rv.cls(), dominating, 2);
    let mut args: Vec<Expr> = ordered(rel).iter().map(canonical_relationals).collect();
    args.extend(non_rel);
    args.extend(non_real_rel);
    new_boolfunc(rv.cls(), args, None)
}

/// The index tuples of `combinations(range(n), 2)` or
/// `permutations(range(n), 3)`.
fn index_tuples(n: usize, terms: usize) -> Vec<Vec<usize>> {
    let mut out = Vec::new();
    for i in 0..n {
        if terms == 2 {
            out.extend((i + 1..n).map(|j| vec![i, j]));
            continue;
        }
        for j in (0..n).filter(|&j| j != i) {
            out.extend((0..n).filter(|&k| k != i && k != j).map(|k| vec![i, j, k]));
        }
    }
    out
}

/// `_apply_patternbased_twoterm_simplification` (`terms` is 2) and
/// `_apply_patternbased_threeterm_simplification` (3).
fn apply_n_term(
    mut rel: Vec<Expr>,
    patterns: &[(Expr, Expr)],
    func: C,
    dominating: Option<bool>,
    terms: usize,
) -> Vec<Expr> {
    let boolean = |b: bool| if b { s::true_() } else { s::false_() };
    let turned = |r: &Expr| match r.cls() {
        C::GreaterThan | C::StrictGreaterThan => terms == 2,
        C::LessThan | C::StrictLessThan => terms == 3,
        _ => false,
    };
    let mut changed = true;
    while changed && rel.len() >= terms {
        changed = false;
        for r in rel.iter_mut() {
            if turned(r) {
                *r = reversed(r);
            }
        }
        // Sort based on ordered
        rel = ordered(rel);
        // Eq and Ne must be tested reversed as well
        let rtmp: Vec<Vec<Expr>> = rel
            .iter()
            .map(|r| {
                if is_inequality(r) {
                    vec![r.clone()]
                } else {
                    vec![r.clone(), reversed(r)]
                }
            })
            .collect();
        // The possible replacement that saves the most, the first of equals
        let mut best: Option<(i64, Vec<usize>, Expr)> = None;
        // Try all combinations of possibly reversed relational
        for idx in index_tuples(rel.len(), terms) {
            let mut exprs: Vec<Vec<Expr>> = vec![vec![]];
            for &i in &idx {
                exprs = exprs
                    .iter()
                    .flat_map(|head| {
                        rtmp[i].iter().map(move |p| {
                            let mut v = head.clone();
                            v.push(p.clone());
                            v
                        })
                    })
                    .collect();
            }
            let exprs: Vec<Expr> = exprs.into_iter().map(|v| raw(C::Tuple, v)).collect();
            for (pattern, simp) in patterns {
                // use SymPy matching
                // (matching every combination before replacing any)
                let res: Vec<_> = exprs
                    .iter()
                    .filter_map(|old| old.match_(pattern).map(|m| (m, old)))
                    .collect();
                for (tmpres, oldexpr) in res {
                    // we have a matching, compute replacement
                    let np = simp.xreplace(&tmpres);
                    if let Some(d) = dominating
                        && np == boolean(d)
                    {
                        // if dominatingvalue, the whole expression
                        // will be replacementvalue
                        return vec![boolean(d)];
                    }
                    // add replacement
                    // We only want to use ITE and Min/Max replacements if
                    // they simplify to a relational
                    if np.is_cls(C::ITE) || np.has_cls(C::Min) || np.has_cls(C::Max) {
                        continue;
                    }
                    let old = new_boolfunc(func, oldexpr.args().to_vec(), None);
                    let costsaving = measure(&old) - measure(&np);
                    if costsaving > 0 && best.as_ref().is_none_or(|b| costsaving > b.0) {
                        best = Some((costsaving, idx.clone(), np));
                    }
                }
            }
        }
        if let Some((_, mut idx, newrel)) = best {
            // Replace the one providing most simplification
            idx.sort_unstable();
            // Remove the old relationals
            for index in idx.into_iter().rev() {
                rel.remove(index);
            }
            if dominating.is_none_or(|d| newrel != not(&boolean(d))) {
                // Insert the new one (no need to insert a value that will
                // not affect the result)
                if newrel.cls() == func {
                    rel.extend(newrel.args().iter().cloned());
                } else {
                    rel.push(newrel);
                }
            }
            // We did change something so try again
            changed = true;
        }
    }
    rel
}
