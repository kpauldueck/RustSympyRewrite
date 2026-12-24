//! The calls of `simplify`, `series` and `calculus` into `sympy.polys`, with
//! SymPy's defaults, and into code that is not in this crate yet (solvers,
//! integrals, hyperexpand). Each is one function with SymPy's name, so
//! connecting the real one changes one line.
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
use crate::error::{ErrorKind, catch_any, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::{factor_terms, gcd_terms_seq};
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::polys::options::Options;
use crate::polys::partfrac::Apart;
use crate::polys::poly::Poly;
use crate::polys::polyroots::{self, RootsOptions};
use crate::polys::{PolyOr, numberfields, polytools, rationaltools};
use crate::py::PyDict;
use crate::testing;
use crate::traversal::{Keys, preorder_traversal};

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
    polytools::cancel(e)
}

/// `factor(e)`.
pub fn factor(e: &Expr) -> Expr {
    polytools::factor(e)
}

/// A product of Rationals and `I`.
fn is_gaussian(t: &Expr) -> bool {
    let known = |f: &Expr| f.is_Rational() || f.is_cls(C::ImaginaryUnit);
    t.mul_args().iter().all(known)
}

/// `together(e)`.
pub fn together(e: &Expr) -> Expr {
    rationaltools::together(e, false, true)
}

/// `together(e, deep=True)`.
pub fn together_deep(e: &Expr) -> Expr {
    rationaltools::together(e, true, true)
}

/// `gcd(a, b)` of two expressions.
pub fn gcd(a: &Expr, b: &Expr) -> Expr {
    polytools::gcd_expr(a, b)
}

/// `gcd(seq)` of a list.
pub fn gcd_list(seq: &[Expr]) -> Expr {
    gcd_or_lcm_list(seq, true)
}

fn gcd_or_lcm_list(seq: &[Expr], is_gcd: bool) -> Expr {
    match polytools::gcd_or_lcm_list(seq, &Options::default(), true, is_gcd).0 {
        PolyOr::Expr(e) => e,
        PolyOr::Poly(p) => p.as_expr(),
    }
}

/// `lcm(a, b)` of two expressions.
pub fn lcm(a: &Expr, b: &Expr) -> Expr {
    polytools::lcm_expr(a, b)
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
    apart_with(e, x, false)
}

/// `parallel_poly_from_expr(exprs)[1].gens`: the generators `polys` picks
/// for `exprs`; `None` for `PolificationFailed`.
pub fn parallel_poly_gens(exprs: &[Expr]) -> Option<Vec<Expr>> {
    let polified = polytools::parallel_poly_from_expr(exprs, &Options::default());
    polified.ok().map(|(_, opt)| opt.gens)
}

/// The generators with a positive exponent in some term of
/// `Poly(e, *gens)`. `Poly.has_only_gens(*s)` is whether `s` has all of
/// them; for a polynomial that is not constant they are
/// `Poly.exclude().gens`.
pub fn poly_occurring_gens(e: &Expr, gens: &[Expr]) -> Vec<Expr> {
    let p = Poly::with_gens(e, gens);
    let monoms = p.monoms(None);
    let occurs = |i: usize| monoms.iter().any(|m| m[i] > 0);
    let gens = p.gens.iter().enumerate();
    gens.filter(|(i, _)| occurs(*i))
        .map(|(_, g)| g.clone())
        .collect()
}

/// `Poly(e, gens=eject + keep).eject(*eject).terms()`: the exponents of
/// `keep` in each term, and its coefficient, an expression in `eject`.
pub fn poly_eject_terms(e: &Expr, eject: &[Expr], keep: &[Expr]) -> Vec<(Vec<i64>, Expr)> {
    let gens: Vec<Expr> = eject.iter().chain(keep).cloned().collect();
    let terms = Poly::with_gens(e, &gens).eject(eject).terms(None);
    terms.into_iter().map(|(m, c)| (m.to_vec(), c)).collect()
}

/// `gens=gens, order=order, domain=ZZ`.
fn hook_options(gens: &[Expr], order: &str) -> Options {
    Options {
        order: Some(rsympy_poly::Order::from_name(order)),
        domain: Some(rsympy_poly::Dom::ZZ),
        ..Options::with_gens(gens)
    }
}

/// `list(groebner(ideal, order=order, gens=gens, domain=ZZ))`.
pub fn groebner_zz(ideal: &[Expr], gens: &[Expr], order: &str) -> Vec<Expr> {
    let args: Vec<Expr> = ideal.iter().chain(gens).cloned().collect();
    match recorded("groebner_zz", &args, &[&gens.len().to_string(), order]) {
        Some(v) => v.iter().map(|t| testing::parse(t)).collect(),
        None => {
            let opt = hook_options(gens, order);
            crate::polys::groebner::groebner(ideal, &opt).exprs()
        }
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
        None => {
            let opt = hook_options(gens, order);
            crate::simplify::ratsimp::ratsimpmodprime(e, basis, &opt, quick, polynomial)
        }
    }
}

/// `apart(e, x, full=full)`.
pub fn apart_with(e: &Expr, x: Option<&Expr>, full: bool) -> Expr {
    let options = Apart {
        x: x.cloned().map(Obj::Expr),
        full,
        options: Vec::new(),
    };
    options.apart(e)
}

/// `roots(p, k)`: each root and its multiplicity, as an Integer.
pub fn roots(p: &Expr, k: &Expr) -> PyDict<Expr, Expr> {
    let found = polyroots::roots(p, &[Obj::Expr(k.clone())], &RootsOptions::default());
    let pairs = found.iter().map(|(r, n)| (r.clone(), Expr::integer(*n)));
    pairs.collect()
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
        Poly::with_gens(e, std::slice::from_ref(generator)).all_coeffs()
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
    let opt = Options {
        field: Some(true),
        expand: Some(false),
        ..Options::default()
    };
    let (q, r, _) = polytools::reduced(f, std::slice::from_ref(g), &opt).ok()?;
    Some((q.iter().map(Poly::as_expr).collect(), r.as_expr()))
}

/// `minimal_polynomial(e).is_Symbol`, so `e` is 0; `None` for
/// `NotAlgebraic` and `NotImplementedError`.
pub fn minimal_polynomial_is_symbol(e: &Expr) -> Option<bool> {
    let x = crate::symbol::dummy(Some("x"), &[]);
    let kinds = [ErrorKind::NotAlgebraic, ErrorKind::NotImplementedError];
    let found = catch_any(&kinds, || {
        numberfields::minimal_polynomial(e, &x, true, None).is_Symbol()
    });
    found.ok()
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
    numberfields::minimal_polynomial_sq(p, n, x)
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

/// `degree(f, gen)` for a polynomial that is not zero.
pub fn degree(f: &Expr, x: &Expr) -> usize {
    let n = polytools::degree(f, x);
    match n.is_Integer().then(|| n.p().as_i64()).flatten() {
        Some(n) if n >= 0 => n as usize,
        _ => not_ported("the degree of the zero polynomial"),
    }
}

/// `lcm_list(seq)`.
pub fn lcm_list(seq: &[Expr]) -> Expr {
    gcd_or_lcm_list(seq, false)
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
    // solveset would write one over a sum anew
    let inverse = |e: &Expr| e.is_Pow() && e.arg(0).is_Add();
    if preorder_traversal(&rest, Keys::None).any(|e| inverse(&e)) {
        return None;
    }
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
            ("hyperexpand".to_string(), key.to_string()),
            vec!["Dummy('Dummy_0', dummy_index=1)".to_string()],
        )]);
        let d = dummy(None, &[]);
        let e = crate::add::from_args(vec![symbol("x"), d.clone()], None);
        with_answers(Rc::new(answers), || {
            assert_eq!(hyperexpand(&e), d);
            let unknown = crate::catch(|| hyperexpand(&d)).unwrap_err();
            assert_eq!(unknown.kind, ErrorKind::NotPortedYet);
        });
        assert!(crate::catch(|| hyperexpand(&e)).is_err());
    }
}
