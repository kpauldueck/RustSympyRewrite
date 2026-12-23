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

use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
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
/// A hook that takes expressions and gives one.
fn hook(name: &str, args: &[Expr]) -> Expr {
    match recorded(name, args, &[]).as_deref() {
        Some([one]) => testing::parse(one),
        Some(_) => panic!("the recorded answer of {name} is no expression"),
        None => not_ported(format!("{name} (sympy.polys)")),
    }
}

// ---------------------------------------------------------------------------
// the hooks

/// `cancel(e)`.
pub fn cancel(e: &Expr) -> Expr {
    hook("cancel", std::slice::from_ref(e))
}

/// `factor(e)`.
pub fn factor(e: &Expr) -> Expr {
    hook("factor", std::slice::from_ref(e))
}

/// `together(e)` with its defaults.
pub fn together(e: &Expr) -> Expr {
    hook("together", std::slice::from_ref(e))
}

/// `gcd(a, b)` of two expressions.
pub fn gcd(a: &Expr, b: &Expr) -> Expr {
    hook("gcd", &[a.clone(), b.clone()])
}

/// `lcm(a, b)` of two expressions.
pub fn lcm(a: &Expr, b: &Expr) -> Expr {
    hook("lcm", &[a.clone(), b.clone()])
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

/// `reduced(f, g, field=True, expand=False)`: the quotients and the
/// remainder; `None` for ComputationFailed.
pub fn reduced(_f: &Expr, _g: &[Expr]) -> Option<(Vec<Expr>, Expr)> {
    not_ported("reduced (sympy.polys)")
}

/// `together(e, deep=True)`.
pub fn together_deep(e: &Expr) -> Expr {
    hook("together_deep", std::slice::from_ref(e))
}

/// `hyperexpand(e)` for an expression with a `hyper` or `meijerg` in it.
pub fn hyperexpand(e: &Expr) -> Expr {
    hook_of("sympy.simplify.hyperexpand", "hyperexpand", std::slice::from_ref(e))
}

/// `gammasimp(e)`.
pub fn gammasimp(e: &Expr) -> Expr {
    hook_of("sympy.simplify.gammasimp", "gammasimp", std::slice::from_ref(e))
}

/// `_gammasimp(e, as_comb=True)`.
pub fn gammasimp_as_comb(e: &Expr) -> Expr {
    hook_of("sympy.simplify.gammasimp", "_gammasimp", std::slice::from_ref(e))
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

/// `solve(e, surd, simplify=False)`; `None` for `NotImplementedError`.
pub fn solve_unsimplified(e: &Expr, surd: &Expr) -> Option<Vec<Expr>> {
    catch_kind(ErrorKind::NotImplementedError, || {
        match recorded("solve", &[e.clone(), surd.clone()], &[]) {
            Some(v) => v.iter().map(|t| testing::parse(t)).collect(),
            None => not_ported("solve (sympy.solvers)"),
        }
    })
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
