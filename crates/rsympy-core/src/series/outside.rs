//! Calls of the series code into parts of SymPy that other modules do not
//! have yet, one function each, and small spellings of Python calls.

use crate::basic::{Pattern, SubsArgs, atoms, subs};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::{HintValue, Hints};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::power::pow_with;

/// `e.limit(x, x0, dir)`.
pub(crate) fn limit(e: &Expr, x: &Expr, x0: &Expr, dir: &str) -> Expr {
    let hints = Hints(vec![("deep".to_string(), HintValue::Bool(false))]);
    crate::limit::limit(e, x, x0, dir).doit(&hints)
}

/// `e.limit(x, 0)`.
pub(crate) fn limit_at_zero(e: &Expr, x: &Expr) -> Expr {
    limit(e, x, &s::zero(), "+")
}

/// `e.trigsimp()`: nothing to do without trigonometric or hyperbolic
/// functions.
pub(crate) fn trigsimp(e: &Expr) -> Expr {
    if e.has_a(Tag::TrigonometricFunction) || e.has_a(Tag::HyperbolicFunction) {
        not_ported("trigsimp");
    }
    e.clone()
}

/// `e.simplify()`.
pub(crate) fn simplify(e: &Expr) -> Expr {
    if e.is_Atom() && e.is_a(Tag::Expr) {
        return e.clone();
    }
    not_ported("simplify")
}

/// `integrate(e, *limits)`.
pub(crate) fn integrate(e: &Expr, limits: &[Expr]) -> Expr {
    limits
        .iter()
        .fold(e.clone(), |e, l| crate::polyhooks::integrate(&e, l))
}

/// `degree(f, x)`, for a polynomial whose leading coefficient cannot vanish:
/// a single term, or a sum of different products of symbols.
pub(crate) fn degree(f: &Expr, x: &Expr) -> Expr {
    let unknown = || -> ! { not_ported("degree (sympy.polys)") };
    if *f == s::zero() {
        return s::negative_infinity();
    }
    if !f.free_symbols().contains(x) {
        return s::zero();
    }
    if f.is_commutative() != Some(true) {
        unknown();
    }
    let mut leading: (i64, Vec<Expr>) = (-1, vec![]);
    for term in f.expand(true, &Hints::default()).add_args() {
        let (c, power) = term.as_independent(&[Pattern::Expr(x.clone())], Some(false));
        let (b, e) = power.as_base_exp();
        let e = match e.as_int().and_then(|e| e.as_i64()) {
            _ if power == s::one() => 0,
            Some(e) if b == *x && e > 0 => e,
            _ => unknown(),
        };
        if e > leading.0 {
            leading = (e, vec![]);
        }
        if e == leading.0 {
            leading.1.push(c);
        }
    }
    let independent = |c: &Expr| {
        c.mul_args().iter().all(|g| {
            let (b, e) = g.as_base_exp();
            g.is_Rational() || b.is_Symbol() && e.is_Integer() && e.p().is_positive()
        })
    };
    if leading.1.len() > 1 && !leading.1.iter().all(independent) {
        unknown();
    }
    Expr::integer(leading.0)
}

/// `powdenest(eq, force=True)`.
pub(crate) fn powdenest_force(eq: &Expr) -> Expr {
    let is_exp = crate::functions::exponential::is_exp;
    let power = |e: &Expr| e.is_Pow() || is_exp(e);
    // the outermost power of a tower, and whether its base is positive
    fn denest(b: &Expr, e: &Expr) -> (Option<bool>, Expr) {
        if b.is_Pow() {
            return denest(b.arg(0), &crate::ops::mul(b.arg(1), e));
        }
        if b.is_cls(C::Exp) {
            return denest(&s::exp1(), &crate::ops::mul(b.arg(0), e));
        }
        (b.is_positive(), pow_with(b, e, false))
    }
    let mut reps = Vec::new();
    for p in atoms(eq, &[Pattern::Tag(Tag::Basic)]) {
        if p.is_Pow() && power(p.arg(0)) {
            let (ok, dp) = denest(p.arg(0), p.arg(1));
            if ok != Some(false) {
                reps.push((p, dp));
            }
        }
    }
    let mut eq = eq.clone();
    if !reps.is_empty() {
        if reps.len() > 1 {
            not_ported("powdenest(force=True) with several nested powers (a set's order)");
        }
        eq = subs(&eq, SubsArgs::Sequence(reps), false);
    }
    let (eq, reps) = posify(&eq);
    let back = reps.into_iter().map(|(symbol, d)| (d, symbol)).collect();
    crate::powsimp::powdenest(&eq).xreplace(&back)
}

/// `posify(eq)`: `eq` with positive Dummies for the symbols of unknown sign,
/// and the pairs `(symbol, dummy)`.
fn posify(eq: &Expr) -> (Expr, Vec<(Expr, Expr)>) {
    let mut reps = Vec::new();
    for symbol in eq.free_symbols() {
        if symbol.is_positive().is_some() {
            continue;
        }
        let Some(data) = symbol.symbol_data() else {
            not_ported(format!("posify with a {}", symbol.class_name()));
        };
        let known = data.assumptions0.items(false).into_iter();
        let mut facts = vec![(Fact::Positive, true)];
        facts.extend(known.filter_map(|(fact, v)| Some((fact, v?))));
        let positive = crate::symbol::dummy(Some(&data.name), &facts);
        reps.push((symbol, positive));
    }
    (subs(eq, SubsArgs::Unordered(reps.clone()), false), reps)
}
