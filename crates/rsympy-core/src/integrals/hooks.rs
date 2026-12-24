//! The calls of the integral transforms, `meijerint` and `gammasimp` into
//! other packages, each with SymPy's name and the arguments used here. What
//! the crate does not have yet (`simplify`) raises `NotPortedYet` here, and
//! only here.

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::functions::complexes::{polarify, unpolarify, unpolarify_subs};
use crate::generated::ClassId as C;
use crate::parsing::Obj;
use crate::polys::options::Options;
use crate::polys::partfrac::Apart;
use crate::polys::poly::Poly;
use crate::polys::polyroots::{self, RootsOptions};
use crate::polys::{polytools, rationaltools};
use crate::py::PyDict;

/// `e.apart(x)`.
pub fn apart(e: &Expr, x: &Expr) -> Expr {
    let x = Some(Obj::Expr(x.clone()));
    let (full, options) = (false, Vec::new());
    Apart { x, full, options }.apart(e)
}

/// `e.together()`.
pub fn together(e: &Expr) -> Expr {
    rationaltools::together(e, false, true)
}

/// `CRootOf.all_roots(Poly(e, x))`.
pub fn all_roots(_e: &Expr, _x: &Expr) -> Vec<Expr> {
    not_ported("CRootOf.all_roots")
}

/// `cancel(e)`.
pub fn cancel(e: &Expr) -> Expr {
    polytools::cancel(e)
}

/// `factor(e)`.
pub fn factor(e: &Expr) -> Expr {
    polytools::factor(e)
}

/// `factor(e, x)`.
pub fn factor_in(e: &Expr, x: &Expr) -> Expr {
    polytools::factor_with(e, &Options::with_gens(std::slice::from_ref(x)))
}

/// `factor(e, gens=e.atoms(Heaviside))`, as `_inverse_mellin_transform`
/// calls it: the generators are a set.
pub fn factor_heaviside(e: &Expr) -> Expr {
    let mut gens = crate::basic::atoms(e, &[crate::basic::Pattern::Class(C::Heaviside)]);
    match gens.len() {
        0 => return polytools::factor(e),
        // (Gens.preprocess looks for gens[0] where there is just one)
        1 => raise(ErrorKind::TypeError, "'set' object is not subscriptable"),
        n if n > 4 => not_ported("factor with a set of this many generators"),
        _ => {}
    }
    let first = polytools::factor_with(e, &Options::with_gens(&gens));
    for i in 0..gens.len() {
        for j in 0..i {
            gens.swap(i, j);
            if polytools::factor_with(e, &Options::with_gens(&gens)) != first {
                not_ported("factor with a set of generators whose order matters");
            }
        }
    }
    first
}

/// `list(roots(e, x).items())`.
pub fn roots(e: &Expr, x: &Expr) -> Vec<(Expr, i64)> {
    let found = polyroots::roots(e, &[Obj::Expr(x.clone())], &RootsOptions::default());
    found.iter().map(|(r, n)| (r.clone(), *n)).collect()
}

/// `e.ratsimp()`.
pub fn ratsimp(e: &Expr) -> Expr {
    polytools::ratsimp(e)
}

/// `simplify(e, doit=doit)`.
pub fn simplify(e: &Expr, doit: bool) -> Expr {
    let options = crate::simplify::SimplifyOptions {
        doit,
        ..Default::default()
    };
    crate::simplify::simplify_with(e, &options)
}

/// `powdenest(e, polar=True)`.
pub fn powdenest_polar(e: &Expr) -> Expr {
    let (e, rep) = polarify(e, true, false);
    let new = crate::powsimp::powdenest(&unpolarify(&e, true));
    unpolarify_subs(&new, rep.unwrap_or_default())
}

/// `collect(e, exps)` for a list of exponentials.
pub fn collect_exps(e: &Expr, exps: &[Expr]) -> Expr {
    // each is a Dummy with its assumptions while collect works
    let dummies: Vec<Expr> = exps
        .iter()
        .map(|i| crate::symbol::dummy(None, &assumptions(i)))
        .collect();
    let reps: Vec<(Expr, Expr)> = exps.iter().cloned().zip(dummies.iter().cloned()).collect();
    let e = crate::exprtools::via::subs_dict(e, &reps);
    let rv = crate::simptools::collect(&e, &dummies, None, false);
    let urep: PyDict<Expr, Expr> = reps.into_iter().map(|(k, v)| (v, k)).collect();
    rv.xreplace(&urep)
}

/// `sympy.core.assumptions.assumptions(e)`: every fact that is known.
fn assumptions(e: &Expr) -> Vec<(crate::facts::Fact, bool)> {
    crate::generated::ALL_FACTS
        .iter()
        .filter_map(|f| Some((*f, e.is(*f)?)))
        .collect()
}

/// `_solve_inequality(rel, x)`.
pub fn solve_inequality(rel: &Expr, x: &Expr) -> Expr {
    // (the two ports cover the linear and the polynomial case)
    let higher = rel.is_Relational()
        && poly(&(rel.arg(0) - rel.arg(1)), x).is_some_and(|p| p.degree(0) > Some(1));
    if higher {
        super::needs::solve_inequality(rel, x)
    } else {
        crate::inequality::solve_inequality(rel, x, false)
    }
}

/// `Poly(e, x)`; `None` for a `PolynomialError`.
fn poly(e: &Expr, x: &Expr) -> Option<Poly> {
    catch_any(&[ErrorKind::PolynomialError], || {
        Poly::with_gens(e, std::slice::from_ref(x))
    })
    .ok()
}

/// `Poly(e, x).all_coeffs()`, highest power first; `None` for a
/// `PolynomialError`.
pub fn all_coeffs(e: &Expr, x: &Expr) -> Option<Vec<Expr>> {
    Some(poly(e, x)?.all_coeffs())
}

/// `e.as_poly(x)`, as the expression `as_expr()` makes of it.
pub fn as_poly_as_expr(e: &Expr, x: &Expr) -> Option<Expr> {
    // as_poly makes no Poly of a noncommutative expression
    if e.is_commutative() != Some(true) {
        return None;
    }
    Some(poly(e, x)?.as_expr())
}
