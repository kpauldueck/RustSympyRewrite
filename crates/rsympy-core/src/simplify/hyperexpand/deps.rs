//! What `hyperexpand` calls in packages that other modules port: each is one
//! function or method here with SymPy's name, so connecting the real one
//! changes one place.
//!
//! A class is looked up in the class table by its SymPy name. While `hyper`
//! is not in the table no expression can contain one.

use crate::basic::{Pattern, SubsArgs, subs};
use crate::containers::tuple;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions;
use crate::functions::complexes::{polarify, unpolarify, unpolarify_subs};
use crate::matching::{ReplaceQuery, ReplaceValue};
use crate::polys::options::Options;
use crate::polys::poly;
use crate::testing::class_by_name;

use super::functions::GFunction;

/// `name(*args)` for a special function.
fn call(name: &str, args: Vec<Expr>) -> Expr {
    match class_by_name(name) {
        Some(c) => functions::call(c, args),
        None => not_ported(format!("class {name}")),
    }
}

/// `hyper(ap, bq, z)`.
pub(super) fn hyper(ap: &[Expr], bq: &[Expr], z: &Expr) -> Expr {
    call(
        "hyper",
        vec![tuple(ap.to_vec()), tuple(bq.to_vec()), z.clone()],
    )
}

/// `meijerg(an, ap, bm, bq, z)`.
pub(super) fn meijerg(g: &GFunction, z: &Expr) -> Expr {
    let pair = |a: &[Expr], b: &[Expr]| tuple(vec![tuple(a.to_vec()), tuple(b.to_vec())]);
    call(
        "meijerg",
        vec![pair(&g.an, &g.ap), pair(&g.bm, &g.bq), z.clone()],
    )
}

/// `lerchphi(z, s, a)`.
pub(super) fn lerchphi(z: &Expr, s: &Expr, a: &Expr) -> Expr {
    call("lerchphi", vec![z.clone(), s.clone(), a.clone()])
}

/// `e.has(name)` for a class.
pub(super) fn has_class(e: &Expr, name: &str) -> bool {
    class_by_name(name).is_some_and(|c| e.has_cls(c))
}

/// `e.count(name)` for a class.
pub(super) fn count_class(e: &Expr, name: &str) -> usize {
    class_by_name(name).map_or(0, |c| e.count(&ReplaceQuery::Type(Pattern::Class(c))))
}

/// `e.replace(name, f)` for a class; `f` gets the args.
pub(super) fn replace_class(e: &Expr, name: &str, f: &dyn Fn(&[Expr]) -> Option<Expr>) -> Expr {
    match class_by_name(name) {
        Some(c) => e.replace(
            &ReplaceQuery::Type(Pattern::Class(c)),
            &ReplaceValue::Args(f),
        ),
        None => e.clone(),
    }
}

/// `simplify(e)`.
pub(super) fn simplify(e: &Expr) -> Expr {
    if e.args().is_empty() {
        return e.clone();
    }
    crate::polyhooks::simplify(e)
}

/// `e.simplify()`.
pub(super) fn simplify_method(e: &Expr) -> Expr {
    simplify(e)
}

/// `apart(e, x)`.
pub(super) fn apart(e: &Expr, x: &Expr) -> Expr {
    crate::polys::partfrac::apart(e, x)
}

/// `residue(e, x, x0)`.
pub(super) fn residue(_e: &Expr, _x: &Expr, _x0: &Expr) -> Expr {
    not_ported("residue (sympy.series)")
}

/// `powdenest(eq, polar=True)`.
pub(super) fn powdenest_polar(eq: &Expr) -> Expr {
    let (eq, rep) = polarify(eq, true, false);
    unpolarify_subs(
        &crate::powsimp::powdenest(&unpolarify(&eq, true)),
        rep.unwrap_or_default(),
    )
}

/// `make_simp(z)(expr)`: simplifies a rational function in `z`.
pub(super) fn simp_rational(expr: &Expr, z: &Expr) -> Expr {
    if expr.is_Rational() {
        // c*1/1, or 1*0/1
        return expr.clone();
    }
    let (numer, denom) = expr.as_numer_denom();
    let numer = numer.expand(true, &functions::Hints::default());
    // denom = denom.expand()  # is this needed?
    let (c, numer, denom) = Poly::new(&numer, z).cancel(&Poly::new(&denom, z));
    c * numer.as_expr() / denom.as_expr()
}

/// `e.subs(dict)`.
pub(super) fn subs_dict(e: &Expr, pairs: &[(Expr, Expr)]) -> Expr {
    subs(e, SubsArgs::Unordered(pairs.to_vec()), false)
}

/// A `Poly` in one generator, as far as `hyperexpand` uses it.
#[derive(Clone, Debug)]
pub struct Poly(poly::Poly);

impl Poly {
    /// `Poly(e, x)`.
    pub(super) fn new(e: &Expr, x: &Expr) -> Poly {
        Poly(poly::Poly::with_gens(e, std::slice::from_ref(x)))
    }

    /// `Poly(coeffs, x)`.
    pub(super) fn from_list(coeffs: &[Expr], x: &Expr) -> Poly {
        let opt = Options::with_gens(std::slice::from_ref(x));
        let (dom, v) = poly::coefficients(coeffs.iter(), &opt);
        Poly(poly::Poly::from_list(v, &dom, &opt))
    }

    /// `self*other`.
    pub(super) fn times(&self, other: &Poly) -> Poly {
        Poly(self.0.mul(&other.0))
    }

    /// `(self - other)/c`, an expression.
    pub(super) fn minus_over(&self, other: &Poly, c: &Expr) -> Expr {
        self.0.sub(&other.0).as_expr() / c
    }

    /// `self.nth(0)`.
    pub(super) fn constant(&self) -> Expr {
        self.0.nth(&[0])
    }

    /// `self.degree()`.
    pub(super) fn degree(&self) -> usize {
        match self.0.degree(0) {
            Some(n) => n as usize,
            None => not_ported("hyperexpand: the degree of the zero polynomial"),
        }
    }

    /// `self.all_coeffs()`.
    pub(super) fn all_coeffs(&self) -> Vec<Expr> {
        self.0.all_coeffs()
    }

    /// `self.as_expr()`.
    pub(super) fn as_expr(&self) -> Expr {
        self.0.as_expr()
    }

    /// `self.cancel(other)`.
    pub(super) fn cancel(&self, other: &Poly) -> (Expr, Poly, Poly) {
        let (c, p, q) = self.0.cancel(&other.0);
        (c, Poly(p), Poly(q))
    }

    /// `self.is_monomial`.
    pub(super) fn is_monomial(&self) -> bool {
        self.0.terms(None).len() <= 1
    }

    /// `self.LT()`: the exponent and the coefficient.
    pub(super) fn leading_term(&self) -> (i64, Expr) {
        let (m, c) = self.0.terms(None).swap_remove(0);
        (m[0], c)
    }
}
