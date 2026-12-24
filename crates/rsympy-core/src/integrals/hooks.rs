//! The calls of the integral transforms into other packages (`sympy.polys`,
//! `simplify`, the inequality solver), each one function with SymPy's name.
//!
//! [`all_coeffs`] is no hook but a small stand-in for
//! `Poly(e, x).all_coeffs()`: it answers where the coefficients are sure to
//! come out as the expansion has them, and raises `NotPortedYet` where the
//! polynomial's domain would rewrite them.

use rsympy_num::Int;

use crate::add::add;
use crate::basic::{Pattern, atoms, has, has_free, is_illegal};
use crate::error::not_ported;
use crate::expand::{expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::exprtools::decompose_power;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::sympify_expr;
use crate::polys::options::Options;
use crate::polys::polyroots::{self, RootsOptions};
use crate::polys::polytools;
use crate::py::PyDict;

/// `e.apart(x)`.
pub fn apart(e: &Expr, x: &Expr) -> Expr {
    crate::polys::partfrac::apart(e, x)
}

/// `e.together()`.
pub fn together(e: &Expr) -> Expr {
    crate::polys::rationaltools::together(e, false, true)
}

/// `factor(e, gens=gens)` (`None`: without the keyword).
pub fn factor(e: &Expr, gens: Option<&[Expr]>) -> Expr {
    match gens {
        None => polytools::factor(e),
        Some(gens) => polytools::factor_with(e, &Options::with_gens(gens)),
    }
}

/// `list(roots(e, x).items())`.
pub fn roots(e: &Expr, x: &Expr) -> Vec<(Expr, i64)> {
    let gens = [Obj::Expr(x.clone())];
    polyroots::roots(e, &gens, &RootsOptions::default())
        .into_iter()
        .collect()
}

/// `CRootOf.all_roots(Poly(e, x))`.
pub fn all_roots(_e: &Expr, _x: &Expr) -> Vec<Expr> {
    not_ported("CRootOf.all_roots (sympy.polys)")
}

/// `e.ratsimp()`.
pub fn ratsimp(e: &Expr) -> Expr {
    polytools::ratsimp(e)
}

/// `e.simplify(doit=doit)`.
pub fn simplify(e: &Expr, doit: bool) -> Expr {
    let kw = vec![("doit", Obj::Bool(doit))];
    let name = "sympy.simplify.simplify.simplify";
    sympify_expr(&crate::polyhooks::call_by_name(name, &[e], kw))
}

/// `powdenest(e, polar=True)`.
pub use crate::powsimp::powdenest_polar;

/// `collect_abs(e)`.
pub use crate::radsimp::collect_abs;

/// `_solve_inequality(rel, x)`.
pub fn solve_inequality(rel: &Expr, x: &Expr) -> Expr {
    let name = "sympy.solvers.inequalities._solve_inequality";
    sympify_expr(&crate::polyhooks::call_by_name(name, &[rel, x], vec![]))
}

/// `meijerint._get_coeff_exp(e, x)`.
pub use super::meijerint::get_coeff_exp;

/// The class called `name`, once this crate has it.
fn class(name: &str) -> Option<C> {
    crate::testing::class_by_name(name)
}

/// Whether this crate has the class called `name`.
pub fn has_class(name: &str) -> bool {
    class(name).is_some()
}

/// `e.has(cls)` for a class this crate may not have yet: nothing is an
/// instance of it then.
pub fn has_named(e: &Expr, name: &str) -> bool {
    class(name).is_some_and(|c| has(e, &[Pattern::Class(c)]))
}

/// `isinstance(e, cls)`, likewise.
pub fn is_named(e: &Expr, name: &str) -> bool {
    class(name).is_some_and(|c| e.is_cls(c))
}

/// `cls(*args)`, likewise.
pub fn call_named(name: &str, args: Vec<Expr>) -> Expr {
    match class(name) {
        Some(c) => crate::functions::call(c, args),
        None => not_ported(format!("calling {name}")),
    }
}

/// `Poly(e, x).all_coeffs()`, highest power first; `None` for a
/// `PolynomialError`.
pub fn all_coeffs(e: &Expr, x: &Expr) -> Option<Vec<Expr>> {
    let unsure = |what: &str| -> ! { not_ported(format!("Poly with {what} (sympy.polys)")) };
    if !x.is_Symbol() {
        unsure("a generator that is no symbol");
    }
    if e.is_commutative() != Some(true) {
        unsure("a noncommutative expression");
    }
    // _dict_from_expr
    let mut e = e.expand(true, &Hints::default());
    let expandable = |i: &Expr| {
        i.is_Pow() && i.arg(0).is_Add() && i.arg(1).is_Integer() && i.arg(1).p() > Int::ZERO
    };
    while e
        .add_args()
        .iter()
        .any(|i| expandable(i) || i.is_Mul() && i.args().iter().any(expandable))
    {
        e = expand_multinomial(&e, true);
    }
    while e
        .add_args()
        .iter()
        .any(|i| i.is_Mul() && i.args().iter().any(Expr::is_Add))
    {
        e = expand_mul(&e, true);
    }
    // _parallel_dict_from_expr_if_gens
    let xs = [Pattern::Expr(x.clone())];
    let mut terms: PyDict<i64, Vec<Expr>> = PyDict::new();
    for term in e.add_args() {
        let (mut coeff, mut monom) = (Vec::new(), 0);
        for factor in term.mul_args() {
            if is_illegal(&factor) {
                unsure("an infinite coefficient");
            }
            if factor.is_Number() {
                coeff.push(factor);
                continue;
            }
            let (base, exp) = decompose_power(&factor);
            if base == *x && exp >= 0 {
                monom = exp;
            } else if !has_free(&factor, &xs) {
                coeff.push(factor);
            } else {
                return None;
            }
        }
        terms.setdefault_with(monom, Vec::new).push(mul(coeff));
    }
    let mut out: Vec<(i64, Expr)> = Vec::new();
    for (monom, parts) in terms {
        let c = add(parts);
        if !c.is_cls(C::Zero) {
            out.push((monom, c));
        }
    }
    for (_, c) in &out {
        check_coeff(c, unsure);
    }
    let degree = out.iter().map(|(m, _)| *m).max().unwrap_or(0);
    if degree > 1000 {
        unsure("a high degree");
    }
    let mut coeffs = vec![s::zero(); degree as usize + 1];
    for (m, c) in out {
        coeffs[(degree - m) as usize] = c;
    }
    Some(coeffs)
}

/// Refuses a coefficient that its domain (`ZZ(a, b)`, `ZZ_I[a]`, `RR`)
/// could give back in another form.
fn check_coeff(c: &Expr, unsure: fn(&str) -> !) {
    if !atoms(c, &[Pattern::Class(C::Float)]).is_empty() {
        unsure("Float coefficients");
    }
    let parts = c.add_args();
    let i = s::imaginary_unit();
    let mut complex: Vec<Expr> = Vec::new();
    let has_i = c.has(&i);
    for p in &parts {
        let (_, d) = p.as_numer_denom();
        let sum = |f: &Expr| f.is_Add() || f.is_Pow() && f.arg(0).is_Add();
        if d.mul_args().iter().any(sum) {
            unsure("a sum in a coefficient's denominator");
        }
        if parts.len() > 1 && !d.is_Integer() {
            unsure("a sum of fractions as a coefficient");
        }
        if has_i {
            // a + I*a is (1 + I)*a in ZZ_I[a]
            let rest = p
                .mul_args()
                .into_iter()
                .filter(|f| !f.is_Number() && *f != i)
                .collect();
            let rest = mul(rest);
            if !rest.is_cls(C::One) && complex.contains(&rest) {
                unsure("complex coefficients");
            }
            complex.push(rest);
        }
    }
}

/// `e.as_poly(x)`, as the expression `as_expr()` makes of it.
pub fn as_poly_as_expr(e: &Expr, x: &Expr) -> Option<Expr> {
    if !e.is_a(Tag::Expr) {
        not_ported("as_poly of what is no Expr");
    }
    // as_poly makes no Poly of a noncommutative expression
    let coeffs = all_coeffs(e, x)?;
    let n = coeffs.len() as i64;
    let terms = coeffs
        .into_iter()
        .zip(0..)
        .map(|(c, i)| ops::mul(&c, &x.powi(n - 1 - i)))
        .collect();
    Some(add(terms))
}
