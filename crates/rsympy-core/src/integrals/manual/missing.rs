//! The functions of `sympy.polys`, `simplify` and `solvers` by the names
//! that [`super::deps`] gives them.

use crate::error::{ErrorKind, catch_any, not_ported};
use crate::expr::Expr;
use crate::numbers::s;
use crate::parsing::{Obj, dispatch, eval::sympify_expr};
use crate::polyhooks::{self, call_by_name};
use crate::polys::poly::{Poly, binary};
use crate::polys::{partfrac, polytools, rationaltools};

/// The answers of the SymPy function `what` for `args`.
pub(super) fn missing(what: &str, args: &[Expr]) -> Vec<Expr> {
    let f = &args[0];
    vec![match what {
        "cancel" => polytools::cancel(f),
        "together" => rationaltools::together(f, false, true),
        "apart" => partfrac::apart(f, &args[1]),
        "simplify" => polyhooks::simplify(f),
        "trigsimp" => sympify_expr(&call_by_name(
            "sympy.simplify.trigsimp.trigsimp",
            &[f],
            vec![],
        )),
        "solve" => {
            let r = call_by_name("sympy.solvers.solvers.solve", &[f, &args[1]], vec![]);
            return dispatch::iterate(&r).iter().map(sympify_expr).collect();
        }
        "Expr.equals" => {
            let other = vec![Obj::Expr(args[1].clone())];
            match dispatch::method(&Obj::Expr(f.clone()), "equals", other, vec![]) {
                Obj::Bool(true) => s::true_(),
                Obj::Bool(false) => s::false_(),
                _ => return vec![],
            }
        }
        "degree" => polytools::degree(f, &args[1]),
        "Expr.as_poly" => {
            return as_poly(f, &args[1]).map_or_else(Vec::new, |p| p.all_coeffs());
        }
        "Poly.__mul__" => {
            let Some(p) = as_poly(f, &args[2]) else {
                not_ported("None*Poly")
            };
            let product = binary('*', &p, &args[1], false);
            let Some(p) = Poly::of(&product) else {
                not_ported("Poly.__mul__ with what is no polynomial")
            };
            let mut out = vec![p.as_expr()];
            out.extend(p.all_coeffs());
            return out;
        }
        _ => not_ported(what),
    }]
}

/// `f.as_poly(x)`
fn as_poly(f: &Expr, x: &Expr) -> Option<Poly> {
    if f.is_commutative() == Some(false) {
        return None;
    }
    let errors = [ErrorKind::PolynomialError, ErrorKind::GeneratorsNeeded];
    catch_any(&errors, || Poly::with_gens(f, std::slice::from_ref(x))).ok()
}
