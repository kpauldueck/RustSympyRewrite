//! Names of the quad area: the Gauss rules.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::integrals::quadrature::{self as q, Rule};
use crate::parsing::eval::{Args, index};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{expr, sympified};

use super::Method;

pub(super) const METHODS: &[Method] = &[];

/// A count of points or digits.
fn count(o: Option<Obj>) -> i64 {
    o.as_ref()
        .and_then(index)
        .and_then(|i| i.as_i64())
        .filter(|n| (1..1 << 20).contains(n))
        .unwrap_or_else(|| not_ported("a Gauss rule with this many points or digits"))
}

fn rule((x, w): Rule) -> Obj {
    let list = |v: Vec<Expr>| Obj::list(v.into_iter().map(expr).collect());
    Obj::tuple(vec![list(x), list(w)])
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.integrals.quadrature.") else {
        return Err(args);
    };
    let two: fn(i64, i64) -> Rule = match name {
        "gauss_legendre" => q::gauss_legendre,
        "gauss_laguerre" => q::gauss_laguerre,
        "gauss_hermite" => q::gauss_hermite,
        "gauss_chebyshev_t" => q::gauss_chebyshev_t,
        "gauss_chebyshev_u" => q::gauss_chebyshev_u,
        "gauss_lobatto" => {
            // (the ends of the interval are Python's -1 and 1)
            let [n, digits] = args.bind(["n", "n_digits"], 2);
            let (x, w) = q::gauss_lobatto(count(n), count(digits));
            let mut points: Vec<Obj> = x.into_iter().map(expr).collect();
            *points.first_mut().expect("an end") = Obj::Int((-1).into());
            *points.last_mut().expect("an end") = Obj::Int(1.into());
            let w = w.into_iter().map(expr).collect();
            return Ok(Obj::tuple(vec![Obj::list(points), Obj::list(w)]));
        }
        "gauss_gen_laguerre" => {
            let [n, alpha, digits] = args.bind(["n", "alpha", "n_digits"], 3);
            let alpha = sympified(alpha);
            return Ok(rule(q::gauss_gen_laguerre(count(n), &alpha, count(digits))));
        }
        "gauss_jacobi" => {
            let [n, a, b, digits] = args.bind(["n", "alpha", "beta", "n_digits"], 4);
            let (a, b) = (sympified(a), sympified(b));
            return Ok(rule(q::gauss_jacobi(count(n), &a, &b, count(digits))));
        }
        _ => return Err(args),
    };
    let [n, digits] = args.bind(["n", "n_digits"], 2);
    Ok(rule(two(count(n), count(digits))))
}

pub(super) fn call_method(_e: &Expr, name: &str, _args: Args) -> Obj {
    not_ported(format!("the method {name}"))
}

pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
