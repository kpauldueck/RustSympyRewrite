//! Routes of the functions that the modules of `sympy.polys` keep for
//! themselves, which their docstrings show.

use rsympy_num::InOrder;
use rsympy_num::Int;
use rsympy_poly::{Dom, El, PolyElem, densetools, modulargcd, monomials};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::linear;
use crate::numbers::s;
use crate::polys::numberfields as nf;
use crate::polys::options::Options;
use crate::polys::polytools::sring;
use crate::polys::{Poly, domains, polyroots};
use crate::py::PyDict;

use super::dispatch;
use super::eval::{Args, sympify_expr, type_error};
use super::poly_dense;
use super::polyobj::{monom, poly_elem};
use super::pyobj::Obj;
use super::routes::exprs;
use super::routes_gaps::dict;
use super::routes_poly::small;

fn int(i: i64) -> Obj {
    Obj::Int(Int::from(i))
}

fn poly(o: &Obj) -> PolyElem {
    match o {
        Obj::Elem(e) if e.0.is_poly() => e.1.as_poly().clone(),
        _ => not_ported("this argument of a function for PolyElements"),
    }
}

fn poly_of(o: &Obj) -> Poly {
    let e = sympify_expr(o);
    let p = Poly::of(&e).cloned();
    p.unwrap_or_else(|| not_ported("this argument of a function for a Poly"))
}

fn domain(o: &Obj) -> Dom {
    match o {
        Obj::Domain(k) => k.clone(),
        _ => not_ported("this argument in place of a domain"),
    }
}

/// `sympy_eqs_to_ring(eqs, symbols)`.
fn sympy_eqs_to_ring(eqs: &[Expr], symbols: &[Expr]) -> Obj {
    let over = |options: &[(&str, Obj)]| {
        let gens: Vec<Obj> = exprs(symbols.to_vec());
        let options: Vec<(String, Obj)> = (options.iter())
            .map(|(k, v)| ((*k).to_string(), v.clone()))
            .collect();
        sring(eqs, &Options::build(&gens, &options))
    };
    let field = [("field", Obj::Bool(true)), ("extension", Obj::Bool(true))];
    let found = catch_any(&[ErrorKind::NotInvertible], || over(&field));
    let (ring, eqs, _) =
        found.unwrap_or_else(|_| over(&[("domain", Obj::Domain(domains::ex_domain()))]));
    let eqs = eqs.into_iter().map(poly_elem).collect();
    Obj::tuple(vec![Obj::list(eqs), Obj::Domain(Dom::Poly(ring))])
}

type Linear = (Expr, PyDict<Expr, Expr>);

fn lin_eq2dict(a: &Expr, symbols: &[Expr]) -> Linear {
    linear::lin_eq2dict(a, symbols).unwrap_or_else(|| {
        raise(
            ErrorKind::PolyNonlinearError,
            format!("nonlinear term: {a}"),
        )
    })
}

fn terms(d: PyDict<Expr, Expr>) -> Obj {
    dict(
        d.into_iter()
            .map(|(k, v)| (Obj::Expr(k), Obj::Expr(v)))
            .collect(),
    )
}

/// `_linear_eq_to_dict(eqs, syms)`.
fn linear_eq_to_dict(eqs: &[Expr], symbols: &[Expr]) -> Obj {
    let (mut coeffs, mut ind) = (vec![], vec![]);
    for e in eqs {
        let (c, d) = if e.is_cls(C::Equality) {
            let (c, mut d) = lin_eq2dict(&e.args()[0], symbols);
            let (cr, tr) = lin_eq2dict(&e.args()[1], symbols);
            for (k, v) in tr {
                let old = d.get(&k).cloned().unwrap_or_else(s::zero);
                d.insert(k, old - v);
            }
            (c - cr, d.into_iter().filter(|(_, v)| v.truthy()).collect())
        } else {
            lin_eq2dict(e, symbols)
        };
        coeffs.push(terms(d));
        ind.push(Obj::Expr(c));
    }
    Obj::tuple(vec![Obj::list(coeffs), Obj::list(ind)])
}

/// `dmp_to_tuple(f, u)`.
fn to_tuple(f: &Obj, u: i64) -> Obj {
    let v = dispatch::iterate(f);
    Obj::tuple(match u {
        0 => v,
        _ => v.iter().map(|c| to_tuple(c, u - 1)).collect(),
    })
}

/// The factors of `_collect_factors(factors_list)`, whose lists are over ZZ.
fn collect_factors(factors: &Obj) -> Obj {
    let mut found: Vec<(Vec<Int>, i64)> = vec![];
    for f in dispatch::iterate(factors) {
        let pair = dispatch::iterate(&f);
        let [f, n] = pair.as_slice() else {
            type_error("a factor and its exponent expected");
        };
        let number = |c: &Obj| match c {
            Obj::Int(c) => c.clone(),
            _ => not_ported("_collect_factors over another domain than ZZ"),
        };
        let f: Vec<Int> = dispatch::iterate(f).iter().map(number).collect();
        match found.iter_mut().find(|(g, _)| *g == f) {
            Some((_, m)) => *m += small(n),
            None => found.push((f, small(n))),
        }
    }
    // _sort_factors
    found.in_order_by(|(f, m), (g, n)| (f.len(), m, f).cmp(&(g.len(), n, g)));
    let factor = |(f, n): (Vec<Int>, i64)| {
        let f = f.into_iter().map(Obj::Int).collect();
        Obj::tuple(vec![Obj::list(f), int(n)])
    };
    Obj::list(found.into_iter().map(factor).collect())
}

/// `target(*args)` for a function below `sympy.polys`.
pub(super) fn call(target: &str, args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.polys.") else {
        return Err(args);
    };
    if !args.kw.is_empty() {
        return Err(args);
    }
    let symbols =
        |o: &Obj| -> Vec<Expr> { dispatch::iterate(o).iter().map(sympify_expr).collect() };
    Ok(match (name, args.pos.as_slice()) {
        ("solvers.sympy_eqs_to_ring", [eqs, gens]) => {
            sympy_eqs_to_ring(&symbols(eqs), &symbols(gens))
        }
        ("matrices.linsolve._lin_eq2dict", [a, gens]) => {
            let (c, d) = lin_eq2dict(&sympify_expr(a), &symbols(gens));
            Obj::tuple(vec![Obj::Expr(c), terms(d)])
        }
        ("matrices.linsolve._linear_eq_to_dict", [eqs, gens]) => {
            linear_eq_to_dict(&symbols(eqs), &symbols(gens))
        }
        ("matrices.domainmatrix._collect_factors", [factors]) => collect_factors(factors),
        ("monomials.monomial_deg", [m]) => int(monomials::monomial_deg(&monom(m))),
        ("densebasic.dmp_to_tuple", [f, u]) => to_tuple(f, small(u)),
        ("densetools.dmp_alg_inject", [f, u, k]) => {
            let k = domain(k);
            let El::List(f) = poly_dense::nested(&k, f) else {
                type_error("a dense polynomial expected");
            };
            let (f, u, k) = densetools::dmp_alg_inject(&f, small(u) as usize, &k);
            let f = poly_dense::plain(&k, El::List(f));
            Obj::tuple(vec![f, int(u as i64), Obj::Domain(k)])
        }
        ("modulargcd._LC", [f]) => poly_elem(modulargcd::lc_last(&poly(f))),
        ("modulargcd._deg", [f]) => {
            let deg = modulargcd::deg_but_last(&poly(f));
            Obj::tuple(deg.into_iter().map(int).collect())
        }
        ("modulargcd._primitive", [f, p]) => {
            let (c, f) = modulargcd::primitive(&poly(f), small(p));
            Obj::tuple(vec![poly_elem(c), poly_elem(f)])
        }
        ("polyroots._inv_totient_estimate", [m]) => {
            let (a, b) = polyroots::inv_totient_estimate(small(m));
            Obj::tuple(vec![int(a), int(b)])
        }
        ("polyroots._integer_basis", [p]) => {
            polyroots::integer_basis(&poly_of(p)).map_or(Obj::None, Obj::Int)
        }
        ("polyroots._roots_quartic_euler", [p, q, r, a]) => {
            let [p, q, r, a] = [p, q, r, a].map(sympify_expr);
            polyroots::roots_quartic_euler(&p, &q, &r, &a)
                .map_or(Obj::None, |v| Obj::list(exprs(v)))
        }
        ("numberfields.minpoly._minimal_polynomial_sq", [p, n, x]) => {
            let [p, n, x] = [p, n, x].map(sympify_expr);
            nf::minimal_polynomial_sq(&p, &n, &x).map_or(Obj::None, Obj::Expr)
        }
        ("numberfields.minpoly._minpoly_pow", [ex, pw, x, k]) => {
            let [ex, pw, x] = [ex, pw, x].map(sympify_expr);
            Obj::Expr(nf::minpoly_pow(&ex, &pw, &x, &domain(k)))
        }
        ("matrices._dfm.DFM", _) | ("matrices.dfm.DFM_dummy", _) => {
            raise(ErrorKind::NotImplementedError, "DFM requires python-flint")
        }
        _ => return Err(args),
    })
}
