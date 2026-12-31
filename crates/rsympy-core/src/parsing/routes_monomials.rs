//! `sympy.polys.monomials.Monomial`: a product of powers of generators, or
//! just its exponents where the generators are not known.

use std::rc::Rc;

use super::areas::Area;
use super::ast::Kind;
use super::eval::{self, Args, sympify_expr, type_error};
use super::instance::Instance;
use super::pyobj::Obj;
use super::routes::given;
use super::routes_poly::int;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::mul::mul;
use crate::numbers::number_int;
use crate::ops;
use crate::polys::options::Options;
use crate::polys::polyutils::dict_from_expr;

pub(super) const MONOMIAL: &str = "sympy.polys.monomials.Monomial";

/// `Monomial(exponents, gens)` for exponents that are ints.
pub(super) fn new(exponents: &[i64], gens: Obj) -> Obj {
    let exponents = Obj::tuple(exponents.iter().map(|&n| int(n)).collect());
    let attributes = vec![("exponents", exponents), ("gens", gens)];
    Obj::Inst(Instance::new(MONOMIAL, Obj::None, attributes))
}

fn ints(v: &[Obj]) -> Vec<i64> {
    let int = |o: &Obj| match o {
        Obj::Int(n) => n.as_i64(),
        Obj::Expr(e) if e.is_Number() => number_int(e).and_then(|n| n.as_i64()),
        _ => None,
    };
    let int = |o: &Obj| int(o).unwrap_or_else(|| not_ported("this exponent of a Monomial"));
    v.iter().map(int).collect()
}

/// The exponents of a Monomial, a tuple or a Tuple.
fn exponents(o: &Obj) -> Option<Vec<i64>> {
    match o {
        Obj::Inst(i) if i.is(MONOMIAL) => exponents(&i.get("exponents")),
        Obj::Tuple(v) => Some(ints(v)),
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::Tuple) => {
            let v: Vec<Obj> = e.args().iter().cloned().map(Obj::Expr).collect();
            Some(ints(&v))
        }
        _ => None,
    }
}

fn ours(o: &Obj) -> Option<&Rc<Instance>> {
    match o {
        Obj::Inst(i) if i.is(MONOMIAL) => Some(i),
        _ => None,
    }
}

/// `Monomial(monom, gens)`.
fn make(monom: &Obj, gens: Obj) -> Obj {
    if let Obj::List(v) = monom {
        return new(&ints(&v.borrow()), gens);
    }
    if let Some(v) = exponents(monom) {
        return new(&v, gens);
    }
    let e = sympify_expr(monom);
    let given: Vec<Expr> = match &gens {
        Obj::Tuple(v) => v.iter().map(sympify_expr).collect(),
        Obj::None => vec![],
        _ => not_ported("Monomial with these generators"),
    };
    let (rep, opt) = dict_from_expr(&e, &Options::with_gens(&given).done());
    let mut terms = rep.iter();
    match (terms.next(), terms.next()) {
        (Some((m, c)), None) if *c == crate::numbers::s::one() => {
            new(m, Obj::tuple(opt.gens.into_iter().map(Obj::Expr).collect()))
        }
        _ => raise(
            ErrorKind::ValueError,
            format!("Expected a monomial got {e}"),
        ),
    }
}

/// `self.rebuild(exponents)`.
fn rebuild(m: &Instance, exponents: &[i64]) -> Obj {
    new(exponents, m.get("gens"))
}

fn zip(a: &[i64], b: &[i64], f: impl Fn(i64, i64) -> i64) -> Vec<i64> {
    a.iter().zip(b).map(|(a, b)| f(*a, *b)).collect()
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target != MONOMIAL {
        return Err(args);
    }
    let [monom, gens] = args.bind(["monom", "gens"], 1);
    Ok(make(
        &monom.expect("required"),
        given(gens).unwrap_or(Obj::None),
    ))
}

fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(m) = ours(o) else { return Err(args) };
    let own = exponents(o).expect("a Monomial");
    match name {
        "as_expr" => {
            let gens = if args.pos.is_empty() {
                match m.get("gens") {
                    Obj::Tuple(v) => v.to_vec(),
                    _ => vec![],
                }
            } else {
                args.pos
            };
            if gens.is_empty() {
                raise(
                    ErrorKind::ValueError,
                    "Cannot convert this Monomial to an expression without generators",
                );
            }
            let power = |(g, n): (&Obj, &i64)| ops::pow(&sympify_expr(g), &Expr::integer(*n));
            Ok(Obj::Expr(mul(gens.iter().zip(&own).map(power).collect())))
        }
        "gcd" | "lcm" => {
            let [other] = args.bind(["other"], 1);
            let Some(other) = exponents(&other.expect("required")) else {
                type_error("an instance of Monomial class expected")
            };
            let pick = if name == "gcd" { i64::min } else { i64::max };
            Ok(rebuild(m, &zip(&own, &other, pick)))
        }
        _ => Err(args),
    }
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let m = ours(o)?;
    match name {
        "exponents" | "gens" => Some(m.get(name)),
        "as_expr" | "gcd" | "lcm" => Some(Obj::Method(Rc::new((o.clone(), name.to_string())))),
        _ => None,
    }
}

fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let m = ours(a)?;
    let own = exponents(a).expect("a Monomial");
    let other = || {
        exponents(b).unwrap_or_else(|| raise(ErrorKind::NotImplementedError, "Monomial operators"))
    };
    let v = match op {
        Kind::Mult => zip(&own, &other(), |a, b| a + b),
        Kind::Div | Kind::FloorDiv => {
            let v = zip(&own, &other(), |a, b| a - b);
            if v.iter().any(|n| *n < 0) {
                raise(
                    ErrorKind::ExactQuotientFailed,
                    "a Monomial does not divide the other",
                );
            }
            v
        }
        Kind::Pow => {
            let n = ints(std::slice::from_ref(b))[0];
            if n < 0 {
                raise(
                    ErrorKind::ValueError,
                    format!("a non-negative integer expected, got {n}"),
                );
            }
            own.iter().map(|k| k * n).collect()
        }
        _ => return None,
    };
    Some(rebuild(m, &v))
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let (m, other) = match (ours(a), ours(b)) {
        (Some(m), _) => (m, b),
        (None, Some(m)) => (m, a),
        _ => return None,
    };
    let own = m.get("exponents");
    Some(match other {
        Obj::Inst(o) if o.is(MONOMIAL) => eval::py_eq(&own, &o.get("exponents")),
        Obj::Tuple(_) => eval::py_eq(&own, other),
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::Tuple) => eval::py_eq(&own, other),
        _ => false,
    })
}

fn subscript(o: &Obj, index: &Obj) -> Option<Obj> {
    ours(o).map(|m| eval::subscript(&m.get("exponents"), index))
}

fn iterate(o: &Obj) -> Option<Vec<Obj>> {
    ours(o).and_then(|m| match m.get("exponents") {
        Obj::Tuple(v) => Some(v.to_vec()),
        _ => None,
    })
}

/// `str(monomial)`.
pub(super) fn py_str(m: &Instance) -> String {
    let own = m.get("exponents");
    match m.get("gens") {
        Obj::Tuple(gens) if !gens.is_empty() => {
            let power = |(g, n): (&Obj, i64)| format!("{}**{n}", sympify_expr(g));
            let own = exponents(&own).expect("a tuple");
            gens.iter()
                .zip(own)
                .map(power)
                .collect::<Vec<_>>()
                .join("*")
        }
        _ => format!("Monomial({})", super::objects::py_str(&own, false)),
    }
}

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    eq,
    subscript,
    iterate,
    ..Area::NONE
};
