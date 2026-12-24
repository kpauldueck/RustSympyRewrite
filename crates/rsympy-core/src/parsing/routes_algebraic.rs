//! `AlgebraicNumber`: its constructor, attributes and methods, and the
//! functions of `sympy.polys.numberfields.subfield` that make or compare
//! such numbers.

use std::rc::Rc;

use rsympy_poly::Dom;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::polys::algebraic::{self as alg, AlgebraicNumber, Coeffs, Source};
use crate::polys::poly::Poly;
use crate::symbol::symbol;

use super::areas::Area;
use super::eval::{Args, sympify_expr, type_error, type_name};
use super::polyobj::elem;
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_domains::items;
use super::routes_poly::node;

const CLASS: &str = "sympy.core.numbers.AlgebraicNumber";
const SUBFIELD: &str = "sympy.polys.numberfields.subfield.";

/// `alias`, a name or a Symbol.
pub(super) fn alias_of(o: &Obj) -> Expr {
    match o {
        Obj::Expr(e) if e.is_a(crate::generated::Tag::Symbol) => e.clone(),
        Obj::Str(s) => symbol(s),
        // Symbol(alias)
        o => type_error(format!("name should be a string, not {}", type_name(o))),
    }
}

/// `coeffs`: a list or an `ANP`.
pub(super) fn coeffs_of(o: &Obj) -> Coeffs {
    if let Some((rep, _)) = super::numberfields::to_anp(o) {
        return Coeffs::Anp(rep);
    }
    match items(o) {
        Some(v) => Coeffs::List(v.iter().map(sympify_expr).collect()),
        // Tuple(*coeffs)
        None => type_error(format!("'{}' object is not iterable", type_name(o))),
    }
}

/// The first argument of `AlgebraicNumber`, as `sympify` leaves it.
fn source(o: &Obj, gen_: Option<&Expr>) -> Source {
    if let Obj::List(_) = o {
        raise(
            ErrorKind::AttributeError,
            "'list' object has no attribute 'is_AlgebraicNumber'",
        );
    }
    Source::new(&sympify_expr(o), gen_)
}

/// An argument that must be an `AlgebraicNumber`.
fn number(o: Option<Obj>) -> AlgebraicNumber {
    let o = o.expect("required");
    match &o {
        Obj::Expr(e) if let Some(a) = AlgebraicNumber::of(e) => a.clone(),
        o => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'minpoly'", type_name(o)),
        ),
    }
}

fn made(a: &AlgebraicNumber) -> Obj {
    Obj::Expr(a.expr())
}

fn exprs(v: Vec<Expr>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Expr).collect())
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == CLASS {
        let gen_ = given(args.take("gen")).map(|x| sympify_expr(&x));
        // (every other keyword is taken and ignored)
        args.kw
            .retain(|(k, _)| matches!(k.as_str(), "expr" | "coeffs" | "alias"));
        let [e, coeffs, alias] = args.bind(["expr", "coeffs", "alias"], 1);
        let e = source(&e.expect("required"), gen_.as_ref());
        let coeffs = given(coeffs);
        if coeffs.as_ref().is_some_and(|c| items(c).is_none()) {
            // (the minimal polynomial is worked out first)
            AlgebraicNumber::new(e.clone(), Coeffs::Root, None);
        }
        let coeffs = coeffs.map_or(Coeffs::Root, |c| coeffs_of(&c));
        // (`alias or alias0`)
        let alias = given(alias).filter(Obj::truthy);
        let alias = alias.as_ref().map(alias_of);
        return Ok(made(&AlgebraicNumber::new(e, coeffs, alias)));
    }
    if target == "sympy.polys.numberfields.minpoly._minpoly_groebner" {
        let [e, x, _] = args.bind(["ex", "x", "cls"], 3);
        let [e, x] = [e, x].map(|o| sympify_expr(&o.expect("required")));
        return Ok(Obj::Expr(crate::polys::numberfields::minpoly_groebner(
            &e, &x,
        )));
    }
    let Some(name) = target.strip_prefix(SUBFIELD) else {
        return Err(args);
    };
    let found = |v: Option<Vec<Expr>>| v.map_or(Obj::None, exprs);
    Ok(match name {
        "is_isomorphism_possible" => {
            let [a, b] = args.bind(["a", "b"], 2);
            Obj::Bool(alg::is_isomorphism_possible(&number(a), &number(b)))
        }
        "field_isomorphism_pslq" => {
            let [a, b] = args.bind(["a", "b"], 2);
            found(alg::field_isomorphism_pslq(&number(a), &number(b)))
        }
        "field_isomorphism_factor" => {
            let [a, b] = args.bind(["a", "b"], 2);
            found(alg::field_isomorphism_factor(&number(a), &number(b)))
        }
        "field_isomorphism" => {
            let fast = flag(args.take("fast"), true);
            let [a, b] = args.bind(["a", "b"], 2);
            let [a, b] = [a, b].map(|o| sympify_expr(&o.expect("required")));
            found(alg::field_isomorphism(&a, &b, fast))
        }
        "to_number_field" => {
            let gen_ = given(args.take("gen")).map(|x| sympify_expr(&x));
            let alias = given(args.take("alias"));
            let alias = alias.as_ref().map(alias_of);
            let [ext, theta] = args.bind(["extension", "theta"], 1);
            let ext = ext.expect("required");
            let v = items(&ext).unwrap_or_else(|| vec![ext]);
            if let [pair @ Obj::Tuple(_)] = v.as_slice() {
                let a = AlgebraicNumber::new(source(pair, None), Coeffs::Root, alias);
                return Ok(made(&a));
            }
            let v: Vec<Expr> = v.iter().map(sympify_expr).collect();
            let theta = given(theta).map(|t| sympify_expr(&t));
            made(&alg::to_number_field(
                &v,
                theta.as_ref(),
                gen_.as_ref(),
                alias,
            ))
        }
        _ => return Err(args),
    })
}

fn of(o: &Obj) -> Option<&AlgebraicNumber> {
    match o {
        Obj::Expr(e) => AlgebraicNumber::of(e),
        _ => None,
    }
}

/// The names that [`method`] answers.
const METHODS: [&str; 10] = [
    "as_expr",
    "as_poly",
    "coeffs",
    "field_element",
    "minpoly_of_element",
    "native_coeffs",
    "primitive_element",
    "to_algebraic_integer",
    "to_primitive_element",
    "to_root",
];

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let a = of(o)?;
    Some(match name {
        _ if METHODS.contains(&name) => Obj::Method(Rc::new((o.clone(), name.to_string()))),
        "rep" => Obj::Dmp(Rc::new(a.rep.clone())),
        "root" => Obj::Expr(a.root.clone()),
        "alias" => a.alias.clone().map_or(Obj::None, Obj::Expr),
        "minpoly" => node(a.minpoly.clone()),
        "is_number" => Obj::Bool(true),
        "free_symbols" => Obj::Set(Rc::new(vec![])),
        "is_aliased" => Obj::Bool(a.alias.is_some()),
        "is_primitive_element" => Obj::Bool(a.is_primitive_element()),
        _ => return None,
    })
}

fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(a) = of(o) else { return Err(args) };
    let plain = |args: Args| {
        let mut args = args;
        let [] = args.bind([], 0);
    };
    Ok(match name {
        "as_poly" | "as_expr" => {
            let [x] = args.bind(["x"], 0);
            let x = given(x).map(|x| sympify_expr(&x));
            if name == "as_poly" {
                node(a.as_poly(x.as_ref()))
            } else {
                Obj::Expr(a.as_expr(x.as_ref()))
            }
        }
        "coeffs" => {
            plain(args);
            exprs(a.coeffs())
        }
        "native_coeffs" => {
            plain(args);
            let dom: &Dom = &a.rep.dom;
            Obj::list(
                a.native_coeffs()
                    .into_iter()
                    .map(|c| elem(dom, c))
                    .collect(),
            )
        }
        "to_algebraic_integer" => {
            plain(args);
            made(&a.to_algebraic_integer())
        }
        "field_element" => {
            let [c] = args.bind(["coeffs"], 1);
            let coeffs = given(c).map_or(Coeffs::Root, |c| coeffs_of(&c));
            made(&a.field_element(coeffs))
        }
        "primitive_element" => {
            plain(args);
            made(&a.primitive_element())
        }
        "to_primitive_element" => {
            let [radicals] = args.bind(["radicals"], 0);
            made(&a.to_primitive_element(flag(radicals, true)))
        }
        "minpoly_of_element" => {
            plain(args);
            node(a.minpoly_of_element())
        }
        "to_root" => {
            let [radicals, minpoly] = args.bind(["radicals", "minpoly"], 0);
            let minpoly = given(minpoly).filter(Obj::truthy);
            let as_is = a.is_primitive_element() && AlgebraicNumber::of(&a.root).is_none();
            let minpoly = minpoly.filter(|_| !as_is).map(|p| match &p {
                Obj::Expr(e) if let Some(p) = Poly::of(e) => p.clone(),
                Obj::Expr(e) => raise(
                    ErrorKind::AttributeError,
                    format!("'{}' object has no attribute 'all_roots'", e.class_name()),
                ),
                o => not_ported(format!("to_root with a {} as minpoly", type_name(o))),
            });
            let r = a.to_root(flag(radicals, true), minpoly.as_ref());
            r.map_or(Obj::None, Obj::Expr)
        }
        "_eval_evalf" => {
            let [prec] = args.bind(["prec"], 1);
            let prec = sympify_expr(&prec.expect("required"));
            let prec = prec.as_int().and_then(|p| p.as_i64());
            let prec = prec.unwrap_or_else(|| not_ported("_eval_evalf to this precision"));
            Obj::Expr(crate::evalf::evalf_prec(&a.as_expr(None), prec))
        }
        _ => return Err(args),
    })
}

/// `AlgebraicNumber(root, [...])`, as `srepr` writes it.
pub(crate) fn of_text(root: Expr, coeffs: &Obj) -> Expr {
    let source = Source::Pair(alg::minpoly_of(&root, None), root);
    AlgebraicNumber::new(source, coeffs_of(coeffs), None).expr()
}

/// The attributes that `New_(...)` gives, `rep` and `minpoly`, and the args.
pub(crate) fn with_state(args: &[Expr], attrs: &[(String, Obj)]) -> Option<Expr> {
    let get = |name: &str| attrs.iter().find(|(k, _)| k == name).map(|(_, v)| v);
    let (Some(Obj::Dmp(rep)), Some(Obj::Expr(minpoly))) = (get("rep"), get("minpoly")) else {
        return None;
    };
    let alias = match get("alias") {
        Some(Obj::Expr(e)) => Some(e.clone()),
        _ => None,
    };
    if args.len() < 2 || !args[1].is_cls(C::Tuple) {
        return None;
    }
    let minpoly = Poly::of(minpoly)?.clone();
    let a = AlgebraicNumber::with_state(args, (**rep).clone(), minpoly, alias);
    Some(a.expr())
}

pub(super) const AREA: Area = Area {
    call,
    method,
    attribute,
    ..Area::NONE
};
