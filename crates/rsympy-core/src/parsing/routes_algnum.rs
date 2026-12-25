//! Routes of `AlgebraicNumber`, of `sympy.polys.numberfields.subfield`, and of
//! what algebraic fields have beside the methods of all domains.

use std::rc::Rc;

use rsympy_poly::domain::AlgField;
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::polys::algebraicnumber::{self as an, Coeffs, Number, Source};
use crate::polys::rootoftools::{RootOfOptions, rootof};
use crate::polys::{Poly, domains, numberfields as nf, specialpolys};

use super::anp::as_anp;
use super::areas::Area;
use super::eval::{Args, index, sympify_expr, type_error};
use super::numberfields as nfo;
use super::polyobj::elem;
use super::pyobj::Obj;
use super::pyop::P;
use super::routes_domains::items;
use super::routes_gaps::{exprs, flag, given};
use super::routes_poly::node;

pub(super) static AREA: Area = Area {
    call,
    method,
    attribute,
    ..Area::NONE
};

/// The `coeffs` argument.
enum Given {
    None,
    Exprs(Vec<Expr>),
    Anp(Vec<El>),
    /// Something that cannot be iterated, which `SymPy` notices after it has
    /// found the minimal polynomial.
    NotIterable(String),
}

impl Given {
    fn new(o: Option<Obj>) -> Given {
        let Some(o) = given(o) else {
            return Given::None;
        };
        if let Some(a) = as_anp(&o) {
            return Given::Anp(a.rep.rep.clone());
        }
        if let Obj::Elem(e) = &o
            && let El::Alg(v) = &e.1
        {
            return Given::Anp(v.clone());
        }
        let v = match (items(&o), &o) {
            (Some(v), _) => v,
            (None, Obj::Expr(e)) if e.is_cls(crate::generated::ClassId::Tuple) => {
                exprs(e.args().to_vec())
            }
            (None, Obj::Int(_)) => return Given::NotIterable("Integer".to_string()),
            (None, o) => not_ported(format!("{o:?} as coefficients")),
        };
        Given::Exprs(v.iter().map(sympify_expr).collect())
    }

    fn get(&self) -> Coeffs<'_> {
        match self {
            Given::None | Given::NotIterable(_) => Coeffs::None,
            Given::Exprs(v) => Coeffs::Exprs(v),
            Given::Anp(v) => Coeffs::Anp(v),
        }
    }
}

/// An alias, which may be the name of a symbol.
fn alias(o: Option<Obj>) -> Option<Expr> {
    given(o).map(|o| match &o {
        Obj::Str(s) => crate::symbol::symbol(s),
        Obj::Int(_) => type_error("name should be a string, not <class 'int'>"),
        o => an::alias_symbol(&sympify_expr(o)),
    })
}

/// `(minpoly, root)`, if `o` is a tuple.
fn pair(o: &Obj) -> Option<(Poly, Expr)> {
    let v = match o {
        Obj::Tuple(v) => v.to_vec(),
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::Tuple) => exprs(e.args().to_vec()),
        _ => return None,
    };
    let [p, root] = v.as_slice() else {
        raise(
            ErrorKind::ValueError,
            "not enough or too many values to unpack (expected 2)",
        );
    };
    let p = sympify_expr(p);
    let p = match Poly::of(&p) {
        Some(p) => p.clone(),
        None => Poly::from_basic(&p, &Default::default()),
    };
    Some((p, sympify_expr(root)))
}

fn algebraic_number(mut args: Args) -> Obj {
    let gen_ = given(args.take("gen")).map(|x| sympify_expr(&x));
    let [e, coeffs, name] = args.bind(["expr", "coeffs", "alias"], 1);
    let e = e.expect("required");
    if matches!(e, Obj::List(_)) {
        raise(
            ErrorKind::AttributeError,
            "'list' object has no attribute 'is_AlgebraicNumber'",
        );
    }
    let (given, name) = (Given::new(coeffs), alias(name));
    let (coeffs, name) = (given.get(), name.as_ref());
    let made = match pair(&e) {
        Some((p, root)) => an::new(Source::Pair(&p, &root), coeffs, name, None),
        None => an::new(Source::Expr(&sympify_expr(&e)), coeffs, name, gen_.as_ref()),
    };
    if let Given::NotIterable(class) = &given {
        type_error(format!("'{class}' object is not iterable"));
    }
    Obj::Expr(made)
}

/// `AlgebraicField(QQ, *extension, alias=alias)`.
pub(super) fn field(extension: &[Obj], name: Option<Obj>) -> Dom {
    let name = alias(name);
    if let [e] = extension
        && let Some((p, root)) = pair(e)
    {
        return domains::algebraic_field_of_poly(&p, &root, name);
    }
    let v: Vec<Expr> = extension.iter().map(sympify_expr).collect();
    domains::algebraic_field_as(&v, name)
}

fn number_field(mut args: Args) -> Obj {
    let gen_ = given(args.take("gen")).map(|x| sympify_expr(&x));
    let name = alias(args.take("alias"));
    let [ext, theta] = args.bind(["extension", "theta"], 1);
    let ext = ext.expect("required");
    let ext = match ext {
        Obj::Expr(ref e) if !e.is_cls(crate::generated::ClassId::Tuple) => vec![ext],
        ref o => items(o).unwrap_or_else(|| vec![ext]),
    };
    if let [e @ Obj::Tuple(_)] = ext.as_slice()
        && let Some((p, root)) = pair(e)
    {
        let of = Source::Pair(&p, &root);
        return Obj::Expr(an::new(of, Coeffs::None, name.as_ref(), None));
    }
    let ext: Vec<Expr> = ext.iter().map(sympify_expr).collect();
    let theta = given(theta).map(|t| sympify_expr(&t));
    Obj::Expr(an::to_number_field(
        &ext,
        theta.as_ref(),
        gen_.as_ref(),
        name.as_ref(),
    ))
}

fn coefficients(v: Option<Vec<Expr>>) -> Obj {
    v.map_or(Obj::None, |v| Obj::list(exprs(v)))
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "sympy.core.numbers.AlgebraicNumber" {
        return Ok(algebraic_number(args));
    }
    let Some(name) = target.strip_prefix("sympy.polys.numberfields.") else {
        return Err(args);
    };
    let two = |mut args: Args| {
        let [a, b] = args.bind(["a", "b"], 2);
        [a, b].map(|o| sympify_expr(&o.expect("required")))
    };
    Ok(match name {
        "subfield.field_isomorphism" => {
            let fast = flag(args.take("fast"), true);
            let [a, b] = two(args);
            coefficients(an::field_isomorphism(&a, &b, fast))
        }
        "subfield.field_isomorphism_pslq" => {
            let [a, b] = two(args);
            coefficients(an::field_isomorphism_pslq(&a, &b))
        }
        "subfield.field_isomorphism_factor" => {
            let [a, b] = two(args);
            coefficients(an::field_isomorphism_factor(&a, &b))
        }
        "subfield.is_isomorphism_possible" => {
            let [a, b] = two(args);
            Obj::Bool(an::is_isomorphism_possible(&a, &b))
        }
        "subfield.to_number_field" => number_field(args),
        "minpoly._minpoly_pow" => {
            let [e, pw, x, dom] = args.bind(["ex", "pw", "x", "dom"], 4);
            let [e, pw, x] = [e, pw, x].map(|o| sympify_expr(&o.expect("required")));
            let Some(Obj::Domain(dom)) = dom else {
                not_ported("a domain of this type")
            };
            Obj::Expr(nf::minpoly_pow(&e, &pw, &x, &dom))
        }
        "minpoly._minimal_polynomial_sq" => {
            let v = args.bind(["p", "n", "x"], 3);
            let [p, n, x] = v.map(|o| sympify_expr(&o.expect("required")));
            nf::minimal_polynomial_sq(&p, &n, &x).map_or(Obj::None, Obj::Expr)
        }
        "minpoly._minpoly_groebner" => {
            let [e, x, _] = args.bind(["ex", "x", "cls"], 3);
            let [e, x] = [e, x].map(|o| sympify_expr(&o.expect("required")));
            Obj::Expr(nf::minpoly_groebner(&e, &x))
        }
        "utilities.isolate" => isolate(args),
        _ => return Err(args),
    })
}

/// `isolate(alg, eps, fast)`.
fn isolate(mut args: Args) -> Obj {
    let [a, eps, fast] = args.bind(["alg", "eps", "fast"], 1);
    let a = sympify_expr(&a.expect("required"));
    if a.is_Rational() {
        return Obj::tuple(exprs(vec![a.clone(), a]));
    }
    if a.is_real() != Some(true) {
        raise(
            ErrorKind::NotImplementedError,
            "complex algebraic numbers are not supported",
        );
    }
    let p = P(node(an::pure_minpoly(&a)));
    // (`lambdify` for mpmath does not know this name)
    if a.has_cls(crate::generated::ClassId::GoldenRatio) {
        raise(ErrorKind::NameError, "name 'GoldenRatio' is not defined");
    }
    let yes = P(Obj::Bool(true));
    let found = p.m_with("intervals", &[], &[("sqf", &yes)]);
    // the interval that mpmath's interval arithmetic puts the number in, once
    // it has the digits for it
    let value = P(Obj::Expr(crate::evalf::evalf(&a, 60)));
    let inside = |v: &P| value.ge(v.at(0)) && v.at(1).ge(&value);
    let Some(v) = found.items().into_iter().find(inside) else {
        not_ported("isolating this number");
    };
    match given(eps) {
        None => Obj::tuple(vec![v.at(0).0, v.at(1).0]),
        Some(eps) => {
            let fast = P(fast.unwrap_or(Obj::Bool(false)));
            let keywords = [("eps", &P(eps)), ("fast", &fast)];
            p.m_with("refine_root", &[&v.at(0), &v.at(1)], &keywords).0
        }
    }
}

fn number_method(a: Number, name: &str, mut args: Args) -> Result<Obj, Args> {
    let x = |mut args: Args| {
        let [x] = args.bind(["x"], 0);
        given(x).map(|x| sympify_expr(&x))
    };
    let nothing = |mut args: Args| {
        args.bind::<0>([], 0);
    };
    Ok(match name {
        "as_poly" => node(a.as_poly(x(args).as_ref())),
        "as_expr" => Obj::Expr(a.as_expr(x(args).as_ref())),
        "coeffs" => {
            nothing(args);
            Obj::list(exprs(a.coeffs()))
        }
        "native_coeffs" => {
            nothing(args);
            let v = a.native_coeffs().into_iter();
            Obj::list(v.map(|c| elem(&a.data.rep.dom, c)).collect())
        }
        "to_algebraic_integer" => {
            nothing(args);
            Obj::Expr(a.to_algebraic_integer())
        }
        "field_element" => {
            let [coeffs] = args.bind(["coeffs"], 1);
            Obj::Expr(a.field_element(Given::new(coeffs).get()))
        }
        "primitive_element" => {
            nothing(args);
            Obj::Expr(a.primitive_element())
        }
        "to_primitive_element" => {
            let [radicals] = args.bind(["radicals"], 0);
            Obj::Expr(a.to_primitive_element(flag(radicals, true)))
        }
        "minpoly" => super::eval::call(&node(a.data.minpoly.clone()), args.pos, args.kw),
        "minpoly_of_element" => {
            nothing(args);
            node(a.minpoly_of_element())
        }
        "to_root" => {
            let [radicals, minpoly] = args.bind(["radicals", "minpoly"], 0);
            let p = given(minpoly).map(|p| sympify_expr(&p));
            let direct = a.is_primitive_element() && an::of(a.root()).is_none();
            // (asked for only where the root is not the number itself)
            let p = p.as_ref().filter(|_| !direct).map(|p| {
                Poly::of(p).unwrap_or_else(|| {
                    raise(
                        ErrorKind::AttributeError,
                        format!("'{}' object has no attribute 'all_roots'", p.class_name()),
                    )
                })
            });
            let root = a.to_root(flag(radicals, true), p);
            root.map_or(Obj::None, Obj::Expr)
        }
        _ => return Err(args),
    })
}

/// `K.alg_field_from_poly(poly, alias, root_index)`.
fn field_from_poly(k: &Dom, p: &Expr, name: Option<Obj>, i: Option<Obj>) -> Obj {
    let i = i.map_or(Some((-1).into()), |i| index(&i));
    let i = i.unwrap_or_else(|| raise(ErrorKind::ValueError, "expected an integer index"));
    let options = RootOfOptions {
        radicals: false,
        expand: true,
    };
    let root = rootof(p, None, &Expr::integer(i), options);
    let name = alias(name);
    let alpha = an::new(Source::Expr(&root), Coeffs::None, name.as_ref(), None);
    extended(k, &[Obj::Expr(alpha)], name.map(Obj::Expr))
}

/// `K.algebraic_field(*extension, alias=alias)`.
pub(super) fn extended(k: &Dom, extension: &[Obj], name: Option<Obj>) -> Obj {
    Obj::Domain(match k {
        Dom::ZZ | Dom::QQ => field(extension, name),
        Dom::Alg(f) => {
            let mut all = vec![Obj::Expr(domains::generator(f))];
            all.extend_from_slice(extension);
            field(&all, name)
        }
        k => raise(
            ErrorKind::DomainError,
            format!("Cannot create algebraic field over {}", domains::name(k)),
        ),
    })
}

fn field_method(k: &Dom, f: &AlgField, name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "to_alg_num" => {
            let [a] = args.bind(["a"], 1);
            let a = Given::new(a);
            let ext = domains::generator(f);
            let ext = an::number(&ext).expect("K.ext");
            Obj::Expr(ext.field_element(a.get()))
        }
        "maximal_order" => {
            args.bind::<0>([], 0);
            nfo::sub(nf::basis::round_two_of(k).order)
        }
        "discriminant" => {
            args.bind::<0>([], 0);
            Obj::Expr(Expr::integer(nf::basis::round_two_of(k).discriminant))
        }
        "integral_basis" => {
            let [fmt] = args.bind(["fmt"], 0);
            let fmt = match given(fmt) {
                Some(Obj::Str(s)) => s.to_string(),
                _ => String::new(),
            };
            let ext = domains::generator(f);
            let ext = an::number(&ext).expect("K.ext");
            let of = |mut v: Vec<El>| {
                v.reverse();
                let v = rsympy_poly::densebasic::dup_strip(v);
                match fmt.as_str() {
                    "alg" => Obj::Expr(ext.field_element(Coeffs::Anp(&v))),
                    "sympy" => Obj::Expr(domains::to_sympy(k, &El::Alg(v))),
                    _ => elem(k, El::Alg(v)),
                }
            };
            let rows = nf::basis::round_two_of(k).order.qq_matrix().to_list();
            let column = |j: usize| rows.iter().map(|r| r[j].clone()).collect();
            Obj::list((0..rows.len()).map(|j| of(column(j))).collect())
        }
        "primes_above" => {
            let [p] = args.bind(["p"], 1);
            let Some(p) = index(&p.expect("required")) else {
                type_error("an integer is required")
            };
            let r = nf::basis::round_two_of(k);
            let radical = r.radical.filter(|(q, _)| *q == p).map(|(_, m)| m);
            let primes = nf::primes::prime_decomp(
                &p,
                None,
                Some(&r.order),
                Some(&r.discriminant),
                radical.as_ref(),
            );
            Obj::list(primes.into_iter().map(nfo::ideal).collect())
        }
        _ => return Err(args),
    })
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Expr(e) = obj {
        return match an::number(e) {
            Some(a) => number_method(a, name, args),
            None => Err(args),
        };
    }
    let Obj::Domain(k) = obj else {
        return Err(args);
    };
    Ok(match (name, k) {
        ("algebraic_field", _) if !matches!(k, Dom::QQI) => {
            let name = args.take("alias");
            args.no_more_keywords();
            extended(k, &args.pos, name)
        }
        ("alg_field_from_poly", _) => {
            let [p, name, i] = args.bind(["poly", "alias", "root_index"], 1);
            field_from_poly(k, &sympify_expr(&p.expect("required")), name, i)
        }
        ("cyclotomic_field", _) => {
            let names = ["n", "ss", "alias", "gen", "root_index"];
            let [n, ss, name, gen_, i] = args.bind(names, 1);
            let Some(n) = index(&n.expect("required")) else {
                type_error("an integer is required")
            };
            let mut name = name.unwrap_or_else(|| Obj::str("zeta"));
            if flag(ss, false) {
                let Obj::Str(s) = &name else {
                    type_error("can only concatenate str (not \"int\") to str")
                };
                name = Obj::str(&format!("{s}{n}"));
            }
            let x = given(gen_).map(|x| sympify_expr(&x));
            let p = specialpolys::cyclotomic_poly(&n, x.as_ref()).as_expr();
            field_from_poly(k, &p, Some(name), i)
        }
        ("as_AlgebraicField", Dom::QQI) => {
            args.bind::<0>([], 0);
            let i = crate::numbers::s::imaginary_unit();
            Obj::Domain(domains::algebraic_field(&[i]))
        }
        (_, Dom::Alg(f)) => return field_method(k, f, name, args),
        _ => return Err(args),
    })
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    if let Obj::Domain(Dom::Alg(f)) = obj {
        return Some(match name {
            "ext" => Obj::Expr(domains::generator(f)),
            "orig_ext" => Obj::tuple(exprs(f.orig_ext.iter().map(domains::unwrap).collect())),
            "mod" => Obj::Dmp(Rc::new(domains::modulus(f))),
            "gens" | "symbols" => Obj::tuple(vec![Obj::Expr(domains::generator(f))]),
            "ngens" => Obj::Int(1.into()),
            _ => return None,
        });
    }
    let Obj::Expr(e) = obj else { return None };
    let a = an::number(e)?;
    let of_node = |e: Option<&Expr>| e.map_or(Obj::None, |e| Obj::Expr(e.clone()));
    Some(match name {
        "rep" => Obj::Dmp(Rc::new(a.data.rep.clone())),
        "root" => Obj::Expr(a.root().clone()),
        "alias" => of_node(a.alias()),
        "minpoly" => node(a.data.minpoly.clone()),
        "_own_minpoly" => (a.data.own_minpoly.get()).map_or(Obj::None, |p| node(p.clone())),
        "is_number" => Obj::Bool(true),
        // (a class attribute)
        "free_symbols" => Obj::Set(Rc::new(vec![])),
        "is_aliased" => Obj::Bool(a.alias().is_some()),
        "is_primitive_element" => Obj::Bool(a.is_primitive_element()),
        _ => return None,
    })
}
