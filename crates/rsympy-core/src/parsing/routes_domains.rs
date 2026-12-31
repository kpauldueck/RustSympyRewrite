//! Attributes, methods and constructors of domains, rings, fields and
//! their elements.

use rsympy_num::InOrder;
use std::sync::Arc;

use rsympy_num::Int;
use rsympy_poly::rings::Value;
use rsympy_poly::{Dom, El, Order, PolyElem, PolyRing, Sign};

use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::expr::Expr;
use crate::generated::Tag;
use crate::ops;
use crate::polys::domains::{self, from_sympy, to_sympy, unwrap_all, wrap_all};
use crate::polys::options;

use super::ast::Kind;
use super::dispatch;
use super::eval::{self, Args, index, py_eq, sympify_expr, type_error, type_name};
use super::polyobj::{
    self, convert, elem, frac_elem, monom, monom_obj, own_domain, poly_elem, ring_index,
};
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_algnum;

fn attribute_error(o: &Obj, name: &str) -> ! {
    let known = ["from_", "monomial_", "leading_expv", "dup_", "dmp_", "gf_"];
    if known.iter().any(|k| name.starts_with(k)) {
        not_ported(format!("{}.{name}", type_name(o)));
    }
    not_ported(format!("the attribute {}.{name}", type_name(o)))
}

/// `_parse_symbols(symbols)`.
pub(super) fn parse_symbols(o: &Obj) -> Vec<Expr> {
    let bad = || -> ! {
        raise(
            ErrorKind::GeneratorsError,
            "expected a string, Symbol or expression or a non-empty sequence of strings, \
             Symbols or expressions",
        )
    };
    let named = |o: &Obj, kw| {
        let made = eval::call_global("symbols", vec![o.clone()], kw);
        items(&made)
            .unwrap_or_else(|| bad())
            .iter()
            .map(sympify_expr)
            .collect()
    };
    match o {
        Obj::Str(t) if t.is_empty() => vec![],
        Obj::Str(_) => named(o, vec![("seq".into(), Obj::Bool(true))]),
        Obj::Expr(e) if e.is_a(Tag::Expr) => vec![e.clone()],
        o => {
            let v = items(o).unwrap_or_else(|| bad());
            if v.iter().all(|s| matches!(s, Obj::Str(_))) {
                if v.is_empty() {
                    return vec![];
                }
                named(o, vec![])
            } else if v
                .iter()
                .all(|s| matches!(s, Obj::Expr(e) if e.is_a(Tag::Expr)))
            {
                v.iter().map(sympify_expr).collect()
            } else {
                bad()
            }
        }
    }
}

/// The items of a list or tuple.
pub(super) fn items(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::List(l) => Some(l.borrow().clone()),
        Obj::Tuple(t) => Some(t.to_vec()),
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::Tuple) => {
            Some(e.args().iter().cloned().map(Obj::Expr).collect())
        }
        Obj::Expr(e) => {
            let g = crate::polys::groebner::GroebnerBasis::of(e)?;
            Some(g.items().into_iter().map(Obj::Expr).collect())
        }
        _ => None,
    }
}

/// `PolyRing(symbols, domain, order)`.
/// `PolyRing(symbols, domain)`.
pub(super) fn ring_of(symbols: &Obj, domain: &Obj) -> Arc<PolyRing> {
    new_ring(symbols, domain, None)
}

fn new_ring(symbols: &Obj, domain: &Obj, order: Option<Obj>) -> Arc<PolyRing> {
    let symbols = parse_symbols(symbols);
    let order = order.map_or(Order::Lex, |o| options::monomial_key(&o));
    PolyRing::new(wrap_all(&symbols), options::domain(domain), order)
}

fn ring_args(mut args: Args) -> Arc<PolyRing> {
    let [s, d, o] = args.bind(["symbols", "domain", "order"], 2);
    new_ring(&s.expect("required"), &d.expect("required"), o)
}

fn ring_gens(r: &Arc<PolyRing>) -> Vec<Obj> {
    r.gens().into_iter().map(poly_elem).collect()
}

fn field_gens(r: &Arc<PolyRing>) -> Vec<Obj> {
    r.gens()
        .iter()
        .map(|g| frac_elem(rsympy_poly::fields::from_poly(r, g)))
        .collect()
}

/// `(R,) + R.gens`.
fn with_gens(r: Obj, gens: Vec<Obj>) -> Obj {
    Obj::tuple(std::iter::once(r).chain(gens).collect())
}

const EXPRESSION: &str = "sympy.polys.domains.expressiondomain.ExpressionDomain.Expression";

/// The functions of `rings`, `fields` and the constructors in `domains`.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.polys.polyoptions.Options" => {
            let [gens, given] = args.bind(["gens", "args"], 2).map(|o| o.expect("required"));
            let gens = match &gens {
                Obj::Tuple(v) => v.to_vec(),
                o => super::dispatch::iterate(o),
            };
            let Obj::Dict(given) = given else {
                not_ported("Options without a dict");
            };
            let given = given
                .borrow()
                .iter()
                .map(|(k, v)| match k {
                    Obj::Str(k) => (k.to_string(), v.clone()),
                    _ => not_ported("Options with a key that is no str"),
                })
                .collect();
            Obj::Options(crate::polys::options::Options::build(&gens, &given).into())
        }
        "sympy.polys.rings.ring" => {
            let r = ring_args(args);
            let gens = ring_gens(&r);
            with_gens(Obj::Ring(r), gens)
        }
        "sympy.polys.rings.xring" => {
            let r = ring_args(args);
            let gens = Obj::tuple(ring_gens(&r));
            Obj::tuple(vec![Obj::Ring(r), gens])
        }
        "sympy.polys.rings.PolyRing" => Obj::Ring(ring_args(args)),
        // PolyElement.__init__: the very coefficients that it gets
        "sympy.polys.rings.PolyElement" => {
            let [ring, init] = args.bind(["ring", "init"], 2);
            let (Some(Obj::Ring(r)), Some(init)) = (ring, init) else {
                not_ported("a PolyElement of another ring");
            };
            let dict = super::dispatch::object("builtins.dict", true);
            let init = super::dispatch::call(&dict, vec![init], vec![]);
            let Obj::Dict(d) = &init else {
                unreachable!("dict() makes a dict")
            };
            let own = |c: &Obj| match c {
                Obj::Elem(e) => e.0 == r.domain,
                Obj::Int(_) => r.domain.is_zz(),
                _ => false,
            };
            if !d.borrow().iter().all(|(_, c)| own(c) && c.truthy()) {
                not_ported("a PolyElement with other coefficients than its domain's");
            }
            super::dispatch::method(&Obj::Ring(r), "from_dict", vec![init.clone()], vec![])
        }
        "sympy.polys.fields.field" => {
            let r = ring_args(args);
            let gens = field_gens(&r);
            with_gens(Obj::Field(r), gens)
        }
        "sympy.polys.fields.xfield" => {
            let r = ring_args(args);
            let gens = Obj::tuple(field_gens(&r));
            Obj::tuple(vec![Obj::Field(r), gens])
        }
        "sympy.polys.fields.vfield" => {
            let field = Obj::Field(ring_args(args));
            super::pyrun::inject_gens(&field);
            field
        }
        "sympy.polys.fields.FracField" => Obj::Field(ring_args(args)),
        "sympy.polys.domains.finitefield.FiniteField"
        | "sympy.polys.domains.pythonfinitefield.PythonFiniteField" => {
            let [m, symmetric] = args.bind(["mod", "symmetric"], 1);
            let m = m.expect("required");
            if let Obj::Float(x) = m {
                if x <= 0.0 {
                    raise(ErrorKind::ValueError, "modulus must be a positive integer");
                }
                // (`index(mod)` in ModularIntegerFactory, or `ZZ.convert`)
                raise(ErrorKind::ValueError, "modulus must be an integer");
            }
            let Some(n) = index(&m) else {
                if matches!(m, Obj::Float(_)) {
                    // (`ZZ.convert(2.1)` in the arithmetic's constructor)
                    raise(ErrorKind::ValueError, "modulus must be an integer");
                }
                not_ported("a modulus that is no integer")
            };
            if !n.is_positive() {
                raise(
                    ErrorKind::ValueError,
                    format!("modulus must be a positive integer, got {n}"),
                );
            }
            Obj::Domain(options::finite_field(n, flag(symmetric, true)))
        }
        "sympy.polys.domains.realfield.RealField"
        | "sympy.polys.domains.complexfield.ComplexField" => {
            let [prec, dps, tol] = args.bind(["prec", "dps", "tol"], 0);
            if given(tol).is_some() {
                not_ported("a RealField with a tolerance");
            }
            let prec = match (given(prec), given(dps)) {
                (None, None) => 53,
                (Some(p), None) => index(&p)
                    .and_then(|p| p.as_i64())
                    .unwrap_or_else(|| not_ported("such a precision")),
                (None, Some(d)) => {
                    let d = index(&d)
                        .and_then(|p| p.as_i64())
                        .unwrap_or_else(|| not_ported("such a precision"));
                    rsympy_mpf::dps_to_prec(d)
                }
                _ => type_error("Cannot set both prec and dps"),
            };
            Obj::Domain(if target.ends_with("RealField") {
                Dom::RR(prec)
            } else {
                Dom::CC(prec)
            })
        }
        "sympy.polys.domains.integerring.IntegerRing" => Obj::Domain(Dom::ZZ),
        "sympy.polys.domains.rationalfield.RationalField" => Obj::Domain(Dom::QQ),
        "sympy.polys.domains.expressiondomain.ExpressionDomain" => {
            Obj::Domain(domains::ex_domain())
        }
        "sympy.polys.domains.algebraicfield.AlgebraicField" => {
            let alias = args.take("alias");
            args.no_more_keywords();
            let Some((k, ext)) = args.pos.split_first() else {
                type_error("AlgebraicField.__init__() missing 1 required positional argument")
            };
            if !options::domain(k).is_qq() {
                raise(
                    ErrorKind::DomainError,
                    "ground domain must be a rational field",
                );
            }
            Obj::Domain(routes_algnum::field(ext, alias))
        }
        "sympy.polys.domains.polynomialring.PolynomialRing"
        | "sympy.polys.domains.fractionfield.FractionField" => {
            let [d, s, o] = args.bind(["domain_or_ring", "symbols", "order"], 1);
            let poly = target.ends_with("PolynomialRing");
            let make = |r| Obj::Domain(if poly { Dom::Poly(r) } else { Dom::Frac(r) });
            match (d.expect("required"), given(s)) {
                (Obj::Ring(r) | Obj::Field(r), None) => make(r),
                (_, None) => type_error("expected symbols"),
                (d, Some(s)) => make(new_ring(&s, &d, given(o))),
            }
        }
        EXPRESSION => {
            args.no_more_keywords();
            polyobj::call_domain(&domains::ex_domain(), &args.pos)
        }
        "sympy.external.pythonmpq.PythonMPQ" => {
            args.no_more_keywords();
            polyobj::mpq(&args.pos)
        }
        _ => match super::routes_domain_methods::construct(target, &args) {
            Some(o) => o,
            None => return Err(args),
        },
    })
}

/// An argument that is an element of `k` already, or an `int` that the
/// elements of `k` compute with as if it were one.
fn number(k: &Dom, o: &Obj) -> El {
    match (k, o) {
        (Dom::FF(_) | Dom::ZZI | Dom::QQI | Dom::Alg(_), Obj::Int(_)) => convert(k, o),
        _ => own(k, o),
    }
}

/// An argument that is an element of `k` already.
pub(super) fn own(k: &Dom, o: &Obj) -> El {
    if k.is_exraw() {
        return convert(k, o);
    }
    if let (Dom::Alg(f), Some(a)) = (k, super::anp::as_anp(o))
        && a.rep.dom.is_qq()
        && a.modulus.rep == f.modulus
    {
        return El::Alg(a.rep.rep.clone());
    }
    match own_domain(o) {
        Some((k0, a)) if k0 == *k => a,
        Some((Dom::ZZ, a)) if k.is_qq() || k.is_rr() => k.convert_from(&a, &Dom::ZZ),
        _ => not_ported(format!(
            "a {} given to a method of the domain {}",
            type_name(o),
            domains::name(k)
        )),
    }
}

/// `ctx.almosteq(a, b)` of mpmath with its own tolerance, `2**(4 - prec)`.
fn almost_equal(k: &Dom, a: &Obj, b: &Obj) -> Obj {
    let (Dom::RR(prec) | Dom::CC(prec)) = k else {
        unreachable!("a field of floats")
    };
    let number = |o: &Obj| elem(k, convert(k, o));
    let (a, b) = (number(a), number(b));
    let size = |o: &Obj| polyobj::abs(o);
    let less = |a: &Obj, b: &Obj| eval::compare_op(Kind::LtE, a, b).truthy();
    let eps = {
        let two = elem(k, k.from_int(&Int::from(2)));
        size(&eval::binop(Kind::Pow, &two, &int(4 - prec)))
    };
    let diff = size(&eval::binop(Kind::Sub, &a, &b));
    if less(&diff, &eps) {
        return Obj::Bool(true);
    }
    let (x, y) = (size(&a), size(&b));
    let larger = if less(&x, &y) { y } else { x };
    Obj::Bool(less(&eval::binop(Kind::Div, &diff, &larger), &eps))
}

fn symbol_args(pos: &[Obj]) -> Vec<Expr> {
    parse_symbols(&Obj::tuple(pos.to_vec()))
}

fn domain_flag(k: &Dom, name: &str) -> Option<bool> {
    Some(match name {
        "is_ZZ" | "is_IntegerRing" => k.is_zz(),
        "is_QQ" | "is_RationalField" => k.is_qq(),
        "is_FF" | "is_FiniteField" => k.is_ff(),
        "is_RR" | "is_RealField" => k.is_rr(),
        "is_CC" | "is_ComplexField" => k.is_cc(),
        "is_ZZ_I" | "is_GaussianRing" => *k == Dom::ZZI,
        "is_QQ_I" | "is_GaussianField" => *k == Dom::QQI,
        "is_Algebraic" | "is_AlgebraicField" => k.is_alg(),
        "is_Poly" | "is_PolynomialRing" => k.is_poly(),
        "is_Frac" | "is_FractionField" => k.is_frac(),
        "is_EX" | "is_SymbolicDomain" => k.is_ex(),
        "is_EXRAW" | "is_SymbolicRawDomain" => k.is_exraw(),
        "is_FiniteExtension" => k.is_ext(),
        "is_Composite" => k.is_composite(),
        "is_Simple" => !k.is_composite() && !k.is_ext(),
        "is_Numerical" => k.is_numerical(),
        "is_Exact" => k.is_exact(),
        "is_Ring" => !k.is_ext(),
        "is_Field" => k.is_field(),
        "is_PID" => k.is_pid(),
        "has_CharacteristicZero" => k.has_characteristic_zero(),
        "has_assoc_Ring" => k.has_assoc_ring(),
        "has_assoc_Field" => k.has_assoc_field(),
        _ => return None,
    })
}

const RING_METHODS: &[&str] = &[
    "clone",
    "is_element",
    "domain_new",
    "ground_new",
    "term_new",
    "ring_new",
    "from_dict",
    "from_terms",
    "from_list",
    "from_expr",
    "index",
    "drop",
    "to_ground",
    "to_domain",
    "to_field",
    "add",
    "mul",
    "drop_to_ground",
    "compose",
    "add_gens",
    "symmetric_poly",
    "monomial_basis",
];

/// The generator named `name`: `R.x`.
fn gen_named(r: &PolyRing, name: &str) -> Option<usize> {
    if RING_METHODS.contains(&name) {
        return None;
    }
    unwrap_all(&r.symbols)
        .iter()
        .position(|s| s.symbol_data().is_some_and(|d| &*d.name == name))
}

fn int(n: i64) -> Obj {
    if n == rsympy_poly::densebasic::NINF {
        return Obj::Float(f64::NEG_INFINITY);
    }
    Obj::Int(Int::from(n))
}

fn symbols_obj(v: &[rsympy_poly::Obj]) -> Obj {
    Obj::tuple(unwrap_all(v).into_iter().map(Obj::Expr).collect())
}

/// `obj.name` of the objects here, `None` for a method.
pub(super) fn getattr(o: &Obj, name: &str) -> Option<Obj> {
    Some(match o {
        Obj::Domain(k) => {
            if name == "Expression" && k.is_ex() && !k.is_exraw() {
                return Some(super::dispatch::object(EXPRESSION, true));
            }
            if let Some(b) = domain_flag(k, name) {
                return Some(Obj::Bool(b));
            }
            match (name, k) {
                ("zero", _) => elem(k, k.zero()),
                ("one", _) => elem(k, k.one()),
                ("Expression", k) if k.is_ex() => dispatch::object(
                    "sympy.polys.domains.expressiondomain.ExpressionDomain.Expression",
                    true,
                ),
                ("dom" | "domain", Dom::Alg(_)) => Obj::Domain(Dom::QQ),
                ("dom", Dom::FF(_)) => Obj::Domain(Dom::ZZ),
                ("dom" | "domain", _) if k.is_composite() || k.is_gaussian() => {
                    Obj::Domain(k.dom())
                }
                ("ring", Dom::Poly(r)) => Obj::Ring(r.clone()),
                ("field", Dom::Frac(r)) => Obj::Field(r.clone()),
                ("symbols", Dom::Poly(r) | Dom::Frac(r)) => symbols_obj(&r.symbols),
                ("gens", Dom::Poly(r)) => Obj::tuple(ring_gens(r)),
                ("gens", Dom::Frac(r)) => Obj::tuple(field_gens(r)),
                ("ngens", Dom::Poly(r) | Dom::Frac(r)) => int(r.ngens() as i64),
                ("order", Dom::Poly(r) | Dom::Frac(r)) => Obj::Order(r.order.clone()),
                ("unit", Dom::Alg(_)) => {
                    elem(k, El::Alg(vec![El::Rat(1.into()), El::Rat(0.into())]))
                }
                ("mod", Dom::FF(f)) => Obj::Int(f.modulus.clone()),
                ("_context", Dom::RR(p) | Dom::CC(p)) => super::mpcontext::MpContext::obj(*p),
                ("precision", Dom::RR(p) | Dom::CC(p)) => int(*p),
                ("dps", Dom::RR(p) | Dom::CC(p)) => int(rsympy_mpf::prec_to_dps(*p)),
                ("_max_denom", Dom::RR(p)) => {
                    let (bound, _) = Int::from(2).pow(*p as u64).div_mod(&Int::from(200)).ok()?;
                    Obj::Int(bound.max(Int::from(99)))
                }
                ("dtype", Dom::ZZ) => Obj::from_entry(super::namespace::builtin("int")?),
                ("rep", Dom::FF(_)) => Obj::str("FF"),
                ("alias", Dom::FF(_)) => Obj::str("FF"),
                ("alias", Dom::Alg(_)) => return None,
                ("alias", Dom::ZZ | Dom::QQ) => Obj::str(&k.name()),
                ("alias", _) => Obj::None,
                ("rep", Dom::Poly(_) | Dom::Frac(_) | Dom::Alg(_)) => Obj::None,
                ("rep", _) => Obj::str(&domains::name(k)),
                _ => return super::routes_domain_methods::attribute_of(k, name),
            }
        }
        Obj::Ring(r) | Obj::Field(r) => {
            let field = matches!(o, Obj::Field(_));
            let made = |p| {
                if field {
                    frac_elem(rsympy_poly::fields::from_poly(r, &p))
                } else {
                    poly_elem(p)
                }
            };
            match name {
                "gens" => Obj::tuple(if field { field_gens(r) } else { ring_gens(r) }),
                "symbols" => symbols_obj(&r.symbols),
                "ngens" => int(r.ngens() as i64),
                "domain" => Obj::Domain(r.domain.clone()),
                "order" => Obj::Order(r.order.clone()),
                "zero" => made(r.zero()),
                "one" => made(r.one()),
                "ring" if field => Obj::Ring(r.clone()),
                "zero_monom" if !field => monom_obj(&r.zero_monom()),
                "is_univariate" if !field => Obj::Bool(r.ngens() == 1),
                "is_multivariate" if !field => Obj::Bool(r.ngens() > 1),
                _ => made(r.gen_at(gen_named(r, name)?)),
            }
        }
        Obj::Elem(e) => match (&e.0, name) {
            (Dom::FF(f), "mod") => Obj::Int(f.modulus.clone()),
            (Dom::FF(_), "dom") => Obj::Domain(Dom::ZZ),
            _ => return elem_attribute(&e.1, name),
        },
        _ => return None,
    })
}

fn elem_attribute(a: &El, name: &str) -> Option<Obj> {
    let mpf = |x: &rsympy_mpf::Mpf| {
        super::core::mpnum::from_value(&rsympy_mpf::ctx::Value::Mpf(x.clone()))
    };
    Some(match (a, name) {
        (El::Rat(q), "numerator") => Obj::Int(q.numer().clone()),
        (El::Rat(q), "denominator") => Obj::Int(q.denom().clone()),
        (El::Ex(_), "ex") => Obj::Expr(domains::ex(a)),
        (El::Real(x), "real") => mpf(x),
        (El::Real(_), "imag") => mpf(&rsympy_mpf::FZERO),
        (El::Real(x), "_mpf_") => super::core::mpnum::mpf_tuple(x),
        (El::Cplx(z), "_mpc_") => {
            Obj::tuple([&z.0, &z.1].map(super::core::mpnum::mpf_tuple).to_vec())
        }
        (El::Cplx(z), "real") => mpf(&z.0),
        (El::Cplx(z), "imag") => mpf(&z.1),
        (El::Ff(v), "val") => Obj::Int(v.clone()),
        (El::GaussZ(z), "x" | "y") => Obj::Int(if name == "x" {
            z.0.clone()
        } else {
            z.1.clone()
        }),
        (El::GaussQ(z), "x" | "y") => elem(
            &Dom::QQ,
            El::Rat(if name == "x" {
                z.0.clone()
            } else {
                z.1.clone()
            }),
        ),
        (El::Frac(f), "numer") => poly_elem(f.numer.clone()),
        (El::Frac(f), "denom") => poly_elem(f.denom.clone()),
        (El::Frac(f), "field") => Obj::Field(f.ring.clone()),
        (El::Poly(p), _) => {
            let d = &p.ring.domain;
            match name {
                "ring" => Obj::Ring(p.ring.clone()),
                "LC" => elem(d, p.lc()),
                "LM" => monom_obj(&p.lm()),
                "LT" => {
                    let (m, c) = p.lt();
                    Obj::tuple(vec![monom_obj(&m), elem(d, c)])
                }
                "is_generator" => Obj::Bool(p.ring.gens().contains(p)),
                "is_ground" => Obj::Bool(p.is_ground()),
                "is_monomial" => Obj::Bool(p.is_zero() || p.is_monomial()),
                "is_term" => Obj::Bool(p.d.len() <= 1),
                "is_negative" => polyobj::sign(d, Sign::Negative, &p.lc()),
                "is_positive" => polyobj::sign(d, Sign::Positive, &p.lc()),
                "is_nonnegative" => polyobj::sign(d, Sign::NonNegative, &p.lc()),
                "is_nonpositive" => polyobj::sign(d, Sign::NonPositive, &p.lc()),
                "is_zero" => Obj::Bool(p.is_zero()),
                "is_one" => Obj::Bool(p.is_one()),
                "is_monic" => Obj::Bool(d.is_one(&p.lc())),
                "is_primitive" => Obj::Bool(d.is_one(&p.content())),
                "is_linear" => Obj::Bool(p.d.iter().all(|(m, _)| m.iter().sum::<i64>() <= 1)),
                "is_quadratic" => Obj::Bool(p.d.iter().all(|(m, _)| m.iter().sum::<i64>() <= 2)),
                "is_squarefree" | "is_irreducible" | "is_cyclotomic" => {
                    let lev = p.ring.ngens() as i64 - 1;
                    if lev < 0 {
                        if name == "is_cyclotomic" {
                            raise(
                                ErrorKind::MultivariatePolynomialError,
                                "cyclotomic polynomial",
                            );
                        }
                        return Some(Obj::Bool(true));
                    }
                    let f = crate::polys::DMP::new(p.to_dense(), d, lev as usize);
                    Obj::Bool(match name {
                        "is_squarefree" => f.is_sqf(),
                        "is_irreducible" => f.is_irreducible(),
                        _ if lev > 0 => raise(
                            ErrorKind::MultivariatePolynomialError,
                            "cyclotomic polynomial",
                        ),
                        _ => f.is_cyclotomic(),
                    })
                }
                _ => return None,
            }
        }
        _ => return None,
    })
}

/// `obj[index]`.
pub(super) fn subscript(o: &Obj, i: &Obj) -> Obj {
    match o {
        Obj::Domain(k) => {
            let s = match items(i) {
                Some(v) => symbol_args(&v),
                None => symbol_args(std::slice::from_ref(i)),
            };
            Obj::Domain(k.poly_ring(wrap_all(&s), Order::Lex))
        }
        Obj::Ring(r) => {
            let picked = match (items(&eval::subscript(&symbols_obj(&r.symbols), i)), i) {
                (Some(v), Obj::Slice(_)) => v,
                _ => type_error("'Symbol' object is not iterable"),
            };
            if picked.is_empty() {
                return Obj::Domain(r.domain.clone());
            }
            let s: Vec<Expr> = picked.iter().map(sympify_expr).collect();
            Obj::Ring(r.with_symbols(wrap_all(&s)))
        }
        Obj::Elem(e) => match &e.1 {
            El::Poly(p) => match p.d.get(&monom(i)) {
                Some(c) => elem(&p.ring.domain, c.clone()),
                None => raise(ErrorKind::KeyError, format!("{i:?}")),
            },
            _ => type_error(format!("'{}' object is not subscriptable", type_name(o))),
        },
        o => type_error(format!("'{}' object is not subscriptable", type_name(o))),
    }
}

pub(super) fn two(pos: &[Obj]) -> (&Obj, &Obj) {
    match pos {
        [a, b] => (a, b),
        _ => type_error("expected two arguments"),
    }
}

pub(super) fn one(pos: &[Obj]) -> &Obj {
    match pos {
        [a] => a,
        _ => type_error("expected one argument"),
    }
}

/// `K.name(*args)`.
fn domain_method(k: &Dom, name: &str, mut args: Args) -> Obj {
    let o = &Obj::Domain(k.clone());
    let e = |a| elem(k, a);
    let given_dom = |o: &Obj| match o {
        Obj::Domain(d) => d.clone(),
        o => {
            if name.starts_with("convert") {
                super::routes_modules::from_quotient_ring(o, "Domain");
            }
            not_ported(format!("a {} as a domain", type_name(o)))
        }
    };
    let dom = Obj::Domain;
    match name {
        "old_poly_ring" | "old_frac_field" => {
            not_ported(format!("the method {}.{name}", type_name(o)));
        }
        "poly_ring" | "frac_field" => {
            let order = args
                .take("order")
                .map_or(Order::Lex, |o| options::monomial_key(&o));
            args.no_more_keywords();
            let s = wrap_all(&symbol_args(&args.pos));
            return dom(if name == "poly_ring" {
                k.poly_ring(s, order)
            } else {
                k.frac_field(s, order)
            });
        }
        "unify" => {
            let [k1, s] = args.bind(["K1", "symbols"], 1);
            let k1 = given_dom(&k1.expect("required"));
            return dom(match given(s) {
                Some(s) => k.unify_with_symbols(&k1, &unify_symbols(&s)),
                None => k.unify(&k1),
            });
        }
        "convert" => {
            let [a, base] = args.bind(["element", "base"], 1);
            let a = a.expect("required");
            return e(match given(base) {
                None => convert(k, &a),
                Some(b) => {
                    let b = given_dom(&b);
                    k.convert_from(&own(&b, &a), &b)
                }
            });
        }
        "almosteq" => {
            let [a, b, tol] = args.bind(["a", "b", "tolerance"], 2);
            let (a, b) = (a.expect("required"), b.expect("required"));
            if let (Some(tol), Obj::Expr(s), Obj::Float(_)) = (given(tol.clone()), &a, &b)
                && k.is_rr()
                && s.is_Float()
            {
                // mpmath's `almosteq(s, t, rel_eps)`, with `s` as it is
                let (t, eps) = (sympify_expr(&b), sympify_expr(&tol));
                let diff = ops::abs(&(s - &t));
                if ops::le(&diff, &eps).truthy() {
                    return Obj::Bool(true);
                }
                let (abss, abst) = (ops::abs(s), ops::abs(&t));
                let larger = if ops::lt(&abss, &abst).truthy() {
                    abst
                } else {
                    abss
                };
                return Obj::Bool(ops::le(&(diff / larger), &eps).truthy());
            }
            let tol = given(tol);
            if (k.is_rr() || k.is_cc())
                && tol
                    .as_ref()
                    .is_none_or(|t| ops::ge(&sympify_expr(t), &sympify_expr(&int(0))).truthy())
                && own(k, &a) == own(k, &b)
            {
                return Obj::Bool(true);
            }
            if tol.is_some() {
                not_ported("almosteq with a tolerance");
            }
            if k.is_rr() || k.is_cc() {
                if ![&a, &b]
                    .iter()
                    .all(|o| own_domain(o).is_some_and(|(k0, _)| k0 == *k || k0.is_zz()))
                {
                    not_ported("almosteq of other objects");
                }
                return almost_equal(k, &a, &b);
            }
            return Obj::Bool(super::eval::py_eq(&a, &b));
        }
        "alg_field_from_poly" | "cyclotomic_field" if !args.kw.is_empty() => {
            not_ported(format!("{name} with these keywords"));
        }
        _ => {}
    }
    args.no_more_keywords();
    let pos = &args.pos;
    if let Some(r) = super::routes_domain_methods::method(k, name, pos) {
        return r;
    }
    let a = || own(k, one(pos));
    let ab = || {
        let (a, b) = two(pos);
        (own(k, a), own(k, b))
    };
    let truth = Obj::Bool;
    match name {
        "new" | "dtype" | "tp" | "normal" => polyobj::call_domain(k, pos),
        "unify_with_symbols" => {
            let (k1, s) = two(pos);
            dom(k.unify_with_symbols(&given_dom(k1), &unify_symbols(s)))
        }
        "convert_from" => {
            let (a, k0) = two(pos);
            let k0 = given_dom(k0);
            e(k.convert_from(&own(&k0, a), &k0))
        }
        "from_sympy" => match one(pos) {
            Obj::Expr(x) => e(from_sympy(k, x)),
            Obj::Int(_) | Obj::Float(_) if matches!(k, Dom::Poly(_) | Dom::Frac(_)) => {
                // ring.from_expr sympifies
                e(from_sympy(k, &super::eval::sympify_strict(one(pos))))
            }
            Obj::Int(_) | Obj::Float(_) if !k.is_ex() && !k.is_exraw() => raise(
                ErrorKind::AttributeError,
                format!(
                    "'{}' object has no attribute 'is_Integer'",
                    type_name(one(pos))
                ),
            ),
            o if k.is_exraw() => polyobj::coercion_failed(k, o),
            o => not_ported(format!("from_sympy of a {}", type_name(o))),
        },
        "to_sympy" => Obj::Expr(to_sympy(k, &a())),
        "to_int" if matches!(k, Dom::FF(_)) => {
            let class = dispatch::object("builtins.int", true);
            dispatch::call(&class, vec![Obj::Expr(to_sympy(k, &a()))], vec![])
        }
        "of_type" => truth(match (k, one(pos)) {
            (Dom::ZZ, Obj::Bool(_)) => true,
            (k, o) if k.is_exraw() => matches!(o, Obj::Expr(e) if e.is_a(Tag::Expr)),
            (k, o) => {
                matches!(own_domain(o), Some((k0, _)) if k0 == *k)
                    && !matches!(o, Obj::Float(_) | Obj::Complex(..))
            }
        }),
        "map" => {
            fn map(k: &Dom, o: &Obj) -> Obj {
                let v = items(o).unwrap_or_else(|| not_ported("map over this object"));
                Obj::list(
                    v.iter()
                        .map(|o| match o {
                            Obj::List(_) => map(k, o),
                            o => polyobj::call_domain(k, std::slice::from_ref(o)),
                        })
                        .collect(),
                )
            }
            map(k, one(pos))
        }
        "get_ring" => dom(k.get_ring()),
        "get_field" => dom(k.get_field()),
        "get_exact" => dom(k.get_exact()),
        "set_domain" => dom(k.set_domain(given_dom(one(pos)))),
        "characteristic" => Obj::Int(k.characteristic()),
        "inject" => dom(k.inject(&wrap_all(&symbol_args(pos)))),
        "drop" => dom(k.drop(&wrap_all(&symbol_args(pos)))),
        "is_zero" => truth(k.is_zero(&a())),
        "is_one" => truth(k.is_one(&a())),
        "is_negative" => truth(k.is_negative(&a())),
        "is_positive" => truth(k.is_positive(&a())),
        "is_nonnegative" => truth(k.is_nonnegative(&a())),
        "is_nonpositive" => truth(k.is_nonpositive(&a())),
        "canonical_unit" => e(k.canonical_unit(&a())),
        "is_unit" => truth(k.is_unit(&a())),
        "is_square" => truth(k.is_square(&a())),
        "exsqrt" => k.exsqrt(&a()).map_or(Obj::None, e),
        "revert" => e(k.revert(&a())),
        "abs" => e(k.abs(&a())),
        "neg" => e(k.neg(&a())),
        "pos" => e(a()),
        "numer" => numer_domain(k, k.numer(&a())),
        "denom" => numer_domain(k, k.denom(&a())),
        "add" => eval::binop(Kind::Add, two(pos).0, two(pos).1),
        "sub" => eval::binop(Kind::Sub, two(pos).0, two(pos).1),
        "mul" => eval::binop(Kind::Mult, two(pos).0, two(pos).1),
        "pow" => eval::binop(Kind::Pow, two(pos).0, two(pos).1),
        "exquo" => e(k.exquo(&ab().0, &ab().1)),
        "quo" => e(k.quo(&ab().0, &ab().1)),
        "rem" => e(k.rem(&ab().0, &ab().1)),
        "div" => {
            let (a, b) = ab();
            let (q, r) = k.div(&a, &b);
            Obj::tuple(vec![e(q), e(r)])
        }
        "invert" => e(k.invert(&ab().0, &ab().1)),
        "gcd" => e(k.gcd(&ab().0, &ab().1)),
        "lcm" => e(k.lcm(&ab().0, &ab().1)),
        "gcdex" => {
            let (a, b) = ab();
            let (s, t, h) = k.gcdex(&a, &b);
            Obj::tuple(vec![e(s), e(t), e(h)])
        }
        "half_gcdex" => {
            let (a, b) = ab();
            let (s, h) = k.half_gcdex(&a, &b);
            Obj::tuple(vec![e(s), e(h)])
        }
        "cofactors" => {
            let (a, b) = ab();
            let (h, p, q) = k.cofactors(&a, &b);
            Obj::tuple(vec![e(h), e(p), e(q)])
        }
        "log" => match (k, ab()) {
            (Dom::ZZ, (El::Int(a), El::Int(b))) => {
                // int(math.log(int(a), b))
                let of = |n: &Int| {
                    if n.signum() <= 0 {
                        raise(ErrorKind::ValueError, "expected a positive input");
                    }
                    n.to_f64()
                        .filter(|x| x.is_finite())
                        .unwrap_or_else(|| not_ported("the logarithm of a large integer"))
                        .ln()
                };
                let (a, b) = (of(&a), of(&b));
                if b == 0.0 {
                    raise(ErrorKind::ZeroDivisionError, "division by zero");
                }
                int((a / b) as i64)
            }
            _ => raise(ErrorKind::NotImplementedError, ""),
        },
        "sum" => {
            let v = items(one(pos)).unwrap_or_else(|| not_ported("sum of this object"));
            e(k.sum(&v.iter().map(|o| own(k, o)).collect::<Vec<_>>()))
        }
        "is_element" => truth(matches!(own_domain(one(pos)), Some((k0, _)) if k0 == *k)),
        _ => attribute_error(&Obj::Domain(k.clone()), name),
    }
}

/// `K.numer(a)`: an element of the ring of `K` where it has one.
fn numer_domain(k: &Dom, a: El) -> Obj {
    match (&a, k) {
        (El::Poly(p), _) => poly_elem((**p).clone()),
        (El::GaussZ(_), _) => elem(&Dom::ZZI, a),
        _ => elem(k, a),
    }
}

fn unify_symbols(o: &Obj) -> Vec<rsympy_poly::Obj> {
    let v = items(o).unwrap_or_else(|| vec![o.clone()]);
    wrap_all(&v.iter().map(sympify_expr).collect::<Vec<_>>())
}

fn ring_or_domain(r: &Arc<PolyRing>, keep: Vec<rsympy_poly::Obj>) -> Obj {
    if keep.is_empty() {
        Obj::Domain(r.domain.clone())
    } else {
        Obj::Ring(r.with_symbols(keep))
    }
}

/// `R.drop(*gens)`.
fn ring_drop(r: &Arc<PolyRing>, gens: &[Obj]) -> Obj {
    let out: Vec<usize> = gens.iter().map(|g| ring_index(r, Some(g))).collect();
    let keep = (0..r.ngens())
        .filter(|i| !out.contains(i))
        .map(|i| r.symbols[i].clone())
        .collect();
    ring_or_domain(r, keep)
}

/// `R.name(*args)`.
fn ring_method(r: &Arc<PolyRing>, name: &str, mut args: Args) -> Obj {
    let this = || Obj::Ring(r.clone());
    if name.starts_with("dup_") || name.starts_with("dmp_") {
        return super::poly_dense::ring_method(r, name, &args.pos, &args.kw)
            .unwrap_or_else(|| attribute_error(&this(), name));
    }
    match name {
        "clone" => {
            let [s, d, o] = args.bind(["symbols", "domain", "order"], 0);
            let symbols = given(s)
                .filter(Obj::truthy)
                .unwrap_or_else(|| symbols_obj(&r.symbols));
            let d = given(d).unwrap_or_else(|| Obj::Domain(r.domain.clone()));
            let o = given(o).unwrap_or_else(|| Obj::Order(r.order.clone()));
            return Obj::Ring(new_ring(&symbols, &d, Some(o)));
        }
        "from_dict" | "from_terms" if args.pos.len() == 1 && args.kw.is_empty() => {
            let o = match one(&args.pos) {
                Obj::Elem(e) if matches!(&e.1, El::Poly(_)) => {
                    let p = e.1.as_poly();
                    return poly_elem(r.from_dict(&p.d, &p.ring.domain));
                }
                o => o,
            };
            return polyobj::ring_new(r, o);
        }
        _ => {}
    }
    args.no_more_keywords();
    let pos = &args.pos;
    match name {
        "ring_new" | "dtype" | "new" if name != "ring_new" && pos.len() == 1 => match one(pos) {
            Obj::Dict(_) | Obj::List(_) => polyobj::ring_new(r, one(pos)),
            _ => not_ported("PolyRing.dtype of this object"),
        },
        "ring_new" => polyobj::ring_new(r, one(pos)),
        "from_list" => match one(pos) {
            Obj::List(_) => poly_elem(polyobj::from_list(r, one(pos))),
            _ => not_ported("PolyRing.from_list of this object"),
        },
        // (`IPolys` of sympy.polys.compatibility)
        "to_dense" => super::poly_dense::dense_list(r, one(pos)),
        "from_dense" if matches!(one(pos), Obj::Int(_)) => {
            type_error("object of type 'int' has no len()")
        }
        "from_dense" => poly_elem(r.from_dense(&super::poly_dense::ring_poly(r, one(pos)))),
        "from_expr" => poly_elem(domains::ring_from_expr(r, &sympify_expr(one(pos)))),
        "domain_new" => elem(&r.domain, convert(&r.domain, one(pos))),
        "ground_new" => poly_elem(r.ground_new(convert(&r.domain, one(pos)))),
        "term_new" => {
            let (m, c) = two(pos);
            poly_elem(r.term_new(monom(m), convert(&r.domain, c)))
        }
        "is_element" => Obj::Bool(is_member(r, one(pos), false)),
        "index" => {
            if r.ngens() == 0 && matches!(one(pos), Obj::None) {
                return int(-1);
            }
            int(ring_index(r, Some(one(pos))) as i64)
        }
        "drop" => ring_drop(r, pos),
        "to_ground" => match &r.domain {
            Dom::Poly(_) | Dom::Frac(_) => Obj::Ring(r.with_domain(r.domain.dom())),
            Dom::Alg(_) => Obj::Ring(r.with_domain(Dom::QQ)),
            d => raise(
                ErrorKind::ValueError,
                format!("{} is not a composite domain", domains::name(d)),
            ),
        },
        "to_domain" => Obj::Domain(Dom::Poly(r.clone())),
        "to_field" => Obj::Field(r.clone()),
        "add" | "mul" => {
            let op = if name == "add" { Kind::Add } else { Kind::Mult };
            fn fold(r: &Arc<PolyRing>, op: Kind, v: &[Obj]) -> Obj {
                let start = if op == Kind::Add { r.zero() } else { r.one() };
                v.iter().fold(poly_elem(start), |p, o| match items(o) {
                    Some(v) => eval::binop(op, &p, &fold(r, op, &v)),
                    None => eval::binop(op, &p, o),
                })
            }
            fold(r, op, pos)
        }
        "drop_to_ground" => {
            let out: Vec<usize> = pos.iter().map(|g| ring_index(r, Some(g))).collect();
            let pick = |keep: bool| -> Vec<rsympy_poly::Obj> {
                (0..r.ngens())
                    .filter(|i| out.contains(i) != keep)
                    .map(|i| r.symbols[i].clone())
                    .collect()
            };
            let kept = pick(true);
            if kept.is_empty() {
                return this();
            }
            // domain=self.drop(*gens), a ring
            let ground = match pick(false) {
                v if v.is_empty() => r.domain.clone(),
                v => Dom::Poly(r.with_symbols(v)),
            };
            Obj::Ring(PolyRing::new(kept, ground, r.order.clone()))
        }
        "symmetric_poly" => {
            let n = index(one(pos)).and_then(|n| n.as_i64());
            match n {
                Some(n) if n >= 0 && n as usize <= r.ngens() => {
                    poly_elem(r.symmetric_poly(n as usize))
                }
                _ => raise(
                    ErrorKind::ValueError,
                    "Cannot generate symmetric polynomial of this order",
                ),
            }
        }
        "monomial_basis" => match index(one(pos)).and_then(|n| n.as_i64()) {
            Some(n) if n >= 0 && (n as usize) < r.ngens() => {
                monom_obj(&r.monomial_basis(n as usize))
            }
            _ => not_ported("monomial_basis of this index"),
        },
        _ => attribute_error(&this(), name),
    }
}

fn is_member(r: &Arc<PolyRing>, o: &Obj, field: bool) -> bool {
    match o {
        Obj::Elem(e) => match &e.0 {
            Dom::Poly(d) => !field && d == r,
            Dom::Frac(d) => field && d == r,
            _ => false,
        },
        _ => false,
    }
}

/// `F.name(*args)`.
fn field_method(r: &Arc<PolyRing>, name: &str, args: Args) -> Obj {
    args.no_more_keywords();
    let pos = &args.pos;
    match name {
        "field_new" => polyobj::field_new(r, one(pos)),
        "from_expr" => frac_elem(domains::field_from_expr(r, &sympify_expr(one(pos)))),
        "is_element" => Obj::Bool(is_member(r, one(pos), true)),
        "to_domain" => Obj::Domain(Dom::Frac(r.clone())),
        "to_ring" => Obj::Ring(r.clone()),
        "domain_new" => elem(&r.domain, convert(&r.domain, one(pos))),
        "index" => {
            let g = one(pos);
            if !is_member(r, g, true) {
                raise(
                    ErrorKind::ValueError,
                    format!("expected an element, got {g:?}"),
                );
            }
            int(ring_index(r, Some(&poly_elem(frac_poly(g)))) as i64)
        }
        _ => attribute_error(&Obj::Field(r.clone()), name),
    }
}

/// `f.to_poly()`.
fn frac_poly(o: &Obj) -> PolyElem {
    match o {
        Obj::Elem(e) => match &e.1 {
            El::Frac(f) if f.denom_is_one() => f.numer.clone(),
            El::Frac(_) => raise(ErrorKind::ValueError, "f.denom should be 1"),
            _ => not_ported("to_poly of this object"),
        },
        _ => not_ported("to_poly of this object"),
    }
}

/// `[(x, a), ...]` or `x, a` with the generators by their index.
fn replacements(pos: &[Obj], dict: bool, at: &dyn Fn(&Obj) -> usize) -> Vec<(usize, Obj)> {
    let pair = |o: &Obj| match items(o).as_deref() {
        Some([x, a]) => (at(x), a.clone()),
        _ => type_error("expected pairs"),
    };
    match pos {
        [x, a] if !matches!(a, Obj::None) => vec![(at(x), a.clone())],
        [Obj::List(l)] | [Obj::List(l), _] => l.borrow().iter().map(pair).collect(),
        [Obj::Dict(d)] | [Obj::Dict(d), _] if dict => {
            let mut v: Vec<(usize, Obj)> =
                d.borrow().iter().map(|(x, a)| (at(x), a.clone())).collect();
            v.in_order_by_key(|(i, _)| *i);
            v
        }
        [_] | [_, _] => not_ported("this replacement"),
        _ => type_error("expected one or two arguments"),
    }
}

/// `p.name(*args)`.
fn poly_method(o: &Obj, p: &PolyElem, name: &str, mut args: Args) -> Obj {
    let r = &p.ring;
    let k = &r.domain;
    let c = |a| elem(k, a);
    let tuple = Obj::tuple;
    match name {
        "sort_key" => {
            args.no_more_keywords();
            let terms = p.terms(None).into_iter();
            return tuple(vec![
                int(p.d.len() as i64),
                Obj::list(
                    terms
                        .map(|(m, a)| tuple(vec![monom_obj(&m), c(a)]))
                        .collect(),
                ),
            ]);
        }
        "to_dict" => {
            args.no_more_keywords();
            let items =
                p.d.iter()
                    .map(|(m, a)| (monom_obj(m), c(a.clone())))
                    .collect();
            return Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(items)));
        }
        "as_expr_dict" => {
            args.no_more_keywords();
            let items = p.d.iter();
            let d = items
                .map(|(m, a)| (monom_obj(m), Obj::Expr(to_sympy(&r.domain, a))))
                .collect();
            return Obj::Dict(std::rc::Rc::new(std::cell::RefCell::new(d)));
        }
        "terms" | "coeffs" | "monoms" => {
            let [order] = args.bind(["order"], 0);
            let order = given(order).map(|o| options::monomial_key(&o));
            let v = p.terms(order.as_ref()).into_iter();
            return Obj::list(match name {
                "terms" => v.map(|(m, a)| tuple(vec![monom_obj(&m), c(a)])).collect(),
                "coeffs" => v.map(|(_, a)| c(a)).collect(),
                _ => v.map(|(m, _)| monom_obj(&m)).collect(),
            });
        }
        "degree" | "tail_degree" => {
            let [x] = args.bind(["x"], 0);
            if p.is_zero() || r.ngens() == 0 {
                if r.ngens() > 0 {
                    ring_index(r, x.as_ref());
                }
                return if p.is_zero() {
                    int(rsympy_poly::densebasic::NINF)
                } else {
                    int(0)
                };
            }
            let i = ring_index(r, x.as_ref());
            return int(if name == "degree" {
                p.degree(i)
            } else {
                p.tail_degree(i)
            });
        }
        "evaluate" => {
            let [x, a] = args.bind(["x", "a"], 1);
            let pos: Vec<Obj> = std::iter::once(x.expect("required")).chain(a).collect();
            return polyobj::evaluate(p, &replacements(&pos, false, &|g| ring_index(r, Some(g))));
        }
        "subs" | "compose" => {
            let [x, a] = args.bind(["x", "a"], 1);
            let pos: Vec<Obj> = std::iter::once(x.expect("required")).chain(a).collect();
            let v = replacements(&pos, name == "compose", &|g| ring_index(r, Some(g)));
            if name == "subs" {
                let f = v
                    .iter()
                    .fold(p.clone(), |f, (i, a)| f.subs(*i, &convert(k, a)));
                return poly_elem(f);
            }
            let with: Vec<(usize, PolyElem)> = v
                .iter()
                .map(|(i, g)| (*i, member(r, &polyobj::ring_new(r, g))))
                .collect();
            return poly_elem(p.compose(&with));
        }
        "prem" | "pdiv" | "pquo" | "pexquo" | "subresultants" => {
            let [g, x] = args.bind(["g", "x"], 1);
            let g = g.expect("required");
            let q = match &g {
                g if is_member(r, g, false) => member(r, g),
                _ => not_ported("a pseudo-division by this object"),
            };
            let i = ring_index(r, x.as_ref());
            // the quotient starts as `x`, the generator's index: a Python int
            let quo = |a: PolyElem| match p.degree(i) < q.degree(i) {
                true => int(i as i64),
                false => poly_elem(a),
            };
            return match name {
                "prem" => poly_elem(p.prem(&q, i)),
                "pdiv" => {
                    let (a, b) = p.pdiv(&q, i);
                    tuple(vec![quo(a), poly_elem(b)])
                }
                "pquo" => quo(p.pdiv(&q, i).0),
                "pexquo" => {
                    let (a, b) = p.pdiv(&q, i);
                    if !b.is_zero() {
                        raise(
                            ErrorKind::ExactQuotientFailed,
                            format!("{g:?} does not divide {o:?}"),
                        );
                    }
                    quo(a)
                }
                _ => match p.subresultants(&q, i) {
                    Some(v) => Obj::list(v.into_iter().map(poly_elem).collect()),
                    // [0, 0] or [f, 1], with Python's ints
                    None if p.is_zero() && q.is_zero() => Obj::list(vec![int(0), int(0)]),
                    None => {
                        let f = if p.is_zero() { q } else { p.clone() };
                        Obj::list(vec![poly_elem(f), int(1)])
                    }
                },
            };
        }
        _ => {}
    }
    args.no_more_keywords();
    let pos = &args.pos;
    let other = || match one(pos) {
        g if is_member(r, g, false) => member(r, g),
        g => not_ported(format!("PolyElement.{name} with a {}", type_name(g))),
    };
    let several = || -> Vec<PolyElem> {
        items(one(pos))
            .unwrap_or_else(|| not_ported("this argument"))
            .iter()
            .map(|g| match g {
                g if is_member(r, g, false) => member(r, g),
                g => not_ported(format!("PolyElement.{name} with a {}", type_name(g))),
            })
            .collect()
    };
    let single = !matches!(pos.first(), Some(Obj::List(_) | Obj::Tuple(_)));
    let degrees = |v: Vec<i64>| tuple(v.into_iter().map(int).collect());
    match name {
        "as_expr" => {
            let e = if pos.is_empty() {
                domains::poly_as_expr(p, None)
            } else {
                if pos.len() != r.ngens() {
                    raise(
                        ErrorKind::ValueError,
                        format!(
                            "Wrong number of symbols, expected {} got {}",
                            r.ngens(),
                            pos.len()
                        ),
                    );
                }
                let s: Vec<Expr> = pos.iter().map(sympify_expr).collect();
                domains::poly_as_expr(p, Some(&s))
            };
            Obj::Expr(e)
        }
        // (another object with the same value)
        "copy" => match o {
            Obj::Elem(e) => Obj::Elem(std::rc::Rc::new((**e).clone())),
            o => o.clone(),
        },
        "parent" => Obj::Domain(Dom::Poly(r.clone())),
        "set_ring" => match one(pos) {
            Obj::Ring(new) => poly_elem(p.set_ring(new)),
            _ => not_ported("set_ring of this object"),
        },
        "clear_denoms" => {
            let (a, q) = p.clear_denoms();
            let k = if k.is_field() && k.has_assoc_ring() {
                k.get_ring()
            } else {
                k.clone()
            };
            tuple(vec![elem(&k, a), poly_elem(q)])
        }
        "div" if single => {
            let (q, s) = p.div(&other());
            tuple(vec![poly_elem(q), poly_elem(s)])
        }
        "div" => {
            let (q, s) = p.div_list(&several());
            let q = Obj::list(q.into_iter().map(poly_elem).collect());
            tuple(vec![q, poly_elem(s)])
        }
        "rem" if single => poly_elem(p.rem(&[other()])),
        "rem" => poly_elem(p.rem(&several())),
        "quo" if single => poly_elem(p.quo(&other())),
        "quo" => Obj::list(
            p.div_list(&several())
                .0
                .into_iter()
                .map(poly_elem)
                .collect(),
        ),
        "exquo" if single => poly_elem(p.exquo(&other())),
        "exquo" => {
            let (q, s) = p.div_list(&several());
            if !s.is_zero() {
                raise(ErrorKind::ExactQuotientFailed, "does not divide");
            }
            Obj::list(q.into_iter().map(poly_elem).collect())
        }
        "degrees" => degrees(p.degrees()),
        "tail_degrees" => degrees(
            (0..r.ngens())
                .map(|i| {
                    if p.is_zero() {
                        rsympy_poly::densebasic::NINF
                    } else {
                        p.tail_degree(i)
                    }
                })
                .collect(),
        ),
        "leading_expv" => match p.leading_expv() {
            Some(m) => monom_obj(m),
            None => Obj::None,
        },
        "leading_monom" => poly_elem(match p.leading_expv() {
            // `if expv:` is true for a tuple of zeros
            Some(m) if !m.is_empty() => r.term_new(m.clone(), k.one()),
            _ => r.zero(),
        }),
        "leading_term" => poly_elem(match p.leading_expv() {
            Some(m) => r.term_new(m.clone(), p.lc()),
            None => r.zero(),
        }),
        "coeff" => {
            let e = one(pos);
            if py_eq(e, &Obj::Int(Int::from(1))) {
                return c(p.constant());
            }
            if is_member(r, e, false) {
                let q = member(r, e);
                let mut t = q.d.iter();
                if let (Some((m, a)), None) = (t.next(), t.next())
                    && k.is_one(a)
                {
                    return c(p.coeff(m));
                }
            }
            raise(
                ErrorKind::ValueError,
                format!("expected a monomial, got {e:?}"),
            )
        }
        "const" => c(p.constant()),
        "to_dense" => super::poly_dense::dense_list(r, o),
        "listcoeffs" | "itercoeffs" => Obj::list(p.d.iter().map(|(_, a)| c(a.clone())).collect()),
        "listmonoms" | "itermonoms" | "keys" => {
            Obj::list(p.d.iter().map(|(m, _)| monom_obj(m)).collect())
        }
        "listterms" | "iterterms" | "items" => Obj::list(
            p.d.iter()
                .map(|(m, a)| tuple(vec![monom_obj(m), c(a.clone())]))
                .collect(),
        ),
        "content" => c(p.content()),
        "primitive" => {
            let (a, q) = p.primitive();
            tuple(vec![c(a), poly_elem(q)])
        }
        "monic" => poly_elem(p.monic()),
        "canonical_unit" => c(k.canonical_unit(&p.lc())),
        "mul_ground" => poly_elem(p.mul_ground(&number(k, one(pos)))),
        "quo_ground" => poly_elem(p.quo_ground(&number(k, one(pos)))),
        "trunc_ground" | "rem_ground" => {
            if matches!((k, one(pos)), (Dom::Alg(_), Obj::Int(_))) && !p.is_zero() {
                raise(
                    ErrorKind::UnificationFailed,
                    "Cannot unify an ANP with an int",
                );
            }
            // (the `int` that stands for the element, by the `int` as it is)
            if let (Dom::FF(f), Obj::Int(n)) = (k, one(pos)) {
                let of = |c: &El| match c {
                    El::Ff(c) => c.py_mod(n).unwrap_or_else(|_| {
                        raise(ErrorKind::ZeroDivisionError, "integer modulo by zero")
                    }),
                    _ => unreachable!("an element of {f:?}"),
                };
                let terms = p.d.iter().map(|(m, c)| (m.clone(), k.from_int(&of(c))));
                let mut q = r.zero();
                q.d.extend(terms.filter(|(_, c)| c.truthy()));
                return poly_elem(q);
            }
            poly_elem(p.trunc_ground(&number(k, one(pos))))
        }
        // These change the polynomial itself, unless it is a generator.
        "imul_num" | "_iadd_monom" | "_iadd_poly_monom" if !r.gens().contains(p) => {
            not_ported(format!("PolyElement.{name}, which changes its object"))
        }
        "imul_num" => poly_elem(p.mul_ground(&own(k, one(pos)))),
        "_iadd_monom" | "_iadd_poly_monom" => {
            let (q, term) = match (name, &pos[..]) {
                ("_iadd_monom", [t]) => (r.one(), t),
                ("_iadd_poly_monom", [q, t]) => (
                    match q {
                        Obj::Elem(e) if e.0.is_poly() => e.1.as_poly().clone(),
                        _ => not_ported("_iadd_poly_monom of another object"),
                    },
                    t,
                ),
                _ => type_error(format!("PolyElement.{name}() takes other arguments")),
            };
            match items(term).as_deref() {
                Some([m, a]) => poly_elem(p.add(&q.mul_term(&monom(m), &own(k, a)))),
                _ => not_ported(format!("PolyElement.{name} of this term")),
            }
        }
        "mul_monom" => {
            let m = monom(one(pos));
            if m.len() != r.ngens() && !p.is_zero() {
                raise(ErrorKind::ValueError, "values to unpack");
            }
            poly_elem(p.mul_term(&m, &k.one()))
        }
        "mul_term" | "quo_term" => match items(one(pos)).as_deref() {
            Some([m, a]) => {
                let (m, a) = (monom(m), own(k, a));
                poly_elem(if name == "mul_term" {
                    p.mul_term(&m, &a)
                } else {
                    p.quo_term(&m, &a)
                })
            }
            _ => type_error("expected a term"),
        },
        "max_norm" => c(p.max_norm()),
        "l1_norm" => c(p.l1_norm()),
        "deflate" => {
            let mut polys = vec![p.clone()];
            for g in pos {
                if !is_member(r, g, false) {
                    not_ported("deflate with this object");
                }
                polys.push(member(r, g));
            }
            let (j, h) = rsympy_poly::rings::deflate(&polys);
            tuple(vec![
                monom_obj(&j),
                Obj::list(h.into_iter().map(poly_elem).collect()),
            ])
        }
        "inflate" => poly_elem(p.inflate(&monom(one(pos)))),
        "gcd" => poly_elem(p.gcd(&other())),
        "lcm" => poly_elem(p.lcm(&other())),
        "cofactors" => {
            let (h, a, b) = p.cofactors(&other());
            tuple(vec![poly_elem(h), poly_elem(a), poly_elem(b)])
        }
        "cancel" => {
            let (a, b) = p.cancel(&other());
            tuple(vec![poly_elem(a), poly_elem(b)])
        }
        "diff" => poly_elem(p.diff(ring_index(r, Some(one(pos))))),
        "coeff_wrt" => {
            let (x, d) = two(pos);
            let d = index(d)
                .and_then(|d| d.as_i64())
                .unwrap_or_else(|| not_ported("coeff_wrt of this degree"));
            poly_elem(p.coeff_wrt(ring_index(r, Some(x)), d))
        }
        "symmetrize" => {
            let (s, rest, polys) = p.symmetrize();
            let map = r
                .gens()
                .into_iter()
                .zip(polys)
                .map(|(g, q)| tuple(vec![poly_elem(g), poly_elem(q)]))
                .collect();
            tuple(vec![poly_elem(s), poly_elem(rest), Obj::list(map)])
        }
        "square" => poly_elem(p.square()),
        "_pow_generic" | "_pow_multinomial" => {
            let n = index(one(pos)).and_then(|n| n.as_i64());
            poly_elem(p.pow(n.unwrap_or_else(|| not_ported("this power"))))
        }
        "drop" => {
            let i = ring_index(r, pos.first());
            if r.ngens() == 1 {
                if !p.is_ground() {
                    raise(ErrorKind::ValueError, format!("Cannot drop {:?}", pos[0]));
                }
                return c(p.constant());
            }
            let new = r.drop_gen(i);
            let mut q = new.zero();
            for (m, a) in p.d.iter() {
                if m[i] != 0 {
                    raise(ErrorKind::ValueError, format!("Cannot drop {:?}", pos[0]));
                }
                let mut m = m.clone();
                m.remove(i);
                q.d.insert(m, a.clone());
            }
            poly_elem(q)
        }
        _ => {
            super::poly_dense::elem_method(p, name, pos).unwrap_or_else(|| attribute_error(o, name))
        }
    }
}

/// The element of `r` in an object known to hold one.
fn member(r: &Arc<PolyRing>, o: &Obj) -> PolyElem {
    match o {
        Obj::Elem(e) if e.0 == Dom::Poly(r.clone()) => e.1.as_poly().clone(),
        _ => unreachable!("an element of the ring"),
    }
}

/// `f.name(*args)` of a fraction.
fn frac_method(o: &Obj, f: &rsympy_poly::FracElem, name: &str, mut args: Args) -> Obj {
    let r = &f.ring;
    let at = |g: &Obj| {
        if is_member(r, g, true) {
            ring_index(r, Some(&poly_elem(frac_poly(g))))
        } else {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute 'to_poly'", type_name(g)),
            )
        }
    };
    match name {
        "evaluate" | "subs" => {
            let [x, a] = args.bind(["x", "a"], 1);
            let pos: Vec<Obj> = std::iter::once(x.expect("required")).chain(a).collect();
            let v = replacements(&pos, false, &at);
            if name == "subs" {
                let g = v
                    .iter()
                    .fold(f.clone(), |f, (i, a)| f.subs(*i, &convert(&r.domain, a)));
                return frac_elem(g);
            }
            return evaluate_frac(f, &v);
        }
        "compose" => {
            args.bind(["x", "a"], 1);
            raise(ErrorKind::NotImplementedError, "");
        }
        _ => args.no_more_keywords(),
    }
    let pos = &args.pos;
    match name {
        "as_expr" => {
            let s: Vec<Expr> = pos.iter().map(sympify_expr).collect();
            if !s.is_empty() && s.len() != r.ngens() {
                raise(
                    ErrorKind::ValueError,
                    format!(
                        "Wrong number of symbols, expected {} got {}",
                        r.ngens(),
                        s.len()
                    ),
                );
            }
            Obj::Expr(domains::frac_as_expr(
                f,
                if s.is_empty() { None } else { Some(&s) },
            ))
        }
        // (another object with the same value)
        "copy" => match o {
            Obj::Elem(e) => Obj::Elem(std::rc::Rc::new((**e).clone())),
            o => o.clone(),
        },
        "parent" => Obj::Domain(Dom::Frac(r.clone())),
        "to_poly" => poly_elem(frac_poly(o)),
        "diff" => frac_elem(f.diff(at(one(pos)))),
        "set_field" => match one(pos) {
            Obj::Field(new) => frac_elem(f.set_field(new)),
            _ => not_ported("set_field of this object"),
        },
        _ => attribute_error(o, name),
    }
}

/// `f.evaluate([(x, a), ...])` of a fraction.
pub(super) fn evaluate_frac(f: &rsympy_poly::FracElem, at: &[(usize, Obj)]) -> Obj {
    let k = &f.ring.domain;
    let side = |p: &PolyElem| {
        let mut p = p.clone();
        let mut left: Vec<usize> = (0..p.ring.ngens()).collect();
        for (i, a) in at {
            let i = left
                .iter()
                .position(|j| j == i)
                .unwrap_or_else(|| not_ported("evaluating a generator twice"));
            left.remove(i);
            match p.evaluate(i, &convert(k, a)) {
                Value::Poly(q) => p = q,
                Value::Ground(_) => raise(
                    ErrorKind::AttributeError,
                    "an element of the domain has no attribute 'ring'",
                ),
            }
        }
        p
    };
    frac_elem(rsympy_poly::FracElem::new(&side(&f.numer), &side(&f.denom)))
}

/// `obj.name(*args)`.
pub(super) fn call_method(o: &Obj, name: &str, mut args: Args) -> Obj {
    match o {
        Obj::Domain(k) => domain_method(k, name, args),
        Obj::Ring(r) => ring_method(r, name, args),
        Obj::Field(r) => field_method(r, name, args),
        Obj::Elem(e) => match &e.1 {
            El::Ff(_) if name == "to_int" => {
                args.no_more_keywords();
                if !args.pos.is_empty() {
                    type_error("ModularInteger.to_int() takes 1 positional argument");
                }
                crate::ctx::warn_deprecated();
                args.pos.push(o.clone());
                domain_method(&e.0, name, args)
            }
            El::Poly(p) => poly_method(o, p, name, args),
            El::Frac(f) => frac_method(o, f, name, args),
            El::GaussZ(_) | El::GaussQ(_) if name == "_get_xy" => {
                let [other] = args.bind(["other"], 1);
                let other = other.expect("required");
                let converted = catch_any(&[ErrorKind::CoercionFailed], || convert(&e.0, &other));
                match converted {
                    Ok(El::GaussZ(z)) => Obj::tuple(vec![Obj::Int(z.0), Obj::Int(z.1)]),
                    Ok(El::GaussQ(z)) => Obj::tuple(vec![
                        elem(&Dom::QQ, El::Rat(z.0)),
                        elem(&Dom::QQ, El::Rat(z.1)),
                    ]),
                    _ => Obj::tuple(vec![Obj::None, Obj::None]),
                }
            }
            a => {
                args.no_more_keywords();
                match (name, a) {
                    ("parent", _) => Obj::Domain(e.0.clone()),
                    ("modulus", El::Ff(_)) => super::dispatch::attribute(o, "mod"),
                    ("invert", El::Ff(_)) => eval::binop(Kind::Pow, o, &int(-1)),
                    ("as_expr", El::Ex(_)) => Obj::Expr(domains::ex(a)),
                    ("quadrant", El::GaussZ(z)) => int(quadrant(z.0.signum(), z.1.signum())),
                    ("quadrant", El::GaussQ(z)) => {
                        int(quadrant(z.0.numer().signum(), z.1.numer().signum()))
                    }
                    _ => attribute_error(o, name),
                }
            }
        },
        o => attribute_error(o, name),
    }
}

/// `GaussianElement.quadrant`, from the signs of the parts.
fn quadrant(x: i32, y: i32) -> i64 {
    if y > 0 {
        if x > 0 { 0 } else { 1 }
    } else if y < 0 {
        if x < 0 { 2 } else { 3 }
    } else if x >= 0 {
        0
    } else {
        2
    }
}

/// `K(...)`, `R(...)`, `F(...)`, `f(...)`.
pub(super) fn call_object(o: &Obj, args: Args) -> Obj {
    args.no_more_keywords();
    let pos = &args.pos;
    match o {
        Obj::Domain(k) => polyobj::call_domain(k, pos),
        Obj::Ring(r) => polyobj::ring_new(r, one(pos)),
        Obj::Field(r) => polyobj::field_new(r, one(pos)),
        Obj::Order(order) => order_key(order, &monom(one(pos))),
        o => polyobj::call_elem(o, pos),
    }
}

/// `order(monom)`, the key.
fn order_key(order: &Order, m: &[i64]) -> Obj {
    let sum = m.iter().sum::<i64>();
    match order {
        Order::Lex => monom_obj(m),
        Order::Grlex => Obj::tuple(vec![int(sum), monom_obj(m)]),
        Order::Grevlex => {
            let back: Vec<i64> = m.iter().rev().map(|e| -e).collect();
            Obj::tuple(vec![int(sum), monom_obj(&back)])
        }
        Order::Inverse(o) => {
            fn neg(o: Obj) -> Obj {
                match o {
                    Obj::Tuple(t) => Obj::tuple(t.iter().cloned().map(neg).collect()),
                    o => eval::unary(Kind::USub, &o),
                }
            }
            neg(order_key(o, m))
        }
        _ => not_ported("the key of a product order"),
    }
}
