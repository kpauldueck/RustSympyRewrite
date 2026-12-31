//! What the methods of domains do with arguments that are no elements of the
//! domain: SymPy's methods check nothing, so Python's operators decide. Also
//! the conversions `K1.from_<K0>(a, K0)`.

use rsympy_num::Int;
use rsympy_poly::Dom;

use crate::error::{ErrorKind, not_ported, raise};
use crate::polys::domains;

use super::ast::Kind;
use super::dispatch;
use super::eval::{self, Args, binop, compare_op, index, py_eq};
use super::polyobj::{self, call_domain, elem, own_domain};
use super::pyobj::Obj;
use super::routes_domains::{one, own, two};

/// Whether `a` is an element of `k`.
fn is_element(k: &Dom, a: &Obj) -> bool {
    match a {
        // (what gives its argument back gives a bool back)
        Obj::Bool(_) => false,
        // (mpmath's numbers, not Python's)
        Obj::Float(_) | Obj::Complex(..) => false,
        _ => {
            matches!(own_domain(a), Some((k0, _)) if k0 == *k)
                || super::anp::in_field(k, a).is_some()
        }
    }
}

fn int(n: i64) -> Obj {
    Obj::Int(Int::from(n))
}

fn zero(k: &Dom) -> Obj {
    elem(k, k.zero())
}

fn unit(k: &Dom) -> Obj {
    elem(k, k.one())
}

fn attribute(a: &Obj, name: &str) -> Obj {
    eval::getattr(a, name)
}

fn send(a: &Obj, name: &str, args: Vec<Obj>) -> Obj {
    dispatch::method(a, name, args, vec![])
}

fn ask(k: &Dom, name: &str, args: Vec<Obj>) -> Obj {
    send(&Obj::Domain(k.clone()), name, args)
}

/// `int(a)`.
fn python_int(a: &Obj) -> Obj {
    dispatch::call(
        &dispatch::object("builtins.int", true),
        vec![a.clone()],
        vec![],
    )
}

fn small(a: &Obj) -> Option<u64> {
    index(a)?.as_i64()?.try_into().ok()
}

/// `K.name(*args)` for the methods that take any argument; `None` where
/// the method of the elements is meant.
pub(super) fn method(k: &Dom, name: &str, pos: &[Obj]) -> Option<Obj> {
    if let Some(from) = name.strip_prefix("from_")
        && from != "sympy"
    {
        return Some(from_domain(k, from, pos));
    }
    if let Some(r) = other_method(k, name, pos) {
        return Some(r);
    }
    if pos.is_empty() || pos.iter().all(|a| is_element(k, a)) {
        return None;
    }
    // (their methods are those of the elements)
    if k.is_ext() {
        return None;
    }
    match pos {
        [a] => with_one(k, name, a),
        [a, b] => with_two(k, name, a, b),
        _ => None,
    }
}

/// Methods that [`super::routes_domains`] does not have.
fn other_method(k: &Dom, name: &str, pos: &[Obj]) -> Option<Obj> {
    Some(match name {
        "evalf" | "n" => {
            let (a, prec) = match pos {
                [a] => (a, vec![]),
                [a, prec] => (a, vec![prec.clone()]),
                _ => return None,
            };
            let e = ask(k, "to_sympy", vec![a.clone()]);
            // (prec=None is given to evalf)
            if prec.is_empty() && k.is_numerical() {
                send(&e, "evalf", vec![])
            } else if prec.is_empty() {
                not_ported("evalf with the precision None")
            } else {
                send(&e, "evalf", prec)
            }
        }
        "real" => one(pos).clone(),
        "imag" => {
            one(pos);
            zero(k)
        }
        "unify_composite" => {
            let Obj::Domain(k1) = one(pos) else {
                return None;
            };
            if !k.is_composite() && !k1.is_composite() {
                raise(
                    ErrorKind::AttributeError,
                    format!(
                        "'{}' object has no attribute 'order'",
                        eval::type_name(one(pos))
                    ),
                );
            }
            Obj::Domain(k.unify_composite(k1))
        }
        "sqrt" if k.is_zz() => {
            let n = index(one(pos)).filter(|n| n.signum() >= 0);
            Obj::Int(
                n.and_then(|n| n.isqrt())
                    .unwrap_or_else(|| not_ported("sqrt of this object")),
            )
        }
        "factorial" if k.is_zz() && matches!(pos, [Obj::Elem(_)]) => eval::type_error(format!(
            "'{}' object cannot be interpreted as an integer",
            eval::type_name(&pos[0])
        )),
        "factorial" if k.is_zz() => {
            let n = small(one(pos))
                .filter(|n| *n < 100_000)
                .unwrap_or_else(|| not_ported("factorial of this object"));
            Obj::Int(crate::combinatorics::perm::factorial(n as usize))
        }
        "factorial" if k.is_composite() => call_domain(k, &[ask(&k.dom(), name, pos.to_vec())]),
        _ => return None,
    })
}

/// The sign of `a` as the class of `k` finds it.
fn sign(k: &Dom, name: &str, a: &Obj) -> Option<Obj> {
    let no = Obj::Bool(false);
    Some(match k {
        Dom::CC(_) | Dom::ZZI | Dom::QQI => no,
        Dom::FF(_) => Obj::Bool(match name {
            "is_positive" => a.truthy(),
            "is_nonnegative" => true,
            "is_negative" => false,
            _ => !a.truthy(),
        }),
        Dom::EX(_) => return None,
        Dom::Alg(_) => ask(&k.dom(), name, vec![send(a, "LC", vec![])]),
        Dom::Poly(_) => ask(&k.dom(), name, vec![attribute(a, "LC")]),
        Dom::Frac(_) => {
            let numer = attribute(a, "numer");
            ask(&k.dom(), name, vec![attribute(&numer, "LC")])
        }
        _ => {
            let op = match name {
                "is_positive" => Kind::Gt,
                "is_negative" => Kind::Lt,
                "is_nonpositive" => Kind::LtE,
                _ => Kind::GtE,
            };
            compare_op(op, a, &int(0))
        }
    })
}

fn with_one(k: &Dom, name: &str, a: &Obj) -> Option<Obj> {
    let truth = Obj::Bool;
    let ring = !k.is_field();
    Some(match name {
        "is_zero" => truth(!a.truthy()),
        "is_one" => truth(py_eq(a, &unit(k))),
        "is_positive" | "is_negative" | "is_nonpositive" | "is_nonnegative" => sign(k, name, a)?,
        "canonical_unit" => match k {
            Dom::ZZI | Dom::QQI => {
                // K.units[-d.quadrant()]
                let quadrant = index(&send(a, "quadrant", vec![]))?.as_i64()?;
                let i = |x: i64, y: i64| call_domain(k, &[int(x), int(y)]);
                match quadrant {
                    0 => i(1, 0),
                    1 => i(0, -1),
                    2 => i(-1, 0),
                    _ => i(0, 1),
                }
            }
            Dom::Poly(_) | Dom::EX(_) => return None,
            _ => {
                let minus = sign(k, "is_negative", a)?.truthy();
                if minus {
                    eval::unary(Kind::USub, &unit(k))
                } else {
                    unit(k)
                }
            }
        },
        "abs" => dispatch::call(
            &dispatch::object("builtins.abs", false),
            vec![a.clone()],
            vec![],
        ),
        "neg" => eval::unary(Kind::USub, a),
        "pos" => eval::unary(Kind::UAdd, a),
        "is_unit" if k.is_poly() && !attribute(a, "is_ground").truthy() => truth(false),
        "is_unit" if !ring => truth(a.truthy()),
        "is_unit" | "revert" if ring && !k.is_poly() => {
            let minus = || eval::unary(Kind::USub, a);
            let is_unit = py_eq(a, &unit(k)) || py_eq(&minus(), &unit(k));
            match (name, is_unit) {
                ("is_unit", _) => truth(is_unit),
                (_, true) => a.clone(),
                _ => raise(
                    ErrorKind::NotReversible,
                    "only units are reversible in a ring",
                ),
            }
        }
        "revert" if k.is_poly() => {
            if py_eq(a, &unit(k)) {
                return Some(a.clone());
            }
            raise(
                ErrorKind::NotReversible,
                "only units are reversible in a ring",
            )
        }
        "revert" if !ring => {
            if !a.truthy() {
                raise(ErrorKind::NotReversible, "zero is not reversible");
            }
            binop(Kind::Div, &int(1), a)
        }
        "numer" | "denom" => match k {
            Dom::ZZ | Dom::Poly(_) | Dom::ZZI | Dom::Alg(_) => {
                if name == "numer" {
                    a.clone()
                } else {
                    unit(k)
                }
            }
            Dom::QQ => attribute(
                a,
                if name == "numer" {
                    "numerator"
                } else {
                    "denominator"
                },
            ),
            Dom::Frac(_) => attribute(a, name),
            Dom::EX(_) => send(a, name, vec![]),
            _ => return None,
        },
        "to_sympy" => to_sympy(k, a)?,
        "to_int" if k.is_ff() => ff_to_int(k, a)?,
        "is_square" | "exsqrt" => match k {
            Dom::CC(_) if name == "is_square" => truth(true),
            Dom::RR(_) if name == "is_square" => compare_op(Kind::GtE, a, &int(0)),
            Dom::RR(_) if !compare_op(Kind::GtE, a, &int(0)).truthy() => Obj::None,
            Dom::RR(_) | Dom::CC(_) => binop(Kind::Pow, a, &Obj::Float(0.5)),
            Dom::FF(f) => {
                if name == "exsqrt" && (f.modulus == Int::from(2) || py_eq(a, &int(0))) {
                    return Some(a.clone());
                }
                let a = k.from_int(&index(a)?);
                if name == "is_square" {
                    truth(k.is_square(&a))
                } else {
                    k.exsqrt(&a).map_or(Obj::None, |a| elem(k, a))
                }
            }
            _ => return None,
        },
        "sum" if k.is_exraw() => {
            let v = dispatch::iterate(a);
            eval::call_global("Add", v, vec![])
        }
        "sum" => dispatch::sum(dispatch::iterate(a), zero(k)),
        "from_sympy" if k.is_ex() && !k.is_exraw() => call_domain(k, std::slice::from_ref(a)),
        _ => return None,
    })
}

fn ff_to_int(k: &Dom, a: &Obj) -> Option<Obj> {
    let Dom::FF(f) = k else { return None };
    if !matches!(a, Obj::Int(_) | Obj::Bool(_)) {
        return None;
    }
    let n = index(a)?;
    let half = f.modulus.div_rem_trunc(&Int::from(2)).ok()?.0;
    Some(Obj::Int(if f.symmetric && n > half {
        &n - &f.modulus
    } else {
        n
    }))
}

fn to_sympy(k: &Dom, a: &Obj) -> Option<Obj> {
    let number = |a: &Obj| eval::new_integer(&python_int(a));
    let float = |x: Obj, dps: i64| eval::call_global("Float", vec![x, int(dps)], vec![]);
    let i = Obj::Expr(crate::numbers::s::imaginary_unit());
    Some(match k {
        Dom::EXRAW(_) => a.clone(),
        Dom::ZZ => Obj::Expr(number(a)),
        Dom::QQ => {
            let part = |name| python_int(&attribute(a, name));
            let (p, q) = (part("numerator"), part("denominator"));
            eval::call_global("Rational", vec![p, q], vec![])
        }
        Dom::FF(_) => Obj::Expr(number(&ff_to_int(k, a)?)),
        Dom::RR(p) => float(a.clone(), rsympy_mpf::prec_to_dps(*p)),
        Dom::CC(p) => {
            let dps = rsympy_mpf::prec_to_dps(*p);
            let (x, y) = (attribute(a, "real"), attribute(a, "imag"));
            let y = binop(Kind::Mult, &i, &float(y, dps));
            binop(Kind::Add, &float(x, dps), &y)
        }
        Dom::ZZI | Dom::QQI => {
            let part = |name| ask(&k.dom(), "to_sympy", vec![attribute(a, name)]);
            let (x, y) = (part("x"), part("y"));
            binop(Kind::Add, &x, &binop(Kind::Mult, &i, &y))
        }
        Dom::Poly(_) | Dom::Frac(_) | Dom::EX(_) => send(a, "as_expr", vec![]),
        _ => return None,
    })
}

fn with_two(k: &Dom, name: &str, a: &Obj, b: &Obj) -> Option<Obj> {
    let ring = !k.is_field();
    // fields without a ring: every gcd is one
    let plain = matches!(k, Dom::FF(_) | Dom::Alg(_)) || k.is_exraw();
    let real = matches!(k, Dom::RR(_) | Dom::CC(_));
    if k.is_qq() && [a, b].iter().all(|a| matches!(a, Obj::Int(_))) && name != "almosteq" {
        return None;
    }
    let pair = |a, b| Obj::tuple(vec![a, b]);
    Some(match name {
        "almosteq" if !real => Obj::Bool(py_eq(a, b)),
        "quo" if ring => binop(Kind::FloorDiv, a, b),
        "rem" if ring => binop(Kind::Mod, a, b),
        "div" if ring => eval::call_global("divmod", vec![a.clone(), b.clone()], vec![]),
        "exquo" if ring => {
            if binop(Kind::Mod, a, b).truthy() {
                raise(ErrorKind::ExactQuotientFailed, "does not divide");
            }
            binop(Kind::FloorDiv, a, b)
        }
        "quo" | "exquo" | "div" | "rem" => {
            let quotient = || {
                if k.is_qq() {
                    let q = |a: &Obj| polyobj::mpq(std::slice::from_ref(a));
                    binop(Kind::Div, &q(a), &q(b))
                } else {
                    binop(Kind::Div, a, b)
                }
            };
            match name {
                "rem" => zero(k),
                "div" => pair(quotient(), zero(k)),
                _ => quotient(),
            }
        }
        "gcd" if plain || real || k.is_ex() => unit(k),
        "lcm" if plain || real => binop(Kind::Mult, a, b),
        "lcm" if k.is_ex() => send(a, "lcm", vec![b.clone()]),
        "gcd" | "lcm" | "gcdex" if k.is_poly() => send(a, name, vec![b.clone()]),
        "gcdex" | "half_gcdex" if plain || real => {
            let d = unit(k);
            let v = if !py_eq(a, &zero(k)) {
                [binop(Kind::Div, &d, a), zero(k), d]
            } else if py_eq(b, &zero(k)) {
                [zero(k), unit(k), zero(k)]
            } else {
                [zero(k), binop(Kind::Div, &d, b), d]
            };
            let [s, t, h] = v;
            if name == "gcdex" {
                Obj::tuple(vec![s, t, h])
            } else {
                pair(s, h)
            }
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// K1.from_<K0>(a, K0)

const PLAIN: [&str; 11] = [
    "FF",
    "FF_python",
    "FF_gmpy",
    "ZZ_python",
    "ZZ_gmpy",
    "QQ_python",
    "QQ_gmpy",
    "RealField",
    "ComplexField",
    "AlgebraicField",
    "FractionField",
];

/// Whether elements of `k` are what `from_<name>` is for.
fn is_for(name: &str, k: &Dom) -> bool {
    match name {
        "ZZ" | "ZZ_python" | "ZZ_gmpy" => k.is_zz(),
        "QQ" | "QQ_python" | "QQ_gmpy" => k.is_qq(),
        "FF" | "FF_python" | "FF_gmpy" => k.is_ff(),
        "RealField" => k.is_rr(),
        "ComplexField" => k.is_cc(),
        "GaussianIntegerRing" => *k == Dom::ZZI,
        "GaussianRationalField" => *k == Dom::QQI,
        "AlgebraicField" => k.is_alg(),
        "PolynomialRing" => k.is_poly(),
        "FractionField" => k.is_frac(),
        "ExpressionDomain" => k.is_ex() && !k.is_exraw(),
        "ExpressionRawDomain" => k.is_exraw(),
        "MonogenicFiniteExtension" => k.is_ext(),
        _ => false,
    }
}

fn from_domain(k: &Dom, name: &str, pos: &[Obj]) -> Obj {
    let (a, base) = match pos {
        [a] if k.is_ff() => (a, &Obj::None),
        _ => two(pos),
    };
    let missing = || -> ! {
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'from_{name}'",
                eval::type_name(&Obj::Domain(k.clone()))
            ),
        )
    };
    if let Obj::Domain(k0) = base
        && is_for(name, k0)
        && is_element(k0, a)
        && !k.is_ext()
    {
        let made = k.try_convert_from(&own(k0, a), k0);
        return made.map_or(Obj::None, |a| elem(k, a));
    }
    // K.convert(a, base)
    let into = |k: &Dom| ask(k, "convert", vec![a.clone(), base.clone()]);
    let make = |a: &Obj| call_domain(k, std::slice::from_ref(a));
    let to_sympy = || send(base, "to_sympy", vec![a.clone()]);
    let is_one = |a: &Obj| py_eq(a, &int(1));
    let (numer, denom) = (|| attribute(a, "numerator"), || attribute(a, "denominator"));
    let kind = name.split('_').next().unwrap_or(name);
    let zz = kind == "ZZ" && name != "ZZ_I";
    let qq = kind == "QQ" && name != "QQ_I";
    let gaussian = matches!(name, "GaussianIntegerRing" | "GaussianRationalField");
    let extension = k.is_ext();
    match (k, name) {
        _ if extension => {}
        (Dom::ZZ, _) if kind == "FF" => return send(base, "to_int", vec![a.clone()]),
        (Dom::FF(_), _) if kind == "FF" => return make(&python_int(a)),
        (Dom::ZZ, "ZZ_gmpy") | (Dom::QQ, "QQ_gmpy") => return a.clone(),
        (Dom::ZZ, _) if zz => return make(a),
        (Dom::ZZ, _) if qq => {
            return match is_one(&denom()) {
                true if name == "QQ_gmpy" => numer(),
                true => make(&numer()),
                false => Obj::None,
            };
        }
        (Dom::ZZ, "EX") => {
            return match attribute(a, "is_Integer").truthy() {
                true => ask(k, "from_sympy", vec![a.clone()]),
                false => Obj::None,
            };
        }
        (Dom::ZZ, "GaussianIntegerRing") | (Dom::QQ, "GaussianRationalField") => {
            return match py_eq(&attribute(a, "y"), &int(0)) {
                true => make(&attribute(a, "x")),
                false => Obj::None,
            };
        }
        (Dom::ZZ | Dom::QQ, "AlgebraicField") => {
            if attribute(a, "is_ground").truthy() {
                let c = send(a, "LC", vec![]);
                return ask(k, "convert", vec![c, attribute(base, "dom")]);
            }
            return Obj::None;
        }
        (Dom::QQ, _) if zz => return make(a),
        (Dom::QQ, _) if qq => return polyobj::mpq(&[numer(), denom()]),
        (Dom::FF(_), _) if zz => return make(&python_int(a)),
        (Dom::FF(_), _) if qq => {
            return match is_one(&denom()) {
                true => make(&numer()),
                false => Obj::None,
            };
        }
        (Dom::RR(_) | Dom::CC(_), "ZZ_gmpy") => return make(&python_int(a)),
        (Dom::RR(_) | Dom::CC(_), _) if zz => return make(a),
        (Dom::RR(_) | Dom::CC(_), _) if qq => {
            return binop(Kind::Div, &make(&numer()), &python_int(&denom()));
        }
        (Dom::RR(_), "RealField") | (Dom::CC(_), "RealField" | "ComplexField") => return make(a),
        (Dom::RR(_), "ComplexField") => {
            return match attribute(a, "imag").truthy() {
                true => Obj::None,
                false => make(&attribute(a, "real")),
            };
        }
        (Dom::RR(p) | Dom::CC(p), "AlgebraicField") => {
            let e = send(&to_sympy(), "evalf", vec![int(rsympy_mpf::prec_to_dps(*p))]);
            return ask(k, "from_sympy", vec![e]);
        }
        (Dom::CC(_), "GaussianIntegerRing") => {
            let part = |name| python_int(&attribute(a, name));
            return call_domain(k, &[part("x"), part("y")]);
        }
        (Dom::CC(_), "GaussianRationalField") => {
            let quotient = |a: &Obj, y: bool| {
                let part = |name| python_int(&attribute(a, name));
                let n = part("numerator");
                let n = if y {
                    call_domain(k, &[int(0), n])
                } else {
                    make(&n)
                };
                binop(Kind::Div, &n, &part("denominator"))
            };
            let x = quotient(&attribute(a, "x"), false);
            return binop(Kind::Add, &x, &quotient(&attribute(a, "y"), true));
        }
        (Dom::ZZI | Dom::QQI, _) if zz || qq => return make(a),
        (Dom::ZZI, "GaussianIntegerRing") | (Dom::QQI, "GaussianRationalField") => {
            return a.clone();
        }
        (Dom::ZZI | Dom::QQI, "AlgebraicField") => {
            let first = dispatch::subscript(&attribute(&attribute(base, "ext"), "args"), &int(0));
            if !py_eq(&first, &Obj::Expr(crate::numbers::s::imaginary_unit())) {
                return Obj::None;
            }
            return ask(k, "from_sympy", vec![to_sympy()]);
        }
        (Dom::ZZI, "GaussianRationalField") => {
            return call_domain(k, &[attribute(a, "x"), attribute(a, "y")]);
        }
        (Dom::QQI, "ComplexField") => {
            return call_domain(k, &[attribute(a, "real"), attribute(a, "imag")]);
        }
        (Dom::EX(_), "ExpressionDomain") => return a.clone(),
        (Dom::EX(_), _)
            if zz
                || qq
                || gaussian
                || matches!(
                    name,
                    "AlgebraicField"
                        | "RealField"
                        | "ComplexField"
                        | "PolynomialRing"
                        | "FractionField"
                ) =>
        {
            return make(&to_sympy());
        }
        (Dom::Alg(_), _) if zz || qq || name == "RealField" => return make(&into(&k.dom())),
        (Dom::Alg(_), "AlgebraicField") => return ask(k, "from_sympy", vec![to_sympy()]),
        (Dom::Alg(_), _) if gaussian => return ask(k, "from_sympy", vec![to_sympy()]),
        // (the numerator and the denominator over ZZ)
        (Dom::Frac(_), "QQ") if k.dom().is_zz() => {
            let part = |name| {
                let n = send(base, name, vec![a.clone()]);
                make(&ask(&Dom::ZZ, "convert_from", vec![n, base.clone()]))
            };
            return binop(Kind::Div, &part("numer"), &part("denom"));
        }
        (Dom::Poly(_) | Dom::Frac(_), _)
            if zz || qq || gaussian || matches!(name, "RealField" | "ComplexField") =>
        {
            return make(&into(&k.dom()));
        }
        (Dom::Poly(_) | Dom::Frac(_), "AlgebraicField") => {
            let Obj::Domain(k0) = base else { missing() };
            let a = if k.dom() == *k0 {
                a.clone()
            } else {
                // K.domain.convert_from(a, K0) raises for None
                ask(&k.dom(), "convert_from", vec![a.clone(), base.clone()])
            };
            return make(&a);
        }
        (Dom::Poly(r), "FractionField") if matches!(base, Obj::Domain(k0) if *k0 == r.domain) => {
            let v = Obj::list(vec![a.clone()]);
            return polyobj::poly_elem(polyobj::from_list(r, &v));
        }
        (Dom::Poly(_) | Dom::Frac(_), "PolynomialRing" | "FractionField")
        | (Dom::ZZ | Dom::QQ | Dom::FF(_), "RealField") => not_ported(format!(
            "from_{name} of a {} from a {}",
            eval::type_name(a),
            eval::type_name(base)
        )),
        _ => {}
    }
    // Domain's own
    match name {
        _ if PLAIN.contains(&name) => Obj::None,
        "PolynomialRing" => match attribute(a, "is_ground").truthy() {
            true => {
                let c = attribute(a, "LC");
                ask(k, "convert", vec![c, attribute(base, "dom")])
            }
            false => Obj::None,
        },
        "GlobalPolynomialRing" => {
            let degree = send(a, "degree", vec![]);
            if !compare_op(Kind::LtE, &degree, &int(0)).truthy() {
                return Obj::None;
            }
            let c = send(a, "LC", vec![]);
            ask(k, "convert", vec![c, attribute(base, "dom")])
        }
        "GeneralizedPolynomialRing" => from_domain(k, "FractionField", pos),
        "ExpressionDomain" => ask(k, "from_sympy", vec![attribute(a, "ex")]),
        "ExpressionRawDomain" => match a {
            Obj::Int(_) if !k.is_composite() => raise(
                ErrorKind::AttributeError,
                "'int' object has no attribute 'is_Integer'",
            ),
            a => ask(k, "from_sympy", vec![a.clone()]),
        },
        _ => missing(),
    }
}

/// `K.name`, for attributes that [`super::routes_domains`] does not have.
pub(super) fn attribute_of(k: &Dom, name: &str) -> Option<Obj> {
    let class = |path: &str| dispatch::object(path, true);
    Some(match (name, k) {
        ("has_default_precision", Dom::RR(p) | Dom::CC(p)) => Obj::Bool(*p == 53),
        ("tolerance", Dom::RR(p) | Dom::CC(p)) => {
            // one / max(2**prec // 200, 99)
            let n = (&Int::from(1) << *p as u64)
                .div_rem_trunc(&Int::from(200))
                .ok()?
                .0;
            let n = n.max(Int::from(99));
            let q = binop(Kind::Div, &unit(k), &Obj::Int(n));
            return Some(q);
        }
        // A class made for each modulus; here the domain's constructor, under
        // the other name (a method under its own name is taken for an
        // attribute that is missing).
        ("tp" | "dtype", Dom::FF(_)) => {
            let other = if name == "tp" { "dtype" } else { "tp" };
            Obj::Method(std::rc::Rc::new((
                Obj::Domain(k.clone()),
                other.to_string(),
            )))
        }
        ("tp", _) => match k {
            Dom::ZZ => class("builtins.int"),
            Dom::QQ => class("sympy.external.pythonmpq.PythonMPQ"),
            Dom::RR(_) => class("mpmath.ctx_mp_python.mpf"),
            Dom::CC(_) => class("mpmath.ctx_mp_python.mpc"),
            Dom::ZZI => class("sympy.polys.domains.gaussiandomains.GaussianInteger"),
            Dom::QQI => class("sympy.polys.domains.gaussiandomains.GaussianRational"),
            Dom::Alg(_) => class("sympy.polys.polyclasses.ANP"),
            Dom::EXRAW(_) => class("sympy.core.expr.Expr"),
            Dom::EX(_) => class("sympy.polys.domains.expressiondomain.ExpressionDomain.Expression"),
            _ => return None,
        },
        ("dtype", Dom::QQ | Dom::ZZI | Dom::QQI | Dom::Alg(_) | Dom::EXRAW(_)) => {
            return attribute_of(k, "tp");
        }
        _ => return None,
    })
}

/// The classes of `sympy.polys.domains` that are called by other names.
pub(super) fn construct(target: &str, args: &Args) -> Option<Obj> {
    let class = target.strip_prefix("sympy.polys.domains.")?;
    let element = |k: &Dom| {
        let part = |i: usize| match args.pos.get(i) {
            Some(a) => a.clone(),
            None => int(0),
        };
        if args.pos.is_empty() || args.pos.len() > 2 {
            eval::type_error("expected one or two arguments");
        }
        Some(call_domain(k, &[part(0), part(1)]))
    };
    let k = match class {
        "gaussiandomains.GaussianInteger" => return element(&Dom::ZZI),
        "gaussiandomains.GaussianRational" => return element(&Dom::QQI),
        "pythonrational.sympify_pythonrational" => {
            return Some(Obj::Expr(eval::sympify_expr(one(&args.pos))));
        }
        "gaussiandomains.GaussianIntegerRing" => Dom::ZZI,
        "gaussiandomains.GaussianRationalField" => Dom::QQI,
        "expressionrawdomain.ExpressionRawDomain" => domains::exraw_domain(),
        "mpelements.MPContext" => return Some(super::mpcontext::MpContext::construct(args)),
        "modularinteger.ModularIntegerFactory" => {
            // ModularIntegerFactory(_mod, _dom, _sym, parent)
            let (Some(Obj::Int(m)), Some(sym), true) =
                (args.pos.first(), args.pos.get(2), args.kw.is_empty())
            else {
                not_ported("ModularIntegerFactory with these arguments");
            };
            let sym = !matches!(sym, Obj::Bool(false));
            let k = Dom::gf(m.clone(), sym);
            return attribute_of(&k, "tp");
        }
        _ => return None,
    };
    if !args.pos.is_empty() || !args.kw.is_empty() {
        eval::type_error("the domain takes no arguments");
    }
    Some(Obj::Domain(k))
}

/// The `__name__` of the class `FF(n).tp`, if the object is that class.
pub(crate) fn ff_class_name(o: &Obj) -> Option<String> {
    match o {
        Obj::Method(m)
            if matches!(m.1.as_str(), "tp" | "dtype")
                && let Obj::Domain(Dom::FF(f)) = &m.0 =>
        {
            let sym = if f.symmetric { "Symmetric" } else { "" };
            Some(format!("{sym}ModularIntegerMod{}", f.modulus))
        }
        _ => None,
    }
}

/// `str()` and `repr()` of that class: its `__qualname__` is that of the class
/// statement in `ModularIntegerFactory`.
pub(crate) const FF_CLASS_TEXT: &str =
    "<class 'sympy.polys.domains.modularinteger.ModularIntegerFactory.<locals>.cls'>";
