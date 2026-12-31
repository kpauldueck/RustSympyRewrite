//! Functions of `sympy.polys` that stand alone: dispersion, the settings of
//! `polyconfig`, polynomial congruences of `galoistools`, and helpers of
//! `polyutils` and `solvers` that its tests call.

use rsympy_num::InOrder;
use std::cmp::Ordering;

use rsympy_ntheory::{NtError, NtResult, isprime, modular, with_nt};
use rsympy_num::Int;
use rsympy_poly::{Dom, El};

use super::areas::Area;
use super::ast::Kind;
use super::dispatch::iterate;
use super::domainmatrix;
use super::eval::{Args, call_global, compare_op, index, is_plain, py_eq, type_error, type_name};
use super::polyobj::{convert, own_domain};
use super::pyobj::Obj;
use super::routes::{flag, given};
use super::routes_domains::items;
use super::routes_poly::int;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::polys::matrices::DomainMatrix;
use crate::polys::{Poly, configure, dispersion};

fn bad(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg.into())
}

// ---------------------------------------------------------------------------
// dispersion

/// `Poly(f, *gens, **args)`.
fn poly(f: Obj, gens: &[Obj], kw: &[(String, Obj)]) -> Poly {
    let args = std::iter::once(f).chain(gens.iter().cloned());
    match call_global("Poly", args.collect(), kw.to_vec()) {
        Obj::Expr(e) => Poly::of(&e).expect("a Poly").clone(),
        o => not_ported(format!("a {} for a Poly", type_name(&o))),
    }
}

fn negative(a: &Expr) -> bool {
    compare_op(Kind::Lt, &Obj::Expr(a.clone()), &int(0)).truthy()
}

/// `dispersionset(p, q, *gens, **args)`.
fn dispersionset(mut args: Args) -> Vec<Obj> {
    let (p, q) = (args.take("p"), args.take("q"));
    let mut pos = args.pos.into_iter();
    let p = p.or_else(|| pos.next());
    let p = p.unwrap_or_else(|| type_error("dispersionset() missing the argument 'p'"));
    let q = q.or_else(|| pos.next()).filter(|q| !matches!(q, Obj::None));
    let gens: Vec<Obj> = pos.collect();
    let q = q.unwrap_or_else(|| p.clone());
    let (p, q) = (poly(p, &gens, &args.kw), poly(q, &gens, &args.kw));
    if !p.is_univariate() || !q.is_univariate() {
        bad("Polynomials need to be univariate");
    }
    if p.generator() != q.generator() {
        bad("Polynomials must have the same generator");
    }
    if [&p, &q].iter().any(|p| p.degree(0).is_none_or(|n| n < 1)) {
        return vec![int(0)];
    }
    dispersion::dispersionset(&p, &q, &negative)
        .into_iter()
        .map(Obj::Expr)
        .collect()
}

/// `dispersion(p, q, *gens, **args)`.
fn dispersion(args: Args) -> Obj {
    let v = dispersionset(args);
    let number = |o: &Obj| index(o).is_some();
    if v.len() > 1 && !v.iter().all(number) {
        not_ported("the largest of symbolic integers, in the order of a set");
    }
    v.into_iter()
        .reduce(|a, b| if index(&b) > index(&a) { b } else { a })
        .unwrap_or_else(|| Obj::Expr(s::negative_infinity()))
}

// ---------------------------------------------------------------------------
// polyconfig

const DEFAULTS: [(&str, &str); 12] = [
    ("USE_COLLINS_RESULTANT", "false"),
    ("USE_SIMPLIFY_GCD", "true"),
    ("USE_HEU_GCD", "true"),
    ("USE_IRREDUCIBLE_IN_FACTOR", "false"),
    ("USE_CYCLOTOMIC_FACTOR", "true"),
    ("EEZ_RESTART_IF_NEEDED", "true"),
    ("EEZ_NUMBER_OF_CONFIGS", "3"),
    ("EEZ_NUMBER_OF_TRIES", "5"),
    ("EEZ_MODULUS_STEP", "2"),
    ("GF_IRRED_METHOD", "rabin"),
    ("GF_FACTOR_METHOD", "zassenhaus"),
    ("GROEBNER", "buchberger"),
];

/// `polyconfig.query(key)`.
fn query(key: &Obj) -> Obj {
    let Obj::Str(key) = key else {
        not_ported("a key of polyconfig that is no string");
    };
    rsympy_poly::config::query(|c| match key.to_uppercase().as_str() {
        "USE_COLLINS_RESULTANT" => Obj::Bool(c.use_collins_resultant),
        "USE_SIMPLIFY_GCD" => Obj::Bool(c.use_simplify_gcd),
        "USE_HEU_GCD" => Obj::Bool(c.use_heu_gcd),
        "USE_IRREDUCIBLE_IN_FACTOR" => Obj::Bool(c.use_irreducible_in_factor),
        "USE_CYCLOTOMIC_FACTOR" => Obj::Bool(c.use_cyclotomic_factor),
        "EEZ_RESTART_IF_NEEDED" => Obj::Bool(c.eez_restart_if_needed),
        "EEZ_NUMBER_OF_CONFIGS" => Obj::Int(Int::from(c.eez_number_of_configs as i64)),
        "EEZ_NUMBER_OF_TRIES" => Obj::Int(Int::from(c.eez_number_of_tries as i64)),
        "EEZ_MODULUS_STEP" => Obj::Int(Int::from(c.eez_modulus_step)),
        "GF_IRRED_METHOD" => Obj::str(&c.gf_irred_method),
        "GF_FACTOR_METHOD" => Obj::str(&c.gf_factor_method),
        "GROEBNER" => Obj::str(&c.groebner),
        _ => Obj::None,
    })
}

/// `polyconfig.setup(key, value)`.
pub(super) fn setup(key: &Obj, value: Option<Obj>) {
    let Obj::Str(key) = key else {
        not_ported("a key of polyconfig that is no string");
    };
    let key = key.to_uppercase();
    let default = DEFAULTS.iter().find(|(k, _)| *k == key).map(|(_, v)| *v);
    let value = match (value, default) {
        (None, None) => raise(ErrorKind::KeyError, format!("'{key}'")),
        // (a key that no function asks for)
        (Some(_), None) => return,
        (None, Some(v)) => v.to_string(),
        (Some(v), Some(default)) => {
            let (flag, number) = (["true", "false"].contains(&default), default.len() == 1);
            match v {
                Obj::Bool(b) if flag => b.to_string(),
                Obj::Int(n) if number && !n.is_negative() => n.to_string(),
                Obj::Str(s) if !flag && !number => s.to_string(),
                _ => not_ported(format!("this value of the setting {key}")),
            }
        }
    };
    if !configure(&key, &value) {
        not_ported(format!("the setting {key}"));
    }
}

// ---------------------------------------------------------------------------
// galoistools: congruences

fn ok<T>(r: NtResult<T>) -> T {
    r.unwrap_or_else(|e| {
        let kind = match e {
            NtError::Value(_) => ErrorKind::ValueError,
            NtError::ZeroDivision(_) => ErrorKind::ZeroDivisionError,
        };
        raise(kind, e.to_string())
    })
}

fn whole(o: Option<Obj>) -> Int {
    match o {
        Some(Obj::Int(n)) => n,
        o => not_ported(format!(
            "a {} for an int",
            o.map_or("missing argument".into(), |o| type_name(&o))
        )),
    }
}

fn coefficients(o: Option<Obj>) -> Vec<Int> {
    let v = o.as_ref().and_then(items);
    let v = v.unwrap_or_else(|| not_ported("this argument of a congruence"));
    v.into_iter().map(|c| whole(Some(c))).collect()
}

/// The solutions: SymPy has some as `Integer`s.
fn solutions(v: Vec<modular::Typed>) -> Obj {
    let one = |(i, sympy)| {
        if sympy {
            Obj::Expr(Expr::integer(i))
        } else {
            Obj::Int(i)
        }
    };
    Obj::list(v.into_iter().map(one).collect())
}

fn prime(p: Option<Obj>) -> Int {
    let p = whole(p);
    if !isprime(&p) {
        not_ported("a congruence modulo a power of a number that is not prime");
    }
    p
}

fn congruence(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "linear_congruence" => {
            let [a, b, m] = args.bind(["a", "b", "m"], 3).map(whole);
            if m <= Int::ZERO {
                not_ported("a congruence with a modulus that is not positive");
            }
            solutions(ok(modular::linear_congruence(&a, &b, &m)))
        }
        "_raise_mod_power" => {
            let [x, s, p, f] = args.bind(["x", "s", "p", "f"], 4);
            let (x, p, f) = (whole(x), prime(p), coefficients(f));
            let s = u64::try_from(small(&s.expect("required")))
                .unwrap_or_else(|_| not_ported("a power that is not positive"));
            solutions(ok(modular::raise_mod_power(&x, s, &p, &f)))
        }
        "csolve_prime" => {
            let [f, p, e] = args.bind(["f", "p", "e"], 2);
            let (f, p) = (coefficients(f), prime(p));
            let e = given(e).map_or(1, |e| small(&e));
            if e < 1 {
                not_ported("a congruence modulo a power that is not positive");
            }
            solutions(ok(with_nt(|nt| {
                modular::csolve_prime(nt, &f, &p, e.unsigned_abs())
            })))
        }
        "_csolve_prime_las_vegas" => {
            let [f, p, seed] = args.bind(["f", "p", "seed"], 2);
            let (f, p) = (coefficients(f), prime(p));
            if !matches!(given(seed), None | Some(Obj::Int(_))) {
                not_ported("a list of random numbers");
            }
            let reduced = f.iter().all(|c| !c.is_negative() && *c < p);
            let ends = [f.first(), f.last()];
            if !reduced || ends.iter().any(|c| c.is_none_or(Int::is_zero)) {
                not_ported("_csolve_prime_las_vegas of a polynomial that is not reduced");
            }
            let found = ok(with_nt(|nt| modular::csolve_prime_las_vegas(nt, &f, &p)));
            solutions(found.into_iter().map(|x| (x, false)).collect())
        }
        "gf_csolve" => {
            let [f, n] = args.bind(["f", "n"], 2);
            let (f, n) = (coefficients(f), whole(n));
            if n < Int::from(2) {
                not_ported("gf_csolve modulo a number below 2");
            }
            solutions(ok(with_nt(|nt| modular::gf_csolve(nt, &f, &n))))
        }
        _ => return Err(args),
    })
}

fn small(o: &Obj) -> i64 {
    match o {
        Obj::Int(n) => n.as_i64(),
        _ => None,
    }
    .unwrap_or_else(|| not_ported("this argument of a congruence"))
}

// ---------------------------------------------------------------------------
// polyutils

/// `_analyze_gens(gens)`.
fn analyze_gens(gens: &Obj) -> Obj {
    let gens = match gens {
        Obj::Str(_) => Some(iterate(gens)),
        _ => items(gens),
    };
    let gens = gens.unwrap_or_else(|| not_ported("_analyze_gens of this object"));
    let [one] = &gens[..] else {
        return Obj::tuple(gens);
    };
    match one {
        // `hasattr(gens[0], '__iter__')`
        Obj::List(_) | Obj::Tuple(_) | Obj::Str(_) | Obj::Dict(_) => Obj::tuple(iterate(one)),
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::Tuple) => Obj::tuple(iterate(one)),
        Obj::Expr(e) if is_plain(e) && e.is_a(crate::generated::Tag::Expr) => Obj::tuple(gens),
        Obj::Int(_) | Obj::Bool(_) | Obj::None => Obj::tuple(gens),
        o => not_ported(format!("_analyze_gens of a {}", type_name(o))),
    }
}

/// How Python orders two dense polynomials.
fn compare(a: &Obj, b: &Obj) -> Ordering {
    if let (Obj::List(a), Obj::List(b)) = (a, b) {
        let (a, b) = (a.borrow(), b.borrow());
        let differ = a.iter().zip(b.iter()).find(|(a, b)| !py_eq(a, b));
        return differ.map_or(a.len().cmp(&b.len()), |(a, b)| compare(a, b));
    }
    for o in [a, b] {
        if !matches!(
            own_domain(o),
            Some((_, El::Int(_) | El::Rat(_) | El::Real(_)))
        ) {
            not_ported(format!("the order of a {}", type_name(o)));
        }
    }
    if compare_op(Kind::Lt, a, b).truthy() {
        Ordering::Less
    } else if py_eq(a, b) {
        Ordering::Equal
    } else {
        Ordering::Greater
    }
}

/// `_sort_factors(factors, multiple=...)`.
fn sort_factors(factors: &Obj, multiple: bool) -> Obj {
    let list = |o: &Obj| match o {
        Obj::List(l) => l.borrow().len(),
        _ => not_ported("_sort_factors of other than dense polynomials"),
    };
    let factors = items(factors).unwrap_or_else(|| not_ported("_sort_factors of this object"));
    let mut keyed: Vec<(usize, i64, Obj, Obj)> = factors
        .into_iter()
        .map(|factor| {
            if !multiple {
                return (list(&factor), 0, factor.clone(), factor);
            }
            match items(&factor).as_deref() {
                Some([f, Obj::Int(n)]) if n.as_i64().is_some() => {
                    let n = n.as_i64().expect("small");
                    (list(f), n, f.clone(), factor)
                }
                _ => not_ported("_sort_factors of these factors"),
            }
        })
        .collect();
    keyed.in_order_by(|(l, n, f, _), (m, k, g, _)| (l, n).cmp(&(m, k)).then_with(|| compare(f, g)));
    Obj::list(keyed.into_iter().map(|k| k.3).collect())
}

// ---------------------------------------------------------------------------
// solvers

/// `eqs_to_matrix(eqs_coeffs, eqs_rhs, gens, domain)`.
fn eqs_to_matrix(eqs: &Obj, rhs: &Obj, gens: &Obj, k: &Dom) -> Obj {
    let list = |o: &Obj| items(o).unwrap_or_else(|| not_ported("eqs_to_matrix of this object"));
    let (eqs, rhs, gens) = (list(eqs), list(rhs), list(gens));
    let cols = gens.len() + 1;
    let mut rows = vec![vec![k.zero(); cols]; eqs.len()];
    for ((row, eq), rhs) in rows.iter_mut().zip(&eqs).zip(&rhs) {
        let Obj::Dict(eq) = eq else {
            not_ported("an equation that is no dict");
        };
        for (gen_, c) in eq.borrow().iter() {
            // (the last of two equal generators counts)
            let at = gens.iter().rposition(|g| py_eq(g, gen_));
            let at = at.unwrap_or_else(|| raise(ErrorKind::KeyError, "no such generator"));
            row[at] = convert(k, c);
        }
        row[cols - 1] = k.neg(&convert(k, rhs));
    }
    let shape = (rows.len(), cols);
    domainmatrix::wrap(DomainMatrix::dense(rows, shape, k))
}

// ---------------------------------------------------------------------------
// routes

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.polys.") else {
        return Err(args);
    };
    if let Some(name) = name.strip_prefix("galoistools.") {
        return congruence(name, args);
    }
    Ok(match name {
        "dispersion.dispersionset" => Obj::set(dispersionset(args)),
        "dispersion.dispersion" => dispersion(args),
        "polyconfig.setup" => {
            let [key, value] = args.bind(["key", "value"], 1);
            setup(&key.expect("required"), given(value));
            Obj::None
        }
        "polyconfig.query" => {
            let [key] = args.bind(["key"], 1);
            query(&key.expect("required"))
        }
        // (the settings from the environment, which has none)
        "polyconfig.configure" => {
            args.bind::<0>([], 0);
            rsympy_poly::config::setup(|c| *c = rsympy_poly::config::Config::default());
            Obj::None
        }
        "polyutils._analyze_gens" => {
            let [gens] = args.bind(["gens"], 1);
            analyze_gens(&gens.expect("required"))
        }
        "polyutils._sort_factors" => {
            let multiple = flag(args.take("multiple"), true);
            args.kw.clear();
            let [factors] = args.bind(["factors"], 1);
            sort_factors(&factors.expect("required"), multiple)
        }
        "solvers.eqs_to_matrix" => {
            let names = ["eqs_coeffs", "eqs_rhs", "gens", "domain"];
            let [eqs, rhs, gens, k] = args.bind(names, 4).map(|o| o.expect("required"));
            let Obj::Domain(k) = &k else {
                not_ported("eqs_to_matrix without a domain");
            };
            eqs_to_matrix(&eqs, &rhs, &gens, k)
        }
        _ => return Err(args),
    })
}

fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match o {
        Obj::Expr(e) if matches!(name, "dispersion" | "dispersionset") && Poly::of(e).is_some() => {
            let [g] = args.bind(["g"], 0);
            let pos = vec![o.clone(), g.unwrap_or(Obj::None)];
            call(
                &format!("sympy.polys.dispersion.{name}"),
                Args {
                    name: name.to_string(),
                    pos,
                    kw: vec![],
                },
            )
        }
        _ => Err(args),
    }
}

pub(crate) static AREA: Area = Area {
    call,
    method,
    ..Area::NONE
};
