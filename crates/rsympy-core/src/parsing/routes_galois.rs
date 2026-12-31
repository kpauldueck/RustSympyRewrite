//! Routes of `sympy.polys.numberfields.galoisgroups`, and the methods
//! `galois_group` of polynomials and algebraic fields.

use rsympy_poly::El;

use crate::combinatorics::named;
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::ClassId as C;
use crate::polys::galoisgroups::{self as gg, Name};
use crate::polys::options::Options;
use crate::polys::polytools::poly_from_expr;
use crate::polys::{DMP, Poly};

use super::areas::Area;
use super::dispatch;
use super::eval::sympify_expr;
use super::eval::{Args, index};
use super::objects::groups;
use super::pyobj::Obj;

pub(super) static AREA: Area = Area {
    call,
    method,
    ..Area::NONE
};

const PATH: &str = "sympy.polys.numberfields.galoisgroups.";

/// The options of the functions of `galoisgroups`.
struct Settings {
    by_name: bool,
    max_tries: i64,
}

/// `by_name`, `max_tries` and `randomize`. Random transformations end in the
/// same group: the answer is a property of the polynomial.
fn settings(v: [Option<Obj>; 3]) -> Settings {
    let [by_name, max_tries, _] = v;
    Settings {
        by_name: by_name.is_some_and(|o| o.truthy()),
        max_tries: max_tries.map_or(30, |o| match index(&o) {
            Some(n) => n.as_i64().unwrap_or(i64::MAX),
            None => raise(ErrorKind::TypeError, "an integer is required"),
        }),
    }
}

fn group((n, member, alt): Name, by_name: bool) -> Obj {
    let class = format!("S{n}TransitiveSubgroups");
    let g = if by_name {
        dispatch::object(
            &format!("sympy.combinatorics.galois.{class}.{member}"),
            false,
        )
    } else {
        groups::obj(&named::galois(&class, member).expect("a group"))
    };
    Obj::tuple(vec![g, Obj::Bool(alt)])
}

/// A monic polynomial over ZZ, which the inner functions expect.
fn coefficients(o: &Obj) -> Vec<El> {
    match o {
        Obj::Expr(e) => match Poly::of(e) {
            Some(p) if p.is_univariate() && p.dom().is_zz() => p.rep.rep.clone(),
            _ => not_ported("a polynomial that is not over ZZ"),
        },
        _ => not_ported("a polynomial that is not over ZZ"),
    }
}

fn galois_group(mut args: Args) -> Obj {
    let v = ["by_name", "max_tries", "randomize"].map(|n| args.take(n));
    let s = settings(v);
    if args.pos.is_empty() {
        raise(ErrorKind::TypeError, "galois_group() missing argument: 'f'");
    }
    let f = sympify_expr(&args.pos.remove(0));
    let opt = Options::build(&args.pos, &args.kw);
    let (f, _) = poly_from_expr(&f, &opt).unwrap_or_else(|e| e.computation_failed("galois_group"));
    group(gg::galois_group(&f, s.max_tries), s.by_name)
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "sympy.polys.numberfields.galois_resolvents.get_resolvent_by_lookup" {
        let [t, n] = args.bind(["T", "number"], 2);
        let n = index(&n.expect("required")).and_then(|n| n.as_i64());
        let n = n.unwrap_or_else(|| not_ported("a resolvent of this number")) as usize;
        let r = gg::get_resolvent_by_lookup(&coefficients(&t.expect("required")), n);
        return Ok(Obj::list(
            r.iter().map(|c| Obj::Int(c.as_int().clone())).collect(),
        ));
    }
    let Some(name) = target.strip_prefix(PATH) else {
        return Err(args);
    };
    let of_degree = |f: fn(&[El], i64) -> Name, mut args: Args| {
        let [t, max_tries, r] = args.bind(["T", "max_tries", "randomize"], 1);
        let s = settings([None, max_tries, r]);
        Ok(group(
            f(&coefficients(&t.expect("required")), s.max_tries),
            true,
        ))
    };
    match name {
        "galois_group" => Ok(galois_group(args)),
        "_galois_group_degree_3" => of_degree(|t, _| gg::degree_3(t), args),
        "_galois_group_degree_4_root_approx" => of_degree(gg::degree_4_root_approx, args),
        "_galois_group_degree_4_lookup" => of_degree(gg::degree_4_lookup, args),
        "_galois_group_degree_5_hybrid" => of_degree(gg::degree_5_hybrid, args),
        "_galois_group_degree_5_lookup_ext_factor" => {
            of_degree(gg::degree_5_lookup_ext_factor, args)
        }
        "_galois_group_degree_6_lookup" => of_degree(gg::degree_6_lookup, args),
        "tschirnhausen_transformation" => {
            let names = ["T", "max_coeff", "max_tries", "history", "fixed_order"];
            let [t, _, max_tries, history, fixed] = args.bind(names, 1);
            if history.is_some_and(|h| !matches!(h, Obj::None)) {
                not_ported("tschirnhausen_transformation with a history");
            }
            if fixed.is_some_and(|f| !f.truthy()) {
                not_ported("a random transformation");
            }
            let s = settings([None, max_tries, None]);
            let t = t.expect("required");
            let Obj::Expr(e) = &t else {
                not_ported("a transformation of this object")
            };
            let list = coefficients(&t);
            // (the generator of U, SymPy's X, comes first)
            let x = crate::symbol::dummy(Some("X"), &[]);
            let (a, u) = gg::tschirnhausen_transformation(&list, s.max_tries, &mut Vec::new());
            let node = |rep: Vec<El>, gen_: &crate::expr::Expr| {
                let rep = DMP::new(rep, &rsympy_poly::Dom::ZZ, 0);
                Obj::Expr(Poly::new(rep, vec![gen_.clone()]).into_expr())
            };
            let gen_ = Poly::of(e).expect("just seen").gens[0].clone();
            Ok(Obj::tuple(vec![node(a, &gen_), node(u, &x)]))
        }
        _ => Err(args),
    }
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match (obj, name) {
        (Obj::Expr(e), "galois_group") if e.is_cls(C::Poly) || e.is_cls(C::PurePoly) => {
            let s = settings(args.bind(["by_name", "max_tries", "randomize"], 0));
            let p = Poly::of(e).expect("a Poly");
            Ok(group(gg::galois_group(p, s.max_tries), s.by_name))
        }
        (Obj::Domain(rsympy_poly::Dom::Alg(k)), "galois_group") => {
            let s = settings(args.bind(["by_name", "max_tries", "randomize"], 0));
            let rep = DMP::new(k.modulus.clone(), &rsympy_poly::Dom::QQ, 0);
            let p = Poly::new(rep, vec![crate::symbol::symbol("x")]);
            Ok(group(gg::galois_group(&p, s.max_tries), s.by_name))
        }
        _ => Err(args),
    }
}

const RESOLVENT: &str = "sympy.polys.numberfields.galois_resolvents.Resolvent";

/// Whether `o.name(...)` is a method of a `Resolvent` (Python code
/// otherwise) that is computed here.
pub(crate) fn is_native(o: &Obj, name: &str) -> bool {
    matches!(o, Obj::Inst(i) if super::instance::type_path(i) == RESOLVENT)
        && matches!(
            name,
            "eval_for_poly" | "round_roots_to_integers_for_poly" | "approximate_roots_of_poly"
        )
}

/// `o.name(...)`, if [`is_native`].
pub(crate) fn native_method(o: &Obj, name: &str, args: &Args) -> Option<Obj> {
    is_native(o, name).then(|| resolvent_method(o, name, args.clone()))
}

/// The methods of a `Resolvent` that SymPy computes with mpmath's numbers,
/// from exact approximations of the roots.
fn resolvent_method(obj: &Obj, name: &str, mut args: Args) -> Obj {
    let attr = |n: &str| super::eval::getattr(obj, n);
    let xs: Vec<crate::expr::Expr> = match attr("X") {
        Obj::Tuple(t) => t.iter().map(sympify_expr).collect(),
        Obj::List(l) => l.borrow().iter().map(sympify_expr).collect(),
        _ => not_ported("a resolvent with these variables"),
    };
    let f = sympify_expr(&attr("F"));
    let p = Poly::from_expr(&f, &Options::with_gens(&xs));
    let terms = p.terms(None);
    // (r terms of degree t; their signs are not in the native resolvent)
    let (count, degree) = (terms.len() as i64, terms[0].0.iter().sum::<i64>());
    let negative = terms.iter().any(|(_, c)| c.is_negative() != Some(false));
    let f: Vec<Vec<usize>> = (terms.into_iter())
        .map(|(m, _)| {
            (m.iter().enumerate())
                .flat_map(|(k, e)| rsympy_num::limit::repeated(k, *e as usize))
                .collect()
        })
        .collect();
    let s: Vec<Vec<usize>> = match attr("s") {
        Obj::List(l) => (l.borrow().iter())
            .map(|o| match o {
                Obj::Expr(e) => e.permutation().map(<[usize]>::to_vec),
                _ => None,
            })
            .collect::<Option<_>>()
            .unwrap_or_else(|| not_ported("a resolvent with these permutations")),
        _ => not_ported("a resolvent with these permutations"),
    };
    let ms = s.len() as i64;
    let r = gg::Resolvent0::new(f, s);
    fn unsure<T>() -> T {
        not_ported("rounding these roots of a resolvent as SymPy does")
    }
    let poly = |t: Option<Obj>| match t.expect("required") {
        Obj::Expr(e) => match Poly::of(&e) {
            Some(p) if p.is_univariate() && p.dom().is_zz() => p.clone(),
            _ => not_ported("a resolvent for a polynomial that is not over ZZ"),
        },
        _ => not_ported("a resolvent for this object"),
    };
    let zz = |a: &El| Obj::Int(a.as_int().clone());
    if negative && name != "approximate_roots_of_poly" {
        not_ported("a resolvent of a form with negative coefficients");
    }
    match name {
        "approximate_roots_of_poly" => {
            let [t, target] = args.bind(["T", "target"], 1);
            let coeffs = match target {
                None => true,
                Some(Obj::Str(s)) => &*s == "coeffs",
                Some(_) => not_ported("this target"),
            };
            let (p, roots) = gg::approximate_roots_mpmath(&poly(t), count, ms, degree, coeffs);
            let k = rsympy_poly::Dom::CC(p);
            let item = |z: rsympy_mpf::Mpc| super::polyobj::elem(&k, El::Cplx(Box::new(z)));
            Obj::list(roots.into_iter().map(item).collect())
        }
        "eval_for_poly" => {
            let [t, find] = args.bind(["T", "find_integer_root"], 1);
            let find = find.is_some_and(|f| f.truthy());
            let (coeffs, root) = r.eval_for_poly(&poly(t), find).unwrap_or_else(unsure);
            let coeffs = Obj::list(coeffs.iter().map(zz).collect());
            let (a, i) = match root {
                Some((a, i)) => (zz(&a), Obj::Int((i as i64).into())),
                None => (Obj::None, Obj::None),
            };
            Obj::tuple(vec![coeffs, a, i])
        }
        _ => {
            let [t] = args.bind(["T"], 1);
            let roots = r
                .round_roots_to_integers_for_poly(&poly(t))
                .unwrap_or_else(unsure);
            let items = roots
                .iter()
                .map(|(i, a)| (Obj::Int((*i as i64).into()), zz(a)));
            Obj::dict(items.collect())
        }
    }
}
