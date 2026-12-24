//! Routes of `sympy.polys.numberfields.galoisgroups`, and the methods
//! `galois_group` of polynomials and algebraic fields.

use rsympy_num::Int;
use rsympy_poly::El;

use crate::combinatorics::named;
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::ClassId as C;
use crate::polys::domains;
use crate::polys::galoisgroups::{self as gg, Name};
use crate::polys::options::Options;
use crate::polys::polytools::poly_from_expr;
use crate::polys::rootoftools::{RootOfOptions, rootof};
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
                Obj::Expr(Poly::new(rep, vec![gen_.clone()]).expr())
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
        (Obj::Domain(k), "alg_field_from_poly") => {
            let [p, alias, index_] = args.bind(["poly", "alias", "root_index"], 1);
            if alias.is_some_and(|a| !matches!(a, Obj::None)) {
                not_ported("an algebraic field with an alias");
            }
            if !(k.is_zz() || k.is_qq()) {
                not_ported("alg_field_from_poly of this domain");
            }
            let i = index_.map_or(Some(-Int::ONE), |i| index(&i));
            let i = i.unwrap_or_else(|| raise(ErrorKind::ValueError, "expected an integer index"));
            let root = rootof(
                &sympify_expr(&p.expect("required")),
                None,
                &crate::expr::Expr::integer(i),
                RootOfOptions {
                    radicals: false,
                    expand: true,
                },
            );
            Ok(Obj::Domain(domains::algebraic_field(&[root])))
        }
        _ => Err(args),
    }
}
