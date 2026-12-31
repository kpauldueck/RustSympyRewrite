//! Names of the transforms area.

use std::sync::Arc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Expr, UndefData};
use crate::functions;
use crate::generated::ClassId as C;
use crate::integrals::laplace;
use crate::integrals::transforms::{self, Answer, TransformHints, gammas, is_transform};
use crate::matrices::Mat;
use crate::numbers::s;
use crate::parsing::eval::{Args, sympify_expr, type_name};
use crate::parsing::matobj;
use crate::parsing::namespace::NsKind;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr, expr_items, exprs, flag, given, pair, sympified};

use super::Method;

pub(super) const METHODS: &[Method] = &[
    ("doit", is_transform),
    ("rewrite", is_transform),
    ("a", has_factors),
    ("b", has_factors),
];

/// Whether it has the methods `a` and `b`: the factors of the kernel
/// `a*K(b*x*k)`.
fn has_factors(e: &Expr) -> bool {
    factors(e.cls()).is_some()
}

fn factors(cls: C) -> Option<[fn() -> Obj; 2]> {
    let of_sine: [fn() -> Obj; 2] = [
        || {
            let sqrt = |e: &Expr| functions::misc::sqrt(e, None);
            expr(sqrt(&Expr::integer(2)) / sqrt(&s::pi()))
        },
        || expr(s::one()),
    ];
    Some(match cls {
        C::FourierTransform => [|| Obj::Int(1.into()), || expr(Expr::integer(-2) * s::pi())],
        C::InverseFourierTransform => [|| Obj::Int(1.into()), || expr(Expr::integer(2) * s::pi())],
        C::SineTransform
        | C::InverseSineTransform
        | C::CosineTransform
        | C::InverseCosineTransform => of_sine,
        _ => return None,
    })
}

fn answer(a: Answer) -> Obj {
    match a {
        Answer::Value(f) => expr(f),
        Answer::Cond(f, c) => pair(f, c),
        Answer::Plane(f, a, c) => Obj::tuple(vec![expr(f), expr(a), expr(c)]),
        Answer::Strip(f, (a, b), c) => Obj::tuple(vec![expr(f), pair(a, b), expr(c)]),
    }
}

/// The keyword arguments of `doit`, taken out.
fn hints(args: &mut Args) -> TransformHints<'static> {
    let mut take = |k| args.take(k).map(|v| v.truthy());
    TransformHints {
        noconds: take("noconds"),
        simplify: take("simplify"),
        needeval: take("needeval"),
        as_meijerg: take("as_meijerg"),
        integrator: None,
    }
}

/// The `noconds` and `simplify` of the functions for Laplace transforms,
/// which ignore other hints.
fn laplace_hints(args: &mut Args, noconds: bool) -> (bool, bool) {
    let h = hints(args);
    if !args.kw.is_empty() {
        args.kw
            .retain(|(k, _)| k == "plane" || k == "legacy_matrix");
    }
    (h.noconds.unwrap_or(noconds), h.simplify.unwrap_or(false))
}

fn is_matrix(o: &Option<Obj>) -> bool {
    matches!(o, Some(Obj::Matrix(_)))
        || matches!(o, Some(Obj::Expr(e)) if e.class_name().contains("Matrix"))
}

/// A transform as an entry of a matrix, which sympifies tuples.
fn entry(a: Answer) -> Expr {
    sympify_expr(&answer(a))
}

/// `laplace_transform` of a matrix, `each` being that of an entry.
fn laplace_matrix(m: &Mat, noconds: bool, legacy: bool, each: &dyn Fn(&Expr) -> Answer) -> Obj {
    if !noconds && legacy {
        crate::ctx::warn_deprecated();
        return matobj::wrap(m.applyfunc(&mut |f| entry(each(f))));
    }
    let (rows, cols) = m.shape();
    let (mut elements, mut avals, mut conditions) = (Vec::new(), Vec::new(), Vec::new());
    for f in m.flat() {
        match each(&f) {
            Answer::Plane(f, a, c) => {
                elements.push(f);
                avals.push(a);
                conditions.push(c);
            }
            other => elements.push(other.value()),
        }
    }
    if !noconds && elements.is_empty() {
        raise(ErrorKind::ValueError, "not enough values to unpack");
    }
    let new = matobj::wrap(Mat::new(m.cls, rows, cols, elements));
    if noconds {
        return new;
    }
    let plane = crate::functions::minmax::max(avals);
    let cond = crate::logic::boolalg::and(conditions);
    Obj::tuple(vec![new, expr(plane), expr(cond)])
}

/// `cls(f, x, k, ...).doit(**hints)`.
fn transform<const K: usize>(cls: C, names: [&str; K], mut args: Args) -> Obj {
    let h = hints(&mut args);
    let bound = args.bind(names, K);
    if is_matrix(&bound[0]) {
        not_ported("the transform of a matrix");
    }
    let e = functions::call(cls, bound.into_iter().map(sympified).collect());
    answer(transforms::doit(&e, h))
}

/// The two ends of a strip, `None` where there is none.
fn strip(o: Obj) -> [Option<Obj>; 2] {
    let items = match &o {
        Obj::Tuple(t) => t.to_vec(),
        Obj::List(l) => l.borrow().clone(),
        Obj::Expr(e) if e.is_cls(C::Tuple) => exprs(e.args().to_vec()),
        _ => not_ported(format!("a strip that is a {}", type_name(&o))),
    };
    let [a, b] = &items[..] else {
        raise(ErrorKind::ValueError, "wrong number of values to unpack")
    };
    [a, b].map(|x| given(Some(x.clone())))
}

/// The items of a dict whose keys are undefined functions.
fn by_function(o: &Obj) -> Vec<(Arc<UndefData>, Obj)> {
    let Obj::Dict(d) = o else {
        not_ported(format!("an fdict that is a {}", type_name(o)))
    };
    let item = |(k, v): &(Obj, Obj)| match k {
        Obj::UndefFunction(y) => (y.clone(), v.clone()),
        k => not_ported(format!("an fdict with a {} as a key", type_name(k))),
    };
    d.borrow().iter().map(item).collect()
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "sympy.core.function.Subs" && args.pos.len() == 3 && args.kw.is_empty() {
        // (the answers of the Laplace transforms have them)
        let plain = |o: &Obj| matches!(o, Obj::Expr(_) | Obj::Int(_) | Obj::Tuple(_));
        if args.pos.iter().all(plain) {
            let [e, x, p] = args.bind(["expr", "variables", "point"], 3).map(sympified);
            return Ok(expr(crate::subs_node::subs_node(&e, &x, &p)));
        }
    }
    let name = match target
        .strip_prefix("sympy.integrals.laplace.")
        .or_else(|| target.strip_prefix("sympy.integrals.transforms."))
    {
        Some(n) => n,
        None => return Err(args),
    };
    let fxk = ["f", "x", "k"];
    let inverse = ["F", "k", "x"];
    let optional = |o: Option<Obj>| given(o).map(|o| sympify_expr(&o));
    Ok(match name {
        "laplace_transform" => {
            let (noconds, simplify) = laplace_hints(&mut args, false);
            let [f, t, s, legacy] = args.bind(["f", "t", "s", "legacy_matrix"], 3);
            let (t, s) = (sympified(t), sympified(s));
            if let Some(m) = f.as_ref().and_then(matobj::matrix) {
                let each = |f: &Expr| laplace::laplace_transform(f, &t, &s, noconds, simplify);
                return Ok(laplace_matrix(&m, noconds, flag(legacy, true), &each));
            }
            let f = sympified(f);
            answer(laplace::laplace_transform(&f, &t, &s, noconds, simplify))
        }
        "inverse_laplace_transform" => {
            let (noconds, simplify) = laplace_hints(&mut args, true);
            let [f, s, t, plane] = args.bind(["F", "s", "t", "plane"], 3);
            let (s, t) = (sympified(s), sympified(t));
            let plane = optional(plane);
            let transform = |f: &Expr| {
                let plane = plane.as_ref();
                laplace::inverse_laplace_transform(f, &s, &t, plane, noconds, simplify)
            };
            if let Some(m) = f.as_ref().and_then(matobj::matrix) {
                return Ok(matobj::wrap(m.applyfunc(&mut |f| entry(transform(f)))));
            }
            answer(transform(&sympified(f)))
        }
        "InverseLaplaceTransform" => {
            let [f, s, t, plane] = args.bind(["F", "s", "x", "plane"], 3);
            if plane.is_none() {
                raise(
                    ErrorKind::TypeError,
                    "InverseLaplaceTransform.__new__() missing 1 required positional argument: 'plane'",
                );
            }
            let (f, s, t) = (sympified(f), sympified(s), sympified(t));
            expr(transforms::inverse_laplace(
                &f,
                &s,
                &t,
                optional(plane).as_ref(),
            ))
        }
        "InverseMellinTransform" => {
            let bound = args.bind(["F", "s", "x", "a", "b"], 5);
            let [f, s, x, a, b] = bound;
            let (f, s, x) = (sympified(f), sympified(s), sympified(x));
            let (a, b) = (optional(a), optional(b));
            expr(transforms::inverse_mellin(
                &f,
                &s,
                &x,
                (a.as_ref(), b.as_ref()),
            ))
        }
        "laplace_correspondence" => {
            let [f, fdict] = args.bind(["f", "fdict"], 2);
            // (what is no Expr is given back)
            if let Some(Obj::Tuple(_) | Obj::List(_) | Obj::Dict(_) | Obj::Str(_)) = f {
                return Ok(f.expect("just seen"));
            }
            let fdict: Vec<_> = by_function(&fdict.expect("required"))
                .into_iter()
                .map(|(y, v)| match v {
                    Obj::UndefFunction(v) => (y, v),
                    v => not_ported(format!("an fdict with a {} as a value", type_name(&v))),
                })
                .collect();
            expr(laplace::laplace_correspondence(
                &basic(f, "laplace_correspondence"),
                &fdict,
            ))
        }
        "laplace_initial_conds" => {
            let [f, t, fdict] = args.bind(["f", "t", "fdict"], 3);
            let fdict: Vec<_> = by_function(&fdict.expect("required"))
                .into_iter()
                .map(|(y, v)| (y, expr_items(&v, "an fdict")))
                .collect();
            expr(laplace::laplace_initial_conds(
                &basic(f, "laplace_initial_conds"),
                &sympified(t),
                &fdict,
            ))
        }
        "_simplifyconds" => {
            let [e, s, a] = args.bind(["expr", "s", "a"], 3).map(sympified);
            expr(laplace::simplifyconds(&e, &s, &a))
        }
        "_laplace_deep_collect" => {
            let [f, t] = args.bind(["f", "t"], 2);
            let (f, t) = (basic(f, name), basic(t, name));
            expr(laplace::laplace_deep_collect(&f, &t))
        }
        "_fast_inverse_laplace" => {
            let bound = args.bind(["e", "s", "t"], 3);
            let [e, s, t] = bound.map(|o| basic(o, name));
            expr(laplace::fast_inverse_laplace(&e, &s, &t))
        }
        "_complete_the_square_in_denom" => {
            let [f, s] = args.bind(["f", "s"], 2).map(|o| basic(o, name));
            expr(laplace::complete_the_square_in_denom(&f, &s))
        }
        "expand_dirac_delta" => {
            let [e] = args.bind(["expr"], 1).map(|o| basic(o, name));
            laplace::expand_dirac_delta(&e)
        }
        "mellin_transform" => transform(C::MellinTransform, ["f", "x", "s"], args),
        "inverse_mellin_transform" => {
            let h = hints(&mut args);
            let [f, s, x, ends] = args.bind(["F", "s", "x", "strip"], 4);
            if is_matrix(&f) {
                not_ported("the transform of a matrix");
            }
            let [a, b] = strip(ends.expect("required")).map(optional);
            let (f, s, x) = (sympified(f), sympified(s), sympified(x));
            let e = transforms::inverse_mellin(&f, &s, &x, (a.as_ref(), b.as_ref()));
            answer(transforms::doit(&e, h))
        }
        "fourier_transform" => transform(C::FourierTransform, fxk, args),
        "inverse_fourier_transform" => transform(C::InverseFourierTransform, inverse, args),
        "sine_transform" => transform(C::SineTransform, fxk, args),
        "inverse_sine_transform" => transform(C::InverseSineTransform, inverse, args),
        "cosine_transform" => transform(C::CosineTransform, fxk, args),
        "inverse_cosine_transform" => transform(C::InverseCosineTransform, inverse, args),
        "hankel_transform" => transform(C::HankelTransform, ["f", "r", "k", "nu"], args),
        "inverse_hankel_transform" => {
            transform(C::InverseHankelTransform, ["F", "k", "r", "nu"], args)
        }
        "_rewrite_sin" => {
            let [m_n, s, a, _] = args.bind(["m_n", "s", "a", "b"], 4);
            let m_n = expr_items(&m_n.expect("required"), "_rewrite_sin");
            let [m, n] = &m_n[..] else {
                raise(ErrorKind::ValueError, "wrong number of values to unpack")
            };
            let (s, a) = (sympified(s), sympified(a));
            let (x, y, z) = gammas::rewrite_sin((m, n), &s, &a);
            Obj::tuple(exprs(vec![x, y, z]))
        }
        "_rewrite_gamma" => {
            let [f, s, a, b] = args.bind(["f", "s", "a", "b"], 4);
            let (a, b) = (optional(a), optional(b));
            let g = gammas::rewrite_gamma(&basic(f, name), &basic(s, name), a.as_ref(), b.as_ref());
            // (SymPy has lists and tuples here, depending on the branch)
            let params = |(x, y): (Vec<Expr>, Vec<Expr>)| {
                Obj::tuple(vec![Obj::list(exprs(x)), Obj::list(exprs(y))])
            };
            Obj::tuple(vec![
                params(g.a),
                params(g.b),
                expr(g.arg),
                expr(g.exponent),
                expr(g.fac),
            ])
        }
        _ => return Err(args),
    })
}

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if name == "rewrite" {
        return match &args.pos[..] {
            [Obj::Entry(rule)] if rule.kind == NsKind::Type && args.kw.is_empty() => {
                let rule = rule.target.rsplit('.').next().expect("a name");
                expr(e.rewrite(rule))
            }
            [Obj::Str(rule)] if args.kw.is_empty() => expr(e.rewrite(rule)),
            _ => not_ported("the method rewrite with these arguments"),
        };
    }
    if let ("a" | "b", Some([a, b])) = (name, factors(e.cls())) {
        let [] = args.bind([], 0);
        return if name == "a" { a() } else { b() };
    }
    let h = hints(&mut args);
    if !matches!(e.cls(), C::LaplaceTransform | C::InverseLaplaceTransform) && !args.kw.is_empty() {
        not_ported(format!("{}.doit with other hints", e.class_name()));
    }
    if !args.pos.is_empty() {
        raise(
            ErrorKind::TypeError,
            "doit() takes 1 positional argument but more were given",
        );
    }
    answer(transforms::doit(e, h))
}

pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    if !is_transform(e) {
        return None;
    }
    let or_none = |o: Option<Expr>| o.map_or(Obj::None, Obj::Expr);
    Some(match (name, e.cls()) {
        ("function", _) => expr(e.arg(0).clone()),
        ("function_variable", _) => expr(e.arg(1).clone()),
        ("transform_variable", _) => expr(e.arg(2).clone()),
        ("free_symbols", _) => {
            let symbols = e.free_symbols().into_iter().map(expr).collect();
            Obj::set(symbols)
        }
        ("func", _) => crate::parsing::dispatch::object(e.info().path, true),
        ("as_integral", _) => expr(transforms::as_integral(e)),
        ("fundamental_plane", C::InverseLaplaceTransform) => {
            or_none(transforms::fundamental_plane(e))
        }
        ("fundamental_strip", C::InverseMellinTransform) => {
            let (a, b) = transforms::fundamental_strip(e);
            Obj::tuple(vec![or_none(a), or_none(b)])
        }
        _ => return None,
    })
}
