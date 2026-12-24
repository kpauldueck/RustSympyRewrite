//! The special functions by name, beyond [`super::routes`]: the classes
//! whose arguments are lists (`hyper`, `meijerg`, the splines), the
//! functions that are no classes (`E1`, `Ynm_c`, `jn_zeros`, ...), and the
//! attributes of these classes.

use std::cmp::Ordering;

use crate::compare::{SortKey, default_sort_key, key_lt, nodes};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::special::{bessel, bsplines, errors, hyper, orthogonal, spherical};
use crate::functions::{self, FunctionClass, HintValue, Hints, head_of};
use crate::generated::{ClassId as C, Tag};
use crate::numerically::{self, Answer, Rect, Tol};

use super::eval::{Args, index, is_plain, sympify_expr, type_error, type_name};
use super::pyobj::Obj;

/// The methods of [`call_method`]: those the classes here define, which
/// `Expr` does not have.
pub(super) const METHODS: &[&str] = &[
    "_eval_expand_func",
    "get_period",
    "integrand",
    "inverse",
    "is_simple",
];

/// `for x in o` of a list, tuple or SymPy tuple; Python's `TypeError` for
/// what has no items.
fn items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::Expr(e) if matches!(e.cls(), C::Tuple | C::TupleArg) => {
            e.args().iter().cloned().map(Obj::Expr).collect()
        }
        Obj::Expr(e) if is_plain(e) && !e.is_a(Tag::Set) => {
            type_error(format!("'{}' object is not iterable", e.class_name()))
        }
        Obj::Int(_) | Obj::Float(_) | Obj::Bool(_) | Obj::None => {
            type_error(format!("'{}' object is not iterable", type_name(o)))
        }
        _ => super::dispatch::iterate(o),
    }
}

/// The items as SymPy objects.
fn exprs(o: &Obj) -> Vec<Expr> {
    items(o).iter().map(sympify_expr).collect()
}

/// `list(ordered(o))`, sympified: `ordered` sees the Python numbers, whose
/// floats count as a whole node where a Float is half a one.
fn python_ordered(o: &Obj) -> Vec<Expr> {
    let mut v: Vec<(f64, SortKey, Expr)> = items(o)
        .iter()
        .map(|x| {
            let e = sympify_expr(x);
            let count = match x {
                Obj::Expr(e) => nodes(e),
                _ => 1.0,
            };
            (count, default_sort_key(&e, None), e)
        })
        .collect();
    v.sort_by(|(m, a, _), (n, b, _)| {
        m.total_cmp(n).then_with(|| {
            if key_lt(a, b) {
                Ordering::Less
            } else if key_lt(b, a) {
                Ordering::Greater
            } else {
                Ordering::Equal
            }
        })
    });
    v.into_iter().map(|(_, _, e)| e).collect()
}

fn tuple(v: Vec<Expr>) -> Expr {
    crate::containers::tuple(v)
}

fn int(o: Option<Obj>, what: &str) -> i64 {
    let o = o.expect("required");
    index(&o)
        .and_then(|i| i.as_i64())
        .filter(|i| i.unsigned_abs() < 1 << 20)
        .unwrap_or_else(|| not_ported(format!("{what} of this type or size")))
}

/// The tolerance argument of `comp` and the functions with one.
fn tolerance(o: Option<&Obj>, default: Tol) -> Tol {
    match o {
        None => default,
        Some(Obj::None) => Tol::Precision,
        Some(Obj::Str(t)) if t.is_empty() => Tol::Text,
        Some(o) if o.truthy() => Tol::Number(sympify_expr(o)),
        Some(_) => not_ported("a tolerance of zero"),
    }
}

/// `str(o)` of a number.
fn str_of(o: &Obj) -> String {
    match o {
        Obj::Expr(e) => e.to_string(),
        Obj::Int(_) | Obj::Float(_) => format!("{o:?}"),
        o => not_ported(format!("str() of a {}", type_name(o))),
    }
}

/// The number checks of `sympy.core.random`, and `comp`.
fn call_numerical(target: &str, mut args: Args) -> Result<Obj, Args> {
    fn rect(v: [Option<Obj>; 4]) -> Rect {
        // Python's arithmetic of ints and floats, or SymPy's
        let python = !v.iter().flatten().any(|o| matches!(o, Obj::Expr(_)));
        let side = |o: Option<Obj>, default: i64| match o {
            Some(o @ Obj::Expr(_)) => sympify_expr(&o),
            Some(o @ Obj::Float(_)) => sympify_expr(&o),
            o => {
                let i = o.map_or(default, |o| int(Some(o), "a side of the rectangle"));
                if python {
                    #[allow(clippy::cast_precision_loss)] // (below 2**20)
                    sympify_expr(&Obj::Float(i as f64))
                } else {
                    Expr::integer(i)
                }
            }
        };
        let [a, b, c, d] = v;
        Rect {
            a: side(a, 2),
            b: side(b, -1),
            c: side(c, 3),
            d: side(d, 1),
        }
    }
    let answer = |a: Answer| match a {
        Answer::Python(b) => Obj::Bool(b),
        a => Obj::Expr(a.into()),
    };
    let default = || Tol::Number(sympify_expr(&Obj::Float(1.0e-6)));
    let sym = |o: Option<Obj>| sympify_expr(&o.expect("required"));
    Ok(match target {
        "sympy.core.random.random_complex_number" => {
            let [a, b, c, d, rational, _tolerance] =
                args.bind(["a", "b", "c", "d", "rational", "tolerance"], 0);
            if rational.is_some_and(|r| r.truthy()) {
                not_ported("nsimplify");
            }
            Obj::Expr(numerically::random_complex_number(&rect([a, b, c, d])))
        }
        "sympy.core.random.verify_numerically" => {
            let [f, g, z, tol, a, b, c, d] =
                args.bind(["f", "g", "z", "tol", "a", "b", "c", "d"], 2);
            let z = match z {
                None | Some(Obj::None) => None,
                Some(Obj::Expr(z)) if z.is_a(Tag::Symbol) => Some(vec![z]),
                Some(z) => Some(items(&z).iter().map(sympify_expr).collect()),
            };
            answer(numerically::verify_numerically(
                &sym(f),
                &sym(g),
                z.as_deref(),
                &tolerance(tol.as_ref(), default()),
                &rect([a, b, c, d]),
            ))
        }
        "sympy.core.random.test_derivative_numerically" => {
            let [f, z, tol, a, b, c, d] = args.bind(["f", "z", "tol", "a", "b", "c", "d"], 2);
            answer(numerically::test_derivative_numerically(
                &sym(f),
                &sym(z),
                &tolerance(tol.as_ref(), default()),
                &rect([a, b, c, d]),
            ))
        }
        "sympy.core.numbers.comp" => {
            let [z1_arg, z2, tol] = args.bind(["z1", "z2", "tol"], 2);
            let z1 = sym(z1_arg.clone());
            if let Some(Obj::Str(z2)) = &z2 {
                if crate::evalf::pure_complex(&z1, true).is_none() {
                    raise(
                        ErrorKind::ValueError,
                        "when z2 is a str z1 must be a Number",
                    );
                }
                return Ok(Obj::Bool(z1.to_string() == **z2));
            }
            let tol = tolerance(tol.as_ref(), Tol::Precision);
            if matches!(tol, Tol::Text) {
                // str() of Python's float is its repr
                let z1_ = z1_arg.expect("required");
                let z2 = z2.expect("required");
                return Ok(Obj::Bool(
                    !z1_.truthy() && !z2.truthy() || str_of(&z1_) == str_of(&z2),
                ));
            }
            answer(numerically::comp(&z1, &sym(z2), &tol))
        }
        _ => return Err(args),
    })
}

/// Calls the function or class called `target`, if it is one of these.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.functions.special.") else {
        return call_numerical(target, args);
    };
    let required = |o: Option<Obj>| sympify_expr(&o.expect("required"));
    Ok(match name {
        "hyper.hyper" => {
            let evaluate = args.take("evaluate");
            let [ap, bq, z] = args.bind(["ap", "bq", "z"], 3);
            let (ap, bq) = (ap.expect("required"), bq.expect("required"));
            let evaluate = evaluate.map(|v| v.truthy());
            if evaluate.unwrap_or_else(crate::ctx::evaluate) {
                let args = vec![tuple(exprs(&ap)), tuple(exprs(&bq)), required(z)];
                return Ok(Obj::Expr(functions::call_with(C::Hyper, args, evaluate)));
            }
            let (ap, bq) = (python_ordered(&ap), python_ordered(&bq));
            Obj::Expr(hyper::hyper_ordered(&ap, &bq, &required(z), evaluate))
        }
        "hyper.meijerg" => {
            let evaluate = args.take("evaluate").map(|v| v.truthy());
            args.no_more_keywords();
            let pair = |o: &Obj| match &items(o)[..] {
                [a, b] => [python_ordered(a), python_ordered(b)],
                _ => type_error("wrong argument"),
            };
            let list = python_ordered;
            let (parts, z) = match &args.pos[..] {
                [an, ap, bm, bq, z] => ([list(an), list(ap), list(bm), list(bq)], z),
                [a, b, z] => {
                    let ([an, ap], [bm, bq]) = (pair(a), pair(b));
                    ([an, ap, bm, bq], z)
                }
                _ => type_error("args must be either as, as', bs, bs', z or as, bs, z"),
            };
            Obj::Expr(hyper::meijerg_ordered(parts, &sympify_expr(z), evaluate))
        }
        "tensor_functions.Eijk" => {
            let evaluate = args.take("evaluate").map(|v| v.truthy());
            args.no_more_keywords();
            Obj::Expr(functions::call_with(
                C::LeviCivita,
                args.sympify(),
                evaluate,
            ))
        }
        "error_functions.E1" => {
            let [z] = args.bind(["z"], 1);
            Obj::Expr(errors::e1(&required(z)))
        }
        "spherical_harmonics.Ynm_c" => {
            let [n, m, theta, phi] = args.bind(["n", "m", "theta", "phi"], 4);
            Obj::Expr(spherical::ynm_c(
                &required(n),
                &required(m),
                &required(theta),
                &required(phi),
            ))
        }
        "polynomials.jacobi_normalized" => {
            let [n, a, b, x] = args.bind(["n", "a", "b", "x"], 4);
            Obj::Expr(orthogonal::jacobi_normalized(
                &required(n),
                &required(a),
                &required(b),
                &required(x),
            ))
        }
        "bessel.jn_zeros" => {
            let [n, k, method, dps] = args.bind(["n", "k", "method", "dps"], 2);
            match &method {
                None => {}
                Some(Obj::Str(m)) if &**m == "sympy" => {}
                Some(Obj::Str(m)) if &**m == "scipy" => not_ported("jn_zeros with scipy"),
                Some(_) => raise(ErrorKind::NotImplementedError, "Unknown method."),
            }
            let dps = if dps.is_some() { int(dps, "dps") } else { 15 };
            let zeros = bessel::jn_zeros(&required(n), int(k, "a number of zeros"), dps);
            Obj::list(zeros.into_iter().map(Obj::Expr).collect())
        }
        "bsplines.bspline_basis" => {
            let [d, knots, n, x] = args.bind(["d", "knots", "n", "x"], 4);
            let knots = knots.expect("required");
            if matches!(knots, Obj::List(_)) {
                type_error("unhashable type: 'list'"); // (it is cached)
            }
            let knots = exprs(&knots);
            let (d, n) = (int(d, "a degree"), int(n, "an index"));
            Obj::Expr(bsplines::bspline_basis(d, &knots, n, &required(x)))
        }
        "bsplines.bspline_basis_set" => {
            let [d, knots, x] = args.bind(["d", "knots", "x"], 3);
            let knots = exprs(&knots.expect("required"));
            let set = bsplines::bspline_basis_set(int(d, "a degree"), &knots, &required(x));
            Obj::list(set.into_iter().map(Obj::Expr).collect())
        }
        "bsplines.interpolating_spline" => {
            let [d, x, xs, ys] = args.bind(["d", "x", "X", "Y"], 4);
            let list = |o: Option<Obj>| exprs(&o.expect("required"));
            Obj::Expr(bsplines::interpolating_spline(
                &required(d),
                &required(x),
                &list(xs),
                &list(ys),
            ))
        }
        _ => return Err(args),
    })
}

/// Whether `e.name` can be handed out as a bound method.
pub(super) fn is_method_of(e: &Expr, name: &str) -> bool {
    match name {
        "get_period" | "integrand" => e.is_cls(C::Meijerg),
        "is_simple" => e.is_cls(C::DiracDelta),
        "_eval_expand_func" | "inverse" => e.is_a(Tag::Function) && !e.is_a(Tag::AppliedUndef),
        _ => false,
    }
}

/// `e.name(*args, **kwargs)` for [`METHODS`].
pub(super) fn call_method(e: &Expr, name: &str, args: &mut Args) -> Obj {
    Obj::Expr(match name {
        "get_period" => {
            args.bind::<0>([], 0);
            hyper::get_period(e)
        }
        "integrand" => {
            let [s] = args.bind(["s"], 1);
            hyper::integrand(e, &sympify_expr(&s.expect("required")))
        }
        "is_simple" => {
            let [x] = args.bind(["x"], 1);
            let x = sympify_expr(&x.expect("required"));
            return Obj::Bool(crate::functions::delta::is_simple(e, &x));
        }
        "inverse" => {
            let [i] = args.bind(["argindex"], 0);
            let i = i.map_or(1, |i| int(Some(i), "an argindex"));
            return match head_of(e).inverse(e, usize::try_from(i).unwrap_or(0)) {
                FunctionClass::Undefined(f) => Obj::UndefFunction(f),
                FunctionClass::Defined(c) => super::routes::class_named(c),
            };
        }
        _ => {
            let mut hints = Hints::default();
            for (k, v) in std::mem::take(&mut args.kw) {
                hints.set(&k, HintValue::Bool(v.truthy()));
            }
            args.bind::<0>([], 0);
            functions::eval_expand_of(e, "func", &hints)
                .unwrap_or_else(|| not_ported("this _eval_expand_func"))
        }
    })
}

/// `e.name` for the properties these classes define.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let arg = |i: usize| Some(Obj::Expr(e.arg(i).clone()));
    let params = |v: &[Expr]| Some(Obj::Expr(tuple(v.to_vec())));
    match (e.cls(), name) {
        (C::KroneckerDelta, "delta_range") => match e.args().get(2) {
            Some(r) => Some(Obj::Expr(r.clone())),
            None => Some(Obj::None),
        },
        (C::KroneckerDelta, "indices") => {
            let indices = e.args()[..2].iter().cloned().map(Obj::Expr);
            Some(Obj::tuple(indices.collect()))
        }
        // (no symbol here has the assumptions `below_fermi` and
        // `above_fermi`: see `tensor.rs`)
        (
            C::KroneckerDelta,
            "is_above_fermi" | "is_below_fermi" | "indices_contain_equal_information",
        ) => Some(Obj::Bool(true)),
        (C::KroneckerDelta, "is_only_above_fermi" | "is_only_below_fermi") => {
            Some(Obj::Bool(false))
        }
        (C::KroneckerDelta, "preferred_index") => arg(0),
        (C::KroneckerDelta, "killable_index") => arg(1),
        (C::Hyper, _) => match name {
            "argument" => arg(2),
            "ap" => params(e.arg(0).args()),
            "bq" => params(e.arg(1).args()),
            "_diffargs" => params(&[e.arg(0).args(), e.arg(1).args()].concat()),
            "eta" => Some(Obj::Expr(hyper::eta(e))),
            "radius_of_convergence" => Some(Obj::Expr(hyper::radius_of_convergence(e))),
            "convergence_statement" => Some(Obj::Expr(hyper::convergence_statement(e))),
            _ => None,
        },
        (C::Meijerg, _) => {
            let p = hyper::params(e);
            let (ap, bq) = p.all();
            match name {
                "argument" => arg(2),
                "an" => params(&p.0[0]),
                "aother" => params(&p.0[1]),
                "bm" => params(&p.0[2]),
                "bother" => params(&p.0[3]),
                "ap" => params(&ap),
                "bq" => params(&bq),
                "_diffargs" => params(&[ap, bq].concat()),
                "nu" => Some(Obj::Expr(hyper::nu(e))),
                "delta" => Some(Obj::Expr(hyper::delta(e))),
                _ => None,
            }
        }
        (
            C::Besselj
            | C::Bessely
            | C::Besseli
            | C::Besselk
            | C::Hankel1
            | C::Hankel2
            | C::Jn
            | C::Yn
            | C::Hn1
            | C::Hn2,
            "order" | "argument",
        ) => arg(usize::from(name == "argument")),
        _ => None,
    }
}
