//! Routes of `simplify.fu` and `simplify.trigsimp`: see [`super::routes`].

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::fu::{self, PowerLimit};
use crate::functions::{application::FunctionClass, head, hook_owner};
use crate::generated::CLASSES;
use crate::generated_function::Hook;
use crate::random::{self, Comparison, Region};
use crate::trigsimp::{self, GroebnerOptions, Hint, OldOptions, TrigsimpMethod, TrigsimpOptions};

use super::dispatch;
use super::eval::{Args, basic_class, py_eq, is_plain, sympify_expr, type_error, type_name};
use super::namespace::{NsEntry, NsKind};
use super::pyobj::Obj;
use super::routes::{basic, expr, expr_items, flag, given, small, string, sympified};

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.simplify.fu.") {
        return call_fu(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.simplify.trigsimp.") {
        return call_trigsimp(name, args);
    }
    match target {
        "sympy.core.random.verify_numerically"
        | "sympy.core.random.test_derivative_numerically"
        | "sympy.core.random.seed"
        | "sympy.core.random.random_complex_number"
        | "sympy.core.numbers.comp" => Ok(call_random(target, args)),
        _ => Err(args),
    }
}

/// `core.random` and `core.numbers.comp`, which tests check results with.
fn call_random(target: &str, mut args: Args) -> Obj {
    let result = |c: Comparison| match c {
        Comparison::Python(b) => Obj::Bool(b),
        Comparison::Sympy(e) => expr(e),
    };
    let region = |bounds: [Option<Obj>; 4]| {
        let Region(mut sides) = Region::default();
        for (side, given) in sides.iter_mut().zip(bounds) {
            if let Some(given) = given {
                *side = sympify_expr(&given);
            }
        }
        Region(sides)
    };
    match target {
        "sympy.core.random.verify_numerically" => {
            let [f, g, z, tol, a, b, c, d] =
                args.bind(["f", "g", "z", "tol", "a", "b", "c", "d"], 2);
            let z = given(z).map(|z| match &z {
                Obj::Expr(x) if x.is_Symbol() => vec![x.clone()],
                z => expr_items(z, "verify_numerically"),
            });
            let tol = tol.map_or_else(
                || crate::numbers::float_from_f64(1e-6),
                |t| sympify_expr(&t),
            );
            let (f, g) = (sympified(f), sympified(g));
            result(random::verify_numerically(
                &f,
                &g,
                z,
                &tol,
                &region([a, b, c, d]),
            ))
        }
        "sympy.core.random.test_derivative_numerically" => {
            let [f, z, tol, a, b, c, d] = args.bind(["f", "z", "tol", "a", "b", "c", "d"], 2);
            let tol = tol.map_or_else(
                || crate::numbers::float_from_f64(1e-6),
                |t| sympify_expr(&t),
            );
            result(random::test_derivative_numerically(
                &basic(f, "test_derivative_numerically"),
                &basic(z, "test_derivative_numerically"),
                &tol,
                &region([a, b, c, d]),
            ))
        }
        "sympy.core.random.seed" => {
            let [seed] = args.bind(["seed"], 1);
            let Some(Obj::Int(seed)) = seed else {
                not_ported("random.seed of anything but an int");
            };
            crate::ctx::with_nt(|nt| nt.rng.seed(&seed));
            Obj::None
        }
        "sympy.core.random.random_complex_number" => {
            let [a, b, c, d, rational, tolerance] =
                args.bind(["a", "b", "c", "d", "rational", "tolerance"], 0);
            if flag(rational, false) {
                let tolerance = given(tolerance).map(|t| super::routes_cse::read_tolerance(&t));
                let region = region([a, b, c, d]);
                return expr(random::random_rational_complex_number(&region, tolerance));
            }
            expr(random::random_complex_number(&region([a, b, c, d])))
        }
        _ => {
            let [z1, z2, tol] = args.bind(["z1", "z2", "tol"], 2);
            let (z1, z2) = (z1.expect("required"), z2.expect("required"));
            if let Obj::Str(text) = &z2 {
                let z1 = sympify_expr(&z1);
                if crate::evalf::pure_complex(&z1, true).is_none() {
                    raise(
                        ErrorKind::ValueError,
                        "when z2 is a str z1 must be a Number",
                    );
                }
                return Obj::Bool(z1.to_string() == **text);
            }
            let tol = given(tol);
            if matches!(&tol, Some(Obj::Str(t)) if t.is_empty()) {
                let str = dispatch::object("builtins.str", true);
                let text = |z: &Obj| dispatch::call(&str, vec![z.clone()], vec![]);
                let zeros = !z1.truthy() && !z2.truthy();
                return Obj::Bool(zeros || py_eq(&text(&z1), &text(&z2)));
            }
            let python = ![Some(&z1), Some(&z2), tol.as_ref()]
                .iter()
                .any(|o| matches!(o, Some(Obj::Expr(_))));
            let tol = tol.map(|t| sympify_expr(&t));
            match random::comp(&sympify_expr(&z1), &sympify_expr(&z2), tol.as_ref()) {
                c if python => Obj::Bool(c.truthy()),
                c => result(c),
            }
        }
    }
}

/// The functions of `simplify.fu`.
fn call_fu(name: &str, mut args: Args) -> Result<Obj, Args> {
    let small_int = |i: i64| Obj::Int(rsympy_num::Int::from(i));
    let limited: Option<fn(&Expr, PowerLimit) -> Expr> = match name {
        "TR5" => Some(fu::tr5_with),
        "TR6" => Some(fu::tr6_with),
        "TR15" => Some(fu::tr15_with),
        "TR16" => Some(fu::tr16_with),
        "TR22" => Some(fu::tr22_with),
        _ => None,
    };
    if let Some(f) = limited {
        let [rv, max, pow] = args.bind(["rv", "max", "pow"], 1);
        let default = PowerLimit::default();
        let limit = PowerLimit {
            max: max.map_or(default.max, |m| small(&m, "a largest exponent")),
            pow: flag(pow, default.pow),
        };
        return Ok(expr(f(&basic(rv, name), limit)));
    }
    let staged: Option<fn(&Expr, bool) -> Expr> = match name {
        "TR8" => Some(fu::tr8_with),
        "TR10" => Some(fu::tr10_with),
        "TR12" => Some(fu::tr12_with),
        "TR14" => Some(fu::tr14_with),
        _ => None,
    };
    if let Some(f) = staged {
        let [rv, first] = args.bind(["rv", "first"], 1);
        return Ok(expr(f(&basic(rv, name), flag(first, true))));
    }
    Ok(match name {
        "TR2i" => {
            let [rv, half] = args.bind(["rv", "half"], 1);
            expr(fu::tr2i_with(&basic(rv, name), flag(half, false)))
        }
        "TR11" => {
            let [rv, base] = args.bind(["rv", "base"], 1);
            let rv = basic(rv, name);
            expr(match given(base) {
                Some(base) => fu::tr11_base(&rv, &sympified(Some(base))),
                None => fu::tr11(&rv),
            })
        }
        "_TR11" => {
            let [rv] = args.bind(["rv"], 1);
            expr(fu::tr11_half(&basic(rv, name)))
        }
        "TRpower" => {
            let [rv] = args.bind(["rv"], 1);
            expr(fu::tr_power(&basic(rv, name)))
        }
        "sincos_to_sum" => {
            let [e] = args.bind(["expr"], 1);
            expr(fu::sincos_to_sum(&basic(e, name)))
        }
        "fu" => {
            let [rv, measure] = args.bind(["rv", "measure"], 1);
            if measure.is_some() {
                not_ported("fu with a measure that is a Python function");
            }
            expr(fu::fu(&sympified(rv)))
        }
        "trig_split" => {
            let [a, b, two] = args.bind(["a", "b", "two"], 2);
            let (a, b) = (sympified(a), sympified(b));
            match fu::trig_split(&a, &b, flag(two, false)) {
                None => Obj::None,
                Some(t) => Obj::tuple(vec![
                    expr(t.gcd),
                    small_int(t.n1),
                    small_int(t.n2),
                    expr(t.a),
                    expr(t.b),
                    Obj::Bool(t.same),
                ]),
            }
        }
        "as_f_sign_1" => {
            let [e] = args.bind(["e"], 1);
            match fu::as_f_sign_1(&basic(e, name)) {
                None => Obj::None,
                Some(m) => {
                    let sign = if m.exact {
                        expr(Expr::integer(m.s))
                    } else {
                        small_int(m.s)
                    };
                    Obj::tuple(vec![expr(m.g), expr(m.a), sign])
                }
            }
        }
        "_osborne" | "_osbornei" => {
            let [e, d] = args.bind(["e", "d"], 2);
            let (e, d) = (basic(e, name), basic(d, name));
            let f = if name == "_osborne" {
                fu::osborne
            } else {
                fu::osbornei
            };
            expr(f(&e, &d))
        }
        _ => {
            let Some((_, f)) = fu::FU.iter().find(|(n, _)| *n == name) else {
                return Err(args);
            };
            let [rv] = args.bind(["rv"], 1);
            expr(f(&basic(rv, name)))
        }
    })
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &["trigsimp"];

/// The modules of the classes [`class_inverse`] knows.
const INVERSE_MODULES: [&str; 2] = [
    "sympy.functions.elementary.trigonometric.",
    "sympy.functions.elementary.hyperbolic.",
];

/// Whether `inverse` of this class is one of those that do not use `self`.
pub(super) fn has_inverse(e: &NsEntry) -> bool {
    INVERSE_MODULES.iter().any(|m| e.target.starts_with(m))
        && basic_class(e).is_some_and(|c| {
            head(c).class_id() == c && !hook_owner(head(c), Hook::Inverse).is_empty()
        })
}

/// `cls.inverse(self, argindex=1)`, called on the class.
pub(super) fn class_inverse(class: &Obj, mut args: Args) -> Obj {
    let [_self, argindex] = args.bind(["self", "argindex"], 1);
    let argindex = argindex.map_or(1, |i| small(&i, "argindex"));
    let Obj::Entry(entry) = class else {
        unreachable!("getattr made it for a class");
    };
    let class = basic_class(entry).expect("has_inverse");
    let argindex = usize::try_from(argindex).unwrap_or(usize::MAX);
    match head(class).inverse(&crate::numbers::s::zero(), argindex) {
        FunctionClass::Defined(c) => {
            let name = CLASSES[c as usize].name;
            let module = entry.target.rsplit_once('.').expect("a path").0;
            dispatch::object(&format!("{module}.{name}"), true)
        }
        FunctionClass::Undefined(_) => unreachable!("the inverse of a known function"),
    }
}

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        // Expr.trigsimp(**args)
        "trigsimp" => {
            if !args.pos.is_empty() {
                type_error("trigsimp() takes 1 positional argument");
            }
            args.pos.push(expr(e.clone()));
            trigsimp_function(args)
        }
        _ => not_ported(format!("the method {name}")),
    }
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}

// ---------------------------------------------------------------------------
// simplify.trigsimp

/// The functions of `simplify.trigsimp`.
fn call_trigsimp(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "trigsimp" => trigsimp_function(args),
        "exptrigsimp" => {
            let [e] = args.bind(["expr"], 1);
            expr(trigsimp::exptrigsimp(&basic(e, name)))
        }
        "futrig" => {
            let hyper = args.take("hyper");
            args.kw.clear(); // (**kwargs that nothing reads)
            let [e] = args.bind(["e"], 1);
            expr(trigsimp::futrig(&sympified(e), flag(hyper, true)))
        }
        "trigsimp_groebner" => {
            let [e, hints, quick, order, polynomial] =
                args.bind(["expr", "hints", "quick", "order", "polynomial"], 1);
            let options = groebner_options(hints, quick, order, polynomial);
            expr(trigsimp::trigsimp_groebner(&basic(e, name), &options))
        }
        "trigsimp_old" => {
            let first = flag(args.take("first"), true);
            let options = trigsimp_options(&mut args);
            let [e] = args.bind(["expr"], 1);
            let options = OldOptions {
                first,
                method: options.method,
                deep: options.deep,
                recursive: options.recursive,
                compare: options.compare,
                groebner: options.groebner,
            };
            expr(trigsimp::trigsimp_old(&basic(e, name), &options))
        }
        _ => return Err(args),
    })
}

/// `trigsimp(expr, inverse=False, **opts)`.
fn trigsimp_function(mut args: Args) -> Obj {
    let mut options = trigsimp_options(&mut args);
    let [e, inverse] = args.bind(["expr", "inverse"], 1);
    options.inverse = flag(inverse, false);
    expr(trigsimp::trigsimp_with(&sympified(e), &options))
}

/// Takes the options of `trigsimp`'s methods out of the keywords.
fn trigsimp_options(args: &mut Args) -> TrigsimpOptions {
    if args.take("measure").is_some() {
        not_ported("trigsimp with a measure");
    }
    let mut given_flag = |name: &str| args.take(name).map(|v| v.truthy());
    let (deep, recursive) = (given_flag("deep"), given_flag("recursive"));
    let (compare, first) = (given_flag("compare"), given_flag("first"));
    let old = given_flag("old").unwrap_or(false);
    let method = args.take("method").map(|m| match &m {
        Obj::Str(m) => match &**m {
            "matching" => TrigsimpMethod::Matching,
            "groebner" => TrigsimpMethod::Groebner,
            "combined" => TrigsimpMethod::Combined,
            "fu" => TrigsimpMethod::Fu,
            "old" => TrigsimpMethod::Old,
            m => raise(ErrorKind::KeyError, m.to_string()),
        },
        m => not_ported(format!("a trigsimp method that is a {}", type_name(m))),
    });
    TrigsimpOptions {
        inverse: false,
        old,
        method,
        deep,
        recursive,
        compare,
        first,
        groebner: groebner_options(
            args.take("hints"),
            args.take("quick"),
            args.take("order"),
            args.take("polynomial"),
        ),
    }
}

fn groebner_options(
    hints: Option<Obj>,
    quick: Option<Obj>,
    order: Option<Obj>,
    polynomial: Option<Obj>,
) -> GroebnerOptions {
    GroebnerOptions {
        hints: hints.map(|h| super::dispatch::iterate(&h).iter().map(hint).collect()),
        quick: quick.map(|q| q.truthy()),
        order: order.map(|o| string(&o, "a monomial order")),
        polynomial: polynomial.map(|p| p.truthy()),
    }
}

/// An entry of the `hints` of `trigsimp_groebner`.
fn hint(o: &Obj) -> Hint {
    let function = |o: &Obj| match o {
        Obj::Entry(e) if e.kind == NsKind::Type => match basic_class(e) {
            Some(c) if head(c).class_id() == c => c,
            _ => not_ported("a trigsimp hint with this class"),
        },
        _ => not_ported("a trigsimp hint with this function"),
    };
    match o {
        Obj::Int(_) => Hint::Multiples(small(o, "a trigsimp hint")),
        Obj::Expr(e) if e.is_Integer() => Hint::Multiples(small(o, "a trigsimp hint")),
        Obj::Entry(_) | Obj::UndefFunction(_) => Hint::Function(function(o)),
        Obj::Tuple(t) if t.len() > 1 => {
            Hint::Sum(function(&t[0]), t[1..].iter().map(sympify_expr).collect())
        }
        Obj::Expr(e) if is_plain(e) => Hint::Generator(e.clone()),
        o => not_ported(format!("a trigsimp hint that is a {}", type_name(o))),
    }
}
