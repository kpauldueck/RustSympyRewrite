//! Routes of the function classes' own methods (`rewrite`, `inverse`,
//! `period`, ...) and of the functions next to them in
//! `sympy.functions.elementary`: see [`super::routes`].

use crate::ctx;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::{FunctionClass, Nargs, complexes, exponential, lambda, misc, piecewise};
use crate::generated::{CLASSES, ClassId as C, Tag};
use crate::numbers::s;
use crate::{ops, polyhooks, relational};

use super::calls::new_float;
use super::eval::{Args, basic_class};
use super::namespace::{NsEntry, NsKind};
use super::pyobj::Obj;
use super::routes::{basic, dict, expr, exprs, flag, given, pair, pattern, sympified};
use super::routes_gaps::hints;

/// `evaluate=...` where None means the default.
fn evaluate(o: Option<Obj>) -> Option<bool> {
    given(o).map(|o| o.truthy())
}

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.functions.elementary.piecewise.piecewise_fold" => {
            let [e, ev] = args.bind(["expr", "evaluate"], 1);
            // (None is a value of its own here)
            let ev = match ev {
                None => Some(true),
                ev => evaluate(ev),
            };
            match e {
                // (what is no Basic is given back)
                Some(e) if !matches!(e, Obj::Expr(_) | Obj::Inst(_)) => e,
                e => expr(piecewise::piecewise_fold(&basic(e, "piecewise_fold"), ev)),
            }
        }
        "sympy.functions.elementary.piecewise.piecewise_exclusive" => {
            let skip_nan = flag(args.take("skip_nan"), false);
            let deep = flag(args.take("deep"), true);
            let [e] = args.bind(["expr"], 1);
            let e = basic(e, "piecewise_exclusive");
            expr(piecewise::piecewise_exclusive(&e, skip_nan, deep))
        }
        "sympy.polys.rationaltools.together" => {
            let e = args.pos.first().cloned();
            if !matches!(e, Some(Obj::Expr(_) | Obj::Int(_) | Obj::Float(_))) {
                not_ported("together of a Python object");
            }
            together(args)
        }
        "sympy.functions.elementary.miscellaneous.root" => {
            let [arg, n, k, ev] = args.bind(["arg", "n", "k", "evaluate"], 2);
            let k = k.map_or_else(s::zero, |k| sympified(Some(k)));
            expr(misc::root(&sympified(arg), &sympified(n), &k, evaluate(ev)))
        }
        "sympy.functions.elementary.miscellaneous.real_root" => {
            let [arg, n, ev] = args.bind(["arg", "n", "evaluate"], 1);
            let n = given(n).map(|n| sympified(Some(n)));
            expr(misc::real_root(&sympified(arg), n.as_ref(), evaluate(ev)))
        }
        "sympy.functions.elementary.exponential.match_real_imag" => {
            let [e] = args.bind(["expr"], 1);
            match exponential::match_real_imag(&basic(e, "match_real_imag")) {
                Some((a, b)) => pair(a, b),
                None => Obj::tuple(vec![Obj::None, Obj::None]),
            }
        }
        "sympy.functions.elementary.complexes.unbranched_argument" => {
            let [e] = args.bind(["arg"], 1);
            expr(complexes::unbranched_argument(&sympified(e)))
        }
        "sympy.functions.elementary.complexes.polarify" => {
            let [e, subs, lift] = args.bind(["eq", "subs", "lift"], 1);
            let (e, reps) = complexes::polarify(&sympified(e), flag(subs, true), flag(lift, false));
            match reps {
                None => expr(e),
                Some(reps) => {
                    let reps = reps.into_iter().map(|(r, s)| (r, expr(s)));
                    Obj::tuple(vec![expr(e), dict(reps, expr)])
                }
            }
        }
        "sympy.functions.elementary.complexes.unpolarify" => {
            let [e, subs, only] = args.bind(["eq", "subs", "exponents_only"], 1);
            if given(subs).is_some() {
                not_ported("unpolarify with subs");
            }
            // (True and False have no args to look into)
            match e {
                Some(e @ Obj::Bool(_)) => e,
                e => expr(complexes::unpolarify(&sympified(e), flag(only, false))),
            }
        }
        _ => return Err(args),
    })
}

/// `together(expr, deep=False, fraction=True)`.
fn together(mut args: Args) -> Obj {
    let [e, deep, fraction] = args.bind(["expr", "deep", "fraction"], 1);
    if !flag(fraction, true) {
        not_ported("together with fraction=False");
    }
    let e = sympified(e);
    expr(if flag(deep, false) {
        polyhooks::together_deep(&e)
    } else {
        polyhooks::together(&e)
    })
}

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[
    "as_expr_set_pairs",
    "as_set",
    "epsilon_eq",
    "inverse",
    "period",
    "rewrite",
    "together",
];

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        "rewrite" => rewrite(e, args),
        "together" => {
            args.pos.insert(0, expr(e.clone()));
            together(args)
        }
        "as_set" => {
            args.bind::<0>([], 0);
            super::calls::check_attribute(e, name);
            expr(crate::sets::as_set::as_set(e))
        }
        "inverse" => {
            let [i] = args.bind(["argindex"], 0);
            let i = i.map_or(1, |i| super::routes::small(&i, "inverse with an argindex"));
            if !e.is_a(Tag::Application) {
                super::calls::check_attribute(e, name);
                not_ported(format!("the method inverse of a {}", e.class_name()));
            }
            let head = FunctionClass::of(e).expect("an applied function");
            let i = usize::try_from(i).unwrap_or(0);
            match head.head().inverse(e, i) {
                FunctionClass::Defined(c) => {
                    let name = CLASSES[c as usize].name;
                    super::namespace::default_global_obj(name)
                        .unwrap_or_else(|| not_ported(format!("the class {name} as an object")))
                }
                FunctionClass::Undefined(f) => Obj::UndefFunction(f),
                FunctionClass::Python(p) => super::pyrun::nodes::class_of_function(&p),
            }
        }
        "period" => {
            let [symbol] = args.bind(["symbol"], 0);
            let symbol = given(symbol).map(|x| sympified(Some(x)));
            expr(crate::functions::trigonometric::period(e, symbol.as_ref()))
        }
        "epsilon_eq" => {
            let [other, epsilon] = args.bind(["other", "epsilon"], 1);
            let epsilon = epsilon.unwrap_or_else(|| Obj::str("1e-15"));
            let difference = crate::functions::abs(&ops::sub(e, &sympified(other)));
            expr(relational::lt(
                &difference,
                &new_float(&epsilon, None, None),
            ))
        }
        "as_expr_set_pairs" => {
            let [domain] = args.bind(["domain"], 0);
            let domain = given(domain).map(|d| basic(Some(d), name));
            let pairs = piecewise::as_expr_set_pairs(e, domain.as_ref());
            Obj::list(pairs.into_iter().map(|(e, s)| pair(e, s)).collect())
        }
        _ => not_ported(format!("the method {name}")),
    }
}

/// `Basic.rewrite(self, *args, deep=True, **hints)`.
fn rewrite(e: &Expr, mut args: Args) -> Obj {
    let deep = flag(args.take("deep"), true);
    let hints = hints(std::mem::take(&mut args.kw), "rewrite");
    let Some((given, patterns)) = args.pos.split_last() else {
        return expr(e.clone());
    };
    let rule = match given {
        // (only the function `abs` stands for `Abs`)
        Obj::Str(s) if &**s == "abs" => not_ported("rewrite with the string 'abs'"),
        Obj::Str(s) => s.to_string(),
        Obj::UndefFunction(f) => f.name.to_string(),
        // `rule.__name__` of a class or function
        Obj::Entry(f) if f.kind != NsKind::Other => {
            let name = f.target.rsplit('.').next();
            name.expect("a name").to_string()
        }
        // `rule.__class__.__name__`
        Obj::Expr(rule) => rule.class_name().to_string(),
        rule => not_ported(format!(
            "rewrite with a {} as rule",
            super::eval::type_name(rule)
        )),
    };
    let patterns: Vec<_> = match patterns {
        [first @ (Obj::Tuple(_) | Obj::List(_) | Obj::Set(_)), ..] => {
            super::dispatch::iterate(first)
        }
        patterns => patterns.to_vec(),
    };
    // (self.has(p) is False for a function that is no class)
    let is_function = |p: &Obj| matches!(p, Obj::Entry(f) if f.kind == NsKind::Callable);
    if !patterns.is_empty() && patterns.iter().all(is_function) {
        return expr(e.clone());
    }
    let patterns = patterns.iter().filter(|p| !is_function(p));
    let patterns: Vec<_> = patterns.map(pattern).collect();
    expr(crate::rewrite::with_rule(&rule, given, || {
        crate::rewrite::rewrite(e, &patterns, &rule, deep, &hints)
    }))
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    match (e.cls(), name) {
        (_, "is_comparable") => return Some(Obj::Bool(e.is_comparable())),
        // Args without default S.Half
        (C::Heaviside, "pargs") => {
            let count = if *e.arg(1) == s::half() { 1 } else { 2 };
            return Some(Obj::tuple(exprs(e.args()[..count].to_vec())));
        }
        (C::KroneckerDelta, "delta_range") => {
            return Some(e.args().get(2).cloned().map_or(Obj::None, expr));
        }
        (C::KroneckerDelta, "indices") => {
            return Some(Obj::tuple(exprs(e.args()[..2].to_vec())));
        }
        // (no symbol here has the assumptions `below_fermi` and
        // `above_fermi`: see `tensor.rs`)
        (
            C::KroneckerDelta,
            "is_above_fermi" | "is_below_fermi" | "indices_contain_equal_information",
        ) => return Some(Obj::Bool(true)),
        (C::KroneckerDelta, "is_only_above_fermi" | "is_only_below_fermi") => {
            return Some(Obj::Bool(false));
        }
        (C::KroneckerDelta, "preferred_index") => return Some(expr(e.arg(0).clone())),
        (C::KroneckerDelta, "killable_index") => return Some(expr(e.arg(1).clone())),
        _ => {}
    }
    if name == "nargs" && e.is_a(Tag::Function) {
        // Application.__new__
        let wild = e.is_cls(C::WildFunction);
        return Some(match crate::functions::application::nargs_of(e) {
            Nargs::Finite(v) if wild || !v.is_empty() => {
                let counts = v.iter().map(|&n| Expr::integer(n));
                expr(crate::sets::finite_set(counts.collect()))
            }
            _ => expr(crate::sets::singleton(C::Naturals0).expect("a singleton")),
        });
    }
    if matches!(e.cls(), C::Lambda | C::IdentityFunction) {
        return Some(match name {
            "expr" => expr(lambda::expr(e)),
            "signature" => expr(lambda::signature(e)),
            "is_identity" => Obj::Bool(lambda::is_identity(e)),
            "variables" | "bound_symbols" => Obj::tuple(exprs(lambda::variables(e))),
            _ => return None,
        });
    }
    Some(expr(match (e.cls(), name) {
        (C::Exp | C::ExpPolar, "exp") => e.arg(0).clone(),
        (C::Exp, "base") => s::exp1(),
        (C::ExprCondPair, "expr") => e.arg(0).clone(),
        (C::ExprCondPair, "cond") => e.arg(1).clone(),
        _ => return None,
    }))
}

/// `cls.name` for a class of the class table: `nargs` of a function class,
/// and the `is_Mul` flags.
pub(super) fn class_attribute(entry: &NsEntry, name: &str) -> Option<Obj> {
    if entry.kind != NsKind::Type {
        return None;
    }
    let class = basic_class(entry)?;
    let info = &CLASSES[class as usize];
    if name == "nargs" && info.tags >> Tag::Application as u8 & 1 == 1 {
        // FunctionClass.nargs: FiniteSet(*self._nargs) if self._nargs else S.Naturals0
        return Some(match crate::functions::head(class).class_nargs() {
            Some(counts) if !counts.is_empty() => {
                let counts = counts.iter().map(|&n| Expr::integer(n));
                expr(crate::sets::finite_set(counts.collect()))
            }
            _ => expr(crate::sets::singleton(C::Naturals0).expect("a singleton")),
        });
    }
    let flag = name
        .strip_prefix("is_")
        .and_then(super::routes::class_flag)?;
    Some(Obj::Bool(info.flags >> flag as u8 & 1 == 1))
}

/// `global_parameters.name`.
pub(super) fn global_parameter(name: &str) -> Option<Obj> {
    Some(Obj::Bool(match name {
        "evaluate" => ctx::evaluate(),
        "distribute" => ctx::distribute(),
        "exp_is_pow" => ctx::exp_is_pow(),
        _ => return None,
    }))
}
