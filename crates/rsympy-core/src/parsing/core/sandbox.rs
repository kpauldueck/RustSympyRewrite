//! `IndexedIntegral` of `sympy.sandbox.indexed_integrals`, and the wildcards
//! of `sympy.utilities.matchpy_connector`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::printing::str::sstr;
use crate::symbol;

use super::{class, dict, expr, int};

const INDEXED_INTEGRAL: &str = "sympy.sandbox.indexed_integrals.IndexedIntegral";
const WILD_DOT: &str = "sympy.utilities.matchpy_connector.WildDot";
const WILD_PLUS: &str = "sympy.utilities.matchpy_connector.WildPlus";
const WILD_STAR: &str = "sympy.utilities.matchpy_connector.WildStar";

pub(super) const CLASSES: &[&str] = &[INDEXED_INTEGRAL, WILD_DOT, WILD_PLUS, WILD_STAR];

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        INDEXED_INTEGRAL => {
            args.no_more_keywords();
            if args.pos.is_empty() {
                args.bind::<1>(["function"], 1);
            }
            indexed_integral(&args.pos[0], &args.pos[1..])
        }
        WILD_DOT => wild(target, args, 1, true),
        WILD_PLUS => wild(target, args, 1, false),
        WILD_STAR => wild(target, args, 0, false),
        _ => return Err(args),
    })
}

/// `IndexedIntegral.__new__`: the integral over a Dummy for each indexed
/// variable, and the two dicts that lead from one to the other.
fn indexed_integral(function: &Obj, limits: &[Obj]) -> Obj {
    let mut repl: Vec<(Expr, Expr)> = Vec::new();
    let mut new = Vec::new();
    for limit in limits {
        let mut parts = match limit {
            Obj::Tuple(_) | Obj::List(_) => dispatch::iterate(limit),
            Obj::Expr(e) if e.is_cls(C::Tuple) => dispatch::iterate(limit),
            _ => vec![limit.clone()],
        };
        match parts.first() {
            Some(Obj::Expr(v)) if v.is_cls(C::Indexed) => {
                if repl.iter().any(|(known, _)| known == v) {
                    // (SymPy takes the Dummy of the limit before this one)
                    not_ported("an IndexedIntegral with one variable twice");
                }
                let r = symbol::dummy(Some(&sstr(v)), &[]);
                repl.push((v.clone(), r.clone()));
                parts[0] = expr(r);
                new.push(Obj::tuple(parts));
            }
            _ => new.push(limit.clone()),
        }
    }
    let rule = repl.iter().cloned().collect();
    let function = sympify_expr(function).xreplace(&rule);
    let mut all = vec![expr(function)];
    all.append(&mut new);
    let made = class("sympy.integrals.integrals.Integral", all);
    let args = dispatch::iterate(&dispatch::attribute(&made, "args"));
    if repl.is_empty() {
        return Obj::Inst(Instance::plain(INDEXED_INTEGRAL, args));
    }
    let pairs = |back: bool| {
        let pair = |(a, b): &(Expr, Expr)| {
            let (a, b) = if back { (b, a) } else { (a, b) };
            (expr(a.clone()), expr(b.clone()))
        };
        dict(repl.iter().map(pair).collect())
    };
    let attributes = vec![
        (
            "is_commutative",
            dispatch::attribute(&made, "is_commutative"),
        ),
        ("_indexed_repl", pairs(false)),
        ("_indexed_reverse_repl", pairs(true)),
    ];
    Obj::Inst(Instance::new(
        INDEXED_INTEGRAL,
        Obj::tuple(args),
        attributes,
    ))
}

/// `_WildAbstract.__new__` and `__init__`.
fn wild(target: &str, mut args: Args, min_length: i64, fixed_size: bool) -> Obj {
    let [name, optional] = args.bind(["variable_name", "optional"], 0);
    let Some(Obj::Str(name)) = name else {
        not_ported("a matchpy wildcard without a name");
    };
    let optional = match optional {
        None | Some(Obj::None) => Obj::None,
        Some(o) => expr(sympify_expr(&o)),
    };
    let commutative = Obj::tuple(vec![Obj::str("commutative"), Obj::Bool(true)]);
    let attributes = vec![
        ("name", Obj::Str(name.clone())),
        ("_assumptions_orig", dict(vec![])),
        ("_assumptions0", Obj::tuple(vec![commutative])),
        ("min_count", int(min_length)),
        ("fixed_size", Obj::Bool(fixed_size)),
        ("variable_name", Obj::Str(name)),
        ("optional", optional),
    ];
    Obj::Inst(Instance::new(target, Obj::tuple(vec![]), attributes))
}

pub(super) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    let Obj::Inst(i) = o else {
        return Err(args);
    };
    if !i.is(INDEXED_INTEGRAL) || name != "doit" {
        return Err(args);
    }
    let back = i.find("_indexed_reverse_repl");
    if !args.pos.is_empty() || !args.kw.is_empty() {
        raise(
            ErrorKind::TypeError,
            "IndexedIntegral.doit() takes 1 positional argument",
        );
    }
    let base = class("sympy.integrals.integrals.Integral", i.args());
    let result = dispatch::method(&base, "doit", vec![], vec![]);
    Ok(match back {
        Some(back) => dispatch::method(&result, "xreplace", vec![back], vec![]),
        None => result,
    })
}
