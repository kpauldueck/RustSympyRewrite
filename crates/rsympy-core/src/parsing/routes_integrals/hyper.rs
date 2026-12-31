//! `sympy.simplify.hyperexpand` by name. Its functions and classes are not
//! in the namespace of `from sympy import *` (except `hyperexpand`), so
//! only the replay of SymPy's tests reaches most of them.
//! The objects that are no `Basic` are made in [`objects`].

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::complexes::{polarify, unpolarify};
use crate::generated::ClassId as C;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{
    basic, dict, expr, expr_items, flag, given, small, string, sympified,
};
use crate::simplify::hyperexpand::functions::{Buckets, Counts, GFunction, HyperFunction, mod1};
use crate::simplify::hyperexpand::operators::{self, MeijerParams, Operator};
use crate::simplify::hyperexpand::{self, plan, recognize};

use super::Method;
use objects::{operator, operator_list};

#[path = "hyper_objects.rs"]
pub(in super::super) mod objects;

const MODULE: &str = "sympy.simplify.hyperexpand.";
const PARAMETERS: &str = "hypergeometric parameters";

fn is_hyper(e: &Expr) -> bool {
    e.is_cls(C::HyperFunction)
}

fn is_g(e: &Expr) -> bool {
    e.is_cls(C::GFunction)
}

pub(super) const METHODS: &[Method] = &[
    ("build_invariants", is_hyper),
    ("difficulty", is_hyper),
    ("_is_suitable_origin", is_hyper),
    ("compute_buckets", is_g),
];

/// The class methods of `sympy.simplify.hyperexpand`.
pub(super) fn class_method(target: &str, name: &str) -> Option<Obj> {
    let known = target.strip_prefix(MODULE) == Some("ReduceOrder")
        && matches!(name, "meijer_minus" | "meijer_plus");
    known.then(|| dispatch::object(&format!("{target}.{name}"), false))
}

/// `e(arg)` for a `Hyper_Function` or `G_Function`.
pub(super) fn call_object(e: &Expr, args: &Args) -> Option<Obj> {
    if !is_hyper(e) && !is_g(e) {
        return None;
    }
    let mut args = Args {
        name: args.name.clone(),
        pos: args.pos.clone(),
        kw: args.kw.clone(),
    };
    let arg = |args: &mut Args, name| {
        let [z] = args.bind([name], 1);
        sympified(z)
    };
    Some(expr(if is_hyper(e) {
        let z = arg(&mut args, "arg");
        hyper_function(&Obj::Expr(e.clone())).call(&z)
    } else {
        let z = arg(&mut args, "z");
        g_function(&Obj::Expr(e.clone())).call(&z)
    }))
}

fn hyper_function(o: &Obj) -> HyperFunction {
    o.as_expr()
        .and_then(HyperFunction::from_expr)
        .unwrap_or_else(|| not_ported("an argument that is no Hyper_Function"))
}

fn g_function(o: &Obj) -> GFunction {
    o.as_expr()
        .and_then(GFunction::from_expr)
        .unwrap_or_else(|| not_ported("an argument that is no G_Function"))
}

fn counts(c: Counts) -> Obj {
    let pair = |(k, n)| Obj::tuple(vec![expr(k), count(n)]);
    Obj::tuple(c.into_iter().map(pair).collect())
}

fn count(n: usize) -> Obj {
    Obj::Int((n as i64).into())
}

fn buckets(b: Buckets) -> Obj {
    let items = |v: Vec<Expr>| Obj::list(v.into_iter().map(expr).collect());
    dict(b.into_iter().map(|(k, v)| (k, items(v))), expr)
}

/// `l.pop(i)` with the parameter `i` of an un-shift operator.
fn position(o: &Obj, len: usize) -> usize {
    let i = small(o, "an index");
    let i = if i < 0 { i + len as i64 } else { i };
    match usize::try_from(i) {
        Ok(i) if i < len => i,
        _ => raise(ErrorKind::IndexError, "pop index out of range"),
    }
}

pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    match target {
        "sympy.functions.elementary.complexes.unpolarify" => {
            let [eq, subs, exponents_only] = args.bind(["eq", "subs", "exponents_only"], 1);
            if matches!(eq, Some(Obj::Bool(_))) {
                return Ok(eq.expect("just seen"));
            }
            if given(subs).is_some() {
                not_ported("unpolarify with subs");
            }
            return Ok(expr(unpolarify(
                &sympified(eq),
                flag(exponents_only, false),
            )));
        }
        "sympy.functions.elementary.complexes.polarify" => {
            let [eq, subs, lift] = args.bind(["eq", "subs", "lift"], 1);
            let (eq, reps) = polarify(&sympified(eq), flag(subs, true), flag(lift, false));
            return Ok(match reps {
                None => expr(eq),
                Some(r) => {
                    let r = r.into_iter().map(|(d, s)| (d, expr(s)));
                    Obj::tuple(vec![expr(eq), dict(r, expr)])
                }
            });
        }
        _ => {}
    }
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    let params = |o: &Option<Obj>| expr_items(o.as_ref().expect("required"), PARAMETERS);
    Ok(match name {
        "hyperexpand" => {
            let [f, allow_hyper, rewrite, place] =
                args.bind(["f", "allow_hyper", "rewrite", "place"], 1);
            let f = sympified(f);
            let allow_hyper = flag(allow_hyper, false);
            let rewrite = match rewrite {
                None => Some("default".to_string()),
                r => given(r).map(|r| string(&r, "a rewrite target")),
            };
            let place = given(place).map(|p| sympify_expr(&p));
            expr(hyperexpand::hyperexpand(
                &f,
                allow_hyper,
                rewrite.as_deref(),
                place.as_ref(),
            ))
        }
        "Hyper_Function" => {
            let [ap, bq] = args.bind(["ap", "bq"], 2);
            expr(HyperFunction::new(&params(&ap), &params(&bq)).to_expr())
        }
        "G_Function" => {
            let p = args.bind(["an", "ap", "bm", "bq"], 4);
            let [an, ap, bm, bq] = p.each_ref().map(params);
            expr(GFunction::new(&an, &ap, &bm, &bq).to_expr())
        }
        "_mod1" => {
            let [x] = args.bind(["x"], 1);
            expr(mod1(&basic(x, "_mod1")))
        }
        "reduce_order" => {
            let [func] = args.bind(["func"], 1);
            let (f, ops) = operators::reduce_order(&hyper_function(&func.expect("required")));
            Obj::tuple(vec![expr(f.to_expr()), operator_list(ops)])
        }
        "reduce_order_meijer" => {
            let [func] = args.bind(["func"], 1);
            let (f, ops) = operators::reduce_order_meijer(&g_function(&func.expect("required")));
            Obj::tuple(vec![expr(f.to_expr()), operator_list(ops)])
        }
        "devise_plan" => {
            let [target, origin, z] = args.bind(["target", "origin", "z"], 3);
            let target = hyper_function(&target.expect("required"));
            let origin = hyper_function(&origin.expect("required"));
            operator_list(plan::devise_plan(&target, &origin, &sympified(z)))
        }
        "devise_plan_meijer" => {
            let [fro, to, z] = args.bind(["fro", "to", "z"], 3);
            let fro = g_function(&fro.expect("required"));
            let to = g_function(&to.expect("required"));
            operator_list(plan::devise_plan_meijer(&fro, &to, &sympified(z)))
        }
        "try_polynomial" => {
            let [func, z] = args.bind(["func", "z"], 2);
            let func = hyper_function(&func.expect("required"));
            recognize::try_polynomial(&func, &sympified(z)).map_or(Obj::None, expr)
        }
        "try_shifted_sum" => {
            let [func, z] = args.bind(["func", "z"], 2);
            let func = hyper_function(&func.expect("required"));
            match recognize::try_shifted_sum(&func, &sympified(z)) {
                None => Obj::None,
                Some((f, ops, p)) => {
                    Obj::tuple(vec![expr(f.to_expr()), operator_list(ops), expr(p)])
                }
            }
        }
        "try_lerchphi" => {
            let [func] = args.bind(["func"], 1);
            match recognize::try_lerchphi(&hyper_function(&func.expect("required"))) {
                None => Obj::None,
                Some(f) => objects::formula(&f),
            }
        }
        "build_hypergeometric_formula" => {
            let [func] = args.bind(["func"], 1);
            let func = hyper_function(&func.expect("required"));
            objects::formula(&recognize::build_hypergeometric_formula(&func))
        }
        "Formula" => objects::new_formula(args),
        "FormulaCollection" => {
            let [] = args.bind([], 0);
            objects::collection()
        }
        "MeijerFormulaCollection" => {
            let [] = args.bind([], 0);
            objects::meijer_collection()
        }
        "make_derivative_operator" => objects::derivative_operator(args),
        "apply_operators" => objects::apply_operators(args),
        "hyperexpand_special" => {
            let [ap, bq, z] = args.bind(["ap", "bq", "z"], 3);
            expr(recognize::hyperexpand_special(
                &params(&ap),
                &params(&bq),
                &sympified(z),
            ))
        }
        "ReduceOrder" => {
            let [ai, bj] = args.bind(["ai", "bj"], 2);
            operator(Operator::reduce_order(&sympified(ai), &sympified(bj)))
        }
        "ReduceOrder.meijer_minus" => {
            let [b, a] = args.bind(["b", "a"], 2);
            operator(Operator::meijer_minus(&sympified(b), &sympified(a)))
        }
        "ReduceOrder.meijer_plus" => {
            let [a, b] = args.bind(["a", "b"], 2);
            operator(Operator::meijer_plus(&sympified(a), &sympified(b)))
        }
        "Operator" => objects::base_operator(args),
        "MultOperator" => {
            let [p] = args.bind(["p"], 1);
            operator(Some(Operator::mult(&sympified(p))))
        }
        "ShiftA" | "ShiftB" | "MeijerShiftA" | "MeijerShiftB" | "MeijerShiftC" | "MeijerShiftD" => {
            let [p] = args.bind([if name == "ShiftA" { "ai" } else { "bi" }], 1);
            let p = sympified(p);
            operator(Some(match name {
                "ShiftA" => Operator::shift_a(&p),
                "ShiftB" => Operator::shift_b(&p),
                "MeijerShiftA" => Operator::meijer_shift_a(&p),
                "MeijerShiftB" => Operator::meijer_shift_b(&p),
                "MeijerShiftC" => Operator::meijer_shift_c(&p),
                _ => Operator::meijer_shift_d(&p),
            }))
        }
        "UnShiftA" | "UnShiftB" => {
            let [ap, bq, i, z] = args.bind(["ap", "bq", "i", "z"], 4);
            let given = [ap, bq].map(|o| o.expect("required"));
            let [ap, bq] = given.each_ref().map(|o| expr_items(o, PARAMETERS));
            let (i, z) = (i.expect("required"), sympified(z));
            let op = if name == "UnShiftA" {
                Operator::unshift_a(&ap, &bq, position(&i, ap.len()), &z)
            } else {
                Operator::unshift_b(&ap, &bq, position(&i, bq.len()), &z)
            };
            objects::made_operator(&op, &given, &i)
        }
        "MeijerUnShiftA" | "MeijerUnShiftB" | "MeijerUnShiftC" | "MeijerUnShiftD" => {
            let [an, ap, bm, bq, i, z] = args.bind(["an", "ap", "bm", "bq", "i", "z"], 6);
            let given = [an, ap, bm, bq].map(|o| o.expect("required"));
            let [an, ap, bm, bq] = given.each_ref().map(|o| expr_items(o, PARAMETERS));
            let (len, new): (usize, fn(MeijerParams) -> Operator) = match name {
                "MeijerUnShiftA" => (bm.len(), Operator::meijer_unshift_a),
                "MeijerUnShiftB" => (an.len(), Operator::meijer_unshift_b),
                "MeijerUnShiftC" => (bq.len(), Operator::meijer_unshift_c),
                _ => (ap.len(), Operator::meijer_unshift_d),
            };
            let i_ = i.expect("required");
            let i = position(&i_, len);
            let z = sympified(z);
            let op = new(MeijerParams {
                an,
                ap,
                bm,
                bq,
                i,
                z,
            });
            objects::made_operator(&op, &given, &i_)
        }
        _ => return Err(args),
    })
}

pub(super) fn call_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    let this = Obj::Expr(e.clone());
    if name == "difficulty" {
        let [func] = args.bind(["func"], 1);
        let (this, func) = (
            hyper_function(&this),
            hyper_function(&func.expect("required")),
        );
        return match this.difficulty(&func) {
            None => Obj::Int((-1).into()),
            // the sum starts from Python's 0
            Some(_) if this.sizes() == (0, 0) => Obj::Int(0.into()),
            Some(d) => expr(d),
        };
    }
    let [] = args.bind([], 0);
    match name {
        "build_invariants" => {
            let (gamma, a, b) = hyper_function(&this).build_invariants();
            Obj::tuple(vec![count(gamma), counts(a), counts(b)])
        }
        "_is_suitable_origin" => Obj::Bool(hyper_function(&this).is_suitable_origin()),
        "compute_buckets" => {
            let b = g_function(&this).compute_buckets();
            Obj::tuple(b.into_iter().map(buckets).collect())
        }
        _ => not_ported(format!("the method {name}")),
    }
}

pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let sizes = || Obj::tuple(e.args().iter().map(|p| count(p.args().len())).collect());
    let part = |i: usize| expr(e.arg(i).clone());
    Some(match name {
        "ap" if is_hyper(e) => part(0),
        "bq" if is_hyper(e) => part(1),
        "args" if is_hyper(e) || is_g(e) => {
            Obj::tuple(e.args().iter().cloned().map(expr).collect())
        }
        "sizes" if is_hyper(e) => sizes(),
        "gamma" if is_hyper(e) => count(HyperFunction::from_expr(e)?.gamma()),
        "an" if is_g(e) => part(0),
        "ap" if is_g(e) => part(1),
        "bm" if is_g(e) => part(2),
        "bq" if is_g(e) => part(3),
        "signature" if is_g(e) => sizes(),
        _ => return None,
    })
}
