//! `sympy.simplify.simplify.simplify` with its default arguments, and
//! `exptrigsimp`: written here because every solver calls it. It goes when
//! `rsympy-core` has its own.
//!
//! Not here, and raised as `NotPortedYet` where the function gets to them:
//! `kroneckersimp`, `nc_simplify`, `sum_simplify`,
//! `product_simplify`.

use super::combsimp::combsimp;
use super::piecewise::piecewise_simplify;
use super::trigsimp::{through_hyper_as_trig, trigsimp};
use rsympy_core::basic::{Pattern, Transform, atoms, has, xreplace_with};
use rsympy_core::error::not_ported;
use rsympy_core::expand::{expand_log, expand_mul, expand_power_exp, mexpand};
use rsympy_core::exprtools::{Exponent, factor_terms, fraction};
use rsympy_core::functions::exponential::is_exp;
use rsympy_core::functions::piecewise::piecewise_fold;
use rsympy_core::functions::{HintValue, Hints, call, exp};
use rsympy_core::matching::replace_filter;
use rsympy_core::mul::mul;
use rsympy_core::nsimplify::{NsimplifyOptions, RationalConversion, Tolerance, nsimplify};
use rsympy_core::numbers::s;
use rsympy_core::parsing::eval::{Args, sympify_expr};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::polys::polytools::cancel;
use rsympy_core::polys::rationaltools::together;
use rsympy_core::powsimp::{Combine, powsimp, powsimp_deep_exp};
use rsympy_core::py::PyDict;
use rsympy_core::radsimp::{collect_abs, normal, radsimp};
use rsympy_core::sets::finite_set;
use rsympy_core::simplify::{logcombine, signsimp};
use rsympy_core::simptools::count_ops;
use rsympy_core::traversal::{Keys, bottom_up, preorder_traversal};
use rsympy_core::{ClassId as C, Expr, Tag, fu, ops, relational};

/// The default of `ratio`.
pub(crate) const RATIO: f64 = 1.7;

/// `shorter(*choices)`: the choice that has the fewest ops, the first of
/// equals.
fn shorter(choices: Vec<Expr>) -> Expr {
    if choices.iter().all(|c| *c == choices[0]) {
        return choices.into_iter().next().expect("a choice");
    }
    choices.into_iter().min_by_key(count_ops).expect("a choice")
}

fn done_with(e: &Expr, doit: bool) -> Expr {
    let rv = if doit {
        e.doit(&Hints::default())
    } else {
        e.clone()
    };
    let abs = collect_abs(&rv);
    shorter(vec![rv, abs])
}

fn has_cls(e: &Expr, classes: &[C]) -> bool {
    let classes: Vec<Pattern> = classes.iter().map(|c| Pattern::Class(*c)).collect();
    has(e, &classes)
}

fn has_tag(e: &Expr, tags: &[Tag]) -> bool {
    let tags: Vec<Pattern> = tags.iter().map(|t| Pattern::Tag(*t)).collect();
    has(e, &tags)
}

fn is_bessel(e: &Expr) -> bool {
    e.is_instance("sympy.functions.special.bessel.BesselBase")
}

/// `isinstance(x, (Add, Mul, Pow, ExpBase))`
fn is_handled(x: &Expr) -> bool {
    x.is_Add() || x.is_Mul() || x.is_Pow() || x.is_a(Tag::ExpBase)
}

/// A `Tuple` or `TupleArg`: neither has `_eval_simplify`.
fn is_tuple(x: &Expr) -> bool {
    x.is_instance("sympy.core.containers.Tuple")
}

/// `expr._eval_simplify()`, if its class has the method.
fn eval_simplify(expr: &Expr, ratio: f64, doit: bool) -> Option<Expr> {
    let e = expr;
    if e.is_Relational()
        || e.is_a(Tag::BooleanFunction)
        || e.is_a(Tag::BooleanAtom)
        || e.is_cls(C::ExprCondPair)
    {
        return Some(relational::simplify(e));
    }
    Some(match e.cls() {
        C::Log => {
            if e.args().len() == 2 {
                // it's unevaluated
                return Some(simplify_opts(&e.func(e.args().to_vec()), ratio, doit));
            }
            let expr = e.func(vec![simplify_opts(e.arg(0), ratio, doit)]);
            let expr = expand_log(&expr, true, false, false);
            [expr, e.clone()].into_iter().min_by_key(count_ops)?
        }
        C::Integral => rsympy_core::integrals::methods::eval_simplify(e),
        _ if e.is_a(Tag::CombinatorialFunction) => {
            // combinatorial function with non-integer arguments is
            // automatically passed to gammasimp
            let expr = combsimp(e);
            if count_ops(&expr) as f64 <= ratio * count_ops(e) as f64 {
                expr
            } else {
                e.clone()
            }
        }
        C::Piecewise => piecewise_simplify(e),
        C::Hyper => {
            rsympy_core::simplify::hyperexpand::hyperexpand(e, false, Some("default"), None)
        }
        // XXX include doit?
        C::Sign => e.func(vec![factor_terms(e.arg(0), false, false, false, false)]),
        C::Sum | C::Product => not_ported(format!("{}._eval_simplify", e.class_name())),
        // BesselBase._eval_simplify
        _ if is_bessel(e) => super::besselsimp::besselsimp(e),
        C::FiniteSet => finite_set(e.args().iter().map(|a| simplify_with(a, ratio)).collect()),
        _ if e.is_a(Tag::Set) => return None,
        _ if e.is_Matrix() || !(e.is_a(Tag::Expr) || is_tuple(e)) => {
            not_ported(format!("simplify of a {}", e.class_name()))
        }
        _ if e.has_own("_eval_simplify") => not_ported(format!("simplify of a {}", e.class_name())),
        _ => return None,
    })
}

/// `simplify(expr)`
pub(crate) fn simplify(expr: &Expr) -> Expr {
    simplify_with(expr, RATIO)
}

/// `simplify(expr, ratio=ratio)`
pub(crate) fn simplify_with(expr: &Expr, ratio: f64) -> Expr {
    simplify_opts(expr, ratio, true)
}

/// `simplify(expr, ratio=ratio, doit=doit)`
pub(crate) fn simplify_opts(expr: &Expr, ratio: f64, doit: bool) -> Expr {
    // no routine for Expr needs to check for is_zero
    if expr.is_a(Tag::Expr) && expr.is_zero() == Some(true) {
        return if expr.is_Number() {
            expr.clone()
        } else {
            s::zero()
        };
    }
    if expr.is_Atom() && expr.is_a(Tag::Expr) {
        return expr.clone();
    }
    if let Some(e) = eval_simplify(expr, ratio, doit) {
        return e;
    }

    let mut expr = collect_abs(&signsimp(expr, None));
    let original_expr = expr.clone();
    if expr.args().is_empty() {
        return expr;
    }

    // do deep simplification
    expr = replace_filter(
        &expr,
        &|x| x.is_a(Tag::Expr) && !x.args().is_empty() && !is_handled(x),
        &|x| {
            x.func(
                x.args()
                    .iter()
                    .map(|a| simplify_opts(a, ratio, doit))
                    .collect(),
            )
        },
        false,
    );
    if !is_handled(&expr) {
        return done_with(&expr, doit);
    }

    if expr.is_commutative() != Some(true) {
        not_ported("nc_simplify");
    }

    // lambda w: getattr(w, 'normal', lambda: w)()
    expr = bottom_up(
        &expr,
        &|w| {
            if w.is_a(Tag::Expr) {
                normal(w)
            } else {
                w.clone()
            }
        },
        false,
    );
    let (c, p) = powsimp(&expr, Combine::All).as_content_primitive(false, true);
    expr = mul(vec![c, p]);
    let e = cancel(&expr);
    let e1 = cancel(&mexpand(&e, false));
    let expr1 = shorter(vec![e, e1]); // issue 6829
    let deep = |e: &Expr| together(e, true, true);
    let expr2 = shorter(vec![deep(&expr), deep(&expr1)]);
    expr = shorter(vec![expr2, expr1, expr]);

    expr = factor_terms(&expr, false, false, false, false);

    // must come before `Piecewise` since this introduces more `Piecewise`
    // terms
    if has_cls(&expr, &[C::Sign]) {
        expr = expr.rewrite("Abs");
    }

    // Deal with Piecewise separately to avoid recursive growth of
    // expressions
    if has_cls(&expr, &[C::Piecewise]) {
        // Fold into a single Piecewise
        expr = done_with(&piecewise_fold(&expr, Some(true)), doit);
        // Still a Piecewise?
        if has_cls(&expr, &[C::Piecewise]) {
            // Fold into a single Piecewise, in case doit lead to some
            // expressions being Piecewise
            expr = piecewise_fold(&expr, Some(true));
            if has_cls(&expr, &[C::KroneckerDelta]) {
                not_ported("kroneckersimp");
            }
            if has_cls(&expr, &[C::Piecewise]) {
                if !expr.is_Piecewise() {
                    // (piecewise_simplify reads its `args[0].cond`)
                    not_ported("piecewise_simplify of an expression with a Piecewise");
                }
                expr = piecewise_simplify(&expr);
                if has_cls(&expr, &[C::Piecewise]) {
                    // Try factor common terms
                    let factored = factor_terms(&expr, false, false, false, true);
                    // As all expressions have been simplified above with the
                    // complete simplify, nothing more needs to be done here
                    return shorter(vec![expr, factored]);
                }
            }
        }
    }

    // hyperexpand automatically only works on hypergeometric terms
    // Do this after the Piecewise part to avoid recursive expansion
    expr = rsympy_core::simplify::hyperexpand::hyperexpand(&expr, false, Some("default"), None);

    if has_cls(&expr, &[C::KroneckerDelta]) {
        not_ported("kroneckersimp");
    }
    if preorder_traversal(&expr, Keys::None).any(|e| is_bessel(&e)) {
        expr = super::besselsimp(&expr);
    }
    if has_tag(
        &expr,
        &[Tag::TrigonometricFunction, Tag::HyperbolicFunction],
    ) {
        expr = super::trigsimp(&expr);
    }
    if has_cls(&expr, &[C::Log]) {
        let logs = expand_log(&expr, true, false, false);
        let combined = logcombine(&expr, false);
        expr = shorter(vec![logs, combined]);
    }
    if has_cls(&expr, &[C::Gamma]) || has_tag(&expr, &[Tag::CombinatorialFunction]) {
        // expression with gamma functions or non-integer arguments is
        // automatically passed to gammasimp
        expr = combsimp(&expr);
    }
    if has_cls(&expr, &[C::Sum]) {
        not_ported("sum_simplify");
    }
    if has_cls(&expr, &[C::Integral]) {
        let rule: PyDict<Expr, Expr> = atoms(&expr, &[Pattern::Class(C::Integral)])
            .into_iter()
            .map(|i| {
                let new = factor_terms(&i, false, false, false, true);
                (i, new)
            })
            .collect();
        expr = expr.xreplace(&rule);
    }
    if has_cls(&expr, &[C::Product]) {
        not_ported("product_simplify");
    }

    let mut short = shorter(vec![
        powsimp_deep_exp(&expr),
        powsimp(&expr, Combine::All),
        expr,
    ]);
    let canceled = cancel(&short);
    short = shorter(vec![short, canceled]);
    let factored = factor_terms(&short, false, false, false, true);
    let expanded = expand_power_exp(&expand_mul(&short, true), true);
    short = shorter(vec![short, factored, expanded]);
    if has_tag(
        &short,
        &[
            Tag::TrigonometricFunction,
            Tag::HyperbolicFunction,
            Tag::ExpBase,
        ],
    ) || preorder_traversal(&short, Keys::None).any(|e| is_exp(&e))
    {
        short = exptrigsimp(&short);
    }

    // get rid of hollow 2-arg Mul factorization
    expr = xreplace_with(
        &short,
        &Transform {
            transform: &|x: &Expr| mul(x.args().to_vec()),
            filter: &|x: &Expr| {
                x.is_Mul()
                    && x.args().len() == 2
                    && x.arg(0).is_Number()
                    && x.arg(1).is_Add()
                    && x.is_commutative() == Some(true)
            },
        },
    );

    let (numer, denom) = expr.as_numer_denom();
    if denom.is_Add() {
        let inverse = radsimp(&ops::div(&s::one(), &denom), false, 1);
        let (n, d) = fraction(&inverse, false);
        if !n.is_cls(C::One) {
            expr = (numer * n).expand(true, &Hints::default()) / d;
        }
    }

    if expr.could_extract_minus_sign() {
        let (n, d) = fraction(&expr, false);
        if !d.is_cls(C::Zero) {
            expr = signsimp(&(-n / -d), None);
        }
    }

    if count_ops(&expr) as f64 > ratio * count_ops(&original_expr) as f64 {
        expr = original_expr;
    }
    done_with(&expr, doit)
}

const TRIGS: [Tag; 2] = [Tag::TrigonometricFunction, Tag::HyperbolicFunction];

/// `signlog(expr)` of `exptrigsimp`: the sign and the exponent of
/// `sign*E**x`.
fn signlog(e: &Expr) -> Option<(i64, Expr)> {
    fn log(e: &Expr) -> Option<Expr> {
        if e.is_cls(C::Exp1) {
            Some(s::one())
        } else if is_exp(e) {
            Some(e.arg(e.args().len() - 1).clone())
        } else {
            None
        }
    }
    log(e).map(|x| (1, x)).or_else(|| log(&-e).map(|x| (-1, x)))
}

/// `exptrigsimp(expr)`
pub(crate) fn exptrigsimp(expr: &Expr) -> Expr {
    // select the better of e, and e rewritten in terms of exp or trig
    // functions
    let exp_trig = |e: &Expr| {
        let mut choices = vec![e.clone()];
        if has_tag(e, &TRIGS) {
            choices.push(e.rewrite("exp"));
        }
        choices.push(e.rewrite("cos"));
        choices.into_iter().min_by_key(count_ops).expect("a choice")
    };
    let mut newexpr = bottom_up(expr, &exp_trig, false);

    fn f(rv: &Expr) -> Expr {
        if !rv.is_Mul() {
            return rv.clone();
        }
        let (commutative_part, noncommutative_part) = rv.args_cnc(true);
        // Since as_powers_dict loses order information,
        // if there is more than one noncommutative factor,
        // it should only be used to simplify the commutative part.
        if noncommutative_part.len() > 1 {
            return f(&mul(commutative_part)) * mul(noncommutative_part);
        }
        let value = |x: &Exponent| match x {
            Exponent::Int(i) => Expr::integer(i.clone()),
            Exponent::Expr(e) => e.clone(),
        };
        let rvd: PyDict<Expr, Expr> = rv
            .as_powers_dict()
            .iter()
            .map(|(k, v)| (k.clone(), value(v)))
            .collect();
        let mut newd = rvd.clone();
        let get = |d: &PyDict<Expr, Expr>, k: &Expr| d.get(k).cloned().unwrap_or_else(s::zero);
        let add = |d: &mut PyDict<Expr, Expr>, k: Expr, v: &Expr| {
            let new = get(d, &k) + v;
            d.insert(k, new);
        };
        let e = s::exp1();
        let mut ee = get(&rvd, &e);
        for (k, m) in rvd.iter() {
            if !(k.is_Add() && k.args().len() == 2) {
                continue;
            }
            // k == c*(1 + sign*E**x)
            let c = k.arg(0);
            let Some((sign, x)) = signlog(&(k.arg(1) / c)) else {
                continue;
            };
            if !x.truthy() {
                continue;
            }
            add(&mut newd, k.clone(), &-m);
            let half = &x / 2;
            let other = s::one() - exp(&x) * sign;
            if ee == -&x * m / 2 {
                // sinh and cosh
                add(&mut newd, e.clone(), &-&ee);
                ee = s::zero();
                let new = if sign == 1 {
                    c * 2 * call(C::Cosh, vec![half])
                } else {
                    c * -2 * call(C::Sinh, vec![half])
                };
                add(&mut newd, new, m);
            } else if get(&newd, &other) == -m {
                // tanh
                newd.remove(&other);
                let tanh = call(C::Tanh, vec![half]);
                let new = if sign == 1 { -c / tanh } else { -c * tanh };
                add(&mut newd, new, m);
            } else {
                add(&mut newd, s::one() + exp(&x) * sign, m);
                add(&mut newd, c.clone(), m);
            }
        }
        mul(newd.iter().map(|(k, v)| ops::pow(k, v)).collect())
    }
    newexpr = bottom_up(&newexpr, &f, false);

    // sin/cos and sinh/cosh ratios to tan and tanh, respectively
    if has_tag(&newexpr, &[Tag::HyperbolicFunction]) {
        newexpr = through_hyper_as_trig(&newexpr, |e| fu::tr2i(e, false));
    }
    if has_tag(&newexpr, &[Tag::TrigonometricFunction]) {
        newexpr = fu::tr2i(&newexpr, false);
    }

    // can we ever generate an I where there was none previously?
    if has_cls(&newexpr, &[C::ImaginaryUnit]) && !has_cls(expr, &[C::ImaginaryUnit]) {
        return expr.clone();
    }
    newexpr
}

/// `_separatevars(expr, force)`
pub(crate) fn separatevars(expr: &Expr, force: bool) -> Expr {
    let mut expr = expr.clone();
    if expr.is_cls(C::Abs) {
        let arg = expr.arg(0);
        if arg.is_Mul() && !arg.is_number() {
            return match separatevars_dict(&separatevars(arg, force), &[]) {
                Some(s) => mul(s.values().map(|v| expr.func(vec![v.clone()])).collect()),
                None => expr,
            };
        }
    }

    if expr.free_symbols().len() < 2 {
        return expr;
    }

    // don't destroy a Mul since much of the work may already be done
    if expr.is_Mul() {
        // (SymPy gives `force` as `symbols` here)
        let args: Vec<Expr> = expr.args().iter().map(|a| separatevars(a, false)).collect();
        if args.as_slice() != expr.args() {
            expr = expr.func(args);
        }
        return expr;
    }

    // get a Pow ready for expansion
    if expr.is_Pow() {
        expr = ops::pow(&separatevars(expr.arg(0), force), expr.arg(1));
    }

    // First try other expansion methods
    let mut hints = Hints::default();
    for (k, v) in [("mul", false), ("multinomial", false), ("force", force)] {
        hints.0.push((k.into(), HintValue::Bool(v)));
    }
    expr = expr.expand(true, &hints);

    let factored = |e: &Expr| {
        if force {
            let (e, reps) = super::posify(e);
            crate::solvers::subs_dict(&super::factor(&e), &reps)
        } else {
            super::factor(e)
        }
    };
    expr = factored(&expr);
    if !expr.is_Add() {
        return expr;
    }

    // Find any common coefficients to pull out
    let args = expr.args();
    let mut commonc = args[0].args_cnc(true).0;
    for i in &args[1..] {
        let c = i.args_cnc(true).0;
        commonc.retain(|x| c.contains(x));
    }
    let commonc = mul(commonc).as_coeff_Mul(false).1; // ignore constants
    let commonc_set = commonc.args_cnc(true).0;

    // remove them
    let args = args.iter().map(|a| {
        let (c, nc) = a.args_cnc(true);
        // (a set, but nothing is in a Mul twice)
        let c = c.into_iter().filter(|x| !commonc_set.contains(x)).collect();
        mul(c) * mul(nc)
    });
    let mut nonsepar = rsympy_core::add::add(args.collect());

    if nonsepar.free_symbols().len() > 1 {
        let e = factored(&nonsepar);
        if !e.is_Add() {
            nonsepar = e;
        }
    }
    commonc * nonsepar
}

/// `_separatevars_dict(expr, symbols)`, with the key `Symbol('coeff')` for
/// `'coeff'`. (Empty `symbols` are all the free ones.)
pub(crate) fn separatevars_dict(expr: &Expr, symbols: &[Expr]) -> Option<PyDict<Expr, Expr>> {
    let symbols = if symbols.is_empty() {
        let free = expr.free_symbols();
        if free.is_empty() {
            return None;
        }
        free
    } else {
        if !symbols.iter().all(Expr::is_Atom) {
            rsympy_core::error::raise(rsympy_core::ErrorKind::ValueError, "symbols must be Atoms.");
        }
        symbols.to_vec()
    };
    let coeff = rsympy_core::symbol::symbol("coeff");
    let mut ret: PyDict<Expr, Vec<Expr>> = PyDict::new();
    for s in symbols.iter().chain([&coeff]) {
        ret.insert(s.clone(), vec![]);
    }
    for i in expr.mul_args() {
        let expsym = i.free_symbols();
        let mut found = expsym.iter().filter(|s| symbols.contains(s));
        let key = match (found.next(), found.next()) {
            (_, Some(_)) => return None,
            // There are no symbols, so it is part of the coefficient
            (None, _) => &coeff,
            (Some(s), None) => s,
        };
        ret.get_mut(key).expect("a key").push(i);
    }
    // rebuild
    Some(ret.into_iter().map(|(k, v)| (k, mul(v))).collect())
}

/// The keywords of `nsimplify(expr, constants=(), tolerance=None, full=False,
/// rational=None, rational_conversion='base10')`.
fn nsimplify_options(mut args: Args) -> NsimplifyOptions {
    let names = [
        "expr",
        "constants",
        "tolerance",
        "full",
        "rational",
        "rational_conversion",
    ];
    let [_, constants, tolerance, full, rational, conversion] = args.bind(names, 1);
    let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
    NsimplifyOptions {
        constants: constants.map_or_else(Vec::new, |c| {
            dispatch::iterate(&c).iter().map(sympify_expr).collect()
        }),
        tolerance: given(tolerance).map(|t| match t {
            Obj::Float(x) => Tolerance::Float(x),
            o => Tolerance::Number(sympify_expr(&o)),
        }),
        full: full.is_some_and(|f| f.truthy()),
        rational: given(rational).map(|r| r.truthy()),
        rational_conversion: match conversion {
            None => RationalConversion::Base10,
            Some(Obj::Str(t)) if &*t == "base10" => RationalConversion::Base10,
            Some(Obj::Str(t)) if &*t == "exact" => RationalConversion::Exact,
            Some(_) => not_ported("nsimplify with an unknown rational_conversion"),
        },
    }
}

/// The functions of this file by name, for calls that they can answer.
pub(crate) fn route(name: &str, args: Args) -> Result<Obj, Args> {
    let one = args.kw.is_empty() && args.pos.len() == 1;
    let flag = |k: &str| args.kw.iter().any(|(n, v)| n == k && v.truthy());
    let e = match args.pos.first() {
        Some(Obj::Expr(e)) if e.is_a(Tag::Expr) => e.clone(),
        Some(Obj::Expr(e)) if matches!(name, "simplify" | "trigsimp" | "separatevars") => e.clone(),
        Some(o @ (Obj::Int(_) | Obj::Float(_))) if name == "nsimplify" => sympify_expr(o),
        _ => return Err(args),
    };
    Ok(Obj::Expr(match name {
        "simplify" if one => simplify(&e),
        "exptrigsimp" if one => exptrigsimp(&e),
        "nsimplify" => {
            let mut args = args;
            args.pos[0] = Obj::Expr(e.clone());
            nsimplify(&e, &nsimplify_options(args))
        }
        "besselsimp" if one => super::besselsimp(&e),
        "trigsimp" if one => trigsimp(&e),
        "separatevars" if one => separatevars(&e, false),
        "separatevars" if args.pos.len() == 1 && args.kw.len() == 1 && flag("force") => {
            separatevars(&e, true)
        }
        _ => return Err(args),
    }))
}
