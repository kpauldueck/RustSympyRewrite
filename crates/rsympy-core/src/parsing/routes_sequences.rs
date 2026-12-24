//! Routes of `series.sequences`, `series_class`, `fourier`, `formal` and of
//! `sympy.discrete`: see [`super::routes`].

use std::rc::Rc;

use rsympy_num::Int;

use crate::construct;
use crate::containers;
use crate::ctx;
use crate::discrete::convolutions::{self, Options};
use crate::discrete::{Number, recurrences, transforms};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::series::formal::compute::{self, Unknown};
use crate::series::formal::{self, product};
use crate::series::sequences::{self, Limits};
use crate::series::{fourier, series_class};

use crate::symbol;

use super::eval::{Args, index, is_plain, sympify_expr, type_error, type_name};
use super::namespace;
use super::pyobj::{Obj, PyIter};
use super::routes::{as_int, expr, exprs, given, small};

/// The functions of this area by module path.
pub(super) fn call_function(target: &str, args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.discrete.convolutions.") {
        return call_convolution(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.discrete.transforms.") {
        return call_transform(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.series.sequences.") {
        return call_sequences(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.series.formal.") {
        return call_formal(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.series.fourier.") {
        return call_fourier(name, args);
    }
    match target {
        "sympy.discrete.recurrences.linrec" => Ok(linrec(args)),
        // Idx('i') and Indexed('r', i): a string is the name of the label
        "sympy.tensor.indexed.Idx" => match args.pos.as_slice() {
            [Obj::Str(name)] if args.kw.is_empty() => {
                let label = symbol::symbol_with(name, &[(Fact::Integer, true)]);
                Ok(expr(construct::raw(C::Idx, vec![label])))
            }
            _ => Err(args),
        },
        "sympy.tensor.indexed.Indexed" => match args.pos.split_first() {
            Some((Obj::Str(name), indices)) if args.kw.is_empty() && !indices.is_empty() => {
                let label = symbol::symbol_with(name, &[]);
                let mut all = vec![construct::raw(C::IndexedBase, vec![label])];
                all.extend(indices.iter().map(sympify_expr));
                Ok(expr(construct::raw(C::Indexed, all)))
            }
            _ => Err(args),
        },
        _ => Err(args),
    }
}

// ---------------------------------------------------------------------------
// sympy.discrete

/// The items of a coefficient list. An object that is not iterable is a
/// `TypeError`; only lists are routed otherwise, because SymPy's algorithms
/// extend the argument's own type.
fn coefficients(o: Option<Obj>) -> Vec<Obj> {
    match o.expect("required") {
        Obj::List(l) => l.borrow().clone(),
        Obj::Int(_) | Obj::Float(_) | Obj::None | Obj::Bool(_) => {
            type_error("Expected a sequence of coefficients")
        }
        Obj::Expr(e) if is_plain(&e) => type_error("Expected a sequence of coefficients"),
        o => not_ported(format!("coefficients in a {}", type_name(&o))),
    }
}

fn sympified(o: Option<Obj>) -> Vec<Expr> {
    coefficients(o).iter().map(sympify_expr).collect()
}

fn ints(o: Option<Obj>) -> Vec<Int> {
    coefficients(o).iter().map(as_int).collect()
}

/// The items as they are, ints apart from SymPy's numbers.
fn numbers(o: Option<Obj>) -> Vec<Number> {
    coefficients(o)
        .iter()
        .map(|o| match o {
            Obj::Int(i) => Number::Int(i.clone()),
            o => Number::Expr(sympify_expr(o)),
        })
        .collect()
}

fn expr_list(v: Vec<Expr>) -> Obj {
    Obj::list(exprs(v))
}

fn int_list(v: Vec<Int>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Int).collect())
}

fn call_convolution(name: &str, mut args: Args) -> Result<Obj, Args> {
    let f = match name {
        "convolution" => {
            let [a, b, cycle, dps, prime, dyadic, subset] =
                args.bind(["a", "b", "cycle", "dps", "prime", "dyadic", "subset"], 2);
            let set = |o: Option<Obj>| o.is_some_and(|o| o.truthy());
            let reduced = matches!(prime, Some(Obj::Expr(_)))
                && cycle.as_ref().is_some_and(|c| !as_int(c).is_zero());
            let options = Options {
                cycle: cycle.map_or(Int::ZERO, |c| as_int(&c)),
                dps: given(dps).map(|d| small(&d, "convolution's dps")),
                prime: given(prime).map(|p| as_int(&p)),
                dyadic: set(dyadic),
                subset: set(subset),
            };
            let out = convolutions::convolution(&numbers(a), &numbers(b), &options);
            let object = |n| match n {
                // (sum(...) % prime)
                Number::Int(i) if reduced => expr(Expr::integer(i)),
                Number::Int(i) => Obj::Int(i),
                Number::Expr(e) => expr(e),
                Number::Float(x) => Obj::Float(x),
            };
            return Ok(Obj::list(out.into_iter().map(object).collect()));
        }
        "convolution_fft" => {
            let [a, b, dps] = args.bind(["a", "b", "dps"], 2);
            let dps = given(dps).map(|d| small(&d, "convolution_fft's dps"));
            let (a, b) = (sympified(a), sympified(b));
            return Ok(expr_list(convolutions::convolution_fft(&a, &b, dps)));
        }
        "convolution_ntt" => {
            let [a, b, prime] = args.bind(["a", "b", "prime"], 3);
            let p = as_int(&prime.expect("required"));
            let (a, b) = (ints(a), ints(b));
            return Ok(int_list(convolutions::convolution_ntt(&a, &b, &p)));
        }
        "convolution_int" => {
            let [a, b] = args.bind(["a", "b"], 2);
            // (`int` of each coefficient)
            let whole = |o: Option<Obj>| -> Vec<Int> {
                let items = super::dispatch::iterate(&o.expect("required"));
                let int = Obj::from_entry(namespace::builtin("int").expect("a builtin"));
                let int = |x| super::eval::call(&int, vec![x], vec![]);
                items.into_iter().map(|x| as_int(&int(x))).collect()
            };
            let (a, b) = (whole(a), whole(b));
            return Ok(int_list(convolutions::convolution_int(&a, &b)));
        }
        "convolution_fwht" => convolutions::convolution_fwht,
        "convolution_subset" => convolutions::convolution_subset,
        "covering_product" => convolutions::covering_product,
        "intersecting_product" => convolutions::intersecting_product,
        _ => return Err(args),
    };
    let [a, b] = args.bind(["a", "b"], 2);
    // (`convolution_subset` alone checks this; the others fail on `len`)
    Ok(expr_list(f(&sympified(a), &sympified(b))))
}

fn call_transform(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "fft" | "ifft" => {
            let [seq, dps] = args.bind(["seq", "dps"], 1);
            let seq = sympified(seq);
            let dps = given(dps).map(|d| small(&d, "fft's dps"));
            let f = if name == "fft" {
                transforms::fft
            } else {
                transforms::ifft
            };
            expr_list(f(&seq, dps))
        }
        "ntt" | "intt" => {
            let [seq, prime] = args.bind(["seq", "prime"], 2);
            let seq = coefficients(seq);
            let p = as_int(&prime.expect("required"));
            let f = if name == "ntt" {
                transforms::ntt
            } else {
                transforms::intt
            };
            // (the primality of the modulus is checked before the items)
            f(&[], &p);
            int_list(f(&seq.iter().map(as_int).collect::<Vec<_>>(), &p))
        }
        "fwht" | "ifwht" => {
            let [seq] = args.bind(["seq"], 1);
            let f = if name == "fwht" {
                transforms::fwht
            } else {
                transforms::ifwht
            };
            expr_list(f(&sympified(seq)))
        }
        "mobius_transform" | "inverse_mobius_transform" => {
            let [seq, subset] = args.bind(["seq", "subset"], 1);
            let subset = subset.is_none_or(|o| o.truthy());
            let f = if name == "mobius_transform" {
                transforms::mobius_transform
            } else {
                transforms::inverse_mobius_transform
            };
            expr_list(f(&sympified(seq), subset))
        }
        _ => return Err(args),
    })
}

fn linrec(mut args: Args) -> Obj {
    let [coeffs, init, n] = args.bind(["coeffs", "init", "n"], 3);
    if !coeffs.as_ref().expect("required").truthy() {
        return expr(crate::numbers::s::zero());
    }
    let items = |o: Option<Obj>| match o {
        Some(Obj::Tuple(t)) => t.iter().map(sympify_expr).collect(),
        o => sympified(o),
    };
    let (c, b): (Vec<Expr>, Vec<Expr>) = (items(coeffs), items(init));
    let n = as_int(&n.expect("required"));
    if n.is_negative() {
        raise(
            ErrorKind::ValueError,
            "Point of evaluation of recurrence must be a non-negative integer",
        );
    }
    let Some(n) = index(&Obj::Int(n)).and_then(|n| n.as_usize()) else {
        not_ported("linrec with an index this large")
    };
    expr(recurrences::linrec(&c, &b, n as u64))
}

// ---------------------------------------------------------------------------
// sympy.series.sequences

/// `sympify` of an argument that may be a list, which stays one in Python;
/// here it is the `Tuple` of its items. `false` if it was a list.
fn sympified_sequence(o: &Obj) -> (Expr, bool) {
    match o {
        Obj::List(l) => {
            let items = l.borrow().iter().map(|x| sympified_sequence(x).0).collect();
            (containers::tuple(items), false)
        }
        o => (sympify_expr(o), true),
    }
}

/// The `limits` argument of the sequence classes.
pub(super) fn limits(o: Option<Obj>) -> Limits {
    let items = match given(o) {
        None => return Limits::Default,
        Some(Obj::Tuple(t)) => t.to_vec(),
        Some(Obj::List(l)) => l.borrow().clone(),
        Some(Obj::Expr(e)) if e.is_cls(C::Tuple) => return Limits::from_items(e.args()),
        Some(_) => return Limits::Invalid,
    };
    // (a None among the bounds is invalid, too)
    let short = items.len();
    if !(2..=3).contains(&short) || items.iter().any(|o| matches!(o, Obj::None)) {
        return Limits::Invalid;
    }
    Limits::from_items(&items.iter().map(sympify_expr).collect::<Vec<_>>())
}

/// `cls(first, limits)` for SeqPer, SeqFormula and `sequence`.
fn new_sequence(f: fn(&Expr, Limits) -> Expr, first: Obj, lim: Option<Obj>) -> Obj {
    let (first, sympified) = sympified_sequence(&first);
    let lim = limits(lim);
    if !sympified && matches!(lim, Limits::Default | Limits::Bounds(..)) {
        raise(
            ErrorKind::AttributeError,
            "'list' object has no attribute 'free_symbols'",
        );
    }
    expr(f(&first, lim))
}

fn call_sequences(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "SeqPer" => {
            let [p, l] = args.bind(["periodical", "limits"], 1);
            new_sequence(sequences::seq_per, p.expect("required"), l)
        }
        "SeqFormula" => {
            let [f, l] = args.bind(["formula", "limits"], 1);
            let f = f.expect("required");
            if matches!(f, Obj::List(_)) {
                not_ported("a SeqFormula of a list");
            }
            new_sequence(sequences::seq_formula, f, l)
        }
        "sequence" => {
            let [q, l] = args.bind(["seq", "limits"], 1);
            new_sequence(sequences::sequence, q.expect("required"), l)
        }
        "RecursiveSeq" => {
            let [recurrence, yn, n, initial, start] =
                args.bind(["recurrence", "yn", "n", "initial", "start"], 3);
            let object = |o: Option<Obj>| match o.expect("required") {
                Obj::Expr(e) => e,
                o => not_ported(format!("a RecursiveSeq of a {}", type_name(&o))),
            };
            // (yn and n are checked first, so that anything can be there)
            let (yn, n) = (yn.expect("required"), n.expect("required"));
            let (Obj::Expr(yn), Obj::Expr(n)) = (yn, n) else {
                type_error("recurrence sequence must be an applied undefined function")
            };
            let initial = match given(initial) {
                None => vec![],
                Some(o) => super::routes::expr_items(&o, "a RecursiveSeq"),
            };
            let start = start.map_or_else(s::zero, |o| sympify_expr(&o));
            expr(sequences::recursive_seq(
                &object(recurrence),
                &yn,
                &n,
                &initial,
                &start,
            ))
        }
        "SeqAdd" | "SeqMul" => {
            let evaluate = args
                .take("evaluate")
                .map_or_else(ctx::evaluate, |o| o.truthy());
            let cls = if name == "SeqAdd" {
                C::SeqAdd
            } else {
                C::SeqMul
            };
            let items: Vec<Expr> = args
                .pos
                .iter()
                .map(|o| match o {
                    Obj::Set(_) | Obj::Dict(_) => not_ported("a sum of a set of sequences"),
                    Obj::Str(_) | Obj::None => type_error("Input must be Sequences"),
                    o => sympified_sequence(o).0,
                })
                .collect();
            expr(sequences::seq_op(cls, &items, evaluate))
        }
        // Basic.__new__: no sympify
        "SeqExpr" | "SeqExprOp" if args.kw.is_empty() => {
            let cls = if name == "SeqExpr" {
                C::SeqExpr
            } else {
                C::SeqExprOp
            };
            let object = |o: &Obj| match o {
                Obj::Expr(e) => e.clone(),
                o => not_ported(format!("a {name} of a {}", type_name(o))),
            };
            expr(construct::raw(cls, args.pos.iter().map(object).collect()))
        }
        _ => return Err(args),
    })
}

/// `e <op> o` or `o <op> e` with a Python object: a TypeError, after what
/// `-e` raises when `e.__rsub__(o)` needs it.
pub(super) fn mixed_operator(reflected_sub: bool, e: &Expr, o: &Obj) -> Obj {
    if reflected_sub {
        sequences::neg(e);
    }
    type_error(format!(
        "unsupported operand types: '{}' and '{}'",
        e.class_name(),
        type_name(o)
    ))
}

/// `e[idx]`.
pub(super) fn subscript(e: &Expr, idx: &Obj) -> Obj {
    let series = e.is_a(Tag::SeriesBase);
    match idx {
        Obj::Int(_) | Obj::Bool(_) => {
            let i = Expr::integer(index(idx).expect("an int"));
            if series {
                return expr(series_class::term(e, &series_class::ith_point(e, &i)));
            }
            expr(sequences::coeff(e, &sequences::ith_point(e, &i)))
        }
        Obj::Slice(parts) => {
            let bound = |o: &Obj| match o {
                Obj::None => None,
                o => Some(sympify_expr(o)),
            };
            let (from, to, step) = (bound(&parts.0), bound(&parts.1), bound(&parts.2));
            let slice = if series {
                series_class::slice
            } else {
                sequences::slice
            };
            expr_list(slice(e, from.as_ref(), to.as_ref(), step.as_ref()))
        }
        // __getitem__ falls through
        _ => Obj::None,
    }
}

/// `e.name` for the properties of `SeqBase`.
fn sequence_attribute(e: &Expr, name: &str) -> Option<Obj> {
    let recursive = e.is_cls(C::RecursiveSeq);
    let exprs = |v: Vec<Expr>| Obj::tuple(exprs(v));
    fn generators(e: &Expr) -> Obj {
        match e.cls() {
            C::SeqExprOp | C::SeqAdd | C::SeqMul => {
                Obj::tuple(e.args().iter().map(generators).collect())
            }
            _ => expr(sequences::generator(e)),
        }
    }
    Some(match name {
        "gen" => generators(e),
        "periodical" | "formula" => expr(sequences::generator(e)),
        "period" => Obj::Int(Int::from(e.arg(0).args().len() as i64)),
        "interval" if recursive => exprs(vec![sequences::start(e), s::infinity()]),
        "interval" => expr(sequences::interval(e)),
        "start" => expr(sequences::start(e)),
        "stop" => expr(sequences::stop(e)),
        "length" => expr(sequences::length(e)),
        "variables" => exprs(sequences::variables(e)),
        "recurrence" => expr(sequences::recurrence(e)),
        "_recurrence" => expr(e.arg(0).clone()),
        "yn" => expr(e.arg(1).clone()),
        "y" => Obj::UndefFunction(sequences::function(e).clone()),
        "n" => expr(e.arg(2).clone()),
        "initial" => expr(e.arg(3).clone()),
        "degree" => expr(Expr::integer(e.arg(3).args().len() as i64)),
        _ => return None,
    })
}

fn sequence_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    match name {
        "coeff" => {
            let [pt] = args.bind(["pt"], 1);
            expr(sequences::coeff(e, &sympify_expr(&pt.expect("required"))))
        }
        "find_linear_recurrence" => {
            let [n, d, gfvar] = args.bind(["n", "d", "gfvar"], 1);
            let n = sympify_expr(&n.expect("required"));
            let d = given(d).map(|d| {
                usize::try_from(small(&d, "an order"))
                    .unwrap_or_else(|_| not_ported("a recurrence of negative order"))
            });
            let gfvar = given(gfvar).map(|v| sympify_expr(&v));
            let (coeffs, gf) = sequences::find_linear_recurrence(e, &n, d, gfvar.as_ref());
            let coeffs = Obj::list(coeffs.into_iter().map(expr).collect());
            if gfvar.is_none() {
                coeffs
            } else {
                Obj::tuple(vec![coeffs, gf.map_or(Obj::None, expr)])
            }
        }
        "coeff_mul" => {
            let [c] = args.bind(["coeff"], 1);
            expr(sequences::coeff_mul(
                e,
                &sympify_expr(&c.expect("required")),
            ))
        }
        "_ith_point" => {
            let [i] = args.bind(["i"], 1);
            expr(sequences::ith_point(
                e,
                &sympify_expr(&i.expect("required")),
            ))
        }
        "expand" => {
            // SeqFormula(expand(self.formula, *args, **kwargs), self.args[1])
            args.pos.insert(0, expr(e.arg(0).clone()));
            args.name = "expand".into();
            let formula = match super::routes::call_function("sympy.core.function.expand", args) {
                Ok(Obj::Expr(f)) => f,
                _ => not_ported("SeqFormula.expand with these arguments"),
            };
            expr(sequences::seq_formula(
                &formula,
                Limits::from_items(e.arg(1).args()),
            ))
        }
        _ => not_ported(format!("the method {name} of a sequence")),
    }
}

// ---------------------------------------------------------------------------
// sympy.series.fourier

fn call_fourier(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "fourier_series" => {
            let [f, l, finite] = args.bind(["f", "limits", "finite"], 1);
            let f = sympify_expr(&f.expect("required"));
            let finite = finite.is_none_or(|o| o.truthy());
            expr(fourier::fourier_series(&f, limits(l), finite))
        }
        "FourierSeries" if args.kw.is_empty() => {
            expr(construct::raw(C::FourierSeries, args.sympify()))
        }
        "FiniteFourierSeries" => {
            let [f, l, exprs] = args.bind(["f", "limits", "exprs"], 3);
            let [f, l, e] = [f, l, exprs].map(|o| sympify_expr(&o.expect("required")));
            expr(fourier::finite_fourier_series(&f, &l, &e))
        }
        _ => return Err(args),
    })
}

/// `e.name` for the properties of the series classes.
fn series_attribute(e: &Expr, name: &str) -> Option<Obj> {
    Some(match name {
        "interval" => expr(series_class::interval(e)),
        "start" => expr(series_class::start(e)),
        "stop" => expr(series_class::stop(e)),
        "length" => expr(series_class::length(e)),
        "variables" => Obj::tuple(vec![]),
        _ if series_class::is_fourier(e) => return fourier_attribute(e, name),
        _ => return formal_attribute(e, name),
    })
}

fn fourier_attribute(e: &Expr, name: &str) -> Option<Obj> {
    let (a0, an, bn) = fourier::coefficients(e);
    Some(match name {
        "function" => expr(fourier::function(e).clone()),
        "x" => expr(fourier::x(e).clone()),
        "period" => {
            let (a, b) = fourier::period(e);
            super::routes::pair(a.clone(), b.clone())
        }
        "a0" => expr(a0.clone()),
        "an" => expr(an.clone()),
        "bn" => expr(bn.clone()),
        "L" => expr(fourier::half_period(e)),
        _ => return None,
    })
}

const SERIES_METHODS: &[&str] = &[
    "_eval_derivative",
    "_eval_term",
    "_eval_terms",
    "_get_pow_x",
    "_ith_point",
    "coeff_bell",
    "compose",
    "integrate",
    "inverse",
    "polynomial",
    "product",
    "scale",
    "scalex",
    "shift",
    "shiftx",
    "sigma_approximation",
    "term",
    "truncate",
    "zero_coeff",
];

fn series_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    if formal::is_formal(e) && !matches!(name, "_eval_term" | "_ith_point" | "term") {
        return formal_method(e, name, args);
    }
    let mut one = |key: &str| {
        let [o] = args.bind([key], 1);
        sympify_expr(&o.expect("required"))
    };
    let f = match name {
        "_eval_term" => return expr(series_class::eval_term(e, &one("pt"))),
        "_ith_point" => return expr(series_class::ith_point(e, &one("i"))),
        "term" => return expr(series_class::term(e, &one("pt"))),
        "truncate" => {
            let [n] = args.bind(["n"], 0);
            let n = match n {
                None => Some(3),
                Some(Obj::None) => return Obj::iter(series_class::terms(e).map(expr)),
                Some(n) => index(&n).and_then(|n| n.as_usize()),
            };
            return expr(fourier::truncate(e, n));
        }
        "sigma_approximation" => {
            let [n] = args.bind(["n"], 0);
            let n = n.map_or_else(|| Expr::integer(3), |n| sympify_expr(&n));
            return expr(fourier::sigma_approximation(e, &n));
        }
        "shift" => fourier::shift,
        "shiftx" => fourier::shiftx,
        "scale" => fourier::scale,
        "scalex" => fourier::scalex,
        _ => not_ported(format!("the method {name} of a series")),
    };
    expr(f(e, &one("s")))
}

// ---------------------------------------------------------------------------
// sympy.series.formal

/// The keyword arguments of `compute_fps` and `fps` after `dir`.
fn formal_options([hyper, order, rational, full]: [Option<Obj>; 4]) -> compute::Options {
    let default = compute::Options::default();
    let flag = super::routes::flag;
    compute::Options {
        hyper: flag(hyper, default.hyper),
        order: order.map_or(default.order, |o| small(&o, "fps's order")),
        rational: flag(rational, default.rational),
        full: flag(full, default.full),
    }
}

fn call_formal(name: &str, mut args: Args) -> Result<Obj, Args> {
    let e = |o: Option<Obj>| sympify_expr(&o.expect("required"));
    let unknown = |o: Option<Obj>| match o {
        Some(Obj::UndefFunction(f)) => Unknown(f),
        _ => not_ported("an equation for something else than a Function"),
    };
    Ok(match name {
        "fps" | "compute_fps" => {
            let names = ["f", "x", "x0", "dir", "hyper", "order", "rational", "full"];
            let required = if name == "fps" { 1 } else { 2 };
            let [f, x, x0, dir, hyper, order, rational, full] = args.bind(names, required);
            let options = formal_options([hyper, order, rational, full]);
            let f = e(f);
            let x = given(x).map(|x| sympify_expr(&x));
            let x0 = x0.map_or_else(s::zero, |o| sympify_expr(&o));
            // The series is made with `dir` as it was given.
            let (dir, text) = match dir {
                None => (s::one(), false),
                Some(Obj::Str(d)) => match &*d {
                    "+" => (s::one(), true),
                    "-" => (s::negative_one(), true),
                    _ => (s::zero(), false),
                },
                Some(o) => (sympify_expr(&o), false),
            };
            if name == "compute_fps" {
                let x = x.unwrap_or_else(|| not_ported("compute_fps without x"));
                return Ok(match compute::compute_fps(&f, &x, &x0, &dir, options) {
                    Some(parts) => Obj::tuple(exprs(parts.to_vec())),
                    None => Obj::None,
                });
            }
            let r = compute::fps(&f, x.as_ref(), &x0, &dir, options);
            if text && r != f {
                raise(ErrorKind::SympifyError, "SympifyError: dir");
            }
            expr(r)
        }
        "rational_algorithm" => {
            let [f, x, k, order, full] = args.bind(["f", "x", "k", "order", "full"], 3);
            let o = formal_options([None, order, None, full]);
            match compute::rational_algorithm(&e(f), &e(x), &e(k), o.order, o.full) {
                Some((a, b, i)) => Obj::tuple(vec![expr(a), expr(b), Obj::Int(Int::from(i))]),
                None => Obj::None,
            }
        }
        "rational_independent" => {
            let [terms, x] = args.bind(["terms", "x"], 2);
            expr_list(compute::rational_independent(&sympified(terms), &e(x)))
        }
        "simpleDE" => {
            let [f, x, g, order] = args.bind(["f", "x", "g", "order"], 3);
            let order = formal_options([None, order, None, None]).order;
            let (f, x, g) = (e(f), e(x), unknown(g));
            let pair = |(de, k)| Obj::tuple(vec![expr(de), Obj::Int(Int::from(k))]);
            let all = compute::simple_de(&f, &x, &g, order).map(pair);
            Obj::Iter(Rc::new(PyIter::new(all)))
        }
        "exp_re" | "hyper_re" => {
            let [de, r, k] = args.bind(["DE", "r", "k"], 3);
            let f = if name == "exp_re" {
                compute::exp_re
            } else {
                compute::hyper_re
            };
            expr(f(&e(de), &unknown(r), &e(k)))
        }
        "hyper_algorithm" => {
            let [f, x, k, order] = args.bind(["f", "x", "k", "order"], 3);
            let order = formal_options([None, order, None, None]).order;
            match compute::hyper_algorithm(&e(f), &e(x), &e(k), order) {
                Some((a, b, c)) => Obj::tuple(exprs(vec![a, b, c])),
                None => Obj::None,
            }
        }
        "FormalPowerSeries" if args.kw.is_empty() => expr(formal::from_args(args.sympify())),
        "FormalPowerSeriesProduct" | "FormalPowerSeriesCompose" | "FormalPowerSeriesInverse"
            if args.kw.is_empty() =>
        {
            let cls = match name {
                "FormalPowerSeriesProduct" => C::FormalPowerSeriesProduct,
                "FormalPowerSeriesCompose" => C::FormalPowerSeriesCompose,
                _ => C::FormalPowerSeriesInverse,
            };
            expr(construct::raw(cls, args.sympify()))
        }
        _ => return Err(args),
    })
}

fn formal_attribute(e: &Expr, name: &str) -> Option<Obj> {
    let finite = formal::is_finite_formal(e);
    Some(expr(match name {
        "function" => formal::function(e),
        "x" => formal::x(e).clone(),
        "x0" => formal::x0(e).clone(),
        "dir" => formal::dir(e).clone(),
        "ak" => formal::parts(e).0.clone(),
        "xk" => formal::parts(e).1.clone(),
        "ind" => formal::parts(e).2.clone(),
        "infinite" => formal::infinite(e),
        "ffps" => product::ffps(e).clone(),
        "gfps" => product::gfps(e).clone(),
        "f" => formal::function(product::ffps(e)),
        "g" => formal::function(product::gfps(e)),
        // set by __init__
        "ak_seq" if !finite => formal::ak_seq(e),
        "fact_seq" if !finite => formal::fact_seq(e),
        "bell_coeff_seq" if !finite => formal::bell_coeff_seq(e),
        "sign_seq" if !finite => formal::sign_seq(e),
        _ => return None,
    }))
}

fn formal_method(e: &Expr, name: &str, mut args: Args) -> Obj {
    let finite = formal::is_finite_formal(e);
    // the order that `truncate` and the operations are asked for
    let order = |n: Option<Obj>| n.map_or_else(|| Expr::integer(6), |n| sympify_expr(&n));
    // ... which is None for `iter(self)`
    let position = match name {
        "truncate" => Some(0),
        "inverse" => Some(1),
        "product" | "compose" => Some(2),
        _ => None,
    };
    let given_n = position.and_then(|i| args.pos.get(i));
    let keyword_n = || args.kw.iter().find(|(k, _)| k == "n");
    let n = given_n.or_else(|| keyword_n().map(|(_, n)| n));
    if position.is_some() && matches!(n, Some(Obj::None)) {
        return Obj::iter(series_class::terms(e).map(expr));
    }
    expr(match name {
        "zero_coeff" => {
            args.bind::<0>([], 0);
            formal::zero_coeff(e)
        }
        "polynomial" => {
            let [n] = args.bind(["n"], usize::from(finite));
            formal::polynomial(e, &order(n))
        }
        "_eval_terms" => {
            let [n] = args.bind(["n"], 1);
            formal::polynomial(e, &order(n))
        }
        "truncate" => {
            let [n] = args.bind(["n"], 0);
            formal::truncate(e, &order(n))
        }
        "_eval_derivative" => {
            let [x] = args.bind(["x"], 1);
            formal::eval_derivative(e, &sympify_expr(&x.expect("required")))
        }
        "integrate" => {
            let [x] = args.bind(["x"], usize::from(finite));
            match given(x) {
                None => formal::integrate(e, formal::x(e)),
                Some(Obj::Tuple(limits)) if !finite => {
                    // `integrate(self.function, x)`
                    let limits = limits.iter().map(sympify_expr).collect();
                    let limits = construct::raw(C::Tuple, limits);
                    crate::polyhooks::integrate(&formal::function(e), &limits)
                }
                Some(Obj::List(_)) => not_ported("a list as the variable of integration"),
                Some(x) => formal::integrate(e, &sympify_expr(&x)),
            }
        }
        "coeff_bell" => {
            let [n] = args.bind(["n"], 1);
            formal::coeff_bell(e, &sympify_expr(&n.expect("required")))
        }
        "product" | "compose" => {
            let [other, _, n] = args.bind(["other", "x", "n"], 1);
            order(n);
            let other = sympify_expr(&other.expect("required"));
            if name == "product" {
                product::product(e, &other)
            } else {
                product::compose(e, &other)
            }
        }
        "inverse" => {
            let [_, n] = args.bind(["x", "n"], 0);
            order(n);
            product::inverse(e)
        }
        _ => not_ported(format!("the method {name} of a formal power series")),
    })
}

// ---------------------------------------------------------------------------
// methods and attributes

/// The methods of [`call_method`].
pub(super) const METHODS: &[&str] = &[
    "_eval_derivative",
    "_eval_term",
    "_eval_terms",
    "_ith_point",
    "coeff_bell",
    "coeff_mul",
    "compose",
    "find_linear_recurrence",
    "fourier_series",
    "fps",
    "integrate",
    "inverse",
    "polynomial",
    "product",
    "scale",
    "scalex",
    "shift",
    "shiftx",
    "sigma_approximation",
    "term",
    "truncate",
    "zero_coeff",
];

/// The methods of the sequence classes, some of which other classes have
/// too.
const SEQUENCE_METHODS: [&str; 5] = [
    "_ith_point",
    "coeff",
    "coeff_mul",
    "expand",
    "find_linear_recurrence",
];

/// Whether `e` is of a class of this area whose method `name` is here.
/// (Only for the methods its class has: see [`calls::check_attribute`].)
///
/// [`calls::check_attribute`]: super::calls::check_attribute
pub(super) fn has_own_method(e: &Expr, name: &str) -> bool {
    e.is_a(Tag::SeqBase) && SEQUENCE_METHODS.contains(&name)
        || e.is_a(Tag::SeriesBase) && SERIES_METHODS.contains(&name)
}

pub(super) fn call_method(e: &Expr, name: &str, args: Args) -> Obj {
    if e.is_a(Tag::SeqBase) {
        return sequence_method(e, name, args);
    }
    if e.is_a(Tag::SeriesBase) {
        return series_method(e, name, args);
    }
    // Expr.fps(self, x=None, x0=0, ...), Expr.fourier_series(self, limits=None)
    let function = match name {
        "fps" => "sympy.series.formal.fps",
        "fourier_series" => "sympy.series.fourier.fourier_series",
        _ => not_ported(format!("the method {name}")),
    };
    let mut args = args;
    args.pos.insert(0, expr(e.clone()));
    if let Ok(o) = call_function(function, args) {
        return o;
    }
    not_ported(format!("the method {name}"))
}

/// `e.name` for a class of this area, before the attributes that every
/// expression has.
pub(super) fn own_attribute(e: &Expr, name: &str) -> Option<Obj> {
    if has_own_method(e, name) {
        return Some(Obj::Method(Rc::new((expr(e.clone()), name.to_string()))));
    }
    if e.is_a(Tag::SeqBase) {
        return sequence_attribute(e, name);
    }
    if e.is_a(Tag::SeriesBase) {
        return series_attribute(e, name);
    }
    None
}

/// `e.name` for the attributes of this area.
pub(super) fn attribute(_e: &Expr, _name: &str) -> Option<Obj> {
    None
}
