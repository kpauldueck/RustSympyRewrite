//! The functions of `sympy.core.evalf` with the values Python code sees:
//! `_mpf_` tuples and mpmath's numbers.

use rsympy_mpf::{FINF, FNINF, FZERO, Mpf, to_int};
use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::{self, Acc, Chop, INF, Mpm, Options, Quad, Res};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{self, s};
use crate::ops;

use super::super::eval::{Args, index, sympify_expr, type_name};
use super::super::pyobj::Obj;
use super::mpnum::{from_mpm, mpf_tuple, raw_mpf, value};
use super::{expr, int, is_none, required};

fn accuracy(a: Option<Acc>) -> Obj {
    match a {
        None => Obj::None,
        Some(a) if a >= INF / 2 => Obj::Float(f64::INFINITY),
        Some(a) if a <= -INF / 2 => Obj::Float(f64::NEG_INFINITY),
        Some(a) => match i64::try_from(a) {
            Ok(a) => int(a),
            Err(_) => not_ported("an accuracy of more than 64 bits"),
        },
    }
}

/// The tuple `(re, im, re_acc, im_acc)`.
fn write(r: Res) -> Obj {
    let q = match r {
        Res::ComplexInfinity => return expr(s::complex_infinity()),
        Res::Quad(q) => q,
    };
    let part = |x: &Option<Mpf>| x.as_ref().map_or(Obj::None, mpf_tuple);
    Obj::tuple(vec![
        part(&q.re),
        part(&q.im),
        accuracy(q.re_acc),
        accuracy(q.im_acc),
    ])
}

fn read(o: &Obj) -> Quad {
    let Obj::Tuple(t) = o else {
        not_ported(format!("a {} as the result of evalf", type_name(o)))
    };
    let part = |o: &Obj| match o {
        Obj::None => None,
        // (what is false counts as None)
        Obj::Int(i) if i.is_zero() => None,
        o => Some(raw_mpf(o)),
    };
    let acc = |o: &Obj| match o {
        Obj::None => None,
        o => index(o).and_then(|i| i.as_i64()).map(Acc::from),
    };
    match t.as_slice() {
        [re, im, re_acc, im_acc] => Quad {
            re: part(re),
            im: part(im),
            re_acc: acc(re_acc),
            im_acc: acc(im_acc),
        },
        _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
    }
}

/// The dict of options.
fn options(o: Option<Obj>) -> Options {
    match o {
        None | Some(Obj::None) => Options::default(),
        Some(Obj::Dict(d)) => {
            let (mut chop, mut maxprec, mut strict) = (Chop::No, None, false);
            let mut subs = None;
            for (k, v) in d.borrow().iter() {
                match (k, v) {
                    (Obj::Str(k), Obj::Bool(b)) if &**k == "chop" => {
                        chop = if *b { Chop::Yes } else { Chop::No };
                    }
                    (Obj::Str(k), Obj::Int(n)) if &**k == "maxprec" => maxprec = n.as_i64(),
                    (Obj::Str(k), v) if &**k == "strict" => strict = v.truthy(),
                    (Obj::Str(k), Obj::Dict(d)) if &**k == "subs" => {
                        let pair = |(k, v): &(Obj, Obj)| match (k, v) {
                            (Obj::Expr(k), Obj::Expr(v)) => (k.clone(), v.clone()),
                            (Obj::Expr(k), v @ (Obj::Int(_) | Obj::Float(_))) => {
                                (k.clone(), crate::parsing::eval::sympify_expr(v))
                            }
                            _ => not_ported("these subs of evalf"),
                        };
                        subs = Some(d.borrow().iter().map(pair).collect());
                    }
                    // (`verbose` is read nowhere)
                    (Obj::Str(k), _) if matches!(&**k, "verbose" | "_cache") => {}
                    _ => not_ported("these options of evalf"),
                }
            }
            let mut options = Options::with_chop(chop);
            options.set_strict(strict);
            if let Some(subs) = subs {
                options.set_subs(subs);
            }
            if let Some(n) = maxprec {
                options.set_maxprec(n);
            }
            options
        }
        Some(_) => not_ported("these options of evalf"),
    }
}

/// What `f` gives with the options, whose dict gets the `maxprec` that some
/// functions set.
fn with_options<T>(given: Option<Obj>, f: impl FnOnce(&mut Options) -> T) -> T {
    let mut o = options(given.clone());
    let v = f(&mut o);
    if let (Some(Obj::Dict(d)), Some(n)) = (given, o.given_maxprec()) {
        d.borrow_mut()
            .push((Obj::str("maxprec"), int(Int::from(n))));
    }
    v
}

fn precision(o: Option<Obj>) -> i64 {
    let o = required(o);
    match index(&o).and_then(|i| i.as_i64()) {
        // (a negative one gives SymPy's internals nonsense)
        Some(p) if (0..1 << 24).contains(&p) => p,
        _ => not_ported("this precision"),
    }
}

/// `_evalf_with_bounded_error(x, eps, m, options)`.
fn bounded(x: &Expr, eps: Option<&Expr>, m: i64, options: &mut Options) -> Res {
    let log = |x: &Expr| {
        let q = evalf::evalf_(x, 1, &mut Options::default()).unpack();
        (evalf::fastlog(q.re.as_ref()), evalf::fastlog(q.im.as_ref()))
    };
    let m = match eps {
        None => Acc::from(m),
        Some(eps) => {
            if !(eps.is_Rational() || eps.is_Float()) || !crate::exprtools::py_gt(eps, &s::zero()) {
                raise(ErrorKind::ValueError, "eps must be positive");
            }
            log(&ops::div(&s::one(), eps)).0
        }
    };
    let (re, im) = log(x);
    let p = (m + re.max(im) + 2).max(1);
    let Ok(p) = i64::try_from(p) else {
        not_ported("this precision")
    };
    evalf::evalf_(x, p, options)
}

/// The class whose entry of `evalf_table` a function is.
fn evaluates(name: &str, c: C) -> bool {
    match name {
        "evalf_float" => c == C::Float,
        "evalf_rational" => matches!(c, C::Rational | C::Half),
        "evalf_integer" => matches!(c, C::Integer | C::Zero | C::One | C::NegativeOne),
        "evalf_exp" => c == C::Exp,
        "evalf_trig" => matches!(c, C::Cos | C::Sin | C::Tan),
        "evalf_alg_num" => c == C::AlgebraicNumber,
        "evalf_add" => c == C::Add,
        "evalf_mul" => c == C::Mul,
        "evalf_pow" => c == C::Pow,
        "evalf_log" => c == C::Log,
        "evalf_atan" => c == C::Atan,
        "evalf_abs" => c == C::Abs,
        "evalf_re" => c == C::Re,
        "evalf_im" => c == C::Im,
        "evalf_floor" => c == C::Floor,
        "evalf_ceiling" => c == C::Ceiling,
        "evalf_piecewise" => c == C::Piecewise,
        "evalf_integral" => c == C::Integral,
        "evalf_sum" => c == C::Sum,
        "evalf_prod" => c == C::Product,
        _ => false,
    }
}

/// `evalf_add(v, prec, options)` and the others of `evalf_table`.
fn entry(name: &str, args: Args) -> Result<Obj, Args> {
    let [x, prec, opts] = match args.pos.as_slice() {
        [x, prec, opts] if args.kw.is_empty() => [x.clone(), prec.clone(), opts.clone()],
        _ => return Err(args),
    };
    let Obj::Expr(x) = x else {
        return Err(args);
    };
    let prec = precision(Some(prec));
    // (these four look only at the first argument)
    if matches!(
        name,
        "evalf_re" | "evalf_im" | "evalf_abs" | "evalf_floor" | "evalf_ceiling"
    ) && !evaluates(name, x.cls())
    {
        let Some(x) = x.args().first() else {
            raise(ErrorKind::IndexError, "tuple index out of range")
        };
        return Ok(write(with_options(Some(opts), |o| match name {
            "evalf_abs" => evalf::get_abs(x, prec, o),
            "evalf_re" => evalf::get_complex_part(x, 0, prec, o),
            "evalf_im" => evalf::get_complex_part(x, 1, prec, o),
            "evalf_floor" => evalf::get_integer_part(x, -1, o),
            _ => evalf::get_integer_part(x, 1, o),
        })));
    }
    if !evaluates(name, x.cls()) {
        return Err(args);
    }
    // (its entry has the numbers written down; these work them out)
    let number = |m: Mpf| {
        Res::Quad(Quad {
            re: Some(m),
            im: None,
            re_acc: Some(prec.into()),
            im_acc: None,
        })
    };
    Ok(write(match name {
        "evalf_rational" => number(
            rsympy_mpf::from_rational(&x.p(), &x.q(), prec, rsympy_mpf::ROUND_FAST)
                .unwrap_or_else(|e| crate::error::raise_mpf(e)),
        ),
        "evalf_integer" => number(rsympy_mpf::from_int(&x.p(), prec, rsympy_mpf::ROUND_FAST)),
        _ => with_options(Some(opts), |o| {
            evalf::table(&x, prec, o).unwrap_or_else(|| raise(ErrorKind::KeyError, "subs"))
        }),
    }))
}

/// `(value, accuracy)`, where a sum that cancels has a list for its
/// mantissa.
fn terms(o: &Obj) -> Vec<(Mpf, Option<Acc>)> {
    let pair = |t: Obj| match &t {
        Obj::Tuple(t) if t.len() == 2 => (
            raw_mpf(&t[0]),
            index(&t[1]).and_then(|i| i.as_i64()).map(Acc::from),
        ),
        _ => not_ported("a term of another form"),
    };
    super::super::dispatch::iterate(o)
        .into_iter()
        .map(pair)
        .collect()
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.core.evalf.") else {
        return Err(args);
    };
    Ok(match name {
        "bitcount" => {
            let [n] = args.bind(["n"], 1);
            let n = index(&required(n)).unwrap_or_else(|| not_ported("bitcount of this object"));
            Obj::Int(rsympy_num::Int::from(n.abs().bit_length() as i64))
        }
        "complex_accuracy" => {
            let [r] = args.bind(["result"], 1);
            match required(r) {
                Obj::Expr(e) if e.is_cls(C::ComplexInfinity) => Obj::Float(f64::INFINITY),
                r => accuracy(Some(evalf::complex_accuracy(&read(&r)))),
            }
        }
        "get_integer_part" => {
            let [x, no, opts, ints] = args.bind(["expr", "no", "options", "return_ints"], 3);
            let x = sympify_expr(&required(x));
            let no = match index(&required(no)).and_then(|i| i.as_i64()) {
                Some(1) => 1,
                Some(-1) => -1,
                _ => not_ported("this rounding of get_integer_part"),
            };
            let r = with_options(opts, |o| evalf::get_integer_part(&x, no, o));
            if ints.is_some_and(|v| v.truthy()) {
                let q = r.unpack();
                let part = |x: Option<Mpf>| -> Int {
                    to_int(&x.unwrap_or(FZERO), None).unwrap_or_else(|e| crate::error::raise_mpf(e))
                };
                Obj::tuple(vec![int(part(q.re)), int(part(q.im))])
            } else {
                write(r)
            }
        }
        "add_terms" => {
            let [t, prec, target] = args.bind(["terms", "prec", "target_prec"], 3);
            let (t, prec) = (terms(&required(t)), precision(prec));
            let cancels = t.iter().map(|(x, _)| x).cloned().fold(FZERO, |a, b| {
                rsympy_mpf::mpf_add(&a, &b, 0, rsympy_mpf::ROUND_FAST)
            }) == FZERO;
            if t.len() > 1 && cancels {
                not_ported("add_terms with a sum that cancels");
            }
            let (x, acc) = evalf::add_terms(t, prec, precision(target));
            let x = x.as_ref().map_or(Obj::None, mpf_tuple);
            Obj::tuple(vec![x, accuracy(acc)])
        }
        "check_target" => {
            let [x, r, prec] = args.bind(["expr", "result", "prec"], 3);
            let r = Res::Quad(read(&required(r)));
            evalf::check_target(&sympify_expr(&required(x)), &r, precision(prec));
            Obj::None
        }
        "chop_parts" => {
            let [r, prec] = args.bind(["value", "prec"], 2);
            write(evalf::chop_parts(
                match required(r) {
                    Obj::Expr(e) if e.is_cls(C::ComplexInfinity) => Res::ComplexInfinity,
                    r => Res::Quad(read(&r)),
                },
                precision(prec),
            ))
        }
        "finalize_complex" => {
            let [re, im, prec] = args.bind(["re", "im", "prec"], 3);
            let z = (raw_mpf(&required(re)), raw_mpf(&required(im)));
            write(evalf::finalize_complex(z, precision(prec)))
        }
        "get_abs" | "do_integral" => {
            let [x, prec, opts] = args.bind(["expr", "prec", "options"], 3);
            let (x, prec) = (sympify_expr(&required(x)), precision(prec));
            if name == "do_integral"
                && (!x.is_cls(C::Integral) || x.args().len() != 2 || x.arg(1).args().len() != 3)
            {
                not_ported("do_integral of this object");
            }
            write(with_options(opts, |o| match name {
                "get_abs" => evalf::get_abs(&x, prec, o),
                _ => Res::Quad(evalf::do_integral(&x, prec, o)),
            }))
        }
        "get_complex_part" => {
            let [x, no, prec, opts] = args.bind(["expr", "no", "prec", "options"], 4);
            let no = match index(&required(no)).and_then(|i| i.as_i64()) {
                Some(n @ (0 | 1)) => n as usize,
                // (`res[no::2]` of another start)
                _ => not_ported("get_complex_part of a part other than 0 or 1"),
            };
            let (x, prec) = (sympify_expr(&required(x)), precision(prec));
            write(with_options(opts, |o| {
                evalf::get_complex_part(&x, no, prec, o)
            }))
        }
        "hypsum" => {
            let [x, n, start, prec] = args.bind(["expr", "n", "start", "prec"], 4);
            let start = index(&required(start)).unwrap_or_else(|| not_ported("this start"));
            let (x, n) = (sympify_expr(&required(x)), sympify_expr(&required(n)));
            mpf_tuple(&evalf::hypsum(&x, &n, &start, precision(prec).into()))
        }
        _ if name.starts_with("evalf_") => return entry(name, args),
        "evalf" => {
            let [x, prec, opts] = args.bind(["x", "prec", "options"], 3);
            let x = sympify_expr(&required(x));
            write(with_options(opts, |o| {
                evalf::evalf_(&x, precision(prec), o)
            }))
        }
        "_evalf_with_bounded_error" => {
            let [x, eps, m, opts] = args.bind(["x", "eps", "m", "options"], 1);
            let eps = eps.filter(|e| !is_none(e)).map(|e| sympify_expr(&e));
            let m = match m {
                None | Some(Obj::None) => 0,
                m => precision(m),
            };
            let x = sympify_expr(&required(x));
            write(bounded(&x, eps.as_ref(), m, &mut options(opts)))
        }
        "as_mpmath" => {
            let [x, prec, opts] = args.bind(["x", "prec", "options"], 3);
            let x = sympify_expr(&required(x));
            if numbers::py_eq(&x, &numbers::float_from_f64(0.0)) || x.is_cls(C::Zero) {
                return Ok(from_mpm(Mpm::Mpf(FZERO)));
            }
            from_mpm(match x.cls() {
                C::Infinity => Mpm::Mpf(FINF),
                C::NegativeInfinity => Mpm::Mpf(FNINF),
                _ => evalf::quad_to_mpmath(with_options(opts, |o| {
                    evalf::evalf_(&x, precision(prec), o)
                })),
            })
        }
        "quad_to_mpmath" => {
            let [q, ctx] = args.bind(["q", "ctx"], 1);
            if !matches!(ctx, None | Some(Obj::None)) {
                not_ported("quad_to_mpmath with a context");
            }
            from_mpm(evalf::quad_to_mpmath(match required(q) {
                Obj::Expr(e) if e.is_cls(C::ComplexInfinity) => Res::ComplexInfinity,
                q => Res::Quad(read(&q)),
            }))
        }
        "fastlog" => {
            let [x] = args.bind(["x"], 1);
            let x = required(x);
            accuracy(Some(evalf::fastlog(
                (!is_none(&x)).then(|| raw_mpf(&x)).as_ref(),
            )))
        }
        _ => return Err(args),
    })
}

pub(super) fn method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    match (o, name) {
        (Obj::Expr(e), "_to_mpmath") if e.is_a(Tag::Expr) && !e.info().area => {
            let [prec, allow_ints] = args.bind(["prec", "allow_ints"], 1);
            let ints = allow_ints.is_none_or(|v| v.truthy());
            Ok(from_mpm(evalf::to_mpmath(e, precision(prec), ints)))
        }
        (Obj::Entry(_) | Obj::Expr(_), "_from_mpmath") => {
            let [x, prec] = args.bind(["x", "prec"], 2);
            let x = required(x);
            match value(&x) {
                Some(v) => Ok(expr(evalf::from_mpmath(&v, precision(prec)))),
                None => raise(ErrorKind::TypeError, "expected mpmath number (mpf or mpc)"),
            }
        }
        _ => Err(args),
    }
}
