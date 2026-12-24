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
            let (mut chop, mut maxprec) = (Chop::No, None);
            for (k, v) in d.borrow().iter() {
                match (k, v) {
                    (Obj::Str(k), Obj::Bool(b)) if &**k == "chop" => {
                        chop = if *b { Chop::Yes } else { Chop::No };
                    }
                    (Obj::Str(k), Obj::Int(n)) if &**k == "maxprec" => maxprec = n.as_i64(),
                    _ => not_ported("these options of evalf"),
                }
            }
            let mut options = Options::with_chop(chop);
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
        Some(p) if p < 1 << 24 => p,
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
