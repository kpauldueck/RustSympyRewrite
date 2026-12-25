//! Calls of mpmath's functions: `mpmath.<name>(*args)`.

use rsympy_mpf::ctx::{self as mp, CtxConstant, Num, Value};
use rsympy_mpf::ctx_quad;
use rsympy_mpf::pynum::{self, N};
use rsympy_mpf::{Mpf, special};
use rsympy_num::Int;

use super::super::core::mpnum::{from_value, mpf_tuple, py_float, raw_mpf, value};
use super::super::dispatch;
use super::super::eval::{Args, type_name};
use super::super::pyobj::Obj;
use super::mpmatrix;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::application::mpmath_call;
use crate::generated::ClassId as C;

fn ok<T>(r: mp::CtxResult<T>) -> T {
    r.unwrap_or_else(|e| crate::error::raise_ctx(e))
}

/// The number whose `_mpf_` (or the two of an `mpc`) these ints are.
pub(super) fn raw(v: &[i64]) -> Obj {
    let mpf = |v: &[i64]| Mpf {
        sign: u8::from(v[0] != 0),
        man: Int::from(v[1]),
        exp: Int::from(v[2]),
        bc: v[3],
    };
    from_value(&match v.len() {
        4 => Value::Mpf(mpf(v)),
        _ => Value::Mpc((mpf(&v[..4]), mpf(&v[4..]))),
    })
}

/// The value of one of mpmath's constants at the working precision.
pub(in crate::parsing) fn constant(target: &str) -> Option<Value> {
    use rsympy_mpf::{mpf_catalan, mpf_euler};
    // (`library.rs` has it)
    if target.ends_with(".to_rational") {
        return None;
    }
    let c = match target.strip_prefix("mpmath.")? {
        "pi" => CtxConstant::Pi,
        "e" => CtxConstant::E,
        "ln2" => CtxConstant::Ln2,
        "ln10" => CtxConstant::Ln10,
        "phi" => CtxConstant::Phi,
        "degree" => CtxConstant::Degree,
        "eps" => CtxConstant::Eps,
        "euler" => return Some(Value::Mpf(mpf_euler(mp::prec(), mp::rounding()))),
        "catalan" => return Some(Value::Mpf(mpf_catalan(mp::prec(), mp::rounding()))),
        c @ ("khinchin" | "glaisher" | "apery" | "twinprime" | "mertens") => {
            not_ported(format!("mpmath.{c}"))
        }
        _ => return None,
    };
    Some(c.value())
}

/// `ctx.convert(o)` with ints kept apart, as the functions that look for
/// them get them.
fn number(o: &Obj) -> N {
    match o {
        Obj::Int(i) => N::I(i.clone()),
        Obj::Bool(b) => N::I(Int::from(i64::from(*b))),
        o => N::V(converted(o)),
    }
}

/// `ctx.convert(o)`.
pub(super) fn converted(o: &Obj) -> Value {
    if let Some(v) = value(o) {
        return v;
    }
    // (`e._mpc_`)
    if let Obj::Expr(e) = o
        && !e.is_Number()
        && let Some(v) = crate::matrices::numeric::mpc(e)
    {
        return v;
    }
    ok(mp::convert(&num(o)))
}

/// `Add._mpc_`, `Mul._mpc_` and `ImaginaryUnit._mpc_`.
fn complex_parts(e: &Expr) -> Option<(Mpf, Mpf)> {
    let (re, rest) = match e.is_Add() {
        true => e.as_coeff_Add(false),
        false => (crate::numbers::s::zero(), e.clone()),
    };
    let (im, unit) = rest.as_coeff_Mul(false);
    if !unit.is_cls(C::ImaginaryUnit) {
        return None;
    }
    let part = |n: Expr| {
        let n = super::super::calls::new_float(&Obj::Expr(n), None, None);
        n.as_float().map(|f| f.0.clone())
    };
    Some((part(re)?, part(im)?))
}

fn num(o: &Obj) -> Num {
    if let Some(v) = value(o) {
        return Num::Val(v);
    }
    match o {
        Obj::Int(i) => Num::Int(i.clone()),
        Obj::Bool(b) => Num::Int(Int::from(i64::from(*b))),
        Obj::Float(x) => Num::Float(*x),
        Obj::Complex(re, im) => Num::Complex(*re, *im),
        Obj::Str(s) => Num::Str(s.to_string()),
        // Float._mpf_, and the _mpmath_ of Rational
        Obj::Expr(e) if e.is_Float() => {
            Num::Val(Value::Mpf(e.as_float().expect("a Float").0.clone()))
        }
        // (registered as a `numbers.Rational`, which `convert` rounds down)
        Obj::Expr(e) if e.is_Rational() => Num::Mpq(e.p(), e.q()),
        Obj::Expr(e) if let Some(z) = complex_parts(e) => Num::Val(Value::Mpc(z)),
        o => raise(
            ErrorKind::TypeError,
            format!("cannot create mpf from a {}", type_name(o)),
        ),
    }
}

/// `mpmath.mpf(val)`.
fn mpf(o: &Obj) -> Value {
    if let Obj::Tuple(t) = o {
        return match t.len() {
            // normalize(sign, man, exp, bc, prec, rounding)
            4 => Value::Mpf(ok(mp::mpf(&Num::Val(Value::Mpf(raw_mpf(o)))))),
            _ => not_ported("mpf of (man, exp)"),
        };
    }
    if let Obj::Expr(e) = o
        && e.is_Rational()
    {
        // mpf_convert_arg: Rational._mpmath_
        return Value::Mpf(crate::numbers::as_mpf_val(e, mp::prec()));
    }
    Value::Mpf(ok(mp::mpf(&num(o))))
}

fn numbers(o: &Obj) -> Vec<N> {
    dispatch::iterate(o).iter().map(number).collect()
}

/// `mpmath.quad(f, *points)`.
fn quad(f: &Obj, points: &[Obj], max_degree: Option<i64>) -> Obj {
    let infinite = |o: &Obj, sign: f64| match o {
        Obj::Float(x) => *x == sign * f64::INFINITY,
        Obj::Expr(e) if sign > 0.0 => e.is_cls(C::Infinity),
        Obj::Expr(e) => e.is_cls(C::NegativeInfinity),
        o => value(o).is_some_and(|v| mp::isinf(&v) && py_float(o) == Some(sign * f64::INFINITY)),
    };
    let one = |points: &Obj| -> Vec<N> {
        let points = dispatch::iterate(points);
        match points.as_slice() {
            // (looked at before they are converted)
            [a, b] if infinite(a, -1.0) && infinite(b, 1.0) => [-f64::INFINITY, f64::INFINITY]
                .iter()
                .map(|x| N::V(converted(&Obj::Float(*x))))
                .collect(),
            v => v.iter().map(|p| N::V(converted(p))).collect(),
        }
    };
    let points: Vec<Vec<N>> = points.iter().map(one).collect();
    let at = |x: &[N]| -> N {
        let x = x.iter().map(|x| from_value(&x.value())).collect();
        number(&dispatch::call(f, x, vec![]))
    };
    let v = ok(pynum::attempt(|| {
        ctx_quad::quad_nd(&at, &points, max_degree)
    }));
    from_value(&v.value())
}

/// Whether one of mpmath's constants is in the arguments. The functions that
/// work with more digits than the caller get more digits of it.
fn has_constant(args: &[Obj]) -> bool {
    args.iter().any(|a| match a {
        Obj::Entry(e) => constant(e.target).is_some(),
        Obj::List(v) => has_constant(&v.borrow()),
        Obj::Tuple(v) => has_constant(v),
        _ => false,
    })
}

/// The functions that take their arguments as they are at the working
/// precision.
fn is_direct(name: &str) -> bool {
    const DIRECT: [&str; 14] = [
        "mpf",
        "mpc",
        "isnan",
        "isinf",
        "isfinite",
        "isnormal",
        "hypot",
        "power",
        "log",
        "ln",
        "atan2",
        "fabs",
        "im",
        "mpmathify",
    ];
    DIRECT.contains(&name) || mp::Builtin::from_name(name).is_some()
}

/// The classes and functions that give no mpmath number, or take something
/// else.
fn special(name: &str, args: &Args) -> Option<Obj> {
    let test = |f: fn(&Value) -> bool, x: &Obj| Some(Obj::Bool(f(&converted(x))));
    Some(match (name, args.pos.as_slice()) {
        ("mpf", []) => from_value(&Value::Mpf(rsympy_mpf::FZERO)),
        ("mpf", [x]) => from_value(&mpf(x)),
        ("mpc", [z @ Obj::Complex(..)]) => from_value(&converted(z)),
        ("mpc", [re]) => match value(re) {
            Some(Value::Mpc(z)) => from_value(&Value::Mpc(z)),
            _ => from_value(&Value::Mpc(ok(mp::mpc_new(&num(re), &Num::Int(Int::ZERO))))),
        },
        ("mpc", [re, im]) => from_value(&Value::Mpc(ok(mp::mpc_new(&num(re), &num(im))))),
        ("mpmathify" | "convert", [x]) => from_value(&converted(x)),
        ("isnan", [x]) => return test(mp::isnan, x),
        ("isinf", [x]) => return test(mp::isinf, x),
        ("isfinite", [x]) => return test(mp::isfinite, x),
        ("isnormal", [x]) => return test(mp::isnormal, x),
        ("hypot", [x, y]) => from_value(&ok(mp::hypot(&converted(x), &converted(y)))),
        ("power", [x, y]) => from_value(&ok(mp::power(&converted(x), &converted(y)))),
        ("log10", [x]) => from_value(&ok(mp::log10(&converted(x)))),
        ("degrees", [x]) => from_value(&ok(mp::degrees(&converted(x)))),
        ("radians", [x]) => from_value(&mp::radians(&converted(x))),
        ("root" | "nthroot", [x, n]) => {
            let n = match converted(n) {
                Value::Mpf(m) => rsympy_mpf::pynum::to_f64(&m),
                Value::Mpc(_) => raise(ErrorKind::TypeError, "int() of an mpc"),
            };
            if n.is_nan() || n.abs() > 1e9 {
                not_ported("mpmath.root with this n");
            }
            from_value(&ok(mp::root(&converted(x), n as i64, 0)))
        }
        ("hyper", [a, b, z]) => {
            from_value(&ok(special::hyper(&numbers(a), &numbers(b), &number(z))))
        }
        ("meijerg", [a, b, z]) => {
            let pair = |o: &Obj| match dispatch::iterate(o).as_slice() {
                [x, y] => (numbers(x), numbers(y)),
                _ => not_ported("mpmath.meijerg of these lists"),
            };
            let ((an, ap), (bm, bq)) = (pair(a), pair(b));
            let one = N::from(1);
            from_value(&ok(special::meijerg(&an, &ap, &bm, &bq, &number(z), &one)))
        }
        ("psi" | "polygamma", [m, z]) => from_value(&ok(rsympy_mpf::ctx_gamma::psi(
            &converted(m),
            &converted(z),
        ))),
        ("matrix", [rows]) => mpmatrix::matrix(rows),
        ("mnorm", [a]) => mpmatrix::mnorm(a, None),
        ("mnorm", [a, p]) => mpmatrix::mnorm(a, Some(p)),
        ("quad", [f, points @ ..]) if (1..4).contains(&points.len()) => quad(f, points, None),
        _ => return None,
    })
}

/// `mpmath.<name>(*args, **kwargs)`.
pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    if name.ends_with(".to_rational") {
        return Err(args);
    }
    if let Some(v) = constant(&format!("mpmath.{name}")) {
        return match args.pos.is_empty() && args.kw.is_empty() {
            true => Ok(from_value(&v)),
            false => not_ported("calling a constant of mpmath with settings"),
        };
    }
    if name == "mpi" {
        return Ok(super::super::core::mpiv::mpi(&mut args));
    }
    if name == "libmp.libmpf.from_float"
        && let ([Obj::Float(x)], []) = (args.pos.as_slice(), args.kw.as_slice())
    {
        return Ok(mpf_tuple(&rsympy_mpf::from_float(*x, 53, mp::rounding())));
    }
    // (where they are written)
    let name = match name.rsplit_once('.') {
        Some(("ctx_mp_python", name @ ("mpf" | "mpc"))) => name,
        Some((module, name)) if module.starts_with("functions.") => name,
        _ => name,
    };
    if has_constant(&args.pos) && !is_direct(name) {
        if let ("re" | "conj", [x @ Obj::Entry(_)]) = (name, args.pos.as_slice()) {
            return Ok(x.clone());
        }
        not_ported(format!("mpmath.{name} of a constant of mpmath"));
    }
    if name == "quad"
        && let ([f, points @ ..], [(k, Obj::Int(m))]) = (args.pos.as_slice(), args.kw.as_slice())
        && k == "maxdegree"
        && (1..4).contains(&points.len())
    {
        return Ok(quad(f, points, m.as_i64()));
    }
    if args.kw.is_empty()
        && let Some(v) = special(name, &args)
    {
        return Ok(v);
    }
    let mut name = name.to_string();
    for (k, v) in std::mem::take(&mut args.kw) {
        match (&*name, &*k, args.pos.len()) {
            ("gammainc", "regularized", 3) | ("betainc", "regularized", 4) => {
                if v.truthy() {
                    name.push_str("_regularized");
                }
            }
            ("zeta" | "airyai" | "airybi", "derivative", 1)
            | ("zeta" | "besselj" | "bessely", "derivative", 2) => {
                if name == "zeta" && args.pos.len() == 1 {
                    args.pos.push(Obj::Int(Int::ONE));
                }
                args.pos.push(v);
            }
            _ => not_ported(format!("mpmath.{name} with {k}=")),
        }
    }
    // (their argument is what mpmath keeps as `_mpf_` and `_mpc_`)
    match (&*name, args.pos.as_slice()) {
        ("make_mpf", [v @ Obj::Tuple(_)]) => return Ok(from_value(&Value::Mpf(raw_mpf(v)))),
        ("make_mpc", [Obj::Tuple(v)]) if v.len() == 2 => {
            return Ok(from_value(&Value::Mpc((raw_mpf(&v[0]), raw_mpf(&v[1])))));
        }
        _ => {}
    }
    if args.pos.is_empty()
        || matches!(
            &*name,
            "matrix"
                | "sum"
                | "nsum"
                | "nprod"
                | "diff"
                | "findroot"
                | "taylor"
                | "fsum"
                | "fprod"
                | "fdot"
                | "quad"
                | "hyper"
                | "meijerg"
                | "mpf"
                | "mpc"
                | "primepi"
                | "fibonacci"
        )
    {
        return Err(args);
    }
    if args
        .pos
        .iter()
        .any(|a| matches!(a, Obj::List(_) | Obj::Tuple(_)))
    {
        raise(ErrorKind::TypeError, "cannot create mpf from a list");
    }
    let numbers: Vec<N> = args.pos.iter().map(number).collect();
    Ok(from_value(&mpmath_call(&name, &numbers)))
}
