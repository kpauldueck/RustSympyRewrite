//! Calls of mpmath's functions: `mpmath.<name>(*args)`.

use rsympy_mpf::ctx::{self as mp, CtxConstant, Num, Value};
use rsympy_mpf::ctx_quad;
use rsympy_mpf::pynum::{self, N};
use rsympy_mpf::{Mpf, special};
use rsympy_num::Int;

use super::super::core::mpnum::{from_value, mpf_tuple, py_float, raw_mpf, value};
use super::super::dispatch;
use super::super::eval::{Args, type_name};
use super::super::numpy::{self, item_of};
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
        // (`ctx.npconvert`)
        o if let Some(x) = item_of(o) => num(&x),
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
    // mpf_convert_arg: of numpy's numbers only `float64` is a Python number.
    if item_of(o).is_some() && type_name(o) != "float64" {
        let text = numpy::text(o, true).unwrap_or_default();
        raise(
            ErrorKind::TypeError,
            format!("cannot create mpf from {text}"),
        );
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
    const DIRECT: [&str; 27] = [
        "_as_points",
        "convert",
        "ldexp",
        "frexp",
        "mag",
        "isint",
        "isnpint",
        "to_fixed",
        "fsum",
        "fdot",
        "nstr",
        "matrix",
        "sign",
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

/// Whether [`quad`] can do it: the tanh-sinh rule over up to three intervals.
fn usual_quad(args: &Args) -> bool {
    let kw = match args.kw.as_slice() {
        [] => true,
        [(k, Obj::Int(_))] => k == "maxdegree",
        _ => false,
    };
    kw && (2..5).contains(&args.pos.len())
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
        ("matrix", [m, n]) => mpmatrix::zeros(m, n),
        ("ldexp", [x, Obj::Int(n)]) => {
            let n = n
                .as_i64()
                .unwrap_or_else(|| not_ported("mpmath.ldexp by this much"));
            from_value(&ok(mp::ldexp(&converted(x), n)))
        }
        ("frexp", [x]) => {
            let (y, n) = ok(mp::frexp(&converted(x)));
            Obj::tuple(vec![from_value(&y), Obj::Int(n.into())])
        }
        ("mag", [Obj::Int(n)]) if !n.is_zero() => mag(&converted(&Obj::Int(n.clone()))),
        ("mag", [x]) => mag(&converted(x)),
        ("isint", [x]) => Obj::Bool(mp::isint(&converted(x), false)),
        ("isint", [x, g]) => Obj::Bool(mp::isint(&converted(x), g.truthy())),
        ("isnpint", [x]) => Obj::Bool(mp::isnpint(&converted(x))),
        ("to_fixed", [x, Obj::Int(prec)]) => match (converted(x), prec.as_i64()) {
            (Value::Mpf(m), Some(prec)) => Obj::Int(rsympy_mpf::to_fixed(&m, prec)),
            _ => return None,
        },
        ("_ifac" | "ifac", [Obj::Int(n)]) => dispatch::call(
            &dispatch::object("math.factorial", false),
            vec![Obj::Int(n.clone())],
            vec![],
        ),
        // (a constant that has the digits of each moment)
        ("fraction", [Obj::Int(p), Obj::Int(q)]) => {
            from_value(&ok(mp::convert(&Num::Mpq(p.clone(), q.clone()))))
        }
        // (intervals have their own context)
        ("_as_points", [x]) => x.clone(),
        ("fsum", [x]) => fsum(x, false, false),
        ("fdot", [_] | [_, _]) => fdot(&args.pos, false),
        ("j0" | "j1", [x]) => {
            let order = N::from(i64::from(name == "j1"));
            from_value(&mpmath_call("besselj", &[order, number(x)]))
        }
        ("agm", [x]) => from_value(&ok(mp::agm(&converted(x), None))),
        ("fmod", [x, y]) => from_value(&ok(mp::fmod(&converted(x), &converted(y)))),
        ("bernoulli", [Obj::Int(n)]) if let Some(n) = n.as_i64() => {
            let b = rsympy_mpf::mpf_bernoulli(n, mp::prec(), Some(mp::rounding()));
            from_value(&Value::Mpf(ok(b.map_err(Into::into))))
        }
        ("nstr", [x]) => Obj::str(&nstr(x, 6, &Digits::default())),
        ("nstr", [x, Obj::Int(n)]) if let Some(n) = n.as_i64() => {
            Obj::str(&nstr(x, n, &Digits::default()))
        }
        ("quad", [f, points @ ..]) if (1..4).contains(&points.len()) => quad(f, points, None),
        _ => return None,
    })
}

/// The keyword arguments of `libmp.to_str`.
struct Digits {
    strip_zeros: bool,
    min_fixed: Option<i64>,
    max_fixed: Option<i64>,
    show_zero_exponent: bool,
}

impl Default for Digits {
    fn default() -> Digits {
        Digits {
            strip_zeros: true,
            min_fixed: None,
            max_fixed: None,
            show_zero_exponent: false,
        }
    }
}

impl Digits {
    fn of(kw: &[(String, Obj)]) -> Option<Digits> {
        let mut d = Digits::default();
        for (k, v) in kw {
            let bound = || match py_float(v) {
                Some(x) if x == f64::INFINITY => Some(i64::MAX),
                Some(x) if x == f64::NEG_INFINITY => Some(i64::MIN),
                _ => match v {
                    Obj::Int(n) => n.as_i64(),
                    _ => None,
                },
            };
            match &**k {
                "strip_zeros" => d.strip_zeros = v.truthy(),
                "show_zero_exponent" => d.show_zero_exponent = v.truthy(),
                "min_fixed" => d.min_fixed = Some(bound()?),
                "max_fixed" => d.max_fixed = Some(bound()?),
                _ => return None,
            }
        }
        Some(d)
    }
}

/// `ctx.nstr(x, n, **kwargs)`.
fn nstr(x: &Obj, n: i64, d: &Digits) -> String {
    let list = |v: &[Obj]| {
        v.iter()
            .map(|x| nstr(x, n, d))
            .collect::<Vec<_>>()
            .join(", ")
    };
    match x {
        Obj::List(v) => return format!("[{}]", list(&v.borrow())),
        Obj::Tuple(v) => return format!("({})", list(v)),
        _ => {}
    }
    if let Some(text) = mpmatrix::nstr(x, |x| nstr(x, n, d)) {
        return text;
    }
    // (a constant and SymPy's Float have a `_mpf_` too)
    let constant = matches!(x, Obj::Entry(e) if constant(e.target).is_some());
    let float = matches!(x, Obj::Expr(e) if e.is_Float());
    let v = if constant || float {
        Some(converted(x))
    } else {
        value(x)
    };
    let (a, b, c) = (d.min_fixed, d.max_fixed, d.show_zero_exponent);
    match v {
        Some(Value::Mpf(m)) => rsympy_mpf::to_str(&m, n, d.strip_zeros, a, b, c),
        Some(Value::Mpc(z)) => {
            format!(
                "({})",
                rsympy_mpf::mpc_to_str(&z, n, d.strip_zeros, a, b, c)
            )
        }
        None => super::super::pyrun::methods::text(
            x,
            if matches!(x, Obj::Str(_)) {
                "repr"
            } else {
                "str"
            },
        ),
    }
}

/// `ctx.fdot(pairs)` or `ctx.fdot(x, y)`.
fn fdot(args: &[Obj], conjugate: bool) -> Obj {
    let second = |b: &Obj| match (converted(b), conjugate) {
        (Value::Mpc((re, im)), true) => {
            Value::Mpc((re, rsympy_mpf::mpf_neg(&im, 0, rsympy_mpf::ROUND_FAST)))
        }
        (b, _) => b,
    };
    let lists: Vec<Vec<Obj>> = args.iter().map(dispatch::iterate).collect();
    let pair = |p: &Obj| match dispatch::iterate(p).as_slice() {
        [a, b] => (converted(a), second(b)),
        _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
    };
    from_value(&match lists.as_slice() {
        [x, y] => mpmatrix::fdot(x.iter().zip(y).map(|(a, b)| (converted(a), second(b)))),
        _ => mpmatrix::fdot(lists[0].iter().map(pair)),
    })
}

/// `ctx.mag(x)`.
fn mag(x: &Value) -> Obj {
    from_value(&Value::Mpf(match mp::mag(x) {
        mp::Mag::Finite(n) => return Obj::Int(n.into()),
        mp::Mag::NegInf => rsympy_mpf::FNINF,
        mp::Mag::PosInf => rsympy_mpf::FINF,
        mp::Mag::Nan => rsympy_mpf::FNAN,
    }))
}

/// `ctx.fsum(terms, absolute, squared)`: rounded once.
fn fsum(terms: &Obj, absolute: bool, squared: bool) -> Obj {
    use rsympy_mpf::{mpc_abs, mpc_pow_int, mpf_abs, mpf_mul, mpf_sum};
    let (prec, rnd) = (mp::prec(), mp::rounding());
    let exact = |a: &Mpf, b: &Mpf| mpf_mul(a, b, 0, rsympy_mpf::ROUND_FAST);
    let (mut real, mut imag) = (vec![], vec![]);
    for x in dispatch::iterate(terms) {
        match converted(&x) {
            Value::Mpf(m) if squared => real.push(exact(&m, &m)),
            Value::Mpf(m) if absolute => real.push(mpf_abs(&m, 0, rnd)),
            Value::Mpf(m) => real.push(m),
            Value::Mpc((a, b)) if squared && absolute => {
                real.push(exact(&a, &a));
                real.push(exact(&b, &b));
            }
            Value::Mpc(z) if squared => {
                let two = Int::from(2);
                let (a, b) =
                    ok(mpc_pow_int(&z, &two, prec + 10, rsympy_mpf::ROUND_FAST)
                        .map_err(Into::into));
                real.push(a);
                imag.push(b);
            }
            Value::Mpc(z) if absolute => real.push(mpc_abs(&z, prec, rsympy_mpf::ROUND_FAST)),
            Value::Mpc((a, b)) => {
                real.push(a);
                imag.push(b);
            }
        }
    }
    let re = mpf_sum(&real, prec, rnd, absolute);
    from_value(&match imag.is_empty() {
        true => Value::Mpf(re),
        false => Value::Mpc((re, mpf_sum(&imag, prec, rnd, false))),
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
    if name == "fsum"
        && args.pos.len() == 1
        && args
            .kw
            .iter()
            .all(|(k, _)| k == "absolute" || k == "squared")
    {
        let (absolute, squared) = (args.take("absolute"), args.take("squared"));
        let on = |o: Option<Obj>| o.is_some_and(|o| o.truthy());
        return Ok(fsum(&args.pos[0], on(absolute), on(squared)));
    }
    if name == "fdot"
        && let ([_, ..], [(k, conjugate)]) = (args.pos.as_slice(), args.kw.as_slice())
        && k == "conjugate"
        && args.pos.len() < 3
    {
        return Ok(fdot(&args.pos, conjugate.truthy()));
    }
    if name == "nstr"
        && let Some(d) = Digits::of(&args.kw)
        && !args.kw.is_empty()
    {
        let n = match args.pos.as_slice() {
            [_] => Some(6),
            [_, Obj::Int(n)] => n.as_i64(),
            _ => None,
        };
        if let Some(n) = n {
            return Ok(Obj::str(&nstr(&args.pos[0], n, &d)));
        }
    }
    if name == "quad" && !usual_quad(&args) {
        return Ok(super::super::core::mpctx::copied("quad", args));
    }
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
        not_ported(format!("mpmath.{name} of a list"));
    }
    let is_code = |o: &Obj| match o {
        Obj::Lambda(_) | Obj::Run(_) | Obj::Inst(_) => value(o).is_none() && item_of(o).is_none(),
        _ => false,
    };
    if args.pos.iter().any(is_code) {
        not_ported(format!("mpmath.{name} of a {}", type_name(&args.pos[0])));
    }
    let numbers: Vec<N> = args.pos.iter().map(number).collect();
    Ok(from_value(&mpmath_call(&name, &numbers)))
}
