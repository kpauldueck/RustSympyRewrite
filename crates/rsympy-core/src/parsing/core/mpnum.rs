//! Python's own numbers from outside SymPy: mpmath's `mpf` and `mpc`,
//! `fractions.Fraction` and `decimal.Decimal`. Each is an [`Instance`]
//! that holds its numbers as a tuple.

use std::rc::Rc;

use rsympy_mpf::Mpf;
use rsympy_mpf::ctx::{self as mp, Num, Value};
use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::{self, Mpm};
use crate::expr::Expr;
use crate::numbers::{self, s};
use crate::parsing::ast::Kind;
use crate::parsing::eval::{index, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::relational::CmpOp;
use rsympy_poly::{Dom, El};

pub(crate) const MPF: &str = "mpmath.ctx_mp_python.mpf";
const MPC: &str = "mpmath.ctx_mp_python.mpc";
const FRACTION: &str = "fractions.Fraction";
/// Its base is its name.
pub(crate) const CONSTANT: &str = "mpmath.ctx_mp_python.constant";
const DECIMAL: &str = "decimal.Decimal";

/// How `oracle/suite/codec.py` writes them, and their classes.
pub(crate) const WRITTEN: [(&str, &str); 4] = [
    ("mpf_(", MPF),
    ("mpc_(", MPC),
    ("Fraction_(", FRACTION),
    ("Decimal_(", DECIMAL),
];

/// The way of writing that `text` starts with, and its class.
pub(crate) fn written(text: &str) -> Option<(&'static str, &'static str)> {
    WRITTEN.into_iter().find(|(t, _)| text.starts_with(t))
}

/// The object `class(*args)` as the recordings write it.
pub(crate) fn read(class: &str, args: Vec<Obj>) -> Obj {
    let base = match args.as_slice() {
        [Obj::Tuple(t)] => Obj::Tuple(t.clone()),
        _ => Obj::tuple(args),
    };
    Obj::Inst(Instance::new(class, base, vec![]))
}

/// Whether it is one of these.
pub(crate) fn is_number(i: &Instance) -> bool {
    WRITTEN.iter().any(|(_, p)| i.is(p))
}

/// `hasattr(x, name)` of an `mpf` or `mpc`, for the names that mpmath asks for.
pub(crate) fn hasattr(o: &Obj, name: &str) -> Option<bool> {
    if let Some(found) = super::mpctx::hasattr(o, name) {
        return Some(found);
    }
    let v = value(o).filter(|_| matches!(o, Obj::Inst(_)))?;
    Some(match name {
        "_mpf_" => matches!(v, Value::Mpf(_)),
        "_mpc_" => matches!(v, Value::Mpc(_)),
        "real" | "imag" | "conjugate" | "ae" => true,
        "_mpi_" | "_mpq_" | "__iter__" | "__len__" | "tolist" => false,
        _ => return None,
    })
}

/// `int(x)` of an `mpf`.
pub(crate) fn whole(i: &Instance) -> Option<Int> {
    let x = (i.path() == MPF).then(|| raw_mpf(&i.base()))?;
    Some(rsympy_mpf::to_int(&x, None).unwrap_or_else(|_| {
        raise(
            crate::error::ErrorKind::ValueError,
            "cannot convert inf or nan to int",
        )
    }))
}

/// The text of such an object.
pub(crate) fn text(i: &Instance) -> Option<String> {
    let path = i.path();
    let (name, _) = WRITTEN.iter().find(|(_, p)| *p == path)?;
    let tuple = |v: &Obj| -> String {
        let v = parts(v);
        let v: Vec<String> = v.iter().map(crate::parsing::instance::encode).collect();
        v.join(", ")
    };
    let base = i.base();
    Some(match path {
        MPF => format!("{name}({}))", tuple(&base)),
        MPC => {
            let v = parts(&base);
            format!("{name}(({}), ({})))", tuple(&v[0]), tuple(&v[1]))
        }
        _ => format!("{name}{})", tuple(&base)),
    })
}

/// The constant that the recordings write as `mpmath_('name')`.
pub(crate) fn read_constant(text: &str) -> Option<Obj> {
    let name = text.strip_prefix("mpmath_('")?.strip_suffix("')")?;
    Some(Obj::Inst(Instance::new(CONSTANT, Obj::str(name), vec![])))
}

/// mpmath's `pi` or another constant as an `mpf` of the precision of `mp`;
/// any other object as it is.
pub(crate) fn of_constant(o: Obj) -> Obj {
    let name = match &o {
        Obj::Inst(i) if i.is(CONSTANT) => i.base(),
        _ => return o,
    };
    let e = match &name {
        Obj::Str(s) if &**s == "pi" => s::pi(),
        Obj::Str(s) if &**s == "e" => s::exp1(),
        _ => not_ported("this constant of mpmath"),
    };
    from_mpm(evalf::to_mpmath(&e, mp::prec(), false))
}

fn parts(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Tuple(t) => t.to_vec(),
        _ => not_ported("an mpmath number of this form"),
    }
}

/// An `_mpf_` tuple as a number, and back.
pub(crate) fn raw_mpf(o: &Obj) -> Mpf {
    let v = parts(o);
    let int = |i: usize| v.get(i).and_then(index);
    let small = |i: usize| int(i).and_then(|x| x.as_i64());
    let (Some(sign), Some(man), Some(exp), Some(bc)) = (small(0), int(1), int(2), small(3)) else {
        not_ported("an mpf with other parts")
    };
    if !(0..=1).contains(&sign) {
        // (mpmath keeps the sign as given, and its arithmetic goes wrong)
        not_ported("an mpf whose sign is neither 0 nor 1")
    }
    Mpf {
        sign: u8::from(sign != 0),
        man,
        exp,
        bc,
    }
}

pub(crate) fn mpf_tuple(m: &Mpf) -> Obj {
    let small = |i: i64| Obj::Int(Int::from(i));
    Obj::tuple(vec![
        small(i64::from(m.sign)),
        Obj::Int(m.man.clone()),
        Obj::Int(m.exp.clone()),
        small(m.bc),
    ])
}

fn instance(o: &Obj) -> Option<(&Rc<Instance>, &'static str)> {
    match o {
        Obj::Inst(i) => {
            let path = i.path();
            WRITTEN.iter().any(|(_, p)| *p == path).then_some((i, path))
        }
        _ => None,
    }
}

pub(crate) fn is_ours(o: &Obj) -> bool {
    instance(o).is_some() || matches!(o, Obj::Entry(_)) && value(o).is_some()
}

/// The object of an mpmath number.
pub(crate) fn from_value(v: &Value) -> Obj {
    let (class, base) = match v {
        Value::Mpf(m) => (MPF, mpf_tuple(m)),
        Value::Mpc((re, im)) => (MPC, Obj::tuple(vec![mpf_tuple(re), mpf_tuple(im)])),
    };
    Obj::Inst(Instance::new(class, base, vec![]))
}

pub(crate) fn from_mpm(m: Mpm) -> Obj {
    match m {
        Mpm::Int(i) => Obj::Int(i),
        Mpm::Mpf(m) => from_value(&Value::Mpf(m)),
        Mpm::Mpc(re, im) => from_value(&Value::Mpc((re, im))),
    }
}

/// `mpmath.fac(n)`.
pub(crate) fn factorial(n: i64) -> Obj {
    let n = Value::Mpf(rsympy_mpf::from_int(
        &Int::from(n),
        0,
        rsympy_mpf::Rnd::Nearest,
    ));
    from_value(&ok(mp::factorial(&n)))
}

/// The mpmath number an object is.
pub(crate) fn value(o: &Obj) -> Option<Value> {
    if let Obj::Entry(e) = o {
        // (its constants are numbers of the working precision)
        return crate::parsing::lambdify::constant(e.target);
    }
    let (i, path) = instance(o)?;
    match path {
        MPF => Some(Value::Mpf(raw_mpf(&i.base()))),
        MPC => {
            let v = parts(&i.base());
            Some(Value::Mpc((raw_mpf(&v[0]), raw_mpf(&v[1]))))
        }
        _ => None,
    }
}

/// `sympify(o)`: the converters of `mpnumeric`, `Fraction` and `Decimal`.
pub(crate) fn convert(o: &Obj) -> Option<Expr> {
    if matches!(o, Obj::Inst(i) if i.is(CONSTANT)) {
        return convert(&of_constant(o.clone()));
    }
    if let Some(v) = value(o) {
        // Expr._from_mpmath(x, x.context.prec)
        return Some(evalf::from_mpmath(&v, mp::prec()));
    }
    let (i, path) = instance(o)?;
    let v = parts(&i.base());
    match path {
        FRACTION => {
            let int = |i: usize| index(&v[i]).expect("a Fraction's integers");
            Some(Expr::rational(int(0), int(1)))
        }
        // Float(a)
        DECIMAL => float(o, rsympy_mpf::dps_to_prec(15)),
        _ => None,
    }
}

/// The digits of a `Decimal`.
fn decimal(o: &Obj) -> Option<String> {
    let (i, path) = instance(o)?;
    match parts(&i.base()).first() {
        Some(Obj::Str(t)) if path == DECIMAL => Some(t.to_string()),
        _ => None,
    }
}

/// `Float(num, dps, precision)` for one of these and a `RealElement`.
pub(crate) fn new_float(o: &Obj, dps: Option<Obj>, precision: Option<Obj>) -> Expr {
    let small = |o: &Obj| match index(o).and_then(|i| i.as_i64()) {
        Some(i) if (1..1 << 20).contains(&i) => i,
        _ => not_ported("Float with this precision"),
    };
    let given = match (&dps, &precision) {
        (Some(_), Some(_)) => raise(
            ErrorKind::ValueError,
            "Both decimal and binary precision supplied. Supply only one. ",
        ),
        (Some(d), None) => Some(rsympy_mpf::dps_to_prec(small(d))),
        (None, Some(p)) => Some(small(p)),
        (None, None) => None,
    };
    if let Obj::Elem(e) = o {
        return match (&e.0, &e.1) {
            // its context has the field's precision
            (Dom::RR(p), El::Real(m)) => {
                numbers::float_new((**m).clone(), given.unwrap_or(*p), true)
            }
            _ => not_ported(format!("Float of a {}", type_name(o))),
        };
    }
    let default = match value(o) {
        Some(_) => mp::prec(),
        None => rsympy_mpf::dps_to_prec(15),
    };
    float(o, given.unwrap_or(default)).unwrap_or_else(|| {
        // mpmath.mpf(num, prec=precision)
        not_ported(format!("Float of a {}", type_name(o)))
    })
}

/// `Float(num, precision=precision)` for one of these.
pub(crate) fn float(o: &Obj, precision: i64) -> Option<Expr> {
    if let Some(t) = decimal(o) {
        let t = t.to_lowercase();
        return Some(match t.as_str() {
            "nan" => s::nan(),
            "infinity" => s::infinity(),
            "-infinity" => s::negative_infinity(),
            _ => numbers::float_from_str(&t, None, Some(precision)),
        });
    }
    match value(o)? {
        Value::Mpf(m) => {
            // Float._new(num._mpf_, precision)
            Some(numbers::float_new(m, precision, true))
        }
        Value::Mpc(_) => raise(ErrorKind::TypeError, "cannot create mpf from mpc"),
    }
}

/// What mpmath's operators make of the other operand (`mpf_convert_rhs`,
/// `ctx.convert(other, strings=False)`), or `None` for `NotImplemented`.
fn operand(o: &Obj) -> Option<Value> {
    if let Some(v) = value(o) {
        return Some(v);
    }
    let num = match o {
        Obj::Int(i) => Num::Int(i.clone()),
        Obj::Bool(b) => Num::Int(Int::from(i64::from(*b))),
        Obj::Float(x) => Num::Float(*x),
        Obj::Complex(re, im) => Num::Complex(*re, *im),
        // Float._mpf_
        Obj::Expr(e) if e.is_Float() => {
            return Some(Value::Mpf(e.as_float().expect("a Float").0.clone()));
        }
        // (registered as a `numbers.Rational`: `convert` rounds it down)
        Obj::Expr(e) if e.is_Rational() => Num::Mpq(e.p(), e.q()),
        _ => return None,
    };
    Some(ok(mp::convert(&num)))
}

fn ok<T>(r: mp::CtxResult<T>) -> T {
    r.unwrap_or_else(|e| crate::error::raise_ctx(e))
}

/// `a op b` where one of them is an mpmath number.
pub(crate) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if value(a).is_none() && value(b).is_none() {
        return None;
    }
    // The method of the left operand goes first: a SymPy object's sympifies
    // the mpf.
    if let Obj::Expr(e) = a {
        let b = convert(b)?;
        return Some(crate::parsing::eval::binop(
            op,
            &Obj::Expr(e.clone()),
            &Obj::Expr(b),
        ));
    }
    match (operand(a), operand(b)) {
        (Some(x), Some(y)) => {
            let v = match op {
                Kind::Pow if let Obj::Int(n) = b => ok(mp::pow_int(&x, n)),
                Kind::Div if let Obj::Int(n) = a => ok(mp::rdiv_int(n, &y)),
                Kind::Add => mp::add(&x, &y),
                Kind::Sub => mp::sub(&x, &y),
                Kind::Mult => mp::mul(&x, &y),
                Kind::Div => ok(mp::div(&x, &y)),
                Kind::Pow => ok(mp::pow(&x, &y)),
                Kind::Mod => ok(mp::fmod(&x, &y)),
                _ => return None,
            };
            Some(from_value(&v))
        }
        // NotImplemented: the reflected method of the SymPy object
        _ => match b {
            Obj::Expr(_) => Some(crate::parsing::eval::binop(op, &Obj::Expr(convert(a)?), b)),
            Obj::None | Obj::Str(_) => raise(
                ErrorKind::TypeError,
                format!(
                    "unsupported operand type(s): '{}' and '{}'",
                    type_name(a),
                    type_name(b)
                ),
            ),
            _ => None,
        },
    }
}

/// `float(o)` of an mpmath number.
pub(crate) fn py_float(o: &Obj) -> Option<f64> {
    match value(o)? {
        Value::Mpf(m) => match rsympy_mpf::to_float(&m, false, mp::rounding()) {
            Some(x) => Some(x),
            None => raise(ErrorKind::OverflowError, "math range error"),
        },
        Value::Mpc(_) => raise(
            ErrorKind::TypeError,
            "float() argument must be a string or a real number, not 'mpc'",
        ),
    }
}

/// `a == b` where one of them is one of these.
pub(crate) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    if !is_ours(a) && !is_ours(b) {
        return None;
    }
    if value(a).is_none() && value(b).is_none() {
        // Fraction and Decimal
        return match (convert(a), convert(b)) {
            (Some(x), Some(y)) => Some(numbers::py_eq(&x, &y)),
            _ => not_ported("comparing a Decimal"),
        };
    }
    if let Obj::Expr(e) = a {
        return Some(numbers::py_eq(e, &convert(b)?));
    }
    match (operand(a), operand(b)) {
        (Some(x), Some(y)) => Some(mp::eq(&x, &y)),
        _ => match b {
            Obj::Expr(e) => Some(numbers::py_eq(e, &convert(a)?)),
            Obj::None | Obj::Str(_) | Obj::List(_) | Obj::Tuple(_) => Some(false),
            _ => None,
        },
    }
}

/// `a < b` and the others.
pub(crate) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    if value(a).is_none() && value(b).is_none() {
        return None;
    }
    if let Obj::Expr(_) = a {
        return Some(crate::parsing::eval::order(op, a, &Obj::Expr(convert(b)?)));
    }
    // mpf_convert_rhs, which takes Rational._mpmath_ instead
    let compared = |o: &Obj| match o {
        Obj::Expr(e) if e.is_Rational() => Some(Value::Mpf(numbers::as_mpf_val(e, mp::prec()))),
        o => operand(o),
    };
    if let (Some(x), Some(y)) = (compared(a), compared(b)) {
        return Some(Obj::Bool(ok(match op {
            CmpOp::Lt => mp::lt(&x, &y),
            CmpOp::Le => mp::le(&x, &y),
            CmpOp::Gt => mp::gt(&x, &y),
            CmpOp::Ge => mp::ge(&x, &y),
        })));
    }
    match b {
        Obj::Expr(_) => Some(crate::parsing::eval::order(op, &Obj::Expr(convert(a)?), b)),
        _ => None,
    }
}

/// `abs(o)`, `-o`, `+o`.
pub(crate) fn unary(op: Option<Kind>, o: &Obj) -> Option<Obj> {
    let v = value(o)?;
    Some(from_value(&match op {
        None => mp::abs(&v),
        Some(Kind::USub) => mp::neg(&v),
        Some(Kind::UAdd) => mp::pos(&v),
        Some(_) => return None,
    }))
}

/// `str(o)` and `repr(o)` of an mpf or mpc.
pub(crate) fn py_str(o: &Obj, repr: bool) -> Option<String> {
    let prec = rsympy_mpf::ctx::prec();
    let mpf = |m: &Mpf, dps| rsympy_mpf::to_str(m, dps, true, None, None, false);
    let quoted = |m: &Mpf| format!("'{}'", mpf(m, rsympy_mpf::repr_dps(prec)));
    // (`mp.dps`, however the precision was set)
    let dps = rsympy_mpf::prec_to_dps(prec);
    Some(match (value(o)?, repr) {
        (Value::Mpf(m), true) => format!("mpf({})", quoted(&m)),
        (Value::Mpf(m), false) => mpf(&m, dps),
        (Value::Mpc((re, im)), true) => {
            format!("mpc(real={}, imag={})", quoted(&re), quoted(&im))
        }
        (Value::Mpc(z), false) => {
            let t = rsympy_mpf::mpc_to_str(&z, dps, true, None, None, false);
            format!("({t})")
        }
    })
}

/// `o.name`.
pub(crate) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let v = value(o)?;
    Some(match (name, &v) {
        ("_mpf_", Value::Mpf(m)) => mpf_tuple(m),
        ("_mpc_", Value::Mpc((re, im))) => Obj::tuple(vec![mpf_tuple(re), mpf_tuple(im)]),
        ("real", v) => from_value(&Value::Mpf(v.real())),
        ("imag", v) => from_value(&Value::Mpf(v.imag())),
        ("context", _) => super::mpctx::context(),
        _ => return None,
    })
}

/// `bool(i)`.
pub(crate) fn truthy(i: &Instance) -> Option<bool> {
    let v = match i.path() {
        MPF => Value::Mpf(raw_mpf(&i.base())),
        MPC => {
            let v = parts(&i.base());
            Value::Mpc((raw_mpf(&v[0]), raw_mpf(&v[1])))
        }
        FRACTION => return Some(parts(&i.base())[0].truthy()),
        _ => return None,
    };
    Some(mp::truthy(&v))
}
