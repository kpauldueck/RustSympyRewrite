//! Real intervals of mpmath (`mpmath.mpi`, the class `ivmpf` of
//! `mpmath/ctx_iv.py`) with the arithmetic of `mpmath/libmp/libmpi.py`.
//! Their context has a precision of its own, which nothing here changes.

use std::any::Any;
use std::rc::Rc;

use rsympy_mpf::Rnd::{Ceiling, Floor};
use rsympy_mpf::{
    FHALF, FINF, FNAN, FNINF, FONE, FZERO, Mpf, MpfResult, from_float, from_int, from_str, mpf_add,
    mpf_div, mpf_exp, mpf_le, mpf_log, mpf_lt, mpf_mul, mpf_neg, mpf_pos, mpf_pow_int, mpf_sign,
    mpf_sqrt, mpf_sub, prec_to_dps, repr_dps, to_int, to_str,
};
use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::ast::Kind;
use crate::parsing::eval::Args;
use crate::parsing::ext::PyObject;
use crate::parsing::pyobj::Obj;

use super::mpnum;

pub(in crate::parsing) const CLASS: &str = "mpmath.ctx_iv.ivmpf";

/// `iv.prec`
const PREC: i64 = 53;

type Mpi = (Mpf, Mpf);

struct Interval(Mpi);

fn wrap(v: Mpi) -> Obj {
    Obj::Py(Rc::new(Interval(v)))
}

fn interval(o: &Obj) -> Option<&Mpi> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref::<Interval>().map(|i| &i.0),
        _ => None,
    }
}

/// `str(o)`, None if it is no interval.
pub(in crate::parsing) fn text(o: &Obj) -> Option<String> {
    interval(o).map(|v| Interval(v.clone()).text())
}

/// The answer of a function that leaves the reals only where mpmath goes on
/// with complex intervals.
fn real(v: MpfResult<Mpf>) -> Mpf {
    v.unwrap_or_else(|_| not_ported("a complex interval of mpmath"))
}

/// `a` with what stands for nan in its place.
fn or(a: Mpf, nan: Mpf) -> Mpf {
    if a == FNAN { nan } else { a }
}

fn add(s: &Mpi, t: &Mpi, prec: i64) -> Mpi {
    let a = mpf_add(&s.0, &t.0, prec, Floor);
    let b = mpf_add(&s.1, &t.1, prec, Ceiling);
    (or(a, FNINF), or(b, FINF))
}

fn sub(s: &Mpi, t: &Mpi, prec: i64) -> Mpi {
    let a = mpf_sub(&s.0, &t.1, prec, Floor);
    let b = mpf_sub(&s.1, &t.0, prec, Ceiling);
    (or(a, FNINF), or(b, FINF))
}

fn neg(s: &Mpi, prec: i64) -> Mpi {
    (mpf_neg(&s.1, prec, Floor), mpf_neg(&s.0, prec, Ceiling))
}

fn pos(s: &Mpi, prec: i64) -> Mpi {
    (mpf_pos(&s.0, prec, Floor), mpf_pos(&s.1, prec, Ceiling))
}

fn mul(s: &Mpi, t: &Mpi, prec: i64) -> Mpi {
    let ((sa, sb), (ta, tb)) = (s, t);
    let (sas, sbs) = (mpf_sign(sa), mpf_sign(sb));
    let (tas, tbs) = (mpf_sign(ta), mpf_sign(tb));
    for (zero, (a, b)) in [(sas == 0 && sbs == 0, t), (tas == 0 && tbs == 0, s)] {
        if zero {
            return match *a == FNINF || *b == FINF {
                true => (FNINF, FINF),
                false => (FZERO, FZERO),
            };
        }
    }
    let down = |x, y, nan| or(mpf_mul(x, y, prec, Floor), nan);
    let up = |x, y, nan| or(mpf_mul(x, y, prec, Ceiling), nan);
    if sas >= 0 {
        return if tas >= 0 {
            (down(sa, ta, FZERO), up(sb, tb, FINF))
        } else if tbs <= 0 {
            (down(sb, ta, FNINF), up(sa, tb, FZERO))
        } else {
            (down(sb, ta, FNINF), up(sb, tb, FINF))
        };
    }
    if sbs <= 0 {
        return if tas >= 0 {
            (down(sa, tb, FNINF), up(sb, ta, FZERO))
        } else if tbs <= 0 {
            (down(sb, tb, FZERO), up(sa, ta, FINF))
        } else {
            (down(sa, tb, FNINF), up(sa, ta, FINF))
        };
    }
    let cases = [(sa, ta), (sa, tb), (sb, ta), (sb, tb)].map(|(x, y)| mpf_mul(x, y, 0, Floor));
    if cases.contains(&FNAN) {
        return (FNINF, FINF);
    }
    let [mut a, mut b] = [&cases[0], &cases[0]];
    for x in &cases[1..] {
        if mpf_lt(x, a) {
            a = x;
        }
        if mpf_lt(b, x) {
            b = x;
        }
    }
    (mpf_pos(a, prec, Floor), mpf_pos(b, prec, Ceiling))
}

fn square(s: &Mpi, prec: i64) -> Mpi {
    let (sa, sb) = s;
    if mpf_le(&FZERO, sa) {
        (mpf_mul(sa, sa, prec, Floor), mpf_mul(sb, sb, prec, Ceiling))
    } else if mpf_le(sb, &FZERO) {
        (mpf_mul(sb, sb, prec, Floor), mpf_mul(sa, sa, prec, Ceiling))
    } else {
        let sa = mpf_neg(sa, 0, Floor);
        let m = if mpf_lt(&sa, sb) { sb } else { &sa };
        (FZERO, mpf_mul(m, m, prec, Ceiling))
    }
}

fn div(s: &Mpi, t: &Mpi, prec: i64) -> Mpi {
    let ((sa, sb), (ta, tb)) = (s, t);
    let (sas, sbs) = (mpf_sign(sa), mpf_sign(sb));
    let (tas, tbs) = (mpf_sign(ta), mpf_sign(tb));
    if sas == 0 && sbs == 0 {
        return match (tas < 0 && tbs > 0) || tas == 0 || tbs == 0 {
            true => (FNINF, FINF),
            false => (FZERO, FZERO),
        };
    }
    // (all of the real line, though this should be two intervals)
    if tas < 0 && tbs > 0 {
        return (FNINF, FINF);
    }
    if tas < 0 {
        return div(&neg(s, 0), &neg(t, 0), prec);
    }
    let down = |x, y, nan| or(real(mpf_div(x, y, prec, Floor)), nan);
    let up = |x, y, nan| or(real(mpf_div(x, y, prec, Ceiling)), nan);
    if tas == 0 {
        return if (sas < 0 && sbs > 0) || tas == tbs {
            (FNINF, FINF)
        } else if sbs <= 0 {
            (FNINF, up(sb, tb, FNAN))
        } else {
            (down(sa, tb, FNAN), FINF)
        };
    }
    if sas >= 0 {
        (down(sa, tb, FZERO), up(sb, ta, FINF))
    } else if sbs <= 0 {
        (down(sa, ta, FNINF), up(sb, tb, FZERO))
    } else {
        (down(sa, ta, FNINF), up(sb, ta, FINF))
    }
}

fn pow_int(s: &Mpi, n: &Int, prec: i64) -> Mpi {
    let (sa, sb) = s;
    if n.is_negative() {
        return div(&(FONE, FONE), &pow_int(s, &-n, prec + 20), prec);
    }
    match n.as_i64() {
        Some(0) => return (FONE, FONE),
        Some(1) => return s.clone(),
        Some(2) => return square(s, prec),
        _ => {}
    }
    let down = |x| real(mpf_pow_int(x, n, prec, Floor));
    let up = |x| real(mpf_pow_int(x, n, prec, Ceiling));
    if n.is_odd() || mpf_sign(sa) >= 0 {
        (down(sa), up(sb))
    } else if mpf_sign(sb) <= 0 {
        (down(sb), up(sa))
    } else {
        let sa = mpf_neg(sa, 0, Floor);
        (FZERO, up(if mpf_le(sb, &sa) { &sa } else { sb }))
    }
}

fn pow(s: &Mpi, t: &Mpi, prec: i64) -> Mpi {
    let (ta, tb) = t;
    if ta == tb && *ta != FINF && *ta != FNINF {
        if let Ok(n) = to_int(ta, None)
            && from_int(&n, 0, Floor) == *ta
        {
            return pow_int(s, &n, prec);
        }
        if *ta == FHALF {
            return (
                real(mpf_sqrt(&s.0, prec, Floor)),
                real(mpf_sqrt(&s.1, prec, Ceiling)),
            );
        }
    }
    let wp = prec + 20;
    let u = (
        real(mpf_log(&s.0, wp, Floor)),
        real(mpf_log(&s.1, wp, Ceiling)),
    );
    let v = mul(&u, t, wp);
    (mpf_exp(&v.0, prec, Floor), mpf_exp(&v.1, prec, Ceiling))
}

/// One end of an interval, `convert_mpf_` of a number or the end that an
/// interval has there.
fn end(o: &Obj, upper: bool) -> Option<Mpf> {
    let rnd = if upper { Ceiling } else { Floor };
    if let Some((a, b)) = interval(o) {
        return Some(if upper { b.clone() } else { a.clone() });
    }
    if let Some(v) = mpnum::value(o) {
        return match v {
            rsympy_mpf::ctx::Value::Mpf(m) => Some(m),
            rsympy_mpf::ctx::Value::Mpc(_) => not_ported("a complex interval of mpmath"),
        };
    }
    match o {
        Obj::Int(n) => Some(from_int(n, PREC, rnd)),
        Obj::Bool(b) => Some(from_int(&Int::from(i64::from(*b)), PREC, rnd)),
        Obj::Float(x) => Some(from_float(*x, PREC, rnd)),
        _ => None,
    }
}

/// `ctx.convert(o)`: None for what no interval is made of here.
fn convert(o: &Obj) -> Option<Mpi> {
    if let Some(v) = interval(o) {
        return Some(v.clone());
    }
    let ends = |a: &Obj, b: &Obj| Some((point(a, false)?, point(b, true)?));
    let (a, b) = match o {
        // (the forms with a width or two ends in the text)
        Obj::Str(s) if s.contains(['+', '(', ',']) => {
            not_ported("an interval of mpmath from this text")
        }
        Obj::Tuple(t) if t.len() == 2 => ends(&t[0], &t[1])?,
        o => ends(o, o)?,
    };
    if a == FNAN || b == FNAN {
        return Some((FNINF, FINF));
    }
    if !mpf_le(&a, &b) {
        raise(
            ErrorKind::AssertionError,
            "endpoints must be properly ordered",
        );
    }
    Some((a, b))
}

/// [`end`] of a number or its text.
fn point(o: &Obj, upper: bool) -> Option<Mpf> {
    let Obj::Str(s) = o else {
        return end(o, upper);
    };
    let v = from_str(s, PREC, if upper { Ceiling } else { Floor });
    Some(v.unwrap_or_else(|_| not_ported("an interval of mpmath from this text")))
}

/// `mpmath.mpi(a, b=None)`
pub(in crate::parsing) fn mpi(args: &mut Args) -> Obj {
    let given = match args.bind(["a", "b"], 1) {
        [Some(a), None | Some(Obj::None)] => a,
        [Some(a), Some(b)] => Obj::tuple(vec![a, b]),
        _ => unreachable!("bind gives the first"),
    };
    wrap(convert(&given).unwrap_or_else(|| not_ported("an interval of mpmath of this object")))
}

pub(super) fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if interval(a).is_none() && interval(b).is_none() {
        return None;
    }
    let f = match op {
        Kind::Add => add,
        Kind::Sub => sub,
        Kind::Mult => mul,
        Kind::Div => div,
        Kind::Pow => pow,
        _ => not_ported("this operator of an interval of mpmath"),
    };
    // (an `mpf` on the left has a method of its own for this)
    if mpnum::value(a).is_some() {
        not_ported("an mpf and an interval of mpmath");
    }
    match (convert(a), convert(b)) {
        (Some(x), Some(y)) => Some(wrap(f(&x, &y, PREC))),
        _ => not_ported("an interval of mpmath and this object"),
    }
}

pub(super) fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    let v = interval(a)?;
    Some(wrap(match op {
        Kind::USub => neg(v, PREC),
        Kind::UAdd => pos(v, PREC),
        _ => not_ported("this operator of an interval of mpmath"),
    }))
}

impl PyObject for Interval {
    fn class(&self) -> &'static str {
        CLASS
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        let dps = prec_to_dps(PREC) + 5;
        let end = |m| to_str(m, dps, true, None, None, false);
        format!("[{}, {}]", end(&self.0.0), end(&self.0.1))
    }

    fn repr(&self) -> Option<String> {
        let end = |m| to_str(m, repr_dps(PREC), true, None, None, false);
        Some(format!("mpi('{}', '{}')", end(&self.0.0), end(&self.0.1)))
    }

    fn eq(&self, other: &Obj) -> bool {
        match other {
            Obj::None => false,
            o => convert(o).map_or_else(
                || not_ported("an interval of mpmath and this object"),
                |v| self.0 == v,
            ),
        }
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        let (a, b) = &self.0;
        let half = |m: Mpf| rsympy_mpf::mpf_shift(&m, -1);
        let v = match name {
            "a" => a.clone(),
            "b" => b.clone(),
            "real" => return Some(wrap(self.0.clone())),
            "imag" => FZERO,
            "mid" => half(mpf_add(a, b, PREC, rsympy_mpf::Rnd::Nearest)),
            "delta" => mpf_sub(b, a, PREC, rsympy_mpf::Rnd::Up),
            _ => return None,
        };
        Some(wrap((v.clone(), v)))
    }
}
