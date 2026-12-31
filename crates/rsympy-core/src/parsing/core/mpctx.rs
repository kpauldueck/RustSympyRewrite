//! mpmath's context `mpmath.mp`, whose precision a program may change, and
//! the methods of its numbers.

use std::any::Any;
use std::rc::Rc;

use rsympy_mpf::ctx as mp;

use crate::error::not_ported;
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::ext::PyObject;
use crate::parsing::pyobj::Obj;
use crate::parsing::{ast::Kind, lambdify, modules};
use crate::relational::CmpOp;

use super::{int, mpnum, required};

/// `mpmath.mp`.
struct Context;

pub(in crate::parsing) fn context() -> Obj {
    Obj::Py(Rc::new(Context))
}

fn is_context(o: &Obj) -> bool {
    matches!(o, Obj::Py(p) if p.as_any().is::<Context>())
}

impl PyObject for Context {
    fn class(&self) -> &'static str {
        "mpmath.ctx_mp.MPContext"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        "mpmath.mp".to_string()
    }

    fn eq(&self, other: &Obj) -> bool {
        is_context(other)
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        match name {
            "dps" => Some(int(mp::dps())),
            "prec" => Some(int(mp::prec())),
            "workprec" | "workdps" | "extraprec" | "extradps" => Some(manager(name)),
            "zero" => Some(number(0)),
            "one" => Some(number(1)),
            "_fixed_precision" => Some(Obj::Bool(false)),
            "NoConvergence" => modules::member("mpmath.libmp", name),
            // (the module has the functions of this context)
            name => lambdify::mpmath_attribute(name),
        }
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        match self.attribute(name) {
            Some(f) => dispatch::call(&f, args.pos, args.kw),
            None => not_ported(format!("mpmath.mp.{name}")),
        }
    }
}

/// `mpf(n)`.
fn number(n: i64) -> Obj {
    dispatch::call(&dispatch::object("mpmath.mpf", true), vec![int(n)], vec![])
}

/// `ctx_mp.PrecisionManager` and the functions that make one.
static MANAGERS: &str = "
class PrecisionManager:
    def __init__(self, ctx, precfun, dpsfun, normalize_output=False):
        self.ctx = ctx
        self.precfun = precfun
        self.dpsfun = dpsfun
        self.normalize_output = normalize_output

    def __call__(self, f):
        def g(*args, **kwargs):
            orig = self.ctx.prec
            try:
                if self.precfun:
                    self.ctx.prec = self.precfun(self.ctx.prec)
                else:
                    self.ctx.dps = self.dpsfun(self.ctx.dps)
                if self.normalize_output:
                    v = f(*args, **kwargs)
                    if type(v) is tuple:
                        return tuple([+a for a in v])
                    return +v
                else:
                    return f(*args, **kwargs)
            finally:
                self.ctx.prec = orig
        return g

    def __enter__(self):
        self.origp = self.ctx.prec
        if self.precfun:
            self.ctx.prec = self.precfun(self.ctx.prec)
        else:
            self.ctx.dps = self.dpsfun(self.ctx.dps)

    def __exit__(self, exc_type, exc_val, exc_tb):
        self.ctx.prec = self.origp
        return False

def workprec(n, normalize_output=False):
    from mpmath import mp
    return PrecisionManager(mp, lambda p: n, None, normalize_output)

def workdps(n, normalize_output=False):
    from mpmath import mp
    return PrecisionManager(mp, None, lambda d: n, normalize_output)

def extraprec(n, normalize_output=False):
    from mpmath import mp
    return PrecisionManager(mp, lambda p: p + n, None, normalize_output)

def extradps(n, normalize_output=False):
    from mpmath import mp
    return PrecisionManager(mp, None, lambda d: d + n, normalize_output)
";

fn manager(name: &str) -> Obj {
    crate::parsing::pyrun::glue::defined_in("mpmath.ctx_mp", MANAGERS, name)
}

/// `mpmath.workprec(n)` and the like.
pub(super) fn call(target: &str, args: Args) -> Result<Obj, Args> {
    match target.strip_prefix("mpmath.") {
        Some("nsum" | "calculus.extrapolation.nsum") => {
            const SUMS: &str = include_str!("../pyrun/mpmath_sums.py");
            let f = crate::parsing::pyrun::glue::defined_in(
                "mpmath.calculus.extrapolation",
                SUMS,
                "nsum",
            );
            Ok(dispatch::call(&f, args.pos, args.kw))
        }
        Some(name @ ("workprec" | "workdps" | "extraprec" | "extradps")) => {
            Ok(dispatch::call(&manager(name), args.pos, args.kw))
        }
        _ => Err(args),
    }
}

/// `mpmath.mp.name = v`; false if `o` is something else.
pub(in crate::parsing) fn set_attribute(o: &Obj, name: &str, v: &Obj) -> bool {
    if !is_context(o) {
        return false;
    }
    let n = match v {
        Obj::Int(n) => n.as_i64(),
        _ => None,
    };
    match (name, n) {
        ("dps", Some(n)) => mp::set_dps(n),
        ("prec", Some(n)) => mp::set_prec(n),
        _ => not_ported(format!("mpmath.mp.{name} = {v:?}")),
    }
    true
}

/// `s.ae(t, rel_eps, abs_eps)`: `ctx.almosteq`.
fn almosteq(s: &Obj, mut args: Args) -> Obj {
    let [t, rel, abs] = args.bind(["t", "rel_eps", "abs_eps"], 1);
    let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
    let op = |k: Kind, a: &Obj, b: &Obj| mpnum::binop(k, a, b).expect("mpmath's numbers");
    let size = |o: &Obj| mpnum::unary(None, o).expect("mpmath's numbers");
    let holds =
        |c: CmpOp, a: &Obj, b: &Obj| mpnum::order(c, a, b).expect("mpmath's numbers").truthy();
    let t = lambdify::mp_convert(&required(t));
    let (rel, abs) = match (given(rel), given(abs)) {
        (None, None) => {
            // ctx.ldexp(1, -ctx.prec+4)
            let eps = mpnum::from_value(&mp::Value::Mpf(rsympy_mpf::mpf_shift(
                &rsympy_mpf::FONE,
                4 - mp::prec(),
            )));
            (eps.clone(), eps)
        }
        (Some(r), None) => (r.clone(), r),
        (None, Some(a)) => (a.clone(), a),
        (Some(r), Some(a)) => (r, a),
    };
    let diff = size(&op(Kind::Sub, s, &t));
    if holds(CmpOp::Le, &diff, &abs) {
        return Obj::Bool(true);
    }
    let (abss, abst) = (size(s), size(&t));
    let largest = if holds(CmpOp::Lt, &abss, &abst) {
        abst
    } else {
        abss
    };
    Obj::Bool(holds(CmpOp::Le, &op(Kind::Div, &diff, &largest), &rel))
}

pub(super) fn method(o: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match name {
        "ae" if mpnum::value(o).is_some() => Ok(almosteq(o, args)),
        _ => Err(args),
    }
}
