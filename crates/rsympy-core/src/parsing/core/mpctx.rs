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

/// `hasattr(mp, name)`.
pub(super) fn hasattr(o: &Obj, name: &str) -> Option<bool> {
    is_context(o).then(|| Context.attribute(name).is_some())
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
            "inf" => Some(value(rsympy_mpf::FINF)),
            "ninf" => Some(value(rsympy_mpf::FNINF)),
            "nan" => Some(value(rsympy_mpf::FNAN)),
            "verbose" | "pretty" | "trap_complex" => Some(Obj::Bool(false)),
            // (the module has the functions of this context)
            name => lambdify::mpmath_attribute(name).or_else(|| {
                source_of(name).map(|_| dispatch::object(&format!("mpmath.{name}"), false))
            }),
        }
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        if source_of(name).is_some() {
            return copied(name, args);
        }
        // (methods that the module does not have)
        let args = match name.starts_with('_') || name == "to_fixed" {
            true => match lambdify::mpmath_function(name, args) {
                Ok(v) => return v,
                Err(args) => args,
            },
            false => args,
        };
        match self.attribute(name) {
            Some(f) => dispatch::call(&f, args.pos, args.kw),
            None => not_ported(format!("mpmath.mp.{name}")),
        }
    }
}

/// The copy of mpmath's code that has this method.
fn source_of(name: &str) -> Option<&'static str> {
    use crate::parsing::pyrun::mpmath::SOURCES;
    let has = |methods: &[&str]| methods.binary_search(&name).is_ok();
    SOURCES.iter().find(|(_, m)| has(m)).map(|(s, _)| *s)
}

/// `mp.name(*args)` of a method that [`source_of`] has.
pub(in crate::parsing) fn copied(name: &str, mut args: Args) -> Obj {
    let source = source_of(name).expect("one of them");
    let f = crate::parsing::pyrun::glue::defined_in("mpmath", source, name);
    args.pos.insert(0, context());
    dispatch::call(&f, args.pos, args.kw)
}

fn value(m: rsympy_mpf::Mpf) -> Obj {
    mpnum::from_value(&mp::Value::Mpf(m))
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
    // (where they are written)
    let name = target
        .strip_prefix("mpmath.")
        .map(|name| match name.rsplit_once('.') {
            Some((module, last))
                if module == "identification"
                    || module.starts_with("calculus.")
                    || module.starts_with("matrices.") && module != "matrices.matrices" =>
            {
                last
            }
            _ => name,
        });
    match name {
        // (`mp.rs` has the usual case)
        Some("quad") => Err(args),
        Some(name) if source_of(name).is_some() => Ok(copied(name, args)),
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
