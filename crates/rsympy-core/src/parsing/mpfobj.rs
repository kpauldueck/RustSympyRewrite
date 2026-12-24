//! `mpmath.mpf` objects, as far as SymPy's tests compute with them: their
//! arithmetic with each other and with Floats, at mpmath's default
//! precision.

use std::rc::Rc;

use rsympy_mpf::{Mpf, Rnd, mpf_add, mpf_div, mpf_eq, mpf_mul, mpf_sub};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;

use super::areas::Area;
use super::ast::Kind;
use super::eval;
use super::ext::PyObject;
use super::pyobj::Obj;

/// `mpmath.mp.prec`
const PREC: i64 = 53;

struct MpfObj(Mpf);

/// The object of `mpf_((sign, man, exp, bc))`.
pub fn object(m: Mpf) -> Obj {
    Obj::Py(Rc::new(MpfObj(m)))
}

fn mpf_of(o: &Obj) -> Option<&Mpf> {
    match o {
        Obj::Py(p) => p.as_any().downcast_ref::<MpfObj>().map(|m| &m.0),
        _ => None,
    }
}

impl PyObject for MpfObj {
    fn class(&self) -> &'static str {
        "mpmath.ctx_mp_python.mpf"
    }

    fn as_any(&self) -> &dyn std::any::Any {
        self
    }

    fn text(&self) -> String {
        format!("mpf_({:?})", self.0)
    }

    fn eq(&self, other: &Obj) -> bool {
        match (mpf_of(other), other) {
            (Some(t), _) => mpf_eq(&self.0, t),
            (_, Obj::Expr(e)) if e.is_Float() => mpf_eq(&self.0, e.as_float().expect("a Float").0),
            _ => not_ported("comparing an mpf with this object"),
        }
    }

    fn truthy(&self) -> bool {
        !mpf_eq(&self.0, &rsympy_mpf::FZERO)
    }

    fn sympified(&self) -> Option<Expr> {
        // Expr._from_mpmath(x, x.context.prec)
        Some(crate::numbers::float_new(self.0.clone(), PREC, false))
    }
}

/// `mpf <op> mpf`, `mpf <op> Float`: an mpf. `Expr <op> mpf` is left to
/// `Expr`, which sympifies it.
fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let Some(x) = mpf_of(a) else {
        let y = mpf_of(b)?;
        return match a {
            Obj::Expr(_) => {
                let y = crate::numbers::float_new(y.clone(), PREC, false);
                Some(eval::binop(op, a, &Obj::Expr(y)))
            }
            _ => not_ported("arithmetic of an mpf with this object"),
        };
    };
    let y = match (mpf_of(b), b) {
        (Some(y), _) => y,
        (_, Obj::Expr(e)) if e.is_Float() => e.as_float().expect("a Float").0,
        _ => not_ported("arithmetic of an mpf with this object"),
    };
    Some(object(match op {
        Kind::Add => mpf_add(x, y, PREC, Rnd::Nearest),
        Kind::Sub => mpf_sub(x, y, PREC, Rnd::Nearest),
        Kind::Mult => mpf_mul(x, y, PREC, Rnd::Nearest),
        Kind::Div => mpf_div(x, y, PREC, Rnd::Nearest)
            .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "")),
        _ => not_ported("this operator of an mpf"),
    }))
}

/// (What an object can do by itself is in `ext::AREA`.)
pub(super) const AREA: Area = Area {
    binop,
    ..Area::NONE
};
