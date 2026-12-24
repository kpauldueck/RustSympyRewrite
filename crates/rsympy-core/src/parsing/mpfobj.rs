//! `mpmath.mpf` objects, as far as SymPy's tests compute with them: their
//! arithmetic and order with each other and with real numbers, at mpmath's default
//! precision.

use std::rc::Rc;

use rsympy_mpf::{
    Mpf, Rnd, from_float, from_int, mpf_add, mpf_div, mpf_eq, mpf_ge, mpf_gt, mpf_le, mpf_lt,
    mpf_mul, mpf_sub,
};

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;

use super::areas::Area;
use super::ast::Kind;
use super::eval;
use super::ext::PyObject;
use super::pyobj::Obj;
use crate::relational::CmpOp;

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

/// `mpf_convert_rhs`, for real numbers
fn convert_rhs(o: &Obj) -> Option<Mpf> {
    match o {
        Obj::Int(n) => Some(from_int(n, 0, Rnd::Nearest)),
        Obj::Float(x) => Some(from_float(*x, 53, Rnd::Nearest)),
        Obj::Expr(e) if e.is_Float() => Some(e.as_float().expect("a Float").0.clone()),
        Obj::Expr(e) if e.is_Rational() => Some(crate::numbers::as_mpf_val(e, PREC)),
        _ => mpf_of(o).cloned(),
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
        match convert_rhs(other) {
            Some(t) => mpf_eq(&self.0, &t),
            None => not_ported("comparing an mpf with this object"),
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

/// What `Expr` sees of an mpf.
fn float_of(m: &Mpf) -> Obj {
    Obj::Expr(crate::numbers::float_new(m.clone(), PREC, false))
}

/// `a < b` and the other orderings, if one of the two is an mpf.
pub(super) fn order(op: CmpOp, a: &Obj, b: &Obj) -> Option<Obj> {
    if let (Obj::Expr(_), Some(y)) = (a, mpf_of(b)) {
        return Some(eval::order(op, a, &float_of(y)));
    }
    if mpf_of(a).is_none() && mpf_of(b).is_none() {
        return None;
    }
    let (Some(x), Some(y)) = (convert_rhs(a), convert_rhs(b)) else {
        // mpf.__lt__ knows no other Expr, and leaves it to Expr.__gt__
        return match (mpf_of(a), b) {
            (Some(x), Obj::Expr(_)) => Some(eval::order(op.reflected(), b, &float_of(x))),
            _ => not_ported("the order of an mpf and this object"),
        };
    };
    Some(Obj::Bool(match op {
        CmpOp::Lt => mpf_lt(&x, &y),
        CmpOp::Le => mpf_le(&x, &y),
        CmpOp::Gt => mpf_gt(&x, &y),
        CmpOp::Ge => mpf_ge(&x, &y),
    }))
}

/// `mpf <op> number`, `number <op> mpf`: an mpf. `Expr <op> mpf` is left
/// to `Expr`, which sympifies it.
fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if let (Obj::Expr(_), Some(y)) = (a, mpf_of(b)) {
        return Some(eval::binop(op, a, &float_of(y)));
    }
    if mpf_of(a).is_none() && mpf_of(b).is_none() {
        return None;
    }
    let (Some(x), Some(y)) = (convert_rhs(a), convert_rhs(b)) else {
        not_ported("arithmetic of an mpf with this object")
    };
    let (x, y) = (&x, &y);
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
