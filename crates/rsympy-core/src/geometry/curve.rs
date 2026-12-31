//! `sympy.geometry.curve`.

use super::ellipse::about;
use super::entity::{self, Entity};
use super::helpers::{sqrt, symbol};
use super::{deps, point};
use crate::containers::tuple;
use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr};
use crate::functions::{cos, sin};
use crate::generated::ClassId as C;
use crate::numbers::s;

/// The methods of `Curve`.
pub(crate) struct CurveClass;

/// `Curve(function, limits)`: a `Tuple`, or a `Point`, each.
pub fn curve(function: &Expr, limits: &Expr) -> Expr {
    let sequence =
        |e: &Expr, n: usize| (e.is_cls(C::Tuple) || point::is_point(e)) && e.args().len() == n;
    if !sequence(function, 2) {
        raise(
            ErrorKind::ValueError,
            format!("Function argument should be (x(t), y(t)) but got {function}"),
        );
    }
    if !sequence(limits, 3) {
        raise(
            ErrorKind::ValueError,
            format!("Limit argument should be (t, tmin, tmax) but got {limits}"),
        );
    }
    let args = [function, limits].map(|a| tuple(a.args().to_vec()));
    Expr::make(C::Curve, Data::None, args.to_vec())
}

/// `e.functions`.
pub fn functions(e: &Expr) -> &Expr {
    e.arg(0)
}

/// `e.limits`.
pub fn limits(e: &Expr) -> &Expr {
    e.arg(1)
}

/// `e.parameter`.
pub fn parameter(e: &Expr) -> &Expr {
    e.arg(1).arg(0)
}

/// `e.arbitrary_point(parameter)`; `None` for `parameter=None`.
pub fn arbitrary_point(e: &Expr, param: Option<&Expr>) -> Expr {
    let f = functions(e);
    let Some(param) = param else {
        return point::new(f, None, None);
    };
    // correct parameter name
    let t = parameter(e);
    let tnew = symbol(param, Some(t));
    if tnew.name() != t.name() && e.free_symbols().iter().any(|f| f.name() == tnew.name()) {
        raise(
            ErrorKind::ValueError,
            format!("Symbol {tnew} already appears in object and cannot be used as a parameter."),
        );
    }
    at(e, t, &tnew)
}

/// `Point(*[f.subs(t, new) for f in e.functions])`.
fn at(e: &Expr, t: &Expr, new: &Expr) -> Expr {
    point::point(
        &functions(e)
            .args()
            .iter()
            .map(|f| f.subs(t, new))
            .collect::<Vec<_>>(),
    )
}

/// `e.length`.
pub fn length(e: &Expr) -> Expr {
    let t = parameter(e);
    let sum = functions(e)
        .args()
        .iter()
        .fold(s::zero(), |sum, f| sum + f.diff(t).powi(2));
    deps::integrate(&sqrt(&sum), limits(e))
}

fn with_functions(e: &Expr, fx: Expr, fy: Expr) -> Expr {
    curve(&tuple(vec![fx, fy]), limits(e))
}

impl Entity for CurveClass {
    fn rebuild(&self, _e: &Expr, args: Vec<Expr>) -> Expr {
        match args.as_slice() {
            [f, l] => curve(f, l),
            _ => raise(ErrorKind::TypeError, "Curve() takes 2 arguments"),
        }
    }

    fn ambient_dimension(&self, e: &Expr) -> usize {
        functions(e).args().len()
    }

    fn arbitrary_point(&self, e: &Expr, parameter: &Expr) -> Expr {
        arbitrary_point(e, Some(parameter))
    }

    fn free_symbols(&self, e: &Expr) -> Vec<Expr> {
        let args = functions(e).args().iter().chain(&limits(e).args()[1..]);
        let mut free = crate::sets::unique(args.flat_map(Expr::free_symbols));
        free.retain(|x| x != parameter(e));
        free
    }

    fn eval_subs(&self, e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
        (old == parameter(e)).then(|| at(e, old, new))
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Expr {
        let dps = rsympy_mpf::prec_to_dps(prec);
        let n = |i: &Expr| crate::evalf::evalf(i, dps);
        let f = functions(e).args().iter().map(n).collect();
        let l = limits(e);
        let limits = vec![l.arg(0).clone(), n(l.arg(1)), n(l.arg(2))];
        curve(&tuple(f), &tuple(limits))
    }

    fn rotate(&self, e: &Expr, angle: &Expr, pt: Option<&Expr>) -> Expr {
        let pt = match pt {
            Some(pt) => point::neg(&point::new(pt, Some(2), None)),
            None => point::point2(&s::zero(), &s::zero()),
        };
        let rv = entity::translate(e, pt.arg(0), pt.arg(1));
        // Matrix(1, 3, [fx, fy, 0])*rot_axis3(angle)
        let (fx, fy) = (functions(&rv).arg(0), functions(&rv).arg(1));
        let (ct, st) = (cos(angle), sin(angle));
        let rv = with_functions(e, fx * &ct + fy * &-&st, fx * &st + fy * &ct);
        let pt = point::neg(&pt);
        entity::translate(&rv, pt.arg(0), pt.arg(1))
    }

    fn scale(&self, e: &Expr, x: &Expr, y: &Expr, pt: Option<&Expr>) -> Expr {
        if let Some(pt) = pt {
            return about(e, &point::new(pt, Some(2), None), x, y);
        }
        let f = functions(e);
        with_functions(e, f.arg(0) * x, f.arg(1) * y)
    }

    fn translate(&self, e: &Expr, x: &Expr, y: &Expr) -> Expr {
        let f = functions(e);
        with_functions(e, f.arg(0) + x, f.arg(1) + y)
    }
}
