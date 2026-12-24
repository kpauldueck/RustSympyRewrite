//! `sympy.geometry.parabola`.

use super::entity::{self, Entity};
use super::helpers::{self, first, symbol};
use super::{deps, ellipse, line, point};
use crate::basic::{SubsArgs, subs};
use crate::error::{ErrorKind, raise};
use crate::expr::{Data, Expr};
use crate::functions::sign;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;

/// The methods of `Parabola`.
pub(crate) struct ParabolaClass;

/// `Parabola(focus, directrix)`: `None` for a focus that is false.
pub fn parabola(focus: Option<&Expr>, directrix: &Expr) -> Expr {
    let focus = match focus {
        Some(f) => point::new(f, Some(2), None),
        None => point::point2(&s::zero(), &s::zero()),
    };
    // Line(directrix)
    if !line::is_linear(directrix) {
        if point::is_point(directrix) {
            raise(
                ErrorKind::ValueError,
                "A 2nd Point or keyword \"slope\" must be used.",
            );
        }
        crate::error::not_ported("Line of one argument that is no LinearEntity");
    }
    let directrix = line::line(directrix.arg(0), directrix.arg(1));
    if line::contains(&directrix, &focus) == Some(true) {
        raise(
            ErrorKind::ValueError,
            "The focus must not be a point of directrix",
        );
    }
    Expr::make(C::Parabola, Data::None, vec![focus, directrix])
}

/// `e.focus`.
pub fn focus(e: &Expr) -> &Expr {
    e.arg(0)
}

/// `e.directrix`.
pub fn directrix(e: &Expr) -> &Expr {
    e.arg(1)
}

/// `e.axis_of_symmetry`.
pub fn axis_of_symmetry(e: &Expr) -> Expr {
    line::perpendicular_line(directrix(e), focus(e))
}

/// `e.focal_length`.
pub fn focal_length(e: &Expr) -> Expr {
    entity::distance(directrix(e), focus(e)) / 2
}

/// `e.p_parameter`.
pub fn p_parameter(e: &Expr) -> Expr {
    let (d, f) = (directrix(e), focus(e));
    let m = line::slope(d);
    let p = if m.is_cls(C::Infinity) {
        sign(&(f.arg(0) + &line::coefficients(d)[2]))
    } else if m.is_cls(C::Zero) {
        sign(&(f.arg(1) + &line::coefficients(d)[2]))
    } else {
        sign(&(f.arg(0) - line::projection(d, f).arg(0)))
    };
    p * focal_length(e)
}

/// `e.vertex`.
pub fn vertex(e: &Expr) -> Expr {
    let f = focus(e);
    let m = line::slope(directrix(e));
    if m.is_cls(C::Infinity) {
        point::point2(&(f.arg(0) - p_parameter(e)), f.arg(1))
    } else if m.is_cls(C::Zero) {
        point::point2(f.arg(0), &(f.arg(1) - p_parameter(e)))
    } else {
        first(entity::intersection(&axis_of_symmetry(e), e))
    }
}

/// `e.equation(x, y)`: Symbols, or `Str`s with their names.
pub fn equation(e: &Expr, x: &Expr, y: &Expr) -> Expr {
    let x = &symbol(x, None);
    let y = &symbol(y, None);
    let d = directrix(e);
    let m = line::slope(d);
    let four = Expr::integer(4);
    let (t1, t2) = if m.is_cls(C::Infinity) {
        let v = vertex(e);
        (
            four * p_parameter(e) * (x - v.arg(0)),
            (y - v.arg(1)).powi(2),
        )
    } else if m.is_cls(C::Zero) {
        let v = vertex(e);
        (
            four * p_parameter(e) * (y - v.arg(1)),
            (x - v.arg(0)).powi(2),
        )
    } else {
        let (a, b) = (focus(e).arg(0), focus(e).arg(1));
        let [c, d_, _] = line::coefficients(d);
        (
            (x - a).powi(2) + (y - b).powi(2),
            line::equation(d, x, y).powi(2) / (c.powi(2) + d_.powi(2)),
        )
    };
    t1 - t2
}

impl Entity for ParabolaClass {
    fn rebuild(&self, _e: &Expr, args: Vec<Expr>) -> Expr {
        match args.as_slice() {
            [f, d] => parabola(Some(f), d),
            _ => raise(ErrorKind::TypeError, "Parabola() takes 2 arguments"),
        }
    }

    fn ambient_dimension(&self, _e: &Expr) -> usize {
        2
    }

    fn intersection(&self, e: &Expr, o: &Expr) -> Vec<Expr> {
        let [x, y] = [helpers::name("x"), helpers::name("y")].map(|n| symbol(&n, None));
        let parabola_eq = equation(e, &x, &y);
        let solved = |other: Expr, keep: &dyn Fn(&Expr) -> bool| {
            let result = deps::solve_set(&[parabola_eq.clone(), other], &[x.clone(), y.clone()]);
            let points = result
                .into_iter()
                .map(crate::containers::tuple)
                .filter(|i| keep(i))
                .map(|i| point::new(&i, Some(2), None))
                .collect();
            crate::compare::ordered(points)
        };
        if o.is_cls(C::Parabola) {
            if o == e {
                return vec![o.clone()];
            }
            return solved(equation(o, &x, &y), &|_| true);
        } else if o.is_cls(C::Point2D) {
            let at = vec![(x.clone(), o.arg(0).clone()), (y.clone(), o.arg(1).clone())];
            let v = subs(&parabola_eq, SubsArgs::Sequence(at), false);
            if deps::simplify(&v).is_cls(C::Zero) {
                return vec![o.clone()];
            }
            return vec![];
        } else if matches!(o.cls(), C::Segment2D | C::Ray2D) {
            let l = line::line(o.arg(0), o.arg(1));
            return solved(line::equation(&l, &x, &y), &|i| entity::contains(o, i));
        } else if o.is_cls(C::Line2D) {
            return solved(line::equation(o, &x, &y), &|_| true);
        } else if ellipse::is_ellipse(o) {
            return solved(ellipse::equation(o, &x, &y, None), &|_| true);
        } else if o.is_a(Tag::LinearEntity3D) {
            raise(
                ErrorKind::TypeError,
                "Entity must be two dimensional, not three dimensional",
            );
        }
        raise(ErrorKind::TypeError, "Wrong type of argument were put")
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Expr {
        crate::sets::eval_evalf(e, prec)
    }
}
