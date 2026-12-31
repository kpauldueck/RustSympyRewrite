//! `sympy.vector.orienters`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::functions::call;
use crate::generated::ClassId as C;
use crate::matrices::{MatClass, special};
use crate::numbers::s;
use crate::ops;

use super::{express, matrix as m, point, vector};

/// `isinstance(e, Orienter)`.
pub fn is_orienter(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::AxisOrienter | C::BodyOrienter | C::SpaceOrienter | C::QuaternionOrienter
    )
}

/// `AxisOrienter(angle, axis)`.
pub fn axis(angle: &Expr, axis: &Expr) -> Expr {
    if !vector::is_vector(axis) {
        raise(ErrorKind::TypeError, "axis should be a Vector");
    }
    Expr::make(
        C::AxisOrienter,
        Data::None,
        vec![angle.clone(), axis.clone()],
    )
}

/// `BodyOrienter(angle1, angle2, angle3, rot_order)` or `SpaceOrienter`.
/// (The `rot_order` attribute, the order as it was given, is not kept.)
pub fn three_angle(cls: C, angles: [&Expr; 3], rot_order: &str) -> Expr {
    const APPROVED: [&str; 12] = [
        "123", "231", "312", "132", "213", "321", "121", "131", "212", "232", "313", "323",
    ];
    let order = rot_order.to_uppercase();
    if order.chars().count() != 3 {
        raise(
            ErrorKind::TypeError,
            "rot_order should be a str of length 3",
        );
    }
    let order = order.replace('X', "1").replace('Y', "2").replace('Z', "3");
    if !APPROVED.contains(&order.as_str()) {
        raise(ErrorKind::TypeError, "Invalid rot_type parameter");
    }
    let mut args: Vec<Expr> = angles.into_iter().cloned().collect();
    args.push(point::str_node(&order));
    Expr::make(cls, Data::None, args)
}

/// `QuaternionOrienter(q0, q1, q2, q3)`.
pub fn quaternion(q: [&Expr; 4]) -> Expr {
    Expr::make(
        C::QuaternionOrienter,
        Data::None,
        q.into_iter().cloned().collect(),
    )
}

/// `_rot(axis, angle)`, `axis` 1, 2 or 3: `Matrix(rot_axis<n>(angle).T)`.
fn rot(axis: char, angle: &Expr) -> Expr {
    let (i, j) = match axis {
        '1' => (1, 2),
        '2' => (2, 0),
        _ => (0, 1),
    };
    special::rot_givens(i, j, angle, 3).transpose().to_expr()
}

/// `orienter.rotation_matrix(system)` of an `AxisOrienter`, and
/// `orienter.rotation_matrix()` of the others.
pub fn rotation_matrix(orienter: &Expr, system: &Expr) -> Expr {
    match (orienter.cls(), orienter.args()) {
        (C::AxisOrienter, [angle, axis]) => axis_rotation_matrix(angle, axis, system),
        (cls @ (C::BodyOrienter | C::SpaceOrienter), [angles @ .., order]) => {
            let order = order.name().expect("a Str");
            let mut r: Vec<Expr> = order.chars().zip(angles).map(|(a, x)| rot(a, x)).collect();
            if cls == C::SpaceOrienter {
                r.reverse();
            }
            m::transpose(&m::mul(&m::mul(&r[0], &r[1]), &r[2]))
        }
        (C::QuaternionOrienter, [q0, q1, q2, q3]) => {
            let two = Expr::integer(2);
            let sq = |x: &Expr| crate::power::pow(x, &two);
            // q0**2 ± q1**2 ± q2**2 ± q3**2
            let diagonal = |plus: [bool; 3]| {
                let mut e = sq(q0);
                for (q, plus) in [q1, q2, q3].into_iter().zip(plus) {
                    e = if plus {
                        ops::add(&e, &sq(q))
                    } else {
                        ops::sub(&e, &sq(q))
                    };
                }
                e
            };
            // 2*(a*b ± c*d)
            let twice = |a: &Expr, b: &Expr, plus: bool, c: &Expr, d: &Expr| {
                let (x, y) = (ops::mul(a, b), ops::mul(c, d));
                let e = if plus {
                    ops::add(&x, &y)
                } else {
                    ops::sub(&x, &y)
                };
                ops::mul(&two, &e)
            };
            m::transpose(&m::matrix(
                3,
                3,
                vec![
                    diagonal([true, false, false]),
                    twice(q1, q2, false, q0, q3),
                    twice(q0, q2, true, q1, q3),
                    twice(q1, q2, true, q0, q3),
                    diagonal([false, true, false]),
                    twice(q2, q3, false, q0, q1),
                    twice(q1, q3, false, q0, q2),
                    twice(q0, q1, true, q2, q3),
                    diagonal([false, false, true]),
                ],
            ))
        }
        _ => not_ported(format!("{}.rotation_matrix", orienter.class_name())),
    }
}

/// `AxisOrienter.rotation_matrix(system)`.
fn axis_rotation_matrix(theta: &Expr, axis: &Expr, system: &Expr) -> Expr {
    let axis = vector::normalize(&express::express(axis, system, None, false));
    let axis = vector::to_matrix(&axis, system);
    let a = m::flat(&axis);
    let neg = |i: usize| ops::neg(&a[i]);
    let zero = s::zero;
    let outer = m::mul(&axis, &m::transpose(&axis));
    let cross = m::matrix(
        3,
        3,
        vec![
            zero(),
            neg(2),
            a[1].clone(),
            a[2].clone(),
            zero(),
            neg(0),
            neg(1),
            a[0].clone(),
            zero(),
        ],
    );
    let outer = outer.as_mat().expect("a matrix");
    let cross = cross.as_mat().expect("a matrix");
    let rest = special::eye(MatClass::Dense, 3, 3).sub(outer);
    rest.scalar_mul(&call(C::Cos, vec![theta.clone()]))
        .add(&cross.scalar_mul(&call(C::Sin, vec![theta.clone()])))
        .add(outer)
        .transpose()
        .to_expr()
}
