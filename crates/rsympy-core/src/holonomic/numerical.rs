//! `sympy/holonomic/numerical.py`: `HolonomicFunction.evalf` with Euler's
//! method and the 4th order Runge-Kutta method.

use rsympy_mpf::ctx::{self, Value};
use rsympy_mpf::{ROUND_FAST, from_float};
use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::evalf::{Mpm, from_mpmath, to_mpmath};
use crate::expr::Expr;
use crate::numbers::s;
use crate::ops;
use crate::parsing::{Obj, sympify_obj};
use crate::polys::domains;

use super::function::Function;
use super::operators::roots_of;
use super::py::{self, sym};
use super::ring::Dmf;

/// `mp.prec`.
const PREC: i64 = 53;

/// What the arithmetic works on: `_to_mpmath` leaves Integers ints, and
/// the quotient of two ints is a Python float.
#[derive(Clone)]
enum Num {
    Int(Int),
    Float(f64),
    Mp(Value),
}

impl Num {
    /// `sympify(e)._to_mpmath(mp.prec)`.
    fn of(e: &Expr) -> Num {
        match to_mpmath(e, PREC, true) {
            Mpm::Int(i) => Num::Int(i),
            Mpm::Mpf(m) => Num::Mp(Value::Mpf(m)),
            Mpm::Mpc(a, b) => Num::Mp(Value::Mpc((a, b))),
        }
    }

    fn obj(&self) -> Obj {
        match self {
            Num::Int(i) => Obj::Int(i.clone()),
            Num::Float(f) => Obj::Float(*f),
            Num::Mp(v) => Obj::Expr(from_mpmath(v, PREC)),
        }
    }

    fn value(&self) -> Value {
        match self {
            Num::Int(i) => ctx::convert_int(i),
            Num::Float(f) => Value::Mpf(from_float(*f, PREC, ROUND_FAST)),
            Num::Mp(v) => v.clone(),
        }
    }

    /// The Python operator `op`; `f` is mpmath's.
    fn with(&self, b: &Num, op: &str, f: impl Fn(&Value, &Value) -> Value) -> Num {
        if let (Num::Mp(_), _) | (_, Num::Mp(_)) = (self, b) {
            return Num::Mp(f(&self.value(), &b.value()));
        }
        match crate::parsing::dispatch::binary(op, &self.obj(), &b.obj()) {
            Obj::Int(i) => Num::Int(i),
            Obj::Float(f) => Num::Float(f),
            o => not_ported(format!("the number {o:?} in an evalf")),
        }
    }

    fn add(&self, b: &Num) -> Num {
        self.with(b, "+", ctx::add)
    }

    fn sub(&self, b: &Num) -> Num {
        self.with(b, "-", ctx::sub)
    }

    fn mul(&self, b: &Num) -> Num {
        self.with(b, "*", ctx::mul)
    }

    fn div(&self, n: i64) -> Num {
        self.with(&int(n), "/", |a, b| ctx::div(a, b).expect("not 0"))
    }

    fn pow(&self, i: usize) -> Num {
        let i = Int::from(i as i64);
        match self {
            Num::Mp(v) => Num::Mp(ctx::pow_int(v, &i).expect("no negative power")),
            v => v.with(&Num::Int(i), "**", |_, _| unreachable!("no mpf")),
        }
    }
}

fn int(n: i64) -> Num {
    Num::Int(Int::from(n))
}

/// `sympify(DMFsubs(f, x0, mpm=True))._to_mpmath(mp.prec)`.
fn at(f: &Dmf, x0: &Num) -> Num {
    let k = &f.dom;
    if matches!(k, rsympy_poly::Dom::Poly(_) | rsympy_poly::Dom::Frac(_)) {
        raise(ErrorKind::SympifyError, "SympifyError");
    }
    let sum = |c: &[rsympy_poly::El]| {
        c.iter().enumerate().fold(s::zero(), |sum, (i, j)| {
            let t = Num::of(&domains::to_sympy(k, j)).mul(&x0.pow(i));
            ops::add(&sum, &sym(&t.obj()))
        })
    };
    let (p, q) = f.coefficients();
    Num::of(&ops::div(&sum(&p), &sum(&q)))
}

/// `y'` for the values `y` at `x0`.
fn slope(red: &[Dmf], x0: &Num, y: &[Num]) -> Vec<Num> {
    let mut f = y[1..].to_vec();
    let last = red
        .iter()
        .zip(y)
        .fold(int(0), |sum, (r, y)| sum.add(&at(r, x0).mul(y)));
    f.push(last);
    f
}

/// `_euler(red, x0, x1, y0, a)`, or `_rk4` if not `euler`.
fn step(red: &[Dmf], x0: &Expr, x1: &Expr, y0: &[Num], euler: bool) -> Vec<Num> {
    let a = Num::of(x0);
    let h = Num::of(x1).sub(&a);
    // (more initial values than needed take the place of the last slope)
    let f0 = slope(red, &a, y0);
    let y0 = &y0[..red.len()];
    if euler {
        return y0.iter().zip(&f0).map(|(y, f)| y.add(&h.mul(f))).collect();
    }
    let half = |f: &[Num]| -> Vec<Num> {
        let to = |(y, f): (&Num, &Num)| y.add(&f.mul(&h).div(2));
        y0.iter().zip(f).map(to).collect()
    };
    let middle = a.add(&h.div(2));
    let f1 = slope(red, &middle, &half(&f0));
    let f2 = slope(red, &middle, &half(&f1));
    let end: Vec<Num> = (y0.iter().zip(&f2))
        .map(|(y, f)| y.add(&f.mul(&h)))
        .collect();
    let f3 = slope(red, &a.add(&h), &end);
    let two = int(2);
    (0..y0.len())
        .map(|i| {
            let sum = f0[i]
                .add(&two.mul(&f1[i]))
                .add(&two.mul(&f2[i]))
                .add(&f3[i]);
            y0[i].add(&h.mul(&sum).div(6))
        })
        .collect()
}

/// `_evalf(func, points, derivatives, method)`.
fn solve(f: &Function, points: &[Obj], derivatives: bool, euler: bool) -> Vec<Obj> {
    let ann = f.annihilator();
    let a = ann.order();
    let dmf = ann.fractions(&f.base());
    let red: Vec<Dmf> = dmf[..a].iter().map(|p| p.neg().div(&dmf[a])).collect();
    let y0 = f.y0();
    if py::len(&y0) < a {
        raise(ErrorKind::TypeError, "Not Enough Initial Conditions");
    }
    if a == 0 {
        not_ported("evalf of a holonomic function of order 0");
    }
    // (the values are only looked at when there is a point)
    let Some(first) = points.first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let mut y: Vec<Num> = py::items(&y0).iter().map(|y| Num::of(&sym(y))).collect();
    let mut from = sym(&f.x0());
    let mut sol = Vec::new();
    for to in std::iter::once(first).chain(&points[1..]) {
        let to = sym(to);
        y = step(&red, &from, &to, &y, euler);
        from = to;
        sol.push(match derivatives {
            false => sympify_obj(&y[0].obj()),
            true => Obj::list(y.iter().map(|v| sympify_obj(&v.obj())).collect()),
        });
        // (each step goes through `sympify` again)
        y = y.iter().map(|v| Num::of(&sym(&v.obj()))).collect();
    }
    sol
}

/// `f.evalf(points, method, h, derivatives)`.
pub(crate) fn evalf(
    f: &Function,
    points: &Obj,
    method: Option<&str>,
    h: Option<&Obj>,
    derivatives: bool,
) -> Obj {
    let euler = method == Some("Euler");
    let mesh = match points {
        Obj::Tuple(_) | Obj::List(_) => true,
        Obj::Expr(e) => e.is_cls(crate::generated::ClassId::Tuple),
        Obj::Int(_) | Obj::Float(_) => false,
        o => not_ported(format!("evalf of a holonomic function at {o:?}")),
    };
    let last = |points: &[Obj]| {
        let mut v = solve(f, points, derivatives, euler);
        v.pop().expect("a point")
    };
    let x0 = f.x0();
    let points = if mesh {
        py::items(points)
    } else {
        let b = Obj::Expr(sym(points));
        if py::eq(&x0, &b) {
            return last(&[b]);
        }
        if !sym(&b).is_Number() {
            raise(ErrorKind::NotImplementedError, "");
        }
        let mut h = h.cloned().unwrap_or(Obj::Float(0.05));
        if py::test(">", &x0, &b) {
            h = py::neg(&h);
        }
        let n = py::int(&py::div(&py::sub(&b, &x0), &h));
        let mut points = vec![py::add(&x0, &h)];
        for i in 1..n {
            let next = py::add(&points[i as usize - 1], &h);
            points.push(next);
        }
        points
    };
    let ann = f.annihilator();
    let lead = f
        .base()
        .to_sympy(ann.polys().last().expect("a coefficient"));
    for (i, _) in roots_of(&lead, &f.x(), None) {
        let i = Obj::Expr(i);
        if py::eq(&i, &x0) || points.iter().any(|p| py::eq(&i, p)) {
            raise(
                ErrorKind::SingularityError,
                format!("{} has a singularity at {}.", f.str(), py::sstr(&i)),
            );
        }
    }
    if mesh {
        return Obj::list(solve(f, &points, derivatives, euler));
    }
    last(&points)
}
