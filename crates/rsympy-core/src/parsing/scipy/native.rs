//! `scipy._native`: the solvers of `rsympy_scipy` for the Python sources in
//! `copied/`, whose `shared.py` calls them with checked arguments.

use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_numpy::{self as np, NdArray};
use rsympy_scipy::linalg::{self, Matrix};
use rsympy_scipy::optimize::{self, Method};
use rsympy_scipy::slsqp::{self, Slsqp};
use rsympy_scipy::{lbfgsb, lsoda, minpack};

use super::value;
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::ext::PyObject;
use crate::parsing::numpy::array::{asarray, given, object};
use crate::parsing::numpy::functions::integer;
use crate::parsing::numpy::got;
use crate::parsing::pyobj::Obj;

fn array(v: Vec<f64>) -> Obj {
    object(NdArray::floats(vec![v.len()], v))
}

fn integers(v: impl Iterator<Item = usize>) -> Obj {
    let v: Vec<i64> = v.map(|i| i as i64).collect();
    object(got(
        NdArray::ints(vec![v.len()], v).astype(np::DType::Int(32))
    ))
}

fn matrix(m: Matrix) -> Obj {
    object(NdArray::floats(vec![m.n, m.m], m.data).t())
}

fn whole(n: usize) -> Obj {
    Obj::Int((n as i64).into())
}

fn floats(o: &Obj) -> Vec<f64> {
    got(got(asarray(o, None).as_type(np::FLOAT64)).to_floats())
}

fn matrix_of(o: &Obj) -> Matrix {
    let a = asarray(o, None);
    if a.ndim() != 2 {
        raise(ErrorKind::ValueError, "expected a matrix");
    }
    let (m, n) = (a.shape()[0], a.shape()[1]);
    let a = got(a.t().as_type(np::FLOAT64));
    Matrix {
        m,
        n,
        data: got(a.to_floats()),
    }
}

/// `a[...] = values`
fn fill(a: &Obj, values: &[f64]) {
    let there = given(a).expect("an array");
    let new = NdArray::floats(there.shape().to_vec(), values.to_vec());
    got(there.set(&[np::Index::Ellipsis], &new));
}

fn float(o: &Obj) -> f64 {
    match o {
        Obj::Float(x) => *x,
        o => floats(o)[0],
    }
}

fn count(o: &Obj) -> usize {
    integer(o)
        .and_then(|n| n.as_i64())
        .and_then(|n| usize::try_from(n).ok())
        .unwrap_or(0)
}

/// `f(x)` or `f(t, x)`, written into the last slice.
fn call_with(f: &Obj, t: Option<f64>, x: &[f64], out: &mut [f64]) {
    let mut args: Vec<Obj> = t.map(Obj::Float).into_iter().collect();
    args.push(array(x.to_vec()));
    out.copy_from_slice(&floats(&dispatch::call(f, args, vec![])));
}

fn band(o: &Obj) -> Option<(usize, usize)> {
    (!matches!(o, Obj::None)).then(|| {
        let v = dispatch::iterate(o);
        (count(&v[0]), count(&v[1]))
    })
}

/// (x, values, info, evaluations, jacobians, factors, r, qtf, order)
fn solution(s: minpack::Solution) -> Obj {
    Obj::tuple(vec![
        array(s.x),
        array(s.values),
        Obj::Int(i64::from(s.info).into()),
        whole(s.evaluations),
        whole(s.jacobians),
        array(s.factors),
        array(s.r),
        array(s.qtf),
        integers(s.order.into_iter()),
    ])
}

/// `scipy._native.name(*args)`.
pub(in crate::parsing) fn call(name: &str, args: Args) -> Obj {
    let a = &args.pos[..];
    let scales = |o: &Obj| (!matches!(o, Obj::None)).then(|| floats(o));
    match name {
        "not_ported" => match a {
            [Obj::Str(s)] => not_ported(format!("scipy: {s}")),
            _ => not_ported("scipy"),
        },
        // the names of the arguments of a Python function
        "arguments" => match a {
            [Obj::Lambda(f)] => match f.positional() {
                Some(names) => Obj::list(names.iter().map(|n| Obj::str(n)).collect()),
                None => Obj::None,
            },
            _ => Obj::None,
        },
        // (f, matrix or None, x, xtol, maxfev, eps, band or None, factor, scales)
        "hybrid" => {
            let mut f = |x: &[f64], out: &mut [f64]| call_with(&a[0], None, x, out);
            let mut m = |x: &[f64], out: &mut [f64]| call_with(&a[1], None, x, out);
            let jacobian = match (&a[1], band(&a[6])) {
                (Obj::None, None) => minpack::Jacobian::Differences(float(&a[5])),
                (Obj::None, Some((l, u))) => minpack::Jacobian::Band(float(&a[5]), l, u),
                _ => minpack::Jacobian::Exact(&mut m),
            };
            let options = minpack::Options {
                ftol: 0.0,
                xtol: float(&a[3]),
                gtol: 0.0,
                evaluations: count(&a[4]),
                factor: float(&a[7]),
                scales: scales(&a[8]),
            };
            solution(minpack::hybrid(&mut f, jacobian, &floats(&a[2]), &options))
        }
        // (f, matrix or None, x, m, ftol, xtol, gtol, maxfev, eps, factor, scales)
        "least_squares" => {
            let mut f = |x: &[f64], out: &mut [f64]| call_with(&a[0], None, x, out);
            let mut m = |x: &[f64], out: &mut [f64]| call_with(&a[1], None, x, out);
            let jacobian = match &a[1] {
                Obj::None => minpack::Jacobian::Differences(float(&a[8])),
                _ => minpack::Jacobian::Exact(&mut m),
            };
            let options = minpack::Options {
                ftol: float(&a[4]),
                xtol: float(&a[5]),
                gtol: float(&a[6]),
                evaluations: count(&a[7]),
                factor: float(&a[9]),
                scales: scales(&a[10]),
            };
            let x = floats(&a[2]);
            solution(minpack::least_squares(
                &mut f,
                jacobian,
                &x,
                count(&a[3]),
                &options,
            ))
        }
        // (method, f, a, b, xtol, rtol, maxiter)
        "root" => {
            let method = match &a[0] {
                Obj::Str(s) if &**s == "bisect" => Method::Bisect,
                Obj::Str(s) if &**s == "ridder" => Method::Ridder,
                Obj::Str(s) if &**s == "brentq" => Method::Brentq,
                _ => Method::Brenth,
            };
            let mut f = |x| value(&a[1], x, &[]);
            let (xtol, rtol) = (float(&a[4]), float(&a[5]));
            let ends = (float(&a[2]), float(&a[3]));
            match optimize::root(method, &mut f, ends.0, ends.1, xtol, rtol, count(&a[6])) {
                Some(r) => Obj::tuple(vec![
                    Obj::Float(r.x),
                    whole(r.evaluations),
                    whole(r.iterations),
                    Obj::Bool(r.converged),
                ]),
                None => raise(
                    ErrorKind::ValueError,
                    "f(a) and f(b) must have different signs",
                ),
            }
        }
        "Lbfgsb" => Obj::Py(Rc::new(Native::Lbfgsb(RefCell::new(lbfgsb::Lbfgsb::new(
            &floats(&a[0]),
            &floats(&a[1]),
            count(&a[2]),
            float(&a[3]),
            float(&a[4]),
            count(&a[5]),
        ))))),
        "Slsqp" => Obj::Py(Rc::new(Native::Slsqp(RefCell::new(Slsqp::new(
            count(&a[0]),
            count(&a[1]),
            count(&a[2]),
            float(&a[3]),
            count(&a[4]),
        ))))),
        "Lsoda" => {
            let settings = lsoda::Settings {
                rtol: floats(&a[2]),
                atol: floats(&a[3]),
                first: float(&a[4]),
                longest: float(&a[5]),
                shortest: float(&a[6]),
                steps: count(&a[7]),
                adams: count(&a[8]),
                stiff: count(&a[9]),
            };
            let s = lsoda::Lsoda::new(count(&a[0]), float(&a[1]), settings);
            Obj::Py(Rc::new(Native::Lsoda(RefCell::new(s))))
        }
        "svd" => {
            let (u, s, vt) = linalg::svd(&matrix_of(&a[0]));
            Obj::tuple(vec![matrix(u), array(s), matrix(vt)])
        }
        "qr" => {
            let (q, r) = linalg::qr_economic(&matrix_of(&a[0]));
            Obj::tuple(vec![matrix(q), matrix(r)])
        }
        // (the lower triangle, and 0 or the order of the part that has none)
        "cholesky" => Obj::tuple(match linalg::cholesky(&matrix_of(&a[0])) {
            Ok(l) => vec![matrix(l), whole(0)],
            Err(k) => vec![Obj::None, whole(k)],
        }),
        // (a, b, rcond): (x, rank, singular values)
        "lstsq" => {
            let (x, rank, s) =
                linalg::least_squares(&matrix_of(&a[0]), &matrix_of(&a[1]), float(&a[2]));
            Obj::tuple(vec![matrix(x), whole(rank), array(s)])
        }
        // (r, b, transposed)
        "upper" => {
            let r = matrix_of(&a[0]);
            let transposed = a[2].truthy();
            let b = asarray(&a[1], None);
            if b.ndim() == 1 {
                let mut b = floats(&a[1]);
                linalg::upper(&r, 0, transposed, &mut b);
                return array(b);
            }
            let mut b = matrix_of(&a[1]);
            for j in 0..b.n {
                linalg::upper(&r, 0, transposed, b.column_mut(j));
            }
            matrix(b)
        }
        "lu_factor" => {
            let there = asarray(&a[0], None);
            let n = there.shape()[0];
            if there.ndim() != 2 || there.shape()[1] != n {
                raise(ErrorKind::ValueError, "Expected square matrix");
            }
            let (lu, swaps, regular) = if there.dtype().kind() == 'c' {
                let mut v: Vec<linalg::C> = got(there.t().to_complexes());
                let (swaps, regular) = linalg::lu(&mut v, n);
                let t = there.dtype();
                (
                    NdArray::new(vec![n, n], t, np::Buf::Complex(v)),
                    swaps,
                    regular,
                )
            } else {
                let mut v = matrix_of(&a[0]).data;
                let (swaps, regular) = linalg::lu(&mut v, n);
                (NdArray::floats(vec![n, n], v), swaps, regular)
            };
            let swaps = integers(swaps.into_iter());
            Obj::tuple(vec![object(lu.t()), swaps, Obj::Bool(regular)])
        }
        // (lu, swaps, b, transposed)
        "lu_solve" => lu_solve(a),
        _ => not_ported(format!("scipy._native.{name}")),
    }
}

fn lu_solve(a: &[Obj]) -> Obj {
    let (lu, b) = (asarray(&a[0], None), asarray(&a[2], None));
    let swaps: Vec<usize> = floats(&a[1]).iter().map(|&i| i as usize).collect();
    let (n, transposed) = (swaps.len(), a[3].truthy());
    if b.ndim() == 0 || b.shape()[0] != n {
        raise(
            ErrorKind::ValueError,
            format!(
                "Shapes of lu {} and b {} are incompatible",
                crate::parsing::numpy::array::shape_text(lu.shape()),
                crate::parsing::numpy::array::shape_text(b.shape())
            ),
        );
    }
    let is_complex = |a: char| a == 'c';
    let shape: Vec<usize> = b.shape().iter().rev().copied().collect();
    if n == 0 || b.size() == 0 {
        return object(NdArray::floats(b.shape().to_vec(), vec![]));
    }
    if is_complex(lu.dtype().kind()) || is_complex(b.dtype().kind()) {
        let lu = got(lu.t().to_complexes());
        let mut v = got(b.t().to_complexes());
        for column in v.chunks_exact_mut(n) {
            linalg::lu_solve(&lu, &swaps, transposed, column);
        }
        let v = NdArray::new(shape, np::DType::Complex(128), np::Buf::Complex(v));
        return object(v.t());
    }
    let lu = got(lu.t().to_floats());
    let mut v = got(b.t().to_floats());
    for column in v.chunks_exact_mut(n) {
        linalg::lu_solve(&lu, &swaps, transposed, column);
    }
    object(NdArray::floats(shape, v).t())
}

/// A solver between two evaluations.
// (there are few of them, each behind its own `Rc`)
#[allow(clippy::large_enum_variant)]
enum Native {
    Lbfgsb(RefCell<lbfgsb::Lbfgsb>),
    Slsqp(RefCell<Slsqp>),
    Lsoda(RefCell<lsoda::Lsoda>),
}

impl PyObject for Native {
    fn class(&self) -> &'static str {
        "scipy._native.Solver"
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of a solver")
    }

    fn eq(&self, other: &Obj) -> bool {
        self.same(other) == Some(true)
    }

    fn same(&self, other: &Obj) -> Option<bool> {
        let Obj::Py(p) = other else {
            return Some(false);
        };
        let it = p.as_any().downcast_ref::<Native>();
        Some(it.is_some_and(|o| std::ptr::eq(o, self)))
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        let Native::Lsoda(s) = self else {
            return None;
        };
        let s = s.borrow();
        Some(match name {
            "t" => Obj::Float(s.t),
            "h" => Obj::Float(s.h),
            "hu" => Obj::Float(s.hu),
            "tcur" => Obj::Float(s.tn),
            "tolsf" => Obj::Float(s.scale),
            "tsw" => Obj::Float(s.changed),
            "nst" => whole(s.steps),
            "nfe" => whole(s.evaluations),
            "nje" => whole(s.jacobians),
            "nqu" => whole(s.order),
            "nq" => whole(s.nq),
            "imxer" => whole(s.worst),
            "mused" => whole(if s.is_stiff() { 2 } else { 1 }),
            "history" => {
                let n = (s.order + 1) * s.size();
                array(s.history[..n.min(s.history.len())].to_vec())
            }
            _ => return None,
        })
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        let a = &args.pos[..];
        match (self, name) {
            // (x, f, g): (task, message)
            (Native::Lbfgsb(s), "advance") => {
                let (mut x, mut g) = (floats(&a[0]), floats(&a[2]));
                let mut f = float(&a[1]);
                use lbfgsb::Task as T;
                let task = s.borrow_mut().advance(&mut x, &mut f, &mut g);
                fill(&a[0], &x);
                fill(&a[2], &g);
                let (task, message) = match task {
                    T::Evaluate => (3, 301),
                    T::Iterated => (1, 0),
                    T::SmallGradient => (4, 401),
                    T::SmallChange => (4, 402),
                    T::Abnormal => (8, 0),
                    T::NotFeasible => (7, 701),
                };
                Obj::tuple(vec![whole(task), whole(message)])
            }
            (Native::Lbfgsb(s), "memory") => {
                let s = s.borrow();
                Obj::tuple(vec![
                    array(s.ws.clone()),
                    array(s.wy.clone()),
                    whole(s.updates),
                ])
            }
            // (x, f, g, normals, constraints, multipliers, lower, upper)
            (Native::Slsqp(s), "advance") => {
                let mut s = s.borrow_mut();
                let mut x = floats(&a[0]);
                let m = s.multipliers.len();
                let (gradient, all) = (floats(&a[2]), matrix_of(&a[3]));
                let mut normals = Matrix::zeros(m, x.len());
                for i in 0..m {
                    for j in 0..x.len() {
                        normals[(i, j)] = all[(i, j)];
                    }
                }
                let constraints = floats(&a[4]);
                let values = slsqp::Values {
                    f: float(&a[1]),
                    gradient: &gradient,
                    constraints: &constraints[..m],
                    normals: &normals,
                };
                s.advance(&mut x, &values, &floats(&a[6]), &floats(&a[7]));
                fill(&a[0], &x);
                let mut multipliers = floats(&a[5]);
                multipliers[..m].copy_from_slice(&s.multipliers);
                fill(&a[5], &multipliers);
                let mode = Obj::Int(i64::from(s.mode).into());
                Obj::tuple(vec![mode, whole(s.iterations)])
            }
            // (f, matrix or None, band, y, t, bound or None, one step only)
            (Native::Lsoda(s), "advance") => {
                let mut y = floats(&a[3]);
                let mut f = |t: f64, y: &[f64], out: &mut [f64]| call_with(&a[0], Some(t), y, out);
                let mut m = |t: f64, y: &[f64], out: &mut [f64]| call_with(&a[1], Some(t), y, out);
                let mut jacobian = match (&a[1], band(&a[2])) {
                    (Obj::None, None) => lsoda::Jacobian::Differences,
                    (Obj::None, Some((l, u))) => lsoda::Jacobian::Band(l, u),
                    _ => lsoda::Jacobian::Exact(&mut m),
                };
                let t = float(&a[4]);
                let task = match &a[5] {
                    Obj::None => lsoda::Task::To(t),
                    bound if a[6].truthy() => lsoda::Task::StepBefore(float(bound)),
                    bound => lsoda::Task::ToBefore(t, float(bound)),
                };
                let r = s.borrow_mut().advance(&mut f, &mut jacobian, &mut y, task);
                fill(&a[3], &y);
                Obj::Int(r.map_or_else(|stop| stop as i64, |()| 2).into())
            }
            _ => not_ported(format!("scipy._native: {name}")),
        }
    }
}
