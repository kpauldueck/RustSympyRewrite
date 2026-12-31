//! Numeric estimates of integrals, limits and sums. Each is made in two ways,
//! and is none if they do not agree.

use std::cell::RefCell;

use rsympy_core::Expr;
use rsympy_mpf::ctx::{self, CtxError, Value};
use rsympy_mpf::ctx_quad::quad_error;
use rsympy_mpf::pynum::{self, N};

use super::number::{Got, No, as_f64, float, int, real_part};
use super::{Point, close, magnitude, place, settled, settled_with, with};

/// `f` as a function that raises, for the algorithms of mpmath. The reason
/// goes to the second.
fn raising<T>(why: &RefCell<Option<No>>, got: Got<T>) -> T {
    got.unwrap_or_else(|no| {
        *why.borrow_mut() = Some(no);
        pynum::raise(CtxError::NoConvergence(String::new()))
    })
}

/// The integral of `e` for `x` from `from` to `to`. An exact 0 stands for less
/// than 1e-14.
pub(super) fn quadrature(e: &Expr, x: &Expr, from: &Expr, to: &Expr, at: &Point) -> Got<Value> {
    let end = |e: &Expr| match e.class_name() {
        "Infinity" => Ok(pynum::inf()),
        "NegativeInfinity" => Ok(pynum::ninf()),
        _ => {
            let v = settled(&|| Ok(place(at).dual(e)?.v))?;
            real_part(&v)
                .map(|v| N::from(Value::Mpf(v)))
                .ok_or(No::Here)
        }
    };
    // (the ends with all the digits that are asked for)
    let ends = |bits: i64| ctx::workprec(bits + 40, || Ok::<_, No>((end(from)?, end(to)?)));
    let kinks = kinks(e, x);
    let once = |bits: i64, cuts: &[f64], tails: &[f64]| {
        let (a, b) = ends(bits)?;
        let limits = [&a, &b].map(|v| as_f64(&v.value().real()));
        let turned = limits[0] > limits[1];
        let (a, b) = if turned { (b, a) } else { (a, b) };
        let (low, high) = if turned {
            (limits[1], limits[0])
        } else {
            (limits[0], limits[1])
        };
        if low == high {
            return Ok(int(0));
        }
        let inner: Vec<f64> = match (low.is_finite(), high.is_finite()) {
            (true, true) => cuts.iter().map(|c| low + (high - low) * c).collect(),
            (true, false) => tails.iter().map(|t| low + t).collect(),
            (false, true) => tails.iter().map(|t| high - t).collect(),
            _ => tails
                .iter()
                .flat_map(|&t| [t, 0.1 - t])
                .chain([0.05])
                .collect(),
        };
        let mut inner: Vec<Value> = inner.into_iter().map(float).collect();
        inner.extend(steps(&kinks, x, (low, high), at));
        let place_of = |v: &Value| as_f64(&v.real());
        inner.sort_by(|a, b| place_of(a).total_cmp(&place_of(b)));
        let mut points = vec![a.clone()];
        points.extend(inner.into_iter().map(N::from));
        points.push(b.clone());
        let why = RefCell::new(None);
        let f = |v: &N| {
            let v = v.value();
            let got = place(&with(at, x, v.clone())).dual(e).map(|d| d.v);
            // Next to an end a function may have no value for lack of digits,
            // and what is there does not count for an integral that exists.
            let beside = |end: &N| {
                let d = magnitude(&ctx::sub(&v, &end.value()));
                d <= 2f64.powi(-(bits as i32) / 2) * magnitude(&v).max(1.0)
            };
            match got {
                Err(No::Here) if beside(&a) || beside(&b) => N::from(int(0)),
                got => N::from(raising(&why, got)),
            }
        };
        let run = || quad_error(&f, &points, Some(6)).0.value();
        let got = ctx::workprec(bits, || pynum::attempt(run));
        match (got, why.take()) {
            (_, Some(no)) => Err(no),
            (Ok(v), _) if ctx::isfinite(&v) => Ok(if turned { ctx::neg(&v) } else { v }),
            _ => Err(No::Here),
        }
    };
    let first = once(60, &[0.23, 0.51, 0.78], &[0.9, 7.3, 61.0])?;
    let second = once(80, &[0.13, 0.37, 0.62, 0.91], &[2.1, 19.0, 170.0, 1500.0])?;
    match close(&first, &second, false) {
        true => Ok(second),
        // (positive and negative parts that cancel out leave rounding)
        false if near_zero(&first) && near_zero(&second) => Ok(int(0)),
        false => Err(No::Here),
    }
}

/// What changes its sign where `e` has a kink or a jump.
fn kinks(e: &Expr, x: &Expr) -> Vec<Expr> {
    fn look(e: &Expr, out: &mut Vec<Expr>) {
        let args = e.args();
        match (e.class_name(), args) {
            ("Abs" | "sign" | "Heaviside" | "log", [a, ..]) => out.push(a.clone()),
            // (not of 1/x: what lies on the two sides of a pole may cancel out)
            ("Pow", [a, n]) if n.as_rational().is_some_and(|n| !n.is_integer()) => {
                out.push(a.clone());
            }
            (
                "Max" | "Min" | "StrictLessThan" | "LessThan" | "StrictGreaterThan" | "GreaterThan",
                [a, b, ..],
            ) => out.push(a - b),
            _ => {}
        }
        for a in args {
            look(a, out);
        }
    }
    let mut out = Vec::new();
    look(e, &mut out);
    out.retain(|e| e.has(x));
    out.truncate(8);
    out
}

/// Where these change their signs between two points.
fn steps(kinks: &[Expr], x: &Expr, (low, high): (f64, f64), at: &Point) -> Vec<Value> {
    const PIECES: i32 = 48;
    let (low, high) = (low.max(-100.0), high.min(100.0));
    let mut out = Vec::new();
    for e in kinks {
        let sign = |v: &Value| {
            let v = place(&with(at, x, v.clone())).dual(e).ok()?.v;
            real_part(&v).map(|v| positive(&Value::Mpf(v)))
        };
        // (a little beside the round numbers, where the kinks often are)
        let nth = |i: i32| float(low + (high - low) * (f64::from(i) + 0.137) / f64::from(PIECES));
        let mut before: Option<(Value, bool)> = None;
        for v in (0..PIECES).map(nth) {
            let Some(now) = sign(&v) else {
                before = None;
                continue;
            };
            if let Some((mut a, was)) = before.replace((v.clone(), now)).filter(|b| b.1 != now) {
                let mut b = v;
                for _ in 0..ctx::prec() + 40 {
                    let half = ctx::mul(&ctx::add(&a, &b), &float(0.5));
                    match sign(&half) {
                        Some(s) if s == was => a = half,
                        _ => b = half,
                    }
                }
                out.push(b);
            }
        }
    }
    out
}

fn near_zero(v: &Value) -> bool {
    magnitude(v) < 1e-14
}

/// Goes near and looks whether `answer` is the limit: `None` if so, otherwise
/// what seems right and what the answer is.
pub(super) fn approach(
    e: &Expr,
    x: &Expr,
    to: &Expr,
    side: i64,
    answer: &Expr,
    at: &Point,
) -> Got<Option<(Value, Value)>> {
    let endless = matches!(to.class_name(), "Infinity" | "NegativeInfinity");
    // The value at the distance `1/far`.
    let value = |far: f64| {
        settled_with(&[(600, 1200)], &|| {
            let far = float(far);
            let near = match endless {
                true => ctx::mul(&int(-side), &far),
                false => {
                    let h = ctx::div(&int(side), &far)?;
                    ctx::add(&place(at).dual(to)?.v, &h)
                }
            };
            Ok(place(&with(at, x, near)).dual(e)?.v)
        })
    };
    let three = |far: [f64; 3]| Ok::<_, No>([value(far[0])?, value(far[1])?, value(far[2])?]);
    let v = match three([1e10, 1e20, 1e40]) {
        // (exponential functions are beyond all numbers there)
        Err(No::Here) => three([50.0, 200.0, 800.0])?,
        other => other?,
    };
    let grows = larger(&v[2], &v[1], 1.0) && larger(&v[1], &v[0], 1.0);
    let step = ctx::sub(&v[2], &v[1]);
    let one = int(1);
    let endless = |sign: f64| {
        let shown = float(sign * f64::INFINITY);
        let right = sign.is_nan() || ctx::truthy(&v[2]) && positive(&v[2]) == (sign > 0.0);
        let far = larger(&v[2], &one, 1e3);
        let vanishes = !larger(&v[2], &one, 1e-6) && !larger(&v[1], &one, 1e-3);
        if grows && right && (far || larger(&v[2], &v[1], 1.5)) {
            Ok(None)
        } else if !larger(&step, &v[2], 1e-6) || vanishes || grows && !right && far {
            Ok(Some((v[2].clone(), shown)))
        } else {
            Err(No::Here)
        }
    };
    if let ("Mul", args) = (answer.class_name(), answer.args())
        && let Some(i) = args
            .iter()
            .position(|a| matches!(a.class_name(), "Infinity" | "NegativeInfinity"))
    {
        // oo*sign(a)
        let mut sign = if args[i].class_name() == "Infinity" {
            1.0
        } else {
            -1.0
        };
        for a in args.iter().enumerate().filter(|a| a.0 != i).map(|a| a.1) {
            let v = settled(&|| Ok(place(at).dual(a)?.v))?;
            sign *= as_f64(&real_part(&v).ok_or(No::Here)?);
        }
        return if sign == 0.0 {
            Err(No::Here)
        } else {
            endless(sign.signum())
        };
    }
    match answer.class_name() {
        "Infinity" => return endless(1.0),
        "NegativeInfinity" => return endless(-1.0),
        "ComplexInfinity" => return endless(f64::NAN),
        _ => {}
    }
    let found = settled(&|| Ok(place(at).dual(answer)?.v))?;
    let off = [1, 2].map(|i| ctx::sub(&v[i], &found));
    let near = match ctx::truthy(&found) {
        true => !larger(&off[1], &found, 1e-8),
        false => !larger(&off[1], &one, 1e-9),
    };
    if near {
        return Ok(None);
    }
    let away = grows && larger(&v[2], &found, 1e6) && larger(&v[2], &one, 1e6);
    let settled = !larger(&step, &off[1], 1e-3) && !larger(&off[0], &off[1], 1.001);
    match away || settled {
        true => Ok(Some((v[2].clone(), found))),
        false => Err(No::Here),
    }
}

fn positive(v: &Value) -> bool {
    ctx::gt(&ctx::re(v), &int(0)).unwrap_or(false)
}

/// `abs(a) > times*abs(b)`, also for numbers beyond doubles.
fn larger(a: &Value, b: &Value, times: f64) -> bool {
    ctx::gt(&ctx::fabs(a), &ctx::mul(&float(times), &ctx::fabs(b))).unwrap_or(false)
}

/// The sum of `e` for `n` from `from` to `to`.
pub(super) fn added(e: &Expr, n: &Expr, from: &Expr, to: &Expr, at: &Point) -> Got<Value> {
    const MOST: i64 = 5000;
    let whole = |e: &Expr| {
        let v = settled(&|| Ok(place(at).dual(e)?.v))?;
        let v = real_part(&v).map(|v| as_f64(&v)).ok_or(No::Here)?;
        (v.fract() == 0.0 && v.abs() < 1e9)
            .then_some(v as i64)
            .ok_or(No::Here)
    };
    let term = |k: i64| Ok::<_, No>(place(&with(at, n, int(k))).dual(e)?.v);
    let first = whole(from)?;
    if to.class_name() != "Infinity" {
        let last = whole(to)?;
        // (SymPy gives sums over an empty range a meaning of their own)
        if last < first - 1 || last - first > MOST {
            return Err(No::Here);
        }
        return settled(&|| {
            let mut sum = int(0);
            for k in first..=last {
                sum = ctx::add(&sum, &term(k)?);
            }
            Ok(sum)
        });
    }
    // Sums of 8, 16, ... terms. What is missing is a series in one over their
    // number for terms such as 1/n**2, and next to nothing for powers: in both
    // cases Richardson's extrapolation finds the whole.
    ctx::workprec(240, || {
        let (mut sum, mut next, mut count) = (int(0), first, 8);
        let mut last: Vec<Value> = Vec::new();
        let mut largest = int(0);
        for _ in 0..10 {
            while next < first + count {
                let term = term(next)?;
                if larger(&term, &largest, 1.0) {
                    largest = ctx::fabs(&term);
                }
                sum = ctx::add(&sum, &term);
                next += 1;
            }
            count *= 2;
            let mut row = vec![sum.clone()];
            for (i, before) in last.iter().enumerate() {
                let gain = float(2f64.powi(i as i32 + 1) - 1.0);
                let d = ctx::sub(&row[i], before);
                row.push(ctx::add(&row[i], &ctx::div(&d, &gain)?));
            }
            // (the plain sums settle by themselves for powers)
            for i in [0, row.len() - 1] {
                let before = if i == 0 { last.first() } else { last.last() };
                let Some(before) = before.filter(|_| last.len() > 2) else {
                    continue;
                };
                let d = ctx::sub(&row[i], before);
                if !larger(&d, &largest, 1e-14) && !larger(&d, &row[i], 1e-10) {
                    return Ok(row[i].clone());
                }
                // (terms that cancel out)
                if !larger(&d, &largest, 1e-25) && !larger(&row[i], &largest, 1e-24) {
                    return Ok(int(0));
                }
            }
            last = row;
        }
        Err(No::Here)
    })
}
