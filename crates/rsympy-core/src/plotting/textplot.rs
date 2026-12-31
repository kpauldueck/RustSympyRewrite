//! `sympy.plotting.textplot`: plots made of characters.

use super::array::{Data, NdArray};
use super::numeric::{self, Function, Value};
use crate::error::{ErrorKind, catch_any, not_ported, raise};
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, f};

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.textplot.",
    function: |path, args| match path {
        "sympy.plotting.textplot.textplot_str" | "sympy.plotting.textplot.textplot" => {
            let [expr, a, b, w, h] = args.bind(["expr", "a", "b", "W", "H"], 3);
            let size = |n: Option<Obj>, default: usize| match n {
                None => default,
                Some(Obj::Int(n)) => n
                    .as_usize()
                    .filter(|n| *n > 1)
                    .unwrap_or_else(|| not_ported("a plot of this size")),
                Some(_) => not_ported("a plot of this size"),
            };
            let (w, h) = (size(w, 55), size(h, 21));
            rsympy_num::limit::room(w.saturating_mul(h).saturating_mul(4));
            let (expr, a, b) = (V(expr?), V(a?), V(b?));
            if path.ends_with(".textplot") {
                textplot(&expr, &a, &b, w, h);
                return Some(Obj::None);
            }
            let lines = textplot_str(&expr, &a, &b, w, h);
            // (a generator in Python)
            Some(Obj::list(lines.iter().map(|x| Obj::str(x)).collect()))
        }
        _ => None,
    },
    ..ObjectArea::NONE
};

/// A value of the function: a float of Python's or of numpy's, which round
/// and divide by zero in their own ways. Python's small integers are floats
/// here, since neither differs for them.
#[derive(Clone, Copy)]
struct Number {
    x: f64,
    numpy: bool,
    /// An array of no dimension (`select`'s number), which has no `round`.
    array: bool,
}

impl Number {
    /// `is_valid(value)`: `None` for what is not.
    fn valid(value: Value) -> Option<Number> {
        let mut array = false;
        let (x, numpy) = match value {
            Value::F(x) => (x, true),
            Value::I(n) => (n as f64, true),
            Value::C(_) | Value::Py(Obj::Complex(..)) => return None,
            Value::Arr(NdArray {
                shape,
                data: Data::F(x),
            }) if shape.is_empty() => {
                array = true;
                (x[0], true)
            }
            Value::Py(Obj::Float(x)) => (x, false),
            Value::Py(Obj::Int(n)) if n.as_i64().is_some_and(|n| n.abs() < 1 << 53) => {
                (n.to_f64()?, false)
            }
            _ => not_ported("a text plot of a function with other values"),
        };
        x.is_finite().then_some(Number { x, numpy, array })
    }

    /// `round(self, digits)`.
    fn round(self, digits: i32) -> Number {
        if self.array {
            raise(
                ErrorKind::TypeError,
                "type numpy.ndarray doesn't define __round__ method",
            );
        }
        let x = if self.numpy {
            numpy_round(self.x, digits)
        } else {
            python_round(self.x, digits)
        };
        Number { x, ..self }
    }
}

/// `round(np.float64(x), digits)`.
fn numpy_round(x: f64, digits: i32) -> f64 {
    let ten = 10f64.powi(digits.abs());
    if digits >= 0 {
        (x * ten).round_ties_even() / ten
    } else {
        (x / ten).round_ties_even() * ten
    }
}

/// `round(x, digits)` of a finite float: the decimal closest to the exact
/// value.
fn python_round(x: f64, digits: i32) -> f64 {
    let read = |s: String| s.parse::<f64>().expect("a float");
    if let Ok(digits) = usize::try_from(digits) {
        return read(format!("{x:.digits$}"));
    }
    let text = format!("{x:e}");
    let exponent: i32 = match text.split_once('e') {
        Some((_, e)) => e.parse().expect("an exponent"),
        None => unreachable!("an exponent is always written"),
    };
    match exponent + 1 + digits {
        ..0 => 0f64.copysign(x),
        // one digit too few: all of it or nothing, and half is nothing
        0 if x.abs() > read(format!("5e{exponent}")) => {
            read(format!("1e{}", exponent + 1)).copysign(x)
        }
        0 => 0f64.copysign(x),
        n => read(format!("{x:.*e}", n as usize - 1)),
    }
}

/// `"%g" % x`.
fn general(x: f64) -> String {
    if !x.is_finite() {
        return match x {
            x if x.is_nan() => "nan",
            f64::INFINITY => "inf",
            _ => "-inf",
        }
        .to_string();
    }
    let trim = |s: &str| match s.contains('.') {
        true => s.trim_end_matches('0').trim_end_matches('.').to_string(),
        false => s.to_string(),
    };
    let text = format!("{x:.5e}");
    let (digits, exponent) = text.split_once('e').expect("an exponent");
    let exponent: i32 = exponent.parse().expect("an exponent");
    if (-4..6).contains(&exponent) {
        let decimals = usize::try_from(5 - exponent).expect("at least 0");
        return trim(&format!("{x:.decimals$}"));
    }
    let sign = if exponent < 0 { '-' } else { '+' };
    format!("{}e{sign}{:02}", trim(digits), exponent.abs())
}

/// `linspace(start, stop, num)`.
fn linspace(start: f64, stop: f64, num: usize) -> Vec<f64> {
    (0..num)
        .map(|x| start + (stop - start) * x as f64 / (num - 1) as f64)
        .collect()
}

/// `rescale(y, W, H, mi, ma)`: the rows of the values.
fn rescale(y: &[Option<Number>], h: usize, mi: Number, ma: Number) -> Vec<Option<i64>> {
    let h = h as f64;
    let norm = ma.x - mi.x;
    let offset = (ma.x + mi.x) / 2.0;
    y.iter()
        .map(|y| {
            let y = (*y)?;
            if norm == 0.0 && !(y.numpy || mi.numpy || ma.numpy) {
                raise(ErrorKind::ZeroDivisionError, "float division by zero");
            }
            let normalized = (y.x - offset) / norm;
            if !normalized.is_finite() {
                return None;
            }
            let row = (normalized * h + h / 2.0) * (h - 1.0) / h;
            let row = f("Float", args![row]).m("round", vec![]);
            row.expr().as_int()?.as_i64()
        })
        .collect()
}

/// `textplot(expr, a, b, W, H)`, which prints the plot.
pub(super) fn textplot(expr: &V, a: &V, b: &V, w: usize, h: usize) {
    for line in textplot_str(expr, a, b, w, h) {
        crate::parsing::pyrun::print(&(line + "\n"));
    }
}

/// `textplot_str(expr, a, b, W, H)`: the lines of the plot.
fn textplot_str(expr: &V, a: &V, b: &V, w: usize, h: usize) -> Vec<String> {
    let free = expr.attr("free_symbols").members();
    let x = match &free[..] {
        [] => f("Dummy", vec![]),
        [x] => x.clone(),
        _ => raise(
            ErrorKind::ValueError,
            "The expression must have a single variable.",
        ),
    };
    let function = numeric::lambdify(vec![x.0], expr.0.clone(), Obj::None, false);
    let function = Function::of(&function).expect("a function");
    let end = |x: &V| match x.0 {
        Obj::Complex(re, 0.0) => re,
        _ => super::series::to_float(x),
    };
    let x = linspace(end(a), end(b), w);
    let caught = [
        ErrorKind::ValueError,
        ErrorKind::TypeError,
        ErrorKind::ZeroDivisionError,
    ];
    let value = |x: &f64| {
        let y = catch_any(&caught, || function.call(vec![Value::Py(Obj::Float(*x))]));
        Number::valid(y.ok()?)
    };
    let y: Vec<Option<Number>> = x.iter().map(value).collect();

    // the smallest and the largest value; the first, if several are equal
    let valid = || y.iter().flatten().copied();
    let best = |better: fn(f64, f64) -> bool| {
        valid().reduce(|best, y| if better(y.x, best.x) { y } else { best })
    };
    let python = |x: f64| Number {
        x,
        numpy: false,
        array: false,
    };
    let (mi, ma) = match (best(|x, y| x < y), best(|x, y| x > y)) {
        (Some(mi), Some(ma)) if mi.x != ma.x => (mi, ma),
        // sorted([0, 2*ma])
        (_, Some(ma)) if ma.x != 0.0 => {
            let twice = Number {
                x: 2.0 * ma.x,
                array: false,
                ..ma
            };
            if twice.x < 0.0 {
                (twice, python(0.0))
            } else {
                (python(0.0), twice)
            }
        }
        _ => (python(-1.0), python(1.0)),
    };
    let magnitude = (ma.x - mi.x).log10().floor();
    if !magnitude.is_finite() {
        raise(
            ErrorKind::OverflowError,
            "cannot convert float infinity to integer",
        );
    }
    let precision = 1 - magnitude as i32;
    let (mi, ma) = (mi.round(precision), ma.round(precision));
    let y = rescale(&y, h, mi, ma);
    let y_bins = linspace(mi.x, ma.x, h);

    const MARGIN: usize = 7;
    let mut lines = vec![];
    for row in (0..h).rev() {
        let at = row as i64;
        let near = |i: Option<usize>, row: i64| match i.and_then(|i| y.get(i)) {
            Some(y) => *y == Some(row),
            None => true,
        };
        let line = (0..w).map(|i| {
            if row == 0 {
                return '_';
            }
            if y[i] != Some(at) {
                return if row == h / 2 { '-' } else { ' ' };
            }
            let (before, after) = (i.checked_sub(1), Some(i + 1));
            if near(before, at - 1) && near(after, at + 1) {
                '/'
            } else if near(before, at + 1) && near(after, at - 1) {
                '\\'
            } else {
                '.'
            }
        });
        let line: String = line.collect();
        let prefix = if row == 0 || row == h / 2 || row == h - 1 {
            let label = format!("{:>MARGIN$}", general(y_bins[row]));
            label.chars().take(MARGIN).collect()
        } else {
            " ".repeat(MARGIN)
        };
        lines.push(format!("{prefix} |{line}"));
    }
    let half = w / 2;
    let middle = if w % 2 == 1 { half } else { half - 1 };
    lines.push(format!(
        "{}{:<half$}{:<middle$}{}",
        " ".repeat(MARGIN + 2),
        general(x[0]),
        general(x[half]),
        general(x[w - 1]),
    ));
    lines
}
