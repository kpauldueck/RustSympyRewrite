//! `sympy.plotting.textplot`, with the functions of one variable that
//! `lambdify` turns into Python's `math`.

use crate::compare;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::{self, s};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::sympified;
use crate::rounding;

use super::required;

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target != "sympy.plotting.textplot.textplot_str" {
        return Err(args);
    }
    let [expr, a, b, w, h] = args.bind(["expr", "a", "b", "W", "H"], 3);
    let size = |o: Option<Obj>, default: i64| match o {
        None => default,
        Some(o) => match crate::parsing::routes::as_int(&o).as_i64() {
            Some(n) if n > 1 => n,
            _ => not_ported("textplot_str of this size"),
        },
    };
    let (w, h) = (size(w, 55), size(h, 21));
    let expr = sympified(expr);
    if expr.free_symbols().len() > 1 {
        raise(
            ErrorKind::ValueError,
            "The expression must have a single variable.",
        );
    }
    let [a, b] = [a, b].map(|v| match required(v) {
        Obj::Complex(re, 0.0) => re,
        Obj::Complex(..) => raise(
            ErrorKind::TypeError,
            "float() argument must be a string or a real number, not 'complex'",
        ),
        v => rounding::py_float(&sympified(Some(v))),
    });
    let lines = textplot_str(&expr, a, b, w as usize, h as usize);
    Ok(Obj::list(lines.iter().map(|l| Obj::str(l)).collect()))
}

/// What the function that `lambdify` makes raises, of the errors that
/// `textplot_str` catches.
struct NoValue;

/// The value of the code that `lambdify([x], e)` makes, at a float.
fn value(e: &Expr, x: &Expr, at: f64) -> Result<f64, NoValue> {
    if e == x {
        return Ok(at);
    }
    let inverse = |v: f64| if v == 0.0 { Err(NoValue) } else { Ok(1.0 / v) };
    match e.cls() {
        C::Pow => {
            let (b, n) = (e.arg(0), e.arg(1));
            let half = Expr::rational(1, 2);
            if *n == half {
                sqrt(value(b, x, at)?)
            } else if *n == crate::ops::neg(&half) {
                inverse(sqrt(value(b, x, at)?)?)
            } else if *n == s::negative_one() {
                inverse(value(b, x, at)?)
            } else {
                not_ported("a power in lambdify")
            }
        }
        C::Mul => {
            let mut num: Option<f64> = None;
            let mut den: Option<f64> = None;
            let factors = compare::as_ordered_factors(e, None);
            for f in &factors {
                let below = f.is_cls(C::Pow) && f.arg(1).is_negative() == Some(true);
                if below {
                    let f = value(&crate::ops::pow(f, &s::negative_one()), x, at)?;
                    den = Some(den.map_or(f, |v| v * f));
                } else if f.is_cls(C::NegativeOne) || f.is_Number() {
                    not_ported("a coefficient in lambdify");
                } else {
                    let f = value(f, x, at)?;
                    num = Some(num.map_or(f, |v| v * f));
                }
            }
            match (num, den) {
                (_, Some(0.0)) => Err(NoValue),
                (num, Some(den)) => Ok(num.unwrap_or(1.0) / den),
                (num, None) => Ok(num.unwrap_or(1.0)),
            }
        }
        // (a complex value counts as none)
        C::ImaginaryUnit => Err(NoValue),
        _ => {
            let name = e.class_name();
            if !matches!(name, "sin" | "cos" | "log") {
                not_ported(format!("{name} in lambdify"));
            }
            let v = value(e.arg(0), x, at)?;
            match name {
                "log" if v > 0.0 => Ok(v.ln()),
                "log" => Err(NoValue),
                _ if v.is_infinite() => Err(NoValue),
                "sin" => Ok(v.sin()),
                _ => Ok(v.cos()),
            }
        }
    }
}

fn sqrt(v: f64) -> Result<f64, NoValue> {
    if v < 0.0 { Err(NoValue) } else { Ok(v.sqrt()) }
}

/// `round(x, n)`.
fn py_round(x: f64, n: i64) -> f64 {
    if !x.is_finite() {
        return x;
    }
    if n >= 0 {
        // (exact: every float has fewer than 1100 decimals)
        let digits = format!("{x:.1100}");
        let point = digits.find('.').expect("decimals") + 1 + n as usize;
        let cut = &digits[..point];
        let rest = &digits[point..];
        let tie = rest.starts_with('5') && rest[1..].bytes().all(|b| b == b'0');
        let last = cut.bytes().rev().find(u8::is_ascii_digit).expect("a digit");
        if tie && last % 2 == 0 {
            return cut.parse().expect("a number");
        }
        return format!("{x:.*}", n as usize).parse().expect("a number");
    }
    let unit = 10f64.powi(-n as i32);
    let rest = x % unit;
    let below = (x - rest) / unit;
    let up = match (rest.abs() * 2.0).partial_cmp(&unit) {
        Some(std::cmp::Ordering::Less) => false,
        Some(std::cmp::Ordering::Equal) => below % 2.0 != 0.0,
        _ => true,
    };
    (below + if up { x.signum() } else { 0.0 }) * unit
}

/// `'%g' % x`.
fn percent_g(x: f64) -> String {
    if x.is_nan() {
        return "nan".into();
    }
    if !x.is_finite() || x == 0.0 {
        return format!("{x}");
    }
    let text = format!("{x:.5e}");
    let (digits, exp) = text.split_once('e').expect("an exponent");
    let exp: i32 = exp.parse().expect("an exponent");
    let trim = |t: &str| match t.contains('.') {
        true => t.trim_end_matches('0').trim_end_matches('.').to_string(),
        false => t.to_string(),
    };
    if !(-4..6).contains(&exp) {
        let sign = if exp < 0 { '-' } else { '+' };
        return format!("{}e{sign}{:02}", trim(digits), exp.abs());
    }
    trim(&format!("{x:.*}", (5 - exp) as usize))
}

fn linspace(start: f64, stop: f64, num: usize) -> Vec<f64> {
    (0..num)
        .map(|x| start + (stop - start) * x as f64 / (num - 1) as f64)
        .collect()
}

fn rescale(y: &[Option<f64>], h: usize, mi: f64, ma: f64) -> Vec<Option<i64>> {
    let norm = ma - mi;
    let offset = (ma + mi) / 2.0;
    y.iter()
        .map(|y| {
            let normalized = ((*y)? - offset) / norm;
            if !normalized.is_finite() {
                return None;
            }
            let h = h as f64;
            let v = (normalized * h + h / 2.0) * (h - 1.0) / h;
            // Float(v).round()
            let v = rounding::round(&numbers::float_from_f64(v), None);
            v.as_int().expect("an Integer").as_i64()
        })
        .collect()
}

/// `s.ljust(width)`.
fn ljust(s: &str, width: usize) -> String {
    format!("{s:<width$}")
}

fn textplot_str(expr: &Expr, a: f64, b: f64, w: usize, h: usize) -> Vec<String> {
    let var = expr.free_symbols().first().cloned();
    let var = var.unwrap_or_else(|| crate::symbol::symbol("_Dummy"));
    // Calculate function values
    let x = linspace(a, b, w);
    let y: Vec<Option<f64>> = (x.iter())
        .map(|&at| value(expr, &var, at).ok().filter(|v| v.is_finite()))
        .collect();
    // Normalize height to screen space
    let valid: Vec<f64> = y.iter().flatten().copied().collect();
    let (mut mi, mut ma) = (-1.0, 1.0);
    if !valid.is_empty() {
        ma = valid.iter().copied().fold(f64::NEG_INFINITY, f64::max);
        mi = valid.iter().copied().fold(f64::INFINITY, f64::min);
        if ma == mi {
            (mi, ma) = match ma {
                0.0 => (-1.0, 1.0),
                m if m > 0.0 => (0.0, 2.0 * m),
                m => (2.0 * m, 0.0),
            };
        }
    }
    let precision = -((ma - mi).log10().floor() as i64 - 1);
    let (mi, ma) = (py_round(mi, precision), py_round(ma, precision));
    let y = rescale(&y, h, mi, ma);
    let bins = linspace(mi, ma, h);
    // Draw plot
    const MARGIN: usize = 7;
    let mut out = Vec::new();
    for row in (0..h).rev() {
        let at = |i: usize, d: i64| y[i] == Some(row as i64 + d);
        let line: String = (0..w)
            .map(|i| {
                let slope = |d: i64| (i == 0 || at(i - 1, -d)) && (i == w - 1 || at(i + 1, d));
                match () {
                    _ if row == 0 => '_',
                    _ if !at(i, 0) => ' ',
                    _ if slope(1) => '/',
                    _ if slope(-1) => '\\',
                    _ => '.',
                }
            })
            .collect();
        // Print y values
        let prefix = if [0, h / 2, h - 1].contains(&row) {
            let g = percent_g(bins[row]);
            format!("{g:>MARGIN$}").chars().take(MARGIN).collect()
        } else {
            " ".repeat(MARGIN)
        };
        let line = if row == h / 2 {
            line.replace(' ', "-")
        } else {
            line
        };
        out.push(format!("{prefix} |{line}"));
    }
    // Print x values
    let mut bottom = " ".repeat(MARGIN + 2);
    bottom += &ljust(&percent_g(x[0]), w / 2);
    bottom += &ljust(
        &percent_g(x[w / 2]),
        if w % 2 == 1 { w / 2 } else { w / 2 - 1 },
    );
    bottom += &percent_g(x[w - 1]);
    out.push(bottom);
    out
}
