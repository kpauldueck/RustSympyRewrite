//! `str(a)` and `repr(a)` (a port of `numpy/_core/arrayprint.py`).

use std::cell::Cell;

use crate::array::Buf;
use crate::{DType, NdArray, Object, Scalar};

/// `numpy.get_printoptions()`, those that are ported.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Settings {
    /// The most digits behind the point.
    pub precision: usize,
    /// How long a line can be.
    pub line: usize,
    /// How many items an array has at most that is written whole.
    pub threshold: usize,
    /// How many items from each end are written of a longer one.
    pub edge: usize,
    /// Never with an exponent.
    pub suppress: bool,
    /// Floats as SciPy writes them in its results: `1.000e+00`.
    pub scipy: bool,
}

/// NumPy's own settings.
pub const SETTINGS: Settings = Settings {
    precision: 8,
    line: 75,
    threshold: 1000,
    edge: 3,
    suppress: false,
    scipy: false,
};

thread_local! {
    static NOW: Cell<Settings> = const { Cell::new(SETTINGS) };
}

/// The settings of this thread.
pub fn settings() -> Settings {
    NOW.get()
}

/// Changes the settings of this thread.
pub fn set_settings(new: Settings) {
    NOW.set(new);
}

/// `format_float_scientific(x, precision=3, pad_left=2, unique=False)`, the
/// others as wide.
fn like_scipy(x: f64) -> String {
    if !x.is_finite() {
        let text = if x.is_nan() {
            "nan"
        } else if x > 0.0 {
            "inf"
        } else {
            "-inf"
        };
        return format!("{text:>10}");
    }
    let text = format!("{x:.3e}");
    let (mantissa, exponent) = text.split_once('e').expect("an exponent");
    let e: i32 = exponent.parse().expect("an exponent");
    let sign = if e < 0 { '-' } else { '+' };
    format!("{mantissa:>6}e{sign}{:02}", e.abs())
}

/// The shortest text of `x` that no other number of this type has, without
/// an exponent, or with one.
fn shortest(t: DType, x: f64, exponent: bool) -> String {
    match (t, exponent) {
        (DType::Float(32) | DType::Complex(64), false) => format!("{}", x as f32),
        (DType::Float(32) | DType::Complex(64), true) => format!("{:e}", x as f32),
        (DType::Float(16), _) => {
            let text = (0..8)
                .map(|n| format!("{x:.n$e}"))
                .find(|s| t.round(s.parse().expect("a float")) == x)
                .unwrap_or_else(|| format!("{x:e}"));
            if exponent {
                text
            } else {
                // (few digits, so this is the same number)
                format!("{}", text.parse::<f64>().expect("a float"))
            }
        }
        (_, false) => format!("{x}"),
        (_, true) => format!("{x:e}"),
    }
}

/// `x` with no more decimals than the settings have, no more than tell it from other
/// numbers: the digits before and after the point.
fn positional(t: DType, x: f64) -> (String, String) {
    let precision = settings().precision;
    let short = shortest(t, x, false);
    let text = match short.split_once('.') {
        Some((_, after)) if after.len() > precision => format!("{x:.precision$}"),
        _ => short,
    };
    split(&text)
}

/// The same for the mantissa of `x`, with the exponent.
fn scientific(t: DType, x: f64) -> (String, String, i32) {
    let precision = settings().precision;
    let digits = |s: &str| s.split_once('.').map_or(0, |(_, after)| after.len());
    let read = |s: &str| {
        let (mantissa, exponent) = s.split_once('e').expect("an exponent");
        let exponent = exponent.parse::<i32>().expect("an exponent");
        (mantissa.to_string(), exponent)
    };
    let (mut mantissa, mut exponent) = read(&shortest(t, x, true));
    if digits(&mantissa) > precision {
        (mantissa, exponent) = read(&format!("{x:.precision$e}"));
    }
    let (before, after) = split(&mantissa);
    (before, after, exponent)
}

fn split(text: &str) -> (String, String) {
    let (before, after) = text.split_once('.').unwrap_or((text, ""));
    (before.to_string(), after.trim_end_matches('0').to_string())
}

/// `FloatingFormat`: the texts of the floats, all of the same length. `plus`:
/// with a sign before every number.
fn floats(t: DType, v: &[f64], plus: bool) -> Vec<String> {
    let finite: Vec<f64> = v.iter().copied().filter(|x| x.is_finite()).collect();
    let sizes = || finite.iter().map(|x| x.abs()).filter(|x| *x != 0.0);
    let (largest, smallest) = (
        sizes().fold(0.0, f64::max),
        sizes().fold(f64::INFINITY, f64::min),
    );
    let cutoff = match t.real() {
        DType::Float(16) => 1e3,
        DType::Float(32) => 1e6,
        _ => 1e8,
    };
    let exponents = !settings().suppress
        && largest != 0.0
        && (largest >= cutoff || smallest < 1e-4 || largest / smallest > 1000.0);
    let longest = |texts: &mut dyn Iterator<Item = usize>| texts.max().unwrap_or(0);
    let signed = |s: String| {
        if plus && !s.starts_with('-') {
            format!("+{s}")
        } else {
            s
        }
    };
    let words: Vec<(String, String)> = if exponents {
        let parts: Vec<_> = finite.iter().map(|x| scientific(t, *x)).collect();
        let digits = longest(&mut parts.iter().map(|p| p.1.len()));
        let size = longest(&mut parts.iter().map(|p| p.2.abs().to_string().len())).max(2);
        (parts.into_iter())
            .map(|(before, after, e)| {
                let sign = if e < 0 { '-' } else { '+' };
                let e = e.abs();
                (
                    signed(before),
                    format!("{after:0<digits$}e{sign}{e:0>size$}"),
                )
            })
            .collect()
    } else {
        finite
            .iter()
            .map(|x| positional(t, *x))
            .map(|(a, b)| (signed(a), b))
            .collect()
    };
    let mut left = longest(&mut words.iter().map(|w| w.0.len()));
    let right = longest(&mut words.iter().map(|w| w.1.len()));
    if v.len() != finite.len() {
        let room = |size: usize| size.saturating_sub(right + 1);
        let negative = plus || v.contains(&f64::NEG_INFINITY);
        left = left.max(room(3)).max(room(3 + usize::from(negative)));
    }
    let mut words = words.into_iter();
    v.iter()
        .map(|x| {
            if x.is_finite() {
                let (before, after) = words.next().expect("a text for each");
                return format!("{before:>left$}.{after:<right$}");
            }
            let width = left + right + 1;
            let text = match *x {
                x if x.is_nan() => "nan",
                f64::INFINITY => "inf",
                _ => "-inf",
            };
            format!("{:>width$}", signed(text.to_string()))
        })
        .collect()
}

/// The text of each item, as an array of all of them has it.
fn words<O: Object>(t: DType, items: &Buf<O>) -> Vec<String> {
    let same_width = |words: Vec<String>| {
        let width = words.iter().map(String::len).max().unwrap_or(0);
        words
            .iter()
            .map(|w| rsympy_num::rjust(w, width, ' '))
            .collect()
    };
    match items {
        Buf::Float(v) if settings().scipy => v.iter().map(|x| like_scipy(*x)).collect(),
        Buf::Float(v) => floats(t, v, false),
        Buf::Int(v) => same_width(v.iter().map(|x| t.int_value(*x).to_string()).collect()),
        // (BoolFormat)
        Buf::Bool(v) => v
            .iter()
            .map(|x| if *x { " True" } else { "False" }.to_string())
            .collect(),
        Buf::Complex(v) => {
            let (re, im): (Vec<f64>, Vec<f64>) = v.iter().copied().unzip();
            floats(t, &re, false)
                .into_iter()
                .zip(floats(t, &im, true))
                .map(|(re, im)| {
                    let digits = im.trim_end();
                    format!("{re}{digits}j{}", " ".repeat(im.len() - digits.len()))
                })
                .collect()
        }
        Buf::Object(v) => v.iter().map(Object::repr).collect(),
    }
}

/// The part of the array that is written: which indices of a dimension, and
/// after how many of them come dots.
struct Layout<'a> {
    shape: &'a [usize],
    separator: &'a str,
    short: bool,
}

impl Layout<'_> {
    fn shown(&self, axis: usize) -> (Vec<usize>, Option<usize>) {
        let (n, edge) = (self.shape[axis], settings().edge);
        if self.short && 2 * edge < n {
            ((0..edge).chain(n - edge..n).collect(), Some(edge))
        } else {
            ((0..n).collect(), None)
        }
    }

    /// `_formatArray`; `next` gives the words in order.
    fn text(
        &self,
        axis: usize,
        indent: &str,
        width: usize,
        next: &mut dyn Iterator<Item = String>,
    ) -> String {
        if axis == self.shape.len() {
            return next.next().expect("a word for each item");
        }
        let deeper = format!("{indent} ");
        let (shown, dots) = self.shown(axis);
        let count = shown.len();
        let mut text = String::new();
        if axis + 1 == self.shape.len() {
            let width = width.saturating_sub(self.separator.trim_end().len().max(1));
            let mut line = indent.to_string();
            let add = |line: &mut String, word: &str, text: &mut String| {
                let mut rows: Vec<&str> = word.split('\n').collect();
                if rows.len() == 1 {
                    if line.chars().count() + word.chars().count() > width
                        && line.chars().count() > indent.len()
                    {
                        *text += line.trim_end();
                        text.push('\n');
                        *line = indent.to_string();
                    }
                    *line += word;
                    return;
                }
                let size = |s: &str| s.chars().count();
                let longest = rows.iter().map(|r| size(r)).max().expect("rows");
                let last = size(rows[rows.len() - 1]);
                let margin;
                if size(line) + longest > width && size(line) > indent.len() {
                    *text += line.trim_end();
                    text.push('\n');
                    *line = format!("{indent}{}", rows[0]);
                    margin = indent.to_string();
                } else {
                    margin = " ".repeat(size(line));
                    *line += rows[0];
                }
                for row in rows.drain(1..) {
                    *text += line.trim_end();
                    text.push('\n');
                    *line = format!("{margin}{row}");
                }
                *line += &" ".repeat(longest - last);
            };
            for i in 0..count {
                if dots == Some(i) {
                    add(&mut line, "...", &mut text);
                    line += self.separator;
                }
                let word = next.next().expect("a word for each item");
                add(&mut line, &word, &mut text);
                if i + 1 < count {
                    line += self.separator;
                }
            }
            text += &line;
        } else {
            let gap = format!(
                "{}{}",
                self.separator.trim_end(),
                "\n".repeat(self.shape.len() - axis - 1)
            );
            for i in 0..count {
                if dots == Some(i) {
                    text += &format!("{indent}...{gap}");
                }
                text += indent;
                text += &self.text(axis + 1, &deeper, width.saturating_sub(1), next);
                if i + 1 < count {
                    text += &gap;
                }
            }
        }
        format!("[{}]", text.get(indent.len()..).unwrap_or(""))
    }
}

impl<O: Object> NdArray<O> {
    /// The words of the items that are written.
    fn written(&self, layout: &Layout) -> Vec<String> {
        let mut places = vec![0usize];
        for axis in 0..self.ndim() {
            let (shown, _) = layout.shown(axis);
            places = (places.iter())
                .flat_map(|p| shown.iter().map(move |i| p * self.shape()[axis] + i))
                .collect();
        }
        words(self.dtype(), &self.items().pick(&places))
    }

    /// `numpy.array2string(self, separator, prefix)` in lines of `width`.
    fn body(&self, separator: &str, prefix: usize, width: usize) -> String {
        if self.size() == 0 {
            return "[]".to_string();
        }
        let layout = Layout {
            shape: self.shape(),
            separator,
            short: self.size() > settings().threshold,
        };
        let words = self.written(&layout);
        let indent = " ".repeat(prefix + 1);
        // (`_formatArray` starts with the array's own bracket)
        layout.text(0, &indent, width, &mut words.into_iter())
    }

    /// `str(self)`.
    pub fn str(&self) -> String {
        if self.ndim() == 0 {
            return match &*self.items() {
                Buf::Object(v) => v[0].str(),
                items => scalar_text(self.dtype(), items.number(self.dtype(), 0).expect("one")),
            };
        }
        self.body(" ", 0, settings().line)
    }

    /// `repr(self)`; `class` is `array`, or the name of a class of its own.
    pub fn repr(&self, class: &str) -> String {
        let prefix = class.len() + 1;
        let body = self.body(", ", prefix, settings().line - 1);
        let mut extras = vec![];
        if self.size() == 0 && self.shape() != [0] || self.size() > settings().threshold {
            let shape: Vec<String> = self.shape().iter().map(usize::to_string).collect();
            let comma = if shape.len() == 1 { "," } else { "" };
            extras.push(format!("shape=({}{comma})", shape.join(", ")));
        }
        let implied = matches!(
            self.dtype(),
            DType::Bool | DType::Int(64) | DType::Float(64) | DType::Complex(128)
        );
        if !implied || self.size() == 0 {
            extras.push(format!("dtype={}", self.dtype().name()));
        }
        if extras.is_empty() {
            return format!("{class}({body})");
        }
        let text = format!("{class}({body},");
        let extras = format!("{})", extras.join(", "));
        let last = text.rsplit('\n').next().expect("a line").chars().count();
        if last + extras.len() + 1 > settings().line {
            format!("{text}\n{}{extras}", " ".repeat(prefix))
        } else {
            format!("{text} {extras}")
        }
    }
}

/// `str(x)` of one of numpy's floats: like Python's, with the digits that
/// its type needs.
pub fn float_text(t: DType, x: f64) -> String {
    if x.is_nan() {
        return "nan".into();
    }
    if x.is_infinite() {
        return if x > 0.0 { "inf" } else { "-inf" }.into();
    }
    let a = x.abs();
    if a == 0.0 || (1e-4..1e16).contains(&a) {
        let text = shortest(t, x, false);
        return if text.contains('.') {
            text
        } else {
            format!("{text}.0")
        };
    }
    let text = shortest(t, x, true);
    let (mantissa, exponent) = text.split_once('e').expect("an exponent");
    let e: i32 = exponent.parse().expect("an exponent");
    let sign = if e < 0 { '-' } else { '+' };
    format!("{mantissa}e{sign}{:02}", e.abs())
}

/// `str(x)` of one of numpy's numbers.
fn scalar_text(t: DType, x: Scalar) -> String {
    match x {
        Scalar::Bool(b) => if b { "True" } else { "False" }.into(),
        Scalar::Int(n) => n.to_string(),
        Scalar::Float(x) => float_text(t, x),
        Scalar::Complex((re, im)) => {
            // (without the ".0" of a whole number, as Python has it)
            let part = |x: f64| {
                let s = float_text(t.real(), x);
                s.strip_suffix(".0").map(str::to_string).unwrap_or(s)
            };
            if re == 0.0 && !re.is_sign_negative() {
                return format!("{}j", part(im));
            }
            let sign = if im.is_sign_negative() && !im.is_nan() {
                ""
            } else {
                "+"
            };
            format!("({}{sign}{}j)", part(re), part(im))
        }
    }
}

impl DType {
    /// `str(x)` for a number of this type.
    pub fn text(self, x: Scalar) -> String {
        scalar_text(self, x)
    }
}

#[cfg(test)]
mod tests {
    use crate::{Buf, DType, NoObject};

    type A = crate::NdArray<NoObject>;

    #[test]
    fn like_numpy() {
        const NAN: f64 = f64::NAN;
        const INF: f64 = f64::INFINITY;
        for (v, text) in [
            (vec![], "[]"),
            (vec![1.0, 2.5, -10.0], "[  1.    2.5 -10. ]"),
            (vec![0.1 + 0.2, 1.0 / 3.0], "[0.3        0.33333333]"),
            (vec![123456789.0], "[1.23456789e+08]"),
            (vec![1.0, 1000.5], "[1.0000e+00 1.0005e+03]"),
            (vec![1e-5, -2.0, 0.0], "[ 1.e-05 -2.e+00  0.e+00]"),
            (vec![1.5e-300, 1.0], "[1.5e-300 1.0e+000]"),
            (vec![NAN, -INF, 0.25], "[ nan -inf 0.25]"),
            (vec![NAN, INF], "[nan inf]"),
        ] {
            assert_eq!(A::floats(vec![v.len()], v).str(), text);
        }
        let a = A::ints(vec![2, 2, 2], (1..9).collect());
        assert_eq!(a.str(), "[[[1 2]\n  [3 4]]\n\n [[5 6]\n  [7 8]]]");
        assert_eq!(
            a.repr("array"),
            "array([[[1, 2],\n        [3, 4]],\n\n       [[5, 6],\n        [7, 8]]])"
        );
        let z = A::new(
            vec![2],
            crate::COMPLEX128,
            Buf::Complex(vec![(1.0, -2.0), (0.5, 1.0)]),
        );
        assert_eq!(z.repr("array"), "array([1. -2.j, 0.5+1.j])");
        let f = A::floats(vec![2], vec![0.1, 1.0])
            .astype(DType::Float(32))
            .unwrap();
        assert_eq!(f.repr("array"), "array([0.1, 1. ], dtype=float32)");
        assert_eq!(
            A::floats(vec![0, 2], vec![]).repr("array"),
            "array([], shape=(0, 2), dtype=float64)"
        );
        assert_eq!(A::floats(vec![], vec![2.0]).repr("array"), "array(2.)");
    }
}
