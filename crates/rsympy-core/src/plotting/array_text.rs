//! `str(a)` of a numpy array, with numpy's own settings: 8 digits, lines of
//! 75 characters and three items from each end of more than 1000.

use super::array::{Data, NdArray};
use crate::error::not_ported;

const PRECISION: usize = 8;
const LINE: usize = 75;
const THRESHOLD: usize = 1000;
const EDGE: usize = 3;

impl NdArray {
    /// `str(self)` for one dimension.
    pub(crate) fn text(&self) -> String {
        if self.shape.len() != 1 {
            not_ported("str() of an array of several dimensions");
        }
        let n = self.len();
        let short = n > THRESHOLD;
        let shown: Vec<usize> = match short {
            true => (0..EDGE).chain(n - EDGE..n).collect(),
            false => (0..n).collect(),
        };
        let words = match &self.data {
            Data::F(v) => floats(&shown.iter().map(|i| v[*i]).collect::<Vec<_>>()),
            Data::I(v) => {
                let words: Vec<String> = shown.iter().map(|i| v[*i].to_string()).collect();
                let width = words.iter().map(String::len).max().unwrap_or(0);
                words.iter().map(|w| format!("{w:>width$}")).collect()
            }
            _ => not_ported(format!("str() of an array of {}", self.dtype())),
        };
        let mut words: Vec<String> = words;
        if short {
            words.insert(EDGE, "...".to_string());
        }
        // _formatArray
        let (mut text, mut line) = (String::new(), " ".to_string());
        let last = words.len().saturating_sub(1);
        for (i, word) in words.iter().enumerate() {
            // (the last word leaves room for the bracket)
            if line.len() + word.len() > LINE - 1 && line.len() > 1 {
                text += line.trim_end();
                text.push('\n');
                line = " ".to_string();
            }
            line += word;
            if i < last {
                line.push(' ');
            }
        }
        text += &line;
        format!("[{}]", &text[1..])
    }
}

/// `x` with at most [`PRECISION`] decimals, no more than tell it from other
/// floats: the digits before and after the point.
fn positional(x: f64) -> (String, String) {
    let shortest = format!("{x}");
    let text = match shortest.split_once('.') {
        Some((_, after)) if after.len() > PRECISION => format!("{x:.PRECISION$}"),
        _ => shortest,
    };
    split(&text)
}

/// The same for the mantissa of `x`, with the exponent.
fn scientific(x: f64) -> (String, String, i32) {
    let shortest = format!("{x:e}");
    let digits = |s: &str| s.split_once('.').map_or(0, |(_, after)| after.len());
    let read = |s: &str| {
        let (mantissa, exponent) = s.split_once('e').expect("an exponent");
        let exponent = exponent.parse::<i32>().expect("an exponent");
        (mantissa.to_string(), exponent)
    };
    let (mut mantissa, mut exponent) = read(&shortest);
    if digits(&mantissa) > PRECISION {
        (mantissa, exponent) = read(&format!("{x:.PRECISION$e}"));
    }
    let (before, after) = split(&mantissa);
    (before, after, exponent)
}

fn split(text: &str) -> (String, String) {
    let (before, after) = text.split_once('.').unwrap_or((text, ""));
    (before.to_string(), after.trim_end_matches('0').to_string())
}

/// `FloatingFormat`: the texts of the floats, all of the same length.
fn floats(v: &[f64]) -> Vec<String> {
    let finite: Vec<f64> = v.iter().copied().filter(|x| x.is_finite()).collect();
    let sizes = || finite.iter().map(|x| x.abs()).filter(|x| *x != 0.0);
    let (largest, smallest) = (
        sizes().fold(0.0, f64::max),
        sizes().fold(f64::INFINITY, f64::min),
    );
    let exponents =
        largest != 0.0 && (largest >= 1e8 || smallest < 1e-4 || largest / smallest > 1000.0);
    let longest = |texts: &mut dyn Iterator<Item = usize>| texts.max().unwrap_or(0);
    let words: Vec<(String, String)> = if exponents {
        let parts: Vec<_> = finite.iter().map(|x| scientific(*x)).collect();
        let digits = longest(&mut parts.iter().map(|p| p.1.len()));
        let size = longest(&mut parts.iter().map(|p| p.2.abs().to_string().len())).max(2);
        (parts.into_iter())
            .map(|(before, after, e)| {
                let sign = if e < 0 { '-' } else { '+' };
                let e = e.abs();
                (before, format!("{after:0<digits$}e{sign}{e:0>size$}"))
            })
            .collect()
    } else {
        finite.iter().map(|x| positional(*x)).collect()
    };
    let mut left = longest(&mut words.iter().map(|w| w.0.len()));
    let right = longest(&mut words.iter().map(|w| w.1.len()));
    for x in v.iter().filter(|x| !x.is_finite()) {
        let size = if *x == f64::NEG_INFINITY { 4 } else { 3 };
        left = left.max(size - (right + 1).min(size));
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
            format!("{text:>width$}")
        })
        .collect()
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::NdArray;

    pub(crate) fn like_numpy() {
        const NAN: f64 = f64::NAN;
        const INF: f64 = f64::INFINITY;
        for (a, text) in [
            (vec![], "[]"),
            (vec![1.0, 2.5, -10.0], "[  1.    2.5 -10. ]"),
            (vec![0.1 + 0.2, 1.0 / 3.0], "[0.3        0.33333333]"),
            (vec![12345678.5], "[12345678.5]"),
            (vec![123456789.0], "[1.23456789e+08]"),
            (vec![1.0, 1000.5], "[1.0000e+00 1.0005e+03]"),
            (vec![0.001953125, 1.0], "[0.00195312 1.        ]"),
            (vec![1e-5, -2.0, 0.0], "[ 1.e-05 -2.e+00  0.e+00]"),
            (vec![1.5e-300, 1.0], "[1.5e-300 1.0e+000]"),
            (vec![NAN, -INF, 0.25], "[ nan -inf 0.25]"),
            (vec![NAN, INF], "[nan inf]"),
        ] {
            assert_eq!(NdArray::floats(a).text(), text);
        }
        // (long ones, and ones that need several lines)
        let steps = |n: i32| NdArray::floats((0..n).map(|i| f64::from(i) / 8.0).collect());
        assert_eq!(
            steps(1001).text(),
            "[  0.      0.125   0.25  ... 124.75  124.875 125.   ]"
        );
        assert_eq!(
            steps(14).text(),
            "[0.    0.125 0.25  0.375 0.5   0.625 0.75  0.875 1.    1.125 1.25  1.375\n \
             1.5   1.625]"
        );
    }
}
