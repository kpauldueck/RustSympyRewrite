//! The Python `str` and `float` behaviour `sympy_parser` depends on:
//! `repr(str)`, `repr(float)`, `str.strip()`, `str.isdigit()`,
//! `keyword.iskeyword`. The Unicode tables are generated from Python 3.13
//! (`generated_namespace.rs`).

use super::generated_namespace::{
    DIGIT_RANGES, KEYWORDS, NFKC_UNSAFE_RANGES, NONPRINTABLE_RANGES, SPACE_RANGES,
    XID_CONTINUE_RANGES, XID_START_RANGES,
};

fn in_ranges(table: &[(u32, u32)], c: char) -> bool {
    let c = c as u32;
    table
        .binary_search_by(|&(lo, hi)| {
            if hi < c {
                std::cmp::Ordering::Less
            } else if lo > c {
                std::cmp::Ordering::Greater
            } else {
                std::cmp::Ordering::Equal
            }
        })
        .is_ok()
}

/// `c.isspace()`.
pub fn isspace(c: char) -> bool {
    in_ranges(SPACE_RANGES, c)
}

/// `c.isdigit()` for a one-character string.
pub fn isdigit(c: char) -> bool {
    in_ranges(DIGIT_RANGES, c)
}

/// `c.isprintable()` for a one-character string.
pub fn isprintable(c: char) -> bool {
    !in_ranges(NONPRINTABLE_RANGES, c)
}

/// `_PyUnicode_IsXidStart(c)` (also true for `_`, which identifiers may
/// start with).
pub fn is_xid_start(c: char) -> bool {
    in_ranges(XID_START_RANGES, c)
}

/// `_PyUnicode_IsXidContinue(c)`.
pub fn is_xid_continue(c: char) -> bool {
    in_ranges(XID_CONTINUE_RANGES, c)
}

/// Whether `unicodedata.normalize('NFKC', name)` is `name` for certain:
/// every character is ASCII or one NFKC keeps whatever surrounds it. A
/// false answer means "not known" (this port has no NFKC tables).
pub fn nfkc_unchanged(name: &str) -> bool {
    name.chars()
        .all(|c| c.is_ascii() || !in_ranges(NFKC_UNSAFE_RANGES, c))
}

/// `s.strip()`.
pub fn strip(s: &str) -> &str {
    s.trim_matches(isspace)
}

/// `keyword.iskeyword(s)`.
pub fn iskeyword(s: &str) -> bool {
    KEYWORDS.contains(&s)
}

/// `repr(s)` for a `str` (`unicode_repr`).
pub fn str_repr(s: &str) -> String {
    // Use a single quote unless the string contains one and no double
    // quote.
    let quote = if s.contains('\'') && !s.contains('"') {
        '"'
    } else {
        '\''
    };
    let mut out = String::with_capacity(s.len() + 2);
    out.push(quote);
    for ch in s.chars() {
        let c = ch as u32;
        if ch == quote || ch == '\\' {
            out.push('\\');
            out.push(ch);
        } else if ch == '\t' {
            out.push_str("\\t");
        } else if ch == '\n' {
            out.push_str("\\n");
        } else if ch == '\r' {
            out.push_str("\\r");
        } else if c < 0x20 || c == 0x7f {
            out.push_str(&format!("\\x{c:02x}"));
        } else if c < 0x7f || isprintable(ch) {
            out.push(ch);
        } else if c <= 0xff {
            out.push_str(&format!("\\x{c:02x}"));
        } else if c <= 0xffff {
            out.push_str(&format!("\\u{c:04x}"));
        } else {
            out.push_str(&format!("\\U{c:08x}"));
        }
    }
    out.push(quote);
    out
}

/// The shortest round-tripping digits of a finite, nonzero `|x|` and its
/// decimal point position: `x = 0.d1d2... * 10**decpt`.
fn shortest_digits(x: f64) -> (String, i32) {
    // Rust's `{:e}` prints the shortest representation that round-trips,
    // as David Gay's dtoa mode 0 (Python's `repr`) does.
    let s = format!("{:e}", x.abs());
    let (mant, exp) = s.split_once('e').expect("exponent");
    let exp: i32 = exp.parse().expect("exponent digits");
    let digits: String = mant.chars().filter(|c| *c != '.').collect();
    (digits, exp + 1)
}

/// `repr(x)` for a Python `float` (`float_repr`: `'r'` format with
/// `Py_DTSF_ADD_DOT_0`).
pub fn float_repr(x: f64) -> String {
    if x.is_nan() {
        return "nan".to_string();
    }
    if x.is_infinite() {
        return if x > 0.0 { "inf" } else { "-inf" }.to_string();
    }
    let sign = if x.is_sign_negative() { "-" } else { "" };
    if x == 0.0 {
        return format!("{sign}0.0");
    }
    let (digits, decpt) = shortest_digits(x);
    let n = digits.len() as i32;
    // format_float_short: exponent notation if decpt <= -4 or decpt > 16.
    if decpt <= -4 || decpt > 16 {
        let exp = decpt - 1;
        let mut out = String::from(sign);
        out.push_str(&digits[..1]);
        if n > 1 {
            out.push('.');
            out.push_str(&digits[1..]);
        }
        out.push('e');
        out.push(if exp < 0 { '-' } else { '+' });
        out.push_str(&format!("{:02}", exp.abs()));
        return out;
    }
    let mut out = String::from(sign);
    if decpt <= 0 {
        out.push_str("0.");
        for _ in 0..(-decpt) {
            out.push('0');
        }
        out.push_str(&digits);
    } else if decpt < n {
        out.push_str(&digits[..decpt as usize]);
        out.push('.');
        out.push_str(&digits[decpt as usize..]);
    } else {
        out.push_str(&digits);
        for _ in 0..(decpt - n) {
            out.push('0');
        }
        out.push_str(".0");
    }
    out
}

/// `repr(complex(re, im))`.
pub fn complex_repr(re: f64, im: f64) -> String {
    // complex_repr: 'r' format without the ".0", "j" suffix; the real part
    // is omitted when it is +0.0.
    fn part(x: f64) -> String {
        let r = float_repr(x);
        r.strip_suffix(".0").map(str::to_string).unwrap_or(r)
    }
    if re == 0.0 && re.is_sign_positive() {
        format!("{}j", part(im))
    } else {
        let im_s = part(im);
        let sign = if im_s.starts_with('-') { "" } else { "+" };
        format!("({}{sign}{im_s}j)", part(re))
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    pub(crate) fn floats() {
        assert_eq!(float_repr(1.5), "1.5");
        assert_eq!(float_repr(1e16), "1e+16");
        assert_eq!(float_repr(1e15), "1000000000000000.0");
        assert_eq!(float_repr(0.0001), "0.0001");
        assert_eq!(float_repr(0.00001), "1e-05");
        assert_eq!(float_repr(-0.0), "-0.0");
        assert_eq!(float_repr(0.1 + 0.2), "0.30000000000000004");
        assert_eq!(float_repr(1.5e300), "1.5e+300");
        assert_eq!(float_repr(123.0), "123.0");
    }

    pub(crate) fn strs() {
        assert_eq!(str_repr("x"), "'x'");
        assert_eq!(str_repr("it's"), "\"it's\"");
        assert_eq!(str_repr("a'\""), "'a\\'\"'");
        assert_eq!(str_repr("\u{a0}"), "'\\xa0'");
        assert_eq!(str_repr("\u{3b1}"), "'\u{3b1}'");
    }
}
