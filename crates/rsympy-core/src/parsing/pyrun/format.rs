//! `format(o, spec)` with Python's format specifications.

use std::fmt::Write;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::type_name;
use crate::parsing::pyobj::Obj;

use super::methods::text;

/// `[[fill]align][sign][#][0][width][grouping][.precision][type]`
struct Spec {
    fill: char,
    align: Option<char>,
    sign: char,
    alternate: bool,
    width: usize,
    grouping: Option<char>,
    precision: Option<usize>,
    kind: Option<char>,
}

fn invalid(spec: &str) -> ! {
    raise(
        ErrorKind::ValueError,
        format!("Invalid format specifier '{spec}'"),
    )
}

impl Spec {
    fn parse(spec: &str) -> Spec {
        let c: Vec<char> = spec.chars().collect();
        let mut at = 0;
        let is_align = |c: Option<&char>| c.is_some_and(|c| "<>=^".contains(*c));
        let (mut fill, mut align) = (' ', None);
        if is_align(c.get(1)) {
            (fill, align, at) = (c[0], Some(c[1]), 2);
        } else if is_align(c.first()) {
            (align, at) = (Some(c[0]), 1);
        }
        let mut take = |set: &str| {
            let v = c.get(at).copied().filter(|c| set.contains(*c));
            at += usize::from(v.is_some());
            v
        };
        let sign = take("+- ").unwrap_or('-');
        let alternate = take("#").is_some();
        if take("0").is_some() && align.is_none() {
            (fill, align) = ('0', Some('='));
        }
        let digits = |at: &mut usize| {
            let start = *at;
            while c.get(*at).is_some_and(char::is_ascii_digit) {
                *at += 1;
            }
            let t: String = c[start..*at].iter().collect();
            t.parse::<usize>().ok()
        };
        let width = digits(&mut at).unwrap_or(0);
        let grouping = c.get(at).copied().filter(|c| ",_".contains(*c));
        at += usize::from(grouping.is_some());
        let mut precision = None;
        if c.get(at) == Some(&'.') {
            at += 1;
            precision = Some(digits(&mut at).unwrap_or_else(|| {
                raise(ErrorKind::ValueError, "Format specifier missing precision")
            }));
        }
        let kind = c.get(at).copied();
        if at + usize::from(kind.is_some()) != c.len() {
            invalid(spec);
        }
        Spec {
            fill,
            align,
            sign,
            alternate,
            width,
            grouping,
            precision,
            kind,
        }
    }

    /// `body` with its sign in front, filled up to the width.
    fn filled(&self, sign: &str, body: &str, default: char) -> String {
        let n = sign.chars().count() + body.chars().count();
        let missing = self.width.saturating_sub(n);
        let fill = |n: usize| self.fill.to_string().repeat(n);
        match self.align.unwrap_or(default) {
            '<' => format!("{sign}{body}{}", fill(missing)),
            '^' => format!(
                "{}{sign}{body}{}",
                fill(missing / 2),
                fill(missing - missing / 2)
            ),
            '=' => format!("{sign}{}{body}", fill(missing)),
            _ => format!("{}{sign}{body}", fill(missing)),
        }
    }

    fn sign_of(&self, negative: bool) -> String {
        match (negative, self.sign) {
            (true, _) => "-".into(),
            (_, '-') => String::new(),
            (_, s) => s.to_string(),
        }
    }

    /// The digits before a point in groups.
    fn grouped(&self, digits: &str, size: usize) -> String {
        let Some(mark) = self.grouping else {
            return digits.to_string();
        };
        if self.align == Some('=') && self.fill == '0' {
            not_ported("a format with groups that is filled with zeros");
        }
        let n = digits.len();
        let mut out = String::new();
        for (i, c) in digits.chars().enumerate() {
            if i > 0 && (n - i).is_multiple_of(size) {
                out.push(mark);
            }
            out.push(c);
        }
        out
    }
}

fn unknown(kind: char, of: &str) -> ! {
    raise(
        ErrorKind::ValueError,
        format!("Unknown format code '{kind}' for object of type '{of}'"),
    )
}

/// `mantissa` and exponent of `x` in scientific form with `p` digits after
/// the point.
fn scientific(x: f64, p: usize) -> (String, i32) {
    let t = format!("{x:.p$e}");
    let (m, e) = t.split_once('e').expect("this format has an exponent");
    (m.to_string(), e.parse().expect("a number"))
}

fn with_exponent(m: &str, e: i32) -> String {
    let sign = if e < 0 { '-' } else { '+' };
    format!("{m}e{sign}{:02}", e.abs())
}

/// The text of `x >= 0` for this type.
fn float_body(spec: &Spec, x: f64) -> String {
    let upper = spec.kind.is_some_and(|k| k.is_ascii_uppercase());
    let p = spec.precision.unwrap_or(6);
    let body = if x.is_nan() {
        "nan".to_string()
    } else if x.is_infinite() {
        "inf".to_string()
    } else {
        let general = |p: usize, least: i32| {
            let p = p.max(1);
            let (m, e) = scientific(x, p - 1);
            let short = |t: String| {
                if t.contains('.') && !spec.alternate {
                    t.trim_end_matches('0').trim_end_matches('.').to_string()
                } else {
                    t
                }
            };
            if (-4..p as i32 + least).contains(&e) {
                let after = (p as i32 - 1 - e).max(0) as usize;
                short(format!("{x:.after$}"))
            } else {
                with_exponent(&short(m), e)
            }
        };
        match spec.kind.map(|k| k.to_ascii_lowercase()) {
            Some('f') => format!("{x:.p$}"),
            Some('%') => format!("{:.p$}%", x * 100.0),
            Some('e') => {
                let (m, e) = scientific(x, p);
                with_exponent(&m, e)
            }
            Some('g') => general(p, 0),
            None => match spec.precision {
                // (as str(), or as 'g' with a digit after the point)
                None => text(&Obj::Float(x), "str"),
                Some(p) => {
                    let t = general(p, -1);
                    match t.contains(['.', 'e']) {
                        true => t,
                        false => t + ".0",
                    }
                }
            },
            Some(k) => unknown(k, "float"),
        }
    };
    if upper { body.to_uppercase() } else { body }
}

fn float(spec: &Spec, x: f64) -> String {
    let body = float_body(spec, x.abs());
    let end = body
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(body.len());
    let body = format!("{}{}", spec.grouped(&body[..end], 3), &body[end..]);
    spec.filled(&spec.sign_of(x.is_sign_negative()), &body, '>')
}

fn integer(spec: &Spec, i: &Int) -> String {
    let radix = match spec.kind {
        None | Some('d' | 'n') => 10,
        Some('b') => 2,
        Some('o') => 8,
        Some('x' | 'X') => 16,
        Some('e' | 'E' | 'f' | 'F' | 'g' | 'G' | '%') => {
            let x = i.to_f64().filter(|x| x.is_finite()).unwrap_or_else(|| {
                raise(
                    ErrorKind::OverflowError,
                    "int too large to convert to float",
                )
            });
            return float(spec, x);
        }
        Some('c') => not_ported("the format of an int as a character"),
        Some(k) => unknown(k, "int"),
    };
    if spec.precision.is_some() {
        raise(
            ErrorKind::ValueError,
            "Precision not allowed in integer format specifier",
        );
    }
    let mut digits = i.abs().to_string();
    if radix != 10 {
        let n: u128 = digits
            .parse()
            .unwrap_or_else(|_| not_ported("the format of so large an int"));
        digits.clear();
        let _ = match radix {
            2 => write!(digits, "{n:b}"),
            8 => write!(digits, "{n:o}"),
            _ if spec.kind == Some('X') => write!(digits, "{n:X}"),
            _ => write!(digits, "{n:x}"),
        };
    }
    let mut sign = spec.sign_of(i.is_negative());
    if spec.alternate && radix != 10 {
        sign.push('0');
        sign.push(spec.kind.expect("not decimal"));
    }
    let body = spec.grouped(&digits, if radix == 10 { 3 } else { 4 });
    spec.filled(&sign, &body, '>')
}

/// `format(decimal.Decimal(number), spec)`
fn decimal(number: &str, spec: &str) -> String {
    let spec = Spec::parse(spec);
    let (negative, number) = match number.strip_prefix('-') {
        Some(n) => (true, n),
        None => (false, number),
    };
    let (Some('f' | 'F'), Some(places)) = (spec.kind, spec.precision) else {
        not_ported("this format of a Float");
    };
    let (mantissa, e) = number.split_once('e').unwrap_or((number, "0"));
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let (Ok(digits), Ok(e)) = (
        format!("{whole}{fraction}").parse::<Int>(),
        e.trim_start_matches('+').parse::<i64>(),
    ) else {
        not_ported("the format of a Float that is no number");
    };
    // (rounded half to even)
    let e = e - fraction.len() as i64 + places as i64;
    let ten = |n: i64| {
        let n = u64::try_from(n).unwrap_or_else(|_| not_ported("a format with so many digits"));
        Int::from(10).pow(n)
    };
    let rounded = if e >= 0 {
        &digits * &ten(e)
    } else {
        let unit = ten(-e);
        let (q, r) = digits.div_mod(&unit).expect("not zero");
        let twice = &r + &r;
        let odd = q.py_mod(&Int::from(2)).expect("not zero") == Int::from(1);
        match twice > unit || twice == unit && odd {
            true => &q + &Int::from(1),
            false => q,
        }
    };
    let digits = format!("{:0>w$}", rounded.to_string(), w = places + 1);
    let (whole, fraction) = digits.split_at(digits.len() - places);
    let point = if places > 0 { "." } else { "" };
    let body = format!("{}{point}{fraction}", spec.grouped(whole, 3));
    spec.filled(&spec.sign_of(negative), &body, '>')
}

/// `\+?\d*\.(\d+)f`, matched at the start: the digits after the point.
fn places(spec: &str) -> Option<i64> {
    let t = spec.strip_prefix('+').unwrap_or(spec);
    let t = t.trim_start_matches(|c: char| c.is_ascii_digit());
    let t = t.strip_prefix('.')?;
    let end = t.find(|c: char| !c.is_ascii_digit())?;
    t[end..].starts_with('f').then_some(())?;
    t[..end].parse().ok()
}

/// `format(o, spec)`, where `spec` is not empty.
pub(in crate::parsing) fn format(o: &Obj, spec: &str) -> String {
    match o {
        Obj::Str(s) => {
            let parsed = Spec::parse(spec);
            match parsed.kind {
                None | Some('s') => {}
                Some(k) => unknown(k, "str"),
            }
            let cut: String = match parsed.precision {
                Some(p) => s.chars().take(p).collect(),
                None => s.to_string(),
            };
            parsed.filled("", &cut, '<')
        }
        Obj::Int(i) => integer(&Spec::parse(spec), i),
        Obj::Float(x) => float(&Spec::parse(spec), *x),
        // Float.__format__: format(decimal.Decimal(str(self)), spec)
        Obj::Expr(e) if e.is_Float() => decimal(&e.to_string(), spec),
        // Expr.__format__
        Obj::Expr(e) => {
            if e.is_number()
                && let Some(places) = places(spec)
            {
                let digits = vec![Obj::Int(Int::from(places))];
                match dispatch::method(o, "round", digits, vec![]) {
                    Obj::Expr(r) if r.is_Integer() => {
                        let int = dispatch::object("builtins.int", true);
                        return format(&dispatch::call(&int, vec![Obj::Expr(r)], vec![]), spec);
                    }
                    Obj::Expr(r) if r.is_Float() => return decimal(&r.to_string(), spec),
                    _ => {}
                }
            }
            raise(
                ErrorKind::TypeError,
                format!(
                    "unsupported format string passed to {}.__format__",
                    type_name(o)
                ),
            )
        }
        Obj::None | Obj::Tuple(_) | Obj::List(_) | Obj::Dict(_) | Obj::Set(_) => raise(
            ErrorKind::TypeError,
            format!(
                "unsupported format string passed to {}.__format__",
                type_name(o)
            ),
        ),
        o => not_ported(format!("a format specification for a {}", type_name(o))),
    }
}

/// One value of `text % values` for a conversion with flags, a width and a
/// precision (`flags`), such as the `3.1` and the `g` of `%3.1g`.
pub(in crate::parsing) fn converted(flags: &str, kind: &str, o: &Obj) -> String {
    let rest = flags.trim_start_matches(['-', '+', ' ', '0', '#']);
    let has = |c| flags[..flags.len() - rest.len()].contains(c);
    let (width, precision) = rest
        .split_once('.')
        .map_or((rest, None), |(w, p)| (w, Some(p)));
    let number = |t: &str| match t {
        "" => 0,
        t => t
            .parse::<usize>()
            .unwrap_or_else(|_| not_ported("a width that is an argument")),
    };
    let width = number(width);
    let precision = precision.map(number);
    let type_error = || -> ! {
        raise(
            ErrorKind::TypeError,
            format!(
                "%{kind} format: a real number is required, not {}",
                type_name(o)
            ),
        )
    };
    let float_of = |o: &Obj| match o {
        Obj::Float(x) => *x,
        Obj::Str(_) | Obj::None | Obj::List(_) | Obj::Dict(_) => type_error(),
        o => match dispatch::call(
            &dispatch::object("builtins.float", true),
            vec![o.clone()],
            vec![],
        ) {
            Obj::Float(x) => x,
            _ => type_error(),
        },
    };
    let align = if has('-') {
        "<"
    } else if has('0') && !matches!(kind, "s" | "r") {
        "0="
    } else {
        ">"
    };
    let sign = if has('+') {
        "+"
    } else if has(' ') {
        " "
    } else {
        ""
    };
    let cut = |t: String| match precision {
        Some(p) => t.chars().take(p).collect(),
        None => t,
    };
    let alternate = if has('#') { "#" } else { "" };
    match kind {
        "s" | "r" => {
            let t = cut(text(o, if kind == "s" { "str" } else { "repr" }));
            format(&Obj::str(&t), &format!("{align}{width}"))
        }
        "e" | "f" | "g" | "E" | "F" | "G" => {
            let p = precision.unwrap_or(6);
            let spec = format!("{align}{sign}{alternate}{width}.{p}{kind}");
            format(&Obj::Float(float_of(o)), &spec)
        }
        "d" | "i" | "x" | "X" | "o" if precision.is_none() => {
            let i = match o {
                Obj::Int(i) => Obj::Int(i.clone()),
                Obj::Bool(b) => Obj::Int(i64::from(*b).into()),
                _ => not_ported("this value with a width in a format"),
            };
            let kind = if kind == "i" { "d" } else { kind };
            format(&i, &format!("{align}{sign}{alternate}{width}{kind}"))
        }
        _ => not_ported("this conversion in a format"),
    }
}
