//! `format(o, spec)` with Python's format specifications.

use rsympy_num::Int;
use rsympy_num::limit::room;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::type_name;
use crate::parsing::numpy;
use crate::parsing::pyobj::Obj;

use super::methods::text;

/// `[[fill]align][sign][z][#][0][width][grouping][.precision][type]`
struct Spec {
    fill: char,
    align: char,
    sign: Option<char>,
    /// `z`: no sign for what is rounded to 0.
    positive_zero: bool,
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
    /// The parts of `spec` for a type whose values stand at the side `side`
    /// of their field and have the type code `usual` if none is given.
    fn parse(spec: &str, side: char, usual: Option<char>) -> Spec {
        let c: Vec<char> = spec.chars().collect();
        let mut at = 0;
        let is_align = |c: Option<&char>| c.is_some_and(|c| "<>=^".contains(*c));
        let (mut fill, mut align) = (None, None);
        if is_align(c.get(1)) {
            (fill, align, at) = (Some(c[0]), Some(c[1]), 2);
        } else if is_align(c.first()) {
            (align, at) = (Some(c[0]), 1);
        }
        let mut take = |set: &str| {
            let v = c.get(at).copied().filter(|c| set.contains(*c));
            at += usize::from(v.is_some());
            v
        };
        let sign = take("+- ");
        let positive_zero = take("z").is_some();
        let alternate = take("#").is_some();
        // (behind a fill character, 0 belongs to the width)
        if fill.is_none() && take("0").is_some() {
            fill = Some('0');
            if align.is_none() && side == '>' {
                align = Some('=');
            }
        }
        let digits = |at: &mut usize| {
            let start = *at;
            while c.get(*at).is_some_and(char::is_ascii_digit) {
                *at += 1;
            }
            let t: String = c[start..*at].iter().collect();
            let n = t.parse::<i64>().map(|n| n as usize);
            if n.is_err() && !t.is_empty() {
                raise(
                    ErrorKind::ValueError,
                    "Too many decimal digits in format string",
                );
            }
            n.ok()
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
        room(width.max(precision.unwrap_or(0)).saturating_mul(4));
        let kind = c.get(at).copied();
        if at + usize::from(kind.is_some()) != c.len() {
            invalid(spec);
        }
        if let Some(mark) = grouping
            && let Some(k) = kind.or(usual)
            && !("defgEG%F".contains(k) || mark == '_' && "boxX".contains(k))
        {
            raise(
                ErrorKind::ValueError,
                format!("Cannot specify '{mark}' with '{k}'."),
            );
        }
        Spec {
            fill: fill.unwrap_or(' '),
            align: align.unwrap_or(side),
            sign,
            positive_zero,
            alternate,
            width,
            grouping,
            precision,
            kind,
        }
    }

    /// `body` with its sign in front, filled up to the width.
    fn filled(&self, sign: &str, body: &str) -> String {
        let n = sign.chars().count() + body.chars().count();
        let missing = self.width.saturating_sub(n);
        let fill = |n: usize| self.fill.to_string().repeat(n);
        match self.align {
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
            (_, None | Some('-')) => String::new(),
            (_, Some(s)) => s.to_string(),
        }
    }

    /// The digits before a point in groups, with zeros in front if these
    /// fill the field (`others`: how much of it the other characters take).
    fn grouped(&self, digits: &str, size: usize, others: usize) -> String {
        let Some(mark) = self.grouping else {
            return digits.to_string();
        };
        let mut width = match self.align == '=' && self.fill == '0' && !digits.is_empty() {
            true => self.width.saturating_sub(others),
            false => 0,
        };
        // (`_PyUnicode_InsertThousandsGrouping`, from the right)
        let mut groups: Vec<String> = vec![];
        let mut rest = digits;
        while !rest.is_empty() || width > 0 {
            let n = size.min(rest.len().max(width).max(1));
            let (more, group) = rest.split_at(rest.len().saturating_sub(n));
            groups.push(format!("{group:0>n$}"));
            rest = more;
            width = width.saturating_sub(n);
            if !rest.is_empty() || width > 0 {
                width = width.saturating_sub(1);
                if rest.is_empty() && width == 0 {
                    // (a separator is not the first character)
                    groups.push("0".into());
                }
            }
        }
        groups.reverse();
        groups.join(&mark.to_string())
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
    let t = format!("{x:.*e}", p.min(LAST_DIGIT));
    let (m, e) = t.split_once('e').expect("this format has an exponent");
    let zeros = "0".repeat(p.saturating_sub(LAST_DIGIT));
    (m.to_string() + &zeros, e.parse().expect("a number"))
}

/// Behind so many digits after the point a float has only zeros (`2**-1074`
/// is the smallest one). Rust writes no more than 65,535.
const LAST_DIGIT: usize = 1100;

/// `x` with `p` digits after the point.
fn fixed(x: f64, p: usize) -> String {
    let t = format!("{x:.*}", p.min(LAST_DIGIT));
    t + &"0".repeat(p.saturating_sub(LAST_DIGIT))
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
                short(fixed(x, after))
            } else {
                with_exponent(&short(m), e)
            }
        };
        match spec.kind.map(|k| k.to_ascii_lowercase()) {
            Some('f') => fixed(x, p),
            Some('%') => fixed(x * 100.0, p) + "%",
            Some('e') => {
                let (m, e) = scientific(x, p);
                with_exponent(&m, e)
            }
            Some('g' | 'n') => general(p, 0),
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
    let body = match body.find(|c: char| !c.is_ascii_digit()) {
        _ if !spec.alternate || !x.is_finite() => body,
        // (`#` keeps the point)
        Some(at) if body[at..].starts_with('.') => body,
        Some(at) => format!("{}.{}", &body[..at], &body[at..]),
        None => body + ".",
    };
    if upper { body.to_uppercase() } else { body }
}

fn float(spec: &Spec, x: f64) -> String {
    let body = float_body(spec, x.abs());
    let end = body
        .find(|c: char| !c.is_ascii_digit())
        .unwrap_or(body.len());
    let (whole, rest) = body.split_at(end);
    let mantissa = body.split(['e', 'E']).next().unwrap_or_default();
    let is_zero = x.is_finite() && !mantissa.contains(|c| matches!(c, '1'..='9'));
    let negative = x.is_sign_negative() && !x.is_nan() && !(spec.positive_zero && is_zero);
    let sign = spec.sign_of(negative);
    let body = spec.grouped(whole, 3, sign.len() + rest.len()) + rest;
    spec.filled(&sign, &body)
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
        Some('c') => {
            if spec.sign.is_some() || spec.alternate || spec.precision.is_some() {
                raise(
                    ErrorKind::ValueError,
                    "Sign not allowed with integer format specifier 'c'",
                );
            }
            let c = i.as_u32().filter(|n| *n < 0x11_0000).unwrap_or_else(|| {
                raise(ErrorKind::OverflowError, "%c arg not in range(0x110000)")
            });
            let c = char::from_u32(c).unwrap_or_else(|| not_ported("a surrogate"));
            return spec.filled("", &c.to_string());
        }
        Some(k) => unknown(k, "int"),
    };
    if spec.precision.is_some() || spec.positive_zero {
        raise(
            ErrorKind::ValueError,
            "Precision not allowed in integer format specifier",
        );
    }
    let mut digits = match radix {
        10 => i.abs().to_string(),
        _ => i.to_ubig_abs().in_radix(radix).to_string(),
    };
    if spec.kind == Some('X') {
        digits.make_ascii_uppercase();
    }
    let mut sign = spec.sign_of(i.is_negative());
    if spec.alternate && radix != 10 {
        sign.push('0');
        sign.push(spec.kind.expect("not decimal"));
    }
    let size = if radix == 10 { 3 } else { 4 };
    let body = spec.grouped(&digits, size, sign.len());
    spec.filled(&sign, &body)
}

/// `digits*10**-drop`, rounded half to even.
fn rounded(digits: &Int, drop: i64) -> Int {
    let ten = |n: i64| {
        let n = u64::try_from(n).unwrap_or_else(|_| not_ported("a format with so many digits"));
        Int::from(10).pow(n)
    };
    if drop <= 0 {
        return digits * &ten(-drop);
    }
    let unit = ten(drop);
    let (q, r) = digits.div_mod(&unit).expect("not zero");
    let twice = &r + &r;
    let odd = q.py_mod(&Int::from(2)).expect("not zero") == Int::from(1);
    match twice > unit || twice == unit && odd {
        true => &q + &Int::from(1),
        false => q,
    }
}

/// `format(decimal.Decimal(number), spec)`
fn decimal(number: &str, spec: &str) -> String {
    let text = spec;
    let spec = Spec::parse(spec, '>', None);
    let (negative, number) = match number.strip_prefix('-') {
        Some(n) => (true, n),
        None => (false, number),
    };
    // (the context has capitals)
    let kind = spec.kind.unwrap_or('G');
    if !matches!(kind, 'e' | 'E' | 'f' | 'F' | 'g' | 'G' | '%') {
        raise(ErrorKind::ValueError, "invalid format string");
    }
    if spec.positive_zero || spec.alternate || matches!(spec.grouping, Some('_')) {
        not_ported(format!("the format {text:?} of a Float"));
    }
    let (mantissa, e) = number.split_once('e').unwrap_or((number, "0"));
    let (whole, fraction) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    let (Ok(mut digits), Ok(e)) = (
        format!("{whole}{fraction}").parse::<Int>(),
        e.trim_start_matches('+').parse::<i64>(),
    ) else {
        not_ported("the format of a Float that is no number");
    };
    // the value is digits*10**e
    let mut e = e - fraction.len() as i64 + if kind == '%' { 2 } else { 0 };
    let fixed = matches!(kind, 'f' | 'F' | '%');
    let exponential = matches!(kind, 'e' | 'E');
    if let Some(p) = spec.precision {
        let p = p as i64;
        if fixed {
            digits = rounded(&digits, -p - e);
            e = -p;
        } else {
            // (`_round(places)`, which also adds zeros for 'e' only)
            let places = if exponential { p + 1 } else { p.max(1) };
            let mut drop = digits.to_string().len() as i64 - places;
            if drop > 0 {
                digits = rounded(&digits, drop);
                if digits.to_string().len() as i64 > places {
                    digits = rounded(&digits, 1);
                    drop += 1;
                }
                e += drop;
            }
        }
    }
    if digits.is_zero() && e > 0 && fixed {
        e = 0;
    }
    let mut digits = digits.to_string();
    let left = e + digits.len() as i64;
    let point = if fixed || !exponential && e <= 0 && left > -6 {
        left
    } else if exponential && digits == "0" && spec.precision.is_some() {
        1 - spec.precision.unwrap_or(0) as i64
    } else {
        1
    };
    let (whole, mut fraction) = if point < 0 {
        let zeros = "0".repeat(point.unsigned_abs() as usize);
        ("0".to_string(), format!("{zeros}{digits}"))
    } else if point as usize > digits.len() {
        digits += &"0".repeat(point as usize - digits.len());
        (digits, String::new())
    } else {
        let fraction = digits.split_off(point as usize);
        let whole = if digits.is_empty() { "0" } else { &digits };
        (whole.to_string(), fraction)
    };
    if exponential && let Some(p) = spec.precision {
        // (`_round` of a number with fewer digits adds zeros)
        fraction += &"0".repeat(p.saturating_sub(fraction.len()));
    }
    if !fraction.is_empty() {
        fraction.insert(0, '.');
    }
    if left != point || exponential {
        let e = if kind.is_lowercase() { 'e' } else { 'E' };
        fraction += &format!("{e}{:+}", left - point);
    }
    if kind == '%' {
        fraction.push('%');
    }
    let sign = spec.sign_of(negative);
    let others = sign.len() + fraction.len();
    let body = format!("{}{fraction}", spec.grouped(&whole, 3, others));
    spec.filled(&sign, &body)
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
    let unsupported = || {
        raise(
            ErrorKind::TypeError,
            format!(
                "unsupported format string passed to {}.__format__",
                type_name(o)
            ),
        )
    };
    if let Some(x) = numpy::python_value(o) {
        return format(&x, spec);
    }
    match o {
        Obj::Str(s) => {
            let parsed = Spec::parse(spec, '<', Some('s'));
            match parsed.kind {
                None | Some('s') => {}
                Some(k) => unknown(k, "str"),
            }
            if parsed.sign.is_some()
                || parsed.positive_zero
                || parsed.alternate
                || parsed.align == '='
            {
                raise(
                    ErrorKind::ValueError,
                    "Sign not allowed in string format specifier",
                );
            }
            let cut: String = match parsed.precision {
                Some(p) => s.chars().take(p).collect(),
                None => s.to_string(),
            };
            parsed.filled("", &cut)
        }
        Obj::Int(i) => integer(&Spec::parse(spec, '>', Some('d')), i),
        Obj::Bool(b) => {
            let i = Int::from(i64::from(*b));
            integer(&Spec::parse(spec, '>', Some('d')), &i)
        }
        Obj::Float(x) => float(&Spec::parse(spec, '>', None), *x),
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
            unsupported()
        }
        Obj::None
        | Obj::Tuple(_)
        | Obj::List(_)
        | Obj::Dict(_)
        | Obj::Set(_)
        | Obj::FrozenSet(_)
        | Obj::Bytes(_)
        | Obj::PyRange(..)
        | Obj::Slice(_)
        | Obj::Ellipsis
        | Obj::Array(_)
        | Obj::Matrix(_)
        | Obj::Elem(_) => unsupported(),
        o if let Some(x) = numpy::without_dimension(o) => format(&x, spec),
        o if numpy::is_array(o) => unsupported(),
        o if super::classes::plain_format(o) => unsupported(),
        o => not_ported(format!("a format specification for a {}", type_name(o))),
    }
}

/// An int in `text % values`, for one of the types `diuxXo`: `precision` is
/// the least number of digits.
pub(in crate::parsing) fn percent_int(
    i: &Int,
    kind: char,
    flags: &str,
    width: usize,
    precision: usize,
) -> String {
    let radix = match kind {
        'x' | 'X' => 16,
        'o' => 8,
        _ => 10,
    };
    room(width.max(precision));
    let mut digits = match radix {
        10 => i.abs().to_string(),
        _ => i.to_ubig_abs().in_radix(radix).to_string(),
    };
    if kind == 'X' {
        digits.make_ascii_uppercase();
    }
    // (Rust's own formats have no width above 65,535)
    let digits = "0".repeat(precision.saturating_sub(digits.len())) + &digits;
    let mut sign = match i.is_negative() {
        true => "-",
        false if flags.contains('+') => "+",
        false if flags.contains(' ') => " ",
        false => "",
    }
    .to_string();
    if radix != 10 && flags.contains('#') {
        sign.push('0');
        sign.push(kind);
    }
    let width = width.saturating_sub(sign.len());
    let missing = width.saturating_sub(digits.len());
    if flags.contains('-') {
        format!("{sign}{digits}{}", " ".repeat(missing))
    } else if flags.contains('0') {
        format!("{sign}{}{digits}", "0".repeat(missing))
    } else {
        format!("{}{sign}{digits}", " ".repeat(missing))
    }
}
