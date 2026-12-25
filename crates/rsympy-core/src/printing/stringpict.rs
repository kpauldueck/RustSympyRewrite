//! `sympy.printing.pretty.stringpict`: ASCII pictures, which can be put next
//! to or on top of each other ([`Pict`] is `stringPict` and `prettyForm`).
//!
//! SymPy's methods return `(string, baseline)`, from which the caller makes
//! the next picture; here they return that picture, with the binding of a
//! plain `prettyForm(*...)`. [`Pict::bind`] is its `binding=` keyword.

use super::pretty_symbology::{Symbology, center, line_width};
use crate::error::{ErrorKind, not_ported, raise};
use std::borrow::{Borrow, Cow};

/// `prettyForm.ATOM`, ...: how strongly the parts of a picture belong
/// together. A picture is parenthesized depending on it.
pub(crate) const ATOM: u8 = 0;
/// A function application.
pub(crate) const FUNC: u8 = 1;
/// A division.
pub(crate) const DIV: u8 = 2;
/// A power.
pub(crate) const POW: u8 = 3;
/// A multiplication.
pub(crate) const MUL: u8 = 4;
/// An addition.
pub(crate) const ADD: u8 = 5;
/// A negative number.
pub(crate) const NEG: u8 = 6;
/// An open object, such as a Piecewise.
pub(crate) const OPEN: u8 = 7;

/// `s.splitlines()`.
pub(crate) fn splitlines(s: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let mut start = 0;
    let mut chars = s.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        if !matches!(
            c,
            '\n' | '\r' | '\x0b' | '\x0c' | '\x1c'..='\x1e' | '\u{85}' | '\u{2028}' | '\u{2029}'
        ) {
            continue;
        }
        out.push(&s[start..i]);
        start = i + c.len_utf8();
        if c == '\r' && chars.next_if(|x| x.1 == '\n').is_some() {
            start += 1;
        }
    }
    if start < s.len() {
        out.push(&s[start..]);
    }
    out
}

/// A `prettyForm`.
#[derive(Clone, Debug)]
pub struct Pict {
    /// The text it was made from, unless that is [`Pict::text`].
    pub made_from: Option<String>,
    /// Its lines, all of the same width.
    pub picture: Vec<String>,
    /// The line that lines up with its neighbours'.
    pub baseline: i64,
    pub binding: u8,
    /// `prettyFunc` and `prettyArgs`: the parts of a function application.
    pub func: Option<Box<(Pict, Pict)>>,
}

impl From<&str> for Pict {
    fn from(s: &str) -> Pict {
        Pict::new(s, 0)
    }
}

impl From<String> for Pict {
    fn from(s: String) -> Pict {
        Pict::new(s, 0)
    }
}

impl From<&Pict> for Pict {
    fn from(p: &Pict) -> Pict {
        p.clone()
    }
}

/// A row of pictures and strings, as `stringPict.next(...)` takes it.
macro_rules! row {
    ($($x:expr),* $(,)?) => {
        $crate::printing::stringpict::Pict::next(vec![$($crate::printing::stringpict::Pict::from($x)),*])
    };
}
pub(crate) use row;

impl Pict {
    /// `prettyForm(s, baseline)`. Multiline strings are centered.
    pub fn new(s: impl Into<String>, baseline: i64) -> Pict {
        let s = s.into();
        let lines = splitlines(&s);
        let picture = match lines.iter().map(|l| line_width(l)).max() {
            None => vec![String::new()],
            Some(width) => lines.iter().map(|l| center(l, width)).collect(),
        };
        Pict {
            made_from: Some(s),
            picture,
            baseline,
            binding: ATOM,
            func: None,
        }
    }

    /// `prettyForm("\n".join(picture), baseline)`, for lines of a picture.
    fn of_lines(picture: Vec<String>, baseline: i64) -> Pict {
        let width = picture.last().map_or(0, |l| line_width(l));
        // (splitlines leaves an empty last line out)
        if width == 0 || picture.iter().any(|l| line_width(l) != width) {
            return Pict::new(picture.join("\n"), baseline);
        }
        Pict {
            made_from: None,
            picture,
            baseline,
            binding: ATOM,
            func: None,
        }
    }

    /// The text it was made from.
    pub fn s(&self) -> Cow<'_, str> {
        match &self.made_from {
            Some(s) => Cow::Borrowed(s),
            None => Cow::Owned(self.text()),
        }
    }

    /// This picture with another binding.
    pub(crate) fn bind(mut self, binding: u8) -> Pict {
        self.binding = binding;
        self
    }

    /// This picture with another baseline.
    pub(crate) fn base(mut self, baseline: i64) -> Pict {
        self.baseline = baseline;
        self
    }

    /// `str(self)`.
    pub fn text(&self) -> String {
        self.picture.join("\n")
    }

    pub fn height(&self) -> i64 {
        self.picture.len() as i64
    }

    pub fn width(&self) -> usize {
        line_width(&self.picture[0])
    }

    /// `stringPict.next(*args)`: the pictures next to each other.
    pub(crate) fn next(objects: Vec<impl Borrow<Pict>>) -> Pict {
        let objects: Vec<&Pict> = objects.iter().map(Borrow::borrow).collect();
        let empty = || raise(ErrorKind::ValueError, "max() iterable argument is empty");
        let new_baseline = objects.iter().map(|o| o.baseline).max();
        let new_baseline = new_baseline.unwrap_or_else(empty);
        let below = objects.iter().map(|o| o.height() - o.baseline).max();
        let new_height = new_baseline + below.unwrap_or_else(empty);

        let length = objects.iter().map(|o| o.picture[0].len()).sum();
        let mut lines: Vec<String> = (0..new_height)
            .map(|_| String::with_capacity(length))
            .collect();
        for obj in &objects {
            let blank = " ".repeat(obj.width());
            let above = usize::try_from(new_baseline - obj.baseline).unwrap_or(0);
            for (i, line) in lines.iter_mut().enumerate() {
                let row = i.checked_sub(above).and_then(|i| obj.picture.get(i));
                line.push_str(row.unwrap_or(&blank));
            }
        }
        Pict::of_lines(lines, new_baseline)
    }

    /// `self.right(x)`.
    pub(crate) fn right(&self, x: impl Into<Pict>) -> Pict {
        Pict::next(vec![self, &x.into()])
    }

    /// `self.left(x)`.
    pub(crate) fn left(&self, x: impl Into<Pict>) -> Pict {
        Pict::next(vec![&x.into(), self])
    }

    /// `stringPict.stack(*args)`: the pictures on top of each other,
    /// centered. The baseline is that of the second one.
    pub(crate) fn stack(objects: Vec<impl Borrow<Pict>>) -> Pict {
        let objects: Vec<&Pict> = objects.iter().map(Borrow::borrow).collect();
        let width = objects.iter().map(|o| o.width()).max();
        let width = width
            .unwrap_or_else(|| raise(ErrorKind::ValueError, "max() iterable argument is empty"));
        if objects.len() < 2 {
            raise(ErrorKind::IndexError, "list index out of range");
        }
        let lines: Vec<String> = objects
            .iter()
            .flat_map(|o| &o.picture)
            .map(|line| center(line, width))
            .collect();
        let baseline = objects[0].height() + objects[1].baseline;
        Pict::of_lines(lines, baseline)
    }

    /// `self.below(x)`: `x` under this picture, whose baseline stays.
    pub(crate) fn below(&self, x: impl Into<Pict>) -> Pict {
        Pict::stack(vec![self, &x.into()]).base(self.baseline)
    }

    /// `self.above(x)`: `x` over this picture.
    pub(crate) fn above(&self, x: impl Into<Pict>) -> Pict {
        let p = Pict::stack(vec![&x.into(), self]);
        let lines = splitlines(&p.s()).len() as i64;
        p.base(lines - self.height() + self.baseline)
    }

    /// The numerator over `stringPict.LINE` over the denominator.
    pub(crate) fn over(&self, sym: Symbology, den: &Pict) -> Pict {
        let line = sym.hobj("-", self.width().max(den.width()));
        Pict::stack(vec![self, &line.into(), den])
    }

    /// `self.parens()`.
    pub(crate) fn parens(&self, sym: Symbology) -> Pict {
        self.brackets(sym, "(", ")", false)
    }

    /// `self.parens(left, right, ifascii_nougly)`; `""` for no paren on
    /// that side.
    pub(crate) fn brackets(
        &self,
        sym: Symbology,
        left: &str,
        right: &str,
        ifascii_nougly: bool,
    ) -> Pict {
        // XXX this is a hack -- ascii parens are ugly!
        let (h, b) = if ifascii_nougly && !sym.unicode {
            (1, 0)
        } else {
            (self.picture.len(), self.baseline)
        };
        let side = |s: &str| (!s.is_empty()).then(|| Pict::new(sym.vobj(s, h), b));
        let (left, right) = (side(left), side(right));
        let parts = [left.as_ref(), Some(self), right.as_ref()];
        let res = Pict::next(parts.into_iter().flatten().collect());
        Pict::of_lines(res.picture, res.baseline)
    }

    /// `prettyForm.__add__(*args)`: a pretty addition.
    pub(crate) fn add(sym: Symbology, args: Vec<Pict>) -> Pict {
        let mut result = Vec::new();
        for (i, arg) in args.into_iter().enumerate() {
            // use an existing minus sign if available
            if i > 0 && arg.binding != NEG {
                result.push(Pict::from(" + "));
            }
            // add parentheses for weak binders
            result.push(if arg.binding > NEG {
                arg.parens(sym)
            } else {
                arg
            });
        }
        if result.is_empty() {
            raise(
                ErrorKind::TypeError,
                "prettyForm.__add__() missing 1 required positional argument: 'self'",
            );
        }
        Pict::next(result).bind(ADD)
    }

    /// `self / den`.
    pub(crate) fn div(&self, sym: Symbology, den: &Pict) -> Pict {
        let paren = |p: &Pict| {
            if p.binding == DIV {
                p.parens(sym)
            } else {
                p.clone()
            }
        };
        let mut num = paren(self);
        if self.binding == NEG {
            num = Pict::from(num.right(" ").text());
        }
        num.over(sym, &paren(den)).bind(DIV)
    }

    /// `prettyForm.__mul__(*args)`: a pretty multiplication.
    pub(crate) fn mul(sym: Symbology, args: Vec<Pict>) -> Pict {
        if args.len() == 1 {
            // We aren't actually multiplying... So nothing to do here.
            return args.into_iter().next().expect("one");
        }
        let times = sym.xsym("*");
        // add parens on args that need them
        let mut result: Vec<Pict> = Vec::new();
        for (i, arg) in args.into_iter().enumerate() {
            if i > 0 && arg.picture[0] != "\u{b0}" {
                result.push(Pict::from(times));
            }
            result.push(if arg.binding > MUL && arg.binding != NEG {
                arg.parens(sym)
            } else {
                arg
            });
        }
        let len_res = result.len();
        if len_res == 0 {
            raise(
                ErrorKind::TypeError,
                "prettyForm.__mul__() missing 1 required positional argument: 'self'",
            );
        }
        let out = || -> ! { raise(ErrorKind::IndexError, "list index out of range") };
        for i in 0..len_res - 1 {
            let is = |i: usize, s: &str| result.get(i).unwrap_or_else(|| out()).picture == [s];
            if is(i, "-1") && is(i + 1, times) {
                // substitute -1 by -, like in -1*x -> -x
                result.splice(i..i + 2, [Pict::from("-")]);
            }
        }
        let mut binding = MUL;
        if result[0].picture[0] == "-" {
            // if there is a - sign in front of all
            binding = NEG;
            if result[0].picture.len() == 1 {
                let right = result.get(1).unwrap_or_else(|| out());
                let line = usize::try_from(right.baseline)
                    .ok()
                    .and_then(|b| right.picture.get(b))
                    .unwrap_or_else(|| not_ported("a picture whose baseline is outside it"));
                match line.chars().next() {
                    None => raise(ErrorKind::IndexError, "string index out of range"),
                    Some('-') => result[0] = Pict::from("- "),
                    Some(_) => {}
                }
            }
        }
        Pict::next(result).bind(binding)
    }

    /// `self ** b`.
    pub(crate) fn pow(&self, sym: Symbology, b: &Pict) -> Pict {
        let paren = |p: &Pict| p.parens(sym);
        let mut a = self.clone();
        let mut b = b.clone();
        if b.binding == POW {
            b = paren(&b);
        }
        if a.binding > FUNC {
            a = paren(&a);
        } else if a.binding == FUNC {
            // heuristic for when to use inline power
            if b.height() > 1 {
                a = paren(&a);
            } else {
                //         2
                //  sin  +   + (x)
                let Some(parts) = &a.func else {
                    raise(
                        ErrorKind::AttributeError,
                        "'prettyForm' object has no attribute 'prettyFunc'",
                    )
                };
                let (func, args) = &**parts;
                b.baseline = func.baseline + b.height();
                return func.right(b).right(args);
            }
        }
        //      2    <-- top
        // (x+y)     <-- bot
        let top = b.left(" ".repeat(a.width()));
        let bot = a.right(" ".repeat(b.width()));
        bot.above(top).bind(POW)
    }

    /// `self.render(wrap_line, num_columns)`: the text, in several blocks if
    /// it is wider than the terminal.
    pub(crate) fn render(
        &self,
        sym: Symbology,
        wrap_line: bool,
        num_columns: Option<i64>,
    ) -> String {
        if !wrap_line {
            return self.text();
        }
        // (without a terminal, its width is 0, and so 80)
        let ncols = num_columns.filter(|n| *n > 0).unwrap_or(80);
        let ncols = usize::try_from(ncols).expect("positive");
        if self.width() <= ncols {
            return self.text();
        }

        let (overflow_start, overflow_end) = if sym.unicode {
            ("\u{21aa} ", " \u{21aa}")
        } else {
            ("> ", " >")
        };
        let chunks = |line: &String| -> Vec<String> {
            let mut out = Vec::new();
            let mut prefix = "";
            let mut width = line_width(overflow_end);
            let mut chunk = String::new();
            for c in line.chars() {
                let wx = line_width(c.encode_utf8(&mut [0; 4]));
                // Only flush the screen when the current character
                // overflows. This way, combining marks can be appended even
                // when width == ncols.
                if width + wx > ncols {
                    out.push(format!("{prefix}{chunk}{overflow_end}"));
                    prefix = overflow_start;
                    width = line_width(prefix) + line_width(overflow_end);
                    chunk.clear();
                }
                width += wx;
                chunk.push(c);
            }
            out.push(format!("{prefix}{chunk}"));
            out
        };
        let rows: Vec<Vec<String>> = self.picture.iter().map(chunks).collect();
        let screens = rows.iter().map(Vec::len).min().unwrap_or(0);
        let screens: Vec<String> = (0..screens)
            .map(|i| {
                let lines: Vec<&str> = rows.iter().map(|r| r[i].as_str()).collect();
                lines.join("\n")
            })
            .collect();
        screens.join("\n\n")
    }
}
