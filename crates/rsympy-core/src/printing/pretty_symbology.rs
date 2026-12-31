//! `sympy.printing.pretty.pretty_symbology`: the characters the pretty
//! printer draws with, in ASCII or Unicode.
//!
//! SymPy keeps the choice in a global (`pretty_use_unicode`), which
//! `pretty()` sets for the time of the call; here it is [`Symbology`].

use super::conventions::split_super_sub;
use crate::error::{ErrorKind, raise};
use crate::generated_pretty::{
    ANNOTATED_ASCII, ANNOTATED_UNICODE, ATOMS, BOLD, COMBINING, GREEK, GREEK_BOLD, MODIFIERS,
    Modifier, SUB, SUP, XOBJ_ASCII, XOBJ_UNICODE, XSYM,
};

/// What [`Symbology::annotated`] returns for a letter: `ha, hb, hs, he, picture`.
pub(crate) type Annotated = (i64, i64, i64, i64, &'static str);

/// The tables in use: `_use_unicode`.
#[derive(Clone, Copy, Debug)]
pub struct Symbology {
    pub unicode: bool,
}

fn lookup(table: &[(&'static str, &'static str)], key: &str) -> Option<&'static str> {
    table.iter().find(|(k, _)| *k == key).map(|(_, v)| *v)
}

/// `greek_unicode.get(name)`.
pub(crate) fn translate_greek(name: &str) -> Option<&'static str> {
    lookup(GREEK, name)
}

/// `greek_unicode[name]`.
pub(crate) fn greek_unicode(name: &str) -> &'static str {
    lookup(GREEK, name).expect("a Greek letter")
}

/// `line_width(line)`: the characters, without the combining ones.
pub(crate) fn line_width(line: &str) -> usize {
    if line.is_ascii() {
        return line.len();
    }
    // Pictures of large matrices are lines of 10,000s of characters, which are
    // measured again with each column. In loops that the compiler makes into
    // vector instructions: the first bytes of all characters, and whether a
    // byte is there that every one of COMBINING has.
    let mut combining = false;
    let mut width = 0;
    for bytes in line.as_bytes().chunks(128) {
        let is_first = |b: &u8| u8::from(b & 0xc0 != 0x80);
        width += usize::from(bytes.iter().map(is_first).sum::<u8>());
        let may_combine = |b: &u8| matches!(b, 0xcc | 0xcd | 0x83);
        combining |= bytes.iter().fold(false, |c, b| c | may_combine(b));
    }
    if !combining {
        return width;
    }
    line.chars()
        .filter(|&c| {
            let c = c as u32;
            !COMBINING.iter().any(|&(a, b)| (a..=b).contains(&c))
        })
        .count()
}

/// `center_pad(wstring, wtarget)`: the numbers of spaces.
pub(crate) fn center_pad(wstring: usize, wtarget: usize) -> (usize, usize) {
    let Some(wdelta) = wtarget.checked_sub(wstring) else {
        raise(ErrorKind::ValueError, "not enough space for string")
    };
    let wleft = wdelta / 2; // favor left '1 '
    (wleft, wdelta - wleft)
}

/// `center(string, width)`.
pub(crate) fn center(string: &str, width: usize) -> String {
    let (left, right) = center_pad(line_width(string), width);
    let mut out = String::with_capacity(left + string.len() + right);
    out.extend(std::iter::repeat_n(' ', left));
    out.push_str(string);
    out.extend(std::iter::repeat_n(' ', right));
    out
}

/// `center_accent(string, accent)`: the accent behind the middle character.
pub(crate) fn center_accent(string: &str, accent: &str) -> String {
    let midpoint = string.chars().count() / 2 + 1;
    let first: String = string.chars().take(midpoint).collect();
    let second: String = string.chars().skip(midpoint).collect();
    format!("{first}{accent}{second}")
}

/// `is_subscriptable_in_unicode(subscript)`, given what iterating over
/// `subscript` yields.
pub(crate) fn is_subscriptable_in_unicode(subscript: &[String]) -> bool {
    subscript.iter().all(|c| lookup(SUB, c).is_some())
}

/// `translate(s, bold_name)` in `pretty_symbol`.
fn translate(s: &str, bold: bool) -> String {
    if let Some(g) = lookup(if bold { GREEK_BOLD } else { GREEK }, s) {
        return g.to_string();
    }
    let lower = s.to_lowercase();
    let n = s.chars().count();
    for (key, modifier) in MODIFIERS {
        if lower.ends_with(key) && n > key.len() {
            let head: String = s.chars().take(n - key.len()).collect();
            let head = translate(&head, bold);
            return match modifier {
                Modifier::Accent(a) => center_accent(&head, a),
                Modifier::Around(before, after) => format!("{before}{head}{after}"),
            };
        }
    }
    if bold {
        let bold = |c: char| {
            lookup(BOLD, c.encode_utf8(&mut [0; 4]))
                .unwrap_or_else(|| raise(ErrorKind::KeyError, format!("{c:?}")))
        };
        return s.chars().map(bold).collect();
    }
    s.to_string()
}

/// `pretty_list(l, mapping)` in `pretty_symbol`.
fn pretty_list(l: &[String], mapping: &[(&'static str, &'static str)]) -> Option<Vec<String>> {
    l.iter()
        .map(|s| match lookup(mapping, s) {
            Some(p) => Some(p.to_string()),
            // match by separate characters
            None => s
                .chars()
                .map(|c| lookup(mapping, c.encode_utf8(&mut [0; 4])))
                .collect(),
        })
        .collect()
}

impl Symbology {
    /// `xobj(symb, length)`: a spatial object of the given length, as the
    /// pieces it is made of.
    pub(crate) fn pieces(self, symb: &str, length: usize) -> Vec<&'static str> {
        if length == 0 {
            raise(ErrorKind::ValueError, "Length should be greater than 0");
        }
        let table = if self.unicode {
            XOBJ_UNICODE
        } else {
            XOBJ_ASCII
        };
        let Some((_, x)) = table.iter().find(|(k, _)| *k == symb) else {
            raise(ErrorKind::KeyError, format!("'{symb}'"))
        };
        let mut length = length;
        if x.mid.is_some() && length.is_multiple_of(2) {
            // even height, but we have to print it somehow anyway...
            length += 1;
        }
        if length == 1 {
            return vec![x.one];
        }
        let next = (length - 2) / 2;
        let nmid = (length - 2) - next * 2;
        let mut res = vec![x.top];
        res.extend(std::iter::repeat_n(x.ext, next));
        res.extend(std::iter::repeat_n(x.mid.unwrap_or(x.ext), nmid));
        res.extend(std::iter::repeat_n(x.ext, next));
        res.push(x.bot);
        res
    }

    /// `xobj(symb, 1)`.
    pub(crate) fn xobj1(self, symb: &str) -> &'static str {
        self.pieces(symb, 1)[0]
    }

    /// `vobj(symb, height)`.
    pub(crate) fn vobj(self, symb: &str, height: usize) -> String {
        self.pieces(symb, height).join("\n")
    }

    /// `hobj(symb, width)`.
    pub(crate) fn hobj(self, symb: &str, width: usize) -> String {
        self.pieces(symb, width).concat()
    }

    /// `xsym(sym)`.
    pub(crate) fn xsym(self, sym: &str) -> &'static str {
        match XSYM.iter().find(|x| x.0 == sym) {
            Some(x) if self.unicode => x.2,
            Some(x) => x.1,
            None => raise(ErrorKind::KeyError, format!("'{sym}'")),
        }
    }

    /// `pretty_atom(atom_name)` without a default: `None` for `KeyError`.
    pub(crate) fn atom(self, name: &str) -> Option<&'static str> {
        if self.unicode {
            lookup(ATOMS, name)
        } else {
            None
        }
    }

    /// `pretty_atom(atom_name, default)`.
    pub(crate) fn atom_or(self, name: &str, default: &'static str) -> &'static str {
        if self.unicode {
            lookup(ATOMS, name).unwrap_or_else(|| raise(ErrorKind::KeyError, format!("'{name}'")))
        } else {
            default
        }
    }

    /// `pretty_symbol(symb_name, bold_name)`.
    pub fn pretty_symbol(self, symb_name: &str, bold: bool) -> String {
        if !self.unicode {
            return symb_name.to_string();
        }
        let (name, sups, subs) = split_super_sub(symb_name);
        let mut name = translate(&name, bold);

        // Let's prettify sups/subs. If it fails at one of them, pretty
        // sups/subs are not used at all.
        if let Some(pretty_sups) = pretty_list(&sups, SUP)
            && let Some(pretty_subs) = pretty_list(&subs, SUB)
        {
            return format!("{name}{}{}", pretty_sups.join(" "), pretty_subs.join(" "));
        }
        // nice formatting of sups/subs did not work
        let all = |v: &[String], sep: &str| -> String {
            let v: Vec<String> = v.iter().map(|s| translate(s, bold)).collect();
            format!("{sep}{}", v.join(sep))
        };
        if !subs.is_empty() {
            name.push_str(&all(&subs, "_"));
        }
        if !sups.is_empty() {
            name.push_str(&all(&sups, "__"));
        }
        name
    }

    /// `annotated(letter)`: a drawing of `F` or `G`, and where annotations
    /// go on it.
    pub(crate) fn annotated(self, letter: &str) -> Annotated {
        let table = if self.unicode {
            ANNOTATED_UNICODE
        } else {
            ANNOTATED_ASCII
        };
        table.iter().find(|x| x.0 == letter).expect("F or G").1
    }
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// The quick way against the count of characters one by one.
    pub(crate) fn widths_of_lines() {
        for (a, b) in COMBINING {
            for c in (*a..=*b).filter_map(char::from_u32) {
                assert_eq!(line_width(&format!("\u{2502}x{c}")), 2, "{c:?}");
            }
        }
        let long = "\u{2502} x\u{b2} \u{23a1}\u{1d53d}".repeat(70);
        assert_eq!(line_width(&long), 7 * 70);
        assert_eq!(line_width(&format!("{long}\u{307}")), 7 * 70);
    }
}
