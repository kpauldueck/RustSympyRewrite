//! The ciphers on text, from shift to bifid, and Morse code.
//!
//! SymPy takes a message, a key or an alphabet as a string or as a list of
//! strings, which it joins; [`Text`] is either.

use rsympy_num::HashMap;
use rsympy_num::InOrder;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::generated_crypto::{BIFID10, MORSE_CHAR, UPPERCASE};
use crate::matrices::{Mat, MatClass};
use crate::py::PyDict;
use crate::symbol::symbol;

/// A string, or a list of strings: what `''.join` makes of it, and
/// whether it is false (`''` or `[]`; `['']` is true).
#[derive(Clone, Debug)]
pub struct Text {
    pub joined: String,
    pub given: bool,
}

impl From<&str> for Text {
    fn from(s: &str) -> Text {
        Text {
            joined: s.to_string(),
            given: !s.is_empty(),
        }
    }
}

/// `str.isspace` of one character.
fn is_space(c: char) -> bool {
    c.is_whitespace() || ('\x1c'..='\x1f').contains(&c)
}

/// `s.split()`.
fn split(s: &str) -> impl Iterator<Item = &str> {
    s.split(is_space).filter(|w| !w.is_empty())
}

fn value_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg)
}

/// `list(uniq(s))` for the characters of a string.
fn uniq(s: &str) -> Vec<char> {
    let mut seen = vec![];
    for c in s.chars() {
        if !seen.contains(&c) {
            seen.push(c);
        }
    }
    seen
}

/// The sorted characters of `s` that `keep` holds for, each once.
fn sorted_where(s: &str, keep: impl Fn(char) -> bool) -> String {
    let mut v: Vec<char> = uniq(s).into_iter().filter(|c| keep(*c)).collect();
    v.sort_unstable();
    v.into_iter().collect()
}

/// `translate(s, old, new, delete)` from `sympy.utilities.misc`, for
/// strings.
pub fn translate(s: &str, old: &str, new: &str, delete: &str) -> String {
    if old.chars().count() != new.chars().count() {
        value_error("oldchars and newchars have different lengths");
    }
    let map: HashMap<char, char> = old.chars().zip(new.chars()).collect();
    s.chars()
        .filter(|c| !delete.contains(*c))
        .map(|c| *map.get(&c).unwrap_or(&c))
        .collect()
}

/// `AZ(s)` for a string.
pub fn az(s: &str) -> String {
    if s.is_empty() {
        return UPPERCASE.to_string();
    }
    letters(s)
}

/// `check_and_join(s.upper().split(), uppercase, filter=True)`.
pub fn letters(s: &str) -> String {
    let upper = s.to_uppercase();
    upper.chars().filter(|c| UPPERCASE.contains(*c)).collect()
}

/// `padded_key(key, symbols)`.
pub fn padded_key(key: &str, symbols: &str) -> String {
    let syms = uniq(symbols);
    if syms.len() != symbols.chars().count() {
        let extra = sorted_where(symbols, |c| symbols.matches(c).count() > 1);
        value_error(format!("duplicate characters in symbols: {extra}"));
    }
    let extra = sorted_where(key, |c| !syms.contains(&c));
    if !extra.is_empty() {
        value_error(format!("characters in key but not symbols: {extra}"));
    }
    let key0 = uniq(key);
    let rest = syms.into_iter().filter(|c| !key0.contains(c));
    key0.iter().copied().chain(rest).collect()
}

/// `check_and_join(phrase, symbols, filter)`.
pub fn check_and_join(phrase: &str, symbols: Option<&str>, filter: bool) -> String {
    let Some(symbols) = symbols else {
        return phrase.to_string();
    };
    let missing = sorted_where(phrase, |c| !symbols.contains(c));
    if !missing.is_empty() && !filter {
        value_error(format!(
            "characters in phrase but not symbols: \"{missing}\""
        ));
    }
    phrase.chars().filter(|c| !missing.contains(*c)).collect()
}

/// `_prep(msg, key, alp, default)`: `(msg, key, alp)`.
fn prep(
    msg: &Text,
    key: &Text,
    alp: Option<&Text>,
    default: Option<&str>,
) -> (String, String, String) {
    let az = |t: &Text| {
        if t.given {
            letters(&t.joined)
        } else {
            UPPERCASE.to_string()
        }
    };
    let (msg, key, alp) = match (alp.filter(|a| a.given), default) {
        (Some(alp), _) => (msg.joined.clone(), key.joined.clone(), alp.joined.clone()),
        (None, Some(default)) => (msg.joined.clone(), key.joined.clone(), default.to_string()),
        (None, None) => (az(msg), az(key), az(&Text::from(""))),
    };
    let key = check_and_join(&key, Some(&alp), true);
    let msg = check_and_join(&msg, Some(&alp), true);
    (msg, key, alp)
}

fn md(a: &Int, n: usize) -> usize {
    match a.py_mod(&Int::from(n)) {
        Ok(r) => r.as_usize().expect("less than n"),
        Err(_) => raise(ErrorKind::ZeroDivisionError, "integer modulo by zero"),
    }
}

/// `encipher_shift(msg, key, symbols)`; deciphering negates the key.
pub fn encipher_shift(msg: &Text, key: &Int, symbols: Option<&Text>) -> String {
    let (msg, _, a) = prep(msg, &Text::from(""), symbols, None);
    let a: Vec<char> = a.chars().collect();
    let shift = a.len() - md(key, a.len());
    let key: String = a[shift..].iter().chain(&a[..shift]).collect();
    translate(&msg, &key, &a.iter().collect::<String>(), "")
}

/// `encipher_affine(msg, (a, b), symbols, _inverse)`.
pub fn encipher_affine(
    msg: &Text,
    (a, b): (&Int, &Int),
    symbols: Option<&Text>,
    inverse: bool,
) -> String {
    let (msg, _, alphabet) = prep(msg, &Text::from(""), symbols, None);
    let chars: Vec<char> = alphabet.chars().collect();
    let n = Int::from(chars.len());
    if n.is_zero() {
        not_ported("an affine cipher without an alphabet");
    }
    if !a.gcd(&n).is_one() {
        raise(ErrorKind::AssertionError, "gcd(a, N) == 1");
    }
    let (a, b) = if inverse {
        let c = rsympy_ntheory::invert(a, &n).expect("a and N are coprime");
        let d = &-b * &c;
        (c, d)
    } else {
        (a.clone(), b.clone())
    };
    let image: String = (0..chars.len())
        .map(|i| chars[md(&(&(&a * &Int::from(i)) + &b), chars.len())])
        .collect();
    translate(&msg, &alphabet, &image, "")
}

/// `{c: i for i, c in enumerate(A)}`.
fn positions(a: &[char]) -> HashMap<char, usize> {
    a.iter().enumerate().map(|(i, c)| (*c, i)).collect()
}

/// `encipher_vigenere(msg, key, symbols)`, or `decipher_vigenere`.
pub fn vigenere(msg: &Text, key: &Text, symbols: Option<&Text>, decipher: bool) -> String {
    let (msg, key, a) = prep(msg, key, symbols, None);
    let a: Vec<char> = a.chars().collect();
    let map = positions(&a);
    let key: Vec<usize> = key.chars().map(|c| map[&c]).collect();
    // (they differ when the alphabet repeats a character)
    let n = if decipher { a.len() } else { map.len() };
    if key.is_empty() && !msg.is_empty() {
        raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
    }
    msg.chars()
        .enumerate()
        .map(|(i, c)| {
            let k = key[i % key.len()];
            let k = if decipher { n - k } else { k };
            a[(map[&c] + k) % n]
        })
        .collect()
}

/// `encipher_hill(msg, key, symbols, pad)`, or `decipher_hill`, which has no
/// `pad`.
pub fn hill(msg: &Text, key: &Mat, symbols: Option<&Text>, pad: Option<&str>) -> String {
    if !key.is_square() {
        raise(ErrorKind::AssertionError, "key.is_square");
    }
    if pad.is_some_and(|p| p.chars().count() != 1) {
        raise(ErrorKind::AssertionError, "len(pad) == 1");
    }
    let (msg, pad_char, a) = prep(msg, &Text::from(pad.unwrap_or("")), symbols, None);
    let a: Vec<char> = a.chars().collect();
    let map = positions(&a);
    let mut p: Vec<usize> = msg.chars().map(|c| map[&c]).collect();
    let k = key.cols();
    if k == 0 {
        raise(
            ErrorKind::ZeroDivisionError,
            "integer division or modulo by zero",
        );
    }
    let r = p.len() % k;
    if r > 0 {
        let fill = match (pad, pad_char.chars().next()) {
            (None, _) => 0,
            (Some(_), Some(c)) => map[&c],
            (Some(_), None) => raise(ErrorKind::KeyError, "the pad is not in the alphabet"),
        };
        p.resize(p.len() + k - r, fill);
    }
    let key = if pad.is_none() {
        if !key.is_square() {
            raise(ErrorKind::NonSquareMatrixError, "");
        }
        crate::matrices::domains::inv_mod(key, &Int::from(a.len()))
    } else {
        key.clone()
    };
    let entries: Vec<Int> = (key.flat().iter())
        .map(|e| match e.as_int() {
            Some(i) => i.clone(),
            None => not_ported("a Hill cipher with a key that is not of integers"),
        })
        .collect();
    let mut out = String::new();
    for column in p.chunks(k) {
        for row in entries.chunks(k) {
            let products = row.iter().zip(column).map(|(x, y)| x * &Int::from(*y));
            out.push(a[md(&products.sum(), a.len())]);
        }
    }
    out
}

/// The square root of the alphabet's length.
pub fn square_side(a: &str) -> usize {
    let len = a.chars().count();
    let n = len.isqrt();
    if n * n != len {
        value_error(format!(
            "Length of alphabet ({len}) is not a square number."
        ));
    }
    n
}

/// `encipher_bifid(msg, key, symbols)`, or `decipher_bifid`.
pub fn bifid(msg: &Text, key: &Text, symbols: Option<&Text>, decipher: bool) -> String {
    let (msg, filtered, a) = prep(msg, key, symbols, Some(BIFID10));
    // (decipher_bifid takes the key as it came)
    let key = if decipher { &key.joined } else { &filtered };
    let mut long_key = uniq(key);
    if long_key.is_empty() {
        long_key = a.chars().collect();
    }
    let n = square_side(&a);
    if long_key.len() < n * n {
        let rest: Vec<char> = a.chars().filter(|c| !long_key.contains(c)).collect();
        long_key.extend(rest);
    }
    let missing = |what: String| -> ! { raise(ErrorKind::KeyError, what) };
    let row_col: HashMap<char, (usize, usize)> = long_key
        .iter()
        .enumerate()
        .map(|(i, c)| (*c, (i / n, i % n)))
        .collect();
    let back: HashMap<(usize, usize), char> = row_col.iter().map(|(c, i)| (*i, *c)).collect();
    let places: Vec<(usize, usize)> = msg
        .chars()
        .map(|c| *row_col.get(&c).unwrap_or_else(|| missing(c.to_string())))
        .collect();
    let pairs: Vec<(usize, usize)> = if decipher {
        let rc: Vec<usize> = places.iter().flat_map(|(r, c)| [*r, *c]).collect();
        let (first, second) = rc.split_at(places.len());
        first.iter().copied().zip(second.iter().copied()).collect()
    } else {
        if places.is_empty() {
            value_error("not enough values to unpack (expected 2, got 0)");
        }
        let rows = places.iter().map(|(r, _)| *r);
        let rc: Vec<usize> = rows.chain(places.iter().map(|(_, c)| *c)).collect();
        rc.chunks(2).map(|p| (p[0], p[1])).collect()
    };
    pairs
        .iter()
        .map(|p| *back.get(p).unwrap_or_else(|| missing(format!("{p:?}"))))
        .collect()
}

/// The alphabet of `encipher_bifid5(msg, key)` and the like for a key:
/// `padded_key(key, alphabet)` after `_prep(..., key.upper(), None, alphabet)`.
fn bifid_key(key: &str, alphabet: &str) -> String {
    let key = check_and_join(&key.to_uppercase(), Some(alphabet), true);
    padded_key(&key, alphabet)
}

/// `encipher_bifid5(msg, key)`, `encipher_bifid6`, and the decipher ones,
/// with `alphabet` `bifid5` or `bifid6`.
pub fn bifid_with_alphabet(msg: &str, key: &str, alphabet: &str, decipher: bool) -> String {
    let msg = check_and_join(&msg.to_uppercase(), Some(alphabet), true);
    let square = bifid_key(key, alphabet);
    bifid(
        &Text::from(msg.as_str()),
        &Text::from(""),
        Some(&Text::from(square.as_str())),
        decipher,
    )
}

/// The rows of `bifid5_square(key)` and `bifid6_square(key)`, joined.
pub fn bifid_square_key(key: &str, alphabet: &str) -> String {
    if key.is_empty() {
        alphabet.to_string()
    } else {
        bifid_key(key, alphabet)
    }
}

/// `bifid_square(key)`.
pub fn bifid_square(key: &str) -> Mat {
    let a = uniq(key);
    let n = square_side(&a.iter().collect::<String>());
    Mat::from_fn(MatClass::Dense, n, n, |i, j| {
        symbol(&a[n * i + j].to_string())
    })
}

/// `cycle_list(k, n)`.
pub fn cycle_list(k: &Int, n: &Int) -> Vec<Int> {
    let Ok(k) = k.py_mod(n) else {
        raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
    };
    let Some(n) = n.as_i64().filter(|n| *n < 1 << 24) else {
        not_ported("cycle_list with this n");
    };
    let k = k.as_i64().expect("smaller than n");
    (k..n).chain(0..k).map(Int::from).collect()
}

/// The rail of each of `len` characters: `next(p)` of
/// `p = cycle(r + r[-2:0:-1])`.
fn rails_of(len: usize, rails: &Int) -> Vec<usize> {
    if len == 0 {
        return vec![];
    }
    if !rails.is_positive() {
        not_ported("a rail fence without rails (StopIteration)");
    }
    // (rails after the last character change nothing)
    let rails = rails.as_usize().map_or(len, |r| r.min(len));
    let period = if rails == 1 { 1 } else { 2 * (rails - 1) };
    (0..len)
        .map(|i| {
            let i = i % period;
            if i < rails { i } else { period - i }
        })
        .collect()
}

/// `sorted(range(len), key=lambda i: next(p))`.
fn rail_order(len: usize, rails: &Int) -> Vec<usize> {
    let rail = rails_of(len, rails);
    let mut idx: Vec<usize> = (0..len).collect();
    idx.in_order_by_key(|i| rail[*i]);
    idx
}

/// `encipher_railfence(message, rails)`.
pub fn encipher_railfence(message: &str, rails: &Int) -> String {
    let m: Vec<char> = message.chars().collect();
    rail_order(m.len(), rails).iter().map(|i| m[*i]).collect()
}

/// `decipher_railfence(ciphertext, rails)`.
pub fn decipher_railfence(ciphertext: &str, rails: &Int) -> String {
    let m: Vec<char> = ciphertext.chars().collect();
    let mut res = vec![' '; m.len()];
    for (i, c) in rail_order(m.len(), rails).into_iter().zip(m) {
        res[i] = c;
    }
    res.into_iter().collect()
}

/// `morse_char`.
pub fn morse_char() -> PyDict<String, String> {
    let pair = |(k, v): &(&str, &str)| (k.to_string(), v.to_string());
    MORSE_CHAR.iter().map(pair).collect()
}

/// `char_morse`.
pub fn char_morse() -> PyDict<String, String> {
    morse_char().into_iter().map(|(k, v)| (v, k)).collect()
}

/// `encode_morse(msg, sep, mapping)`, after the test that `sep` is not in
/// the mapping.
pub fn encode_morse(msg: &str, sep: &str, mapping: &PyDict<String, String>) -> String {
    let word_sep = sep.repeat(2);
    let suffix = msg.ends_with([' ', '\t', '\n', '\r', '\x0b', '\x0c']);
    // (without a separator the words run together)
    let msg: String =
        split(msg)
            .collect::<Vec<_>>()
            .join(if word_sep.is_empty() { "" } else { " " });
    let words: Vec<String> = split(&msg)
        .map(|word| {
            word.chars()
                .filter_map(|c| mapping.get(&c.to_string()).cloned())
                .collect::<Vec<_>>()
        })
        // a word without any known character is gone
        .filter(|w| !w.is_empty())
        .map(|w| w.join(sep))
        .collect();
    words.join(&word_sep) + if suffix { &word_sep } else { "" }
}

/// `decode_morse(msg, sep, mapping)`.
pub fn decode_morse(msg: &str, sep: &str, mapping: &PyDict<String, String>) -> String {
    if sep.is_empty() {
        value_error("empty separator");
    }
    let word_sep = sep.repeat(2);
    let words: Vec<String> = msg
        .trim_matches(|c| word_sep.contains(c))
        .split(&word_sep)
        .map(|word| {
            word.split(sep)
                .map(|c| match mapping.get(c) {
                    Some(v) => v.as_str(),
                    None => raise(ErrorKind::KeyError, c),
                })
                .collect()
        })
        .collect();
    words.join(" ")
}
