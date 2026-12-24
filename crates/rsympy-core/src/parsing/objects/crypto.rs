//! `sympy.crypto.crypto`: the ciphers on strings, integers and matrices,
//! and the shift registers over a finite field.

use rsympy_ntheory::{self as nt, FactorOpts, invert, isprime, pow_mod};
use rsympy_num::Int;

use crate::ctx::with_nt;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;

use rsympy_poly::{Dom, El};

use crate::matrices::{Mat, MatClass};
use crate::{ops, symbol};

use super::super::eval::{self, Args, type_error, type_name};
use super::super::routes::{as_int, expr, flag, given};
use super::super::{dispatch, matobj, polyobj};
use super::random::Random;
use super::*;

const UPPER: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZ";
const BIFID5: &str = "ABCDEFGHIKLMNOPQRSTUVWXYZ";
const BIFID6: &str = "ABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789";
/// `string.printable`.
const BIFID10: &str = "0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ\
    !\"#$%&'()*+,-./:;<=>?@[\\]^_`{|}~ \t\n\r\u{b}\u{c}";

const MORSE: [(&str, char); 52] = [
    (".-", 'A'),
    ("-...", 'B'),
    ("-.-.", 'C'),
    ("-..", 'D'),
    (".", 'E'),
    ("..-.", 'F'),
    ("--.", 'G'),
    ("....", 'H'),
    ("..", 'I'),
    (".---", 'J'),
    ("-.-", 'K'),
    (".-..", 'L'),
    ("--", 'M'),
    ("-.", 'N'),
    ("---", 'O'),
    (".--.", 'P'),
    ("--.-", 'Q'),
    (".-.", 'R'),
    ("...", 'S'),
    ("-", 'T'),
    ("..-", 'U'),
    ("...-", 'V'),
    (".--", 'W'),
    ("-..-", 'X'),
    ("-.--", 'Y'),
    ("--..", 'Z'),
    ("-----", '0'),
    (".----", '1'),
    ("..---", '2'),
    ("...--", '3'),
    ("....-", '4'),
    (".....", '5'),
    ("-....", '6'),
    ("--...", '7'),
    ("---..", '8'),
    ("----.", '9'),
    (".-.-.-", '.'),
    ("--..--", ','),
    ("---...", ':'),
    ("-.-.-.", ';'),
    ("..--..", '?'),
    ("-....-", '-'),
    ("..--.-", '_'),
    ("-.--.", '('),
    ("-.--.-", ')'),
    (".----.", '\''),
    ("-...-", '='),
    (".-.-.", '+'),
    ("-..-.", '/'),
    (".--.-.", '@'),
    ("...-..-", '$'),
    ("-.-.--", '!'),
];

type Text = Vec<char>;

fn chars(s: &str) -> Text {
    s.chars().collect()
}

fn text(v: impl IntoIterator<Item = char>) -> Obj {
    Obj::str(&v.into_iter().collect::<String>())
}

/// `''.join(phrase)` of a string or a list of strings.
fn joined(o: &Obj) -> Text {
    match o {
        Obj::Str(t) => chars(t),
        Obj::List(_) | Obj::Tuple(_) => items(o).iter().flat_map(joined).collect(),
        Obj::Iter(_) => (crate::parsing::dispatch::iterate(o).iter())
            .flat_map(joined)
            .collect(),
        o => not_ported(format!("a {} as text", type_name(o))),
    }
}

fn uniq(v: &[char]) -> Text {
    let mut out = Text::new();
    for c in v {
        if !out.contains(c) {
            out.push(*c);
        }
    }
    out
}

/// `check_and_join(phrase, symbols, filter)`.
fn check_and_join(phrase: Text, symbols: Option<&[char]>, filter: bool) -> Text {
    let Some(symbols) = symbols else {
        return phrase;
    };
    let known = |c: &char| symbols.contains(c);
    if !filter && !phrase.iter().all(known) {
        value_error("characters in phrase but not symbols");
    }
    phrase.into_iter().filter(known).collect()
}

/// `AZ(s)`.
fn az(v: &[char]) -> Text {
    let upper = v.iter().flat_map(|c| c.to_uppercase()).collect();
    check_and_join(upper, Some(&chars(UPPER)), true)
}

/// `AZ(text)`: the alphabet for an empty text.
fn az_or_all(v: &[char]) -> Text {
    if v.is_empty() { chars(UPPER) } else { az(v) }
}

/// `_prep(msg, key, alp, default)`.
fn prep(msg: Text, key: Text, alp: Option<&Obj>, default: Option<&str>) -> (Text, Text, Text) {
    let (msg, key, alp) = match (alp.filter(|a| a.truthy()), default) {
        (Some(a), _) => (msg, key, joined(a)),
        (None, Some(d)) => (msg, key, chars(d)),
        (None, None) => (az_or_all(&msg), az_or_all(&key), chars(UPPER)),
    };
    let key = check_and_join(key, Some(&alp), true);
    (check_and_join(msg, Some(&alp), true), key, alp)
}

/// `translate(s, old, new)`: the last `old` character that fits counts, as
/// in `str.maketrans`.
fn translate(s: &[char], old: &[char], new: &[char]) -> Text {
    if old.len() != new.len() {
        value_error("oldchars and newchars have different lengths");
    }
    let swap = |c: &char| old.iter().rposition(|o| o == c).map_or(*c, |i| new[i]);
    s.iter().map(swap).collect()
}

/// `s[i]` with a remainder for the index.
fn modulo(i: &Int, n: usize) -> usize {
    if n == 0 {
        raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
    }
    let i = i.py_mod(&Int::from(n as i64)).expect("n > 0");
    i.as_usize().expect("below n")
}

fn shift(msg: Text, key: &Int, symbols: Option<&Obj>) -> Obj {
    let (msg, _, a) = prep(msg, vec![], symbols, None);
    let shift = a.len() - modulo(key, a.len());
    let mut key = a.clone();
    key.rotate_left(shift);
    text(translate(&msg, &key, &a))
}

fn affine(msg: Text, key: [Int; 2], symbols: Option<&Obj>, inverse: bool) -> Obj {
    let (msg, _, alphabet) = prep(msg, vec![], symbols, None);
    let n = alphabet.len();
    let size = Int::from(n as i64);
    let [mut a, mut b] = key;
    if !a.gcd(&size).is_one() {
        raise(ErrorKind::AssertionError, "");
    }
    if inverse {
        let c = ok(invert(&a, &size));
        b = -&(&b * &c);
        a = c;
    }
    let to: Text = (0..n)
        .map(|i| alphabet[modulo(&(&(&a * &Int::from(i as i64)) + &b), n)])
        .collect();
    text(translate(&msg, &alphabet, &to))
}

fn vigenere(msg: Text, key: Text, symbols: Option<&Obj>, decipher: bool) -> Obj {
    let (msg, key, a) = prep(msg, key, symbols, None);
    let n = a.len();
    let at = |c: &char| a.iter().rposition(|x| x == c).expect("in the alphabet");
    if key.is_empty() && !msg.is_empty() {
        raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
    }
    let shifts: Vec<usize> = key.iter().map(at).collect();
    text(msg.iter().enumerate().map(|(i, m)| {
        let k = shifts[i % shifts.len()];
        a[(at(m) + if decipher { n - k } else { k }) % n]
    }))
}

/// The key square of a bifid cipher as a list, and its side.
fn bifid_key(key: &[char], a: &[char]) -> (Text, usize) {
    let mut long = uniq(key);
    if long.is_empty() {
        long = a.to_vec();
    }
    let n = a.len().isqrt();
    if n * n != a.len() {
        value_error("Length of alphabet is not a square number.");
    }
    if long.len() < n * n {
        let rest: Text = a.iter().filter(|x| !long.contains(x)).copied().collect();
        long.extend(rest);
    }
    (long, n)
}

fn bifid(msg: Text, key: Text, symbols: Option<&Obj>, decipher: bool) -> Obj {
    let (msg, key, a) = if decipher {
        // (this one does not check the key)
        let (msg, _, a) = prep(msg, vec![], symbols, Some(BIFID10));
        (msg, key, a)
    } else {
        prep(msg, key, symbols, Some(BIFID10))
    };
    let (long, n) = bifid_key(&key, &a);
    let place = |c: &char| match long.iter().rposition(|x| x == c) {
        Some(i) => (i / n, i % n),
        None => raise(ErrorKind::KeyError, format!("{c:?}")),
    };
    let at = |r: usize, c: usize| match long.get(r * n + c) {
        Some(c) => *c,
        None => raise(ErrorKind::KeyError, format!("({r}, {c})")),
    };
    let places: Vec<(usize, usize)> = msg.iter().map(place).collect();
    if decipher {
        let flat: Vec<usize> = places.iter().flat_map(|(r, c)| [*r, *c]).collect();
        let (rows, cols) = flat.split_at(msg.len());
        return text(rows.iter().zip(cols).map(|(r, c)| at(*r, *c)));
    }
    if places.is_empty() {
        value_error("not enough values to unpack (expected 2, got 0)");
    }
    let rows = places.iter().map(|p| p.0);
    let flat: Vec<usize> = rows.chain(places.iter().map(|p| p.1)).collect();
    text(flat.chunks(2).map(|p| at(p[0], p[1])))
}

/// `padded_key(key, symbols)`.
fn padded_key(key: &[char], symbols: &[char]) -> Text {
    if uniq(symbols).len() != symbols.len() {
        value_error("duplicate characters in symbols");
    }
    if !key.iter().all(|c| symbols.contains(c)) {
        value_error("characters in key but not symbols");
    }
    let mut out = uniq(key);
    let rest: Text = (symbols.iter())
        .filter(|c| !out.contains(c))
        .copied()
        .collect();
    out.extend(rest);
    out
}

/// `encipher_bifid5` and the like.
fn small_bifid(mut args: Args, alphabet: &str, decipher: bool) -> Obj {
    let [msg, key] = args.bind(["msg", "key"], 2).map(|o| match required(o) {
        Obj::Str(t) => chars(&t.to_uppercase()),
        o => not_ported(format!("a {} as text", type_name(&o))),
    });
    let (msg, key, _) = prep(msg, key, None, Some(alphabet));
    let key = padded_key(&key, &chars(alphabet));
    bifid(msg, vec![], Some(&text(key)), decipher)
}

fn encode_morse(msg: &str, sep: &str) -> Obj {
    let word_sep = sep.repeat(2);
    let code = |c: char| MORSE.iter().find(|(_, x)| *x == c);
    if sep.chars().count() == 1 && sep.chars().all(|c| code(c).is_some()) {
        raise(ErrorKind::AssertionError, "");
    }
    let suffix = msg.ends_with(|c: char| " \t\n\r\u{b}\u{c}".contains(c));
    let glue = if word_sep.is_empty() { "" } else { " " };
    let msg = msg.split_whitespace().collect::<Vec<_>>().join(glue);
    let known: String = (msg.chars())
        .filter(|c| c.is_whitespace() || code(*c).is_some())
        .collect();
    let words: Vec<String> = known
        .split_whitespace()
        .map(|w| {
            let letters: Vec<&str> = w.chars().filter_map(|c| code(c).map(|m| m.0)).collect();
            letters.join(sep)
        })
        .collect();
    let mut out = words.join(&word_sep);
    if suffix {
        out.push_str(&word_sep);
    }
    Obj::str(&out)
}

fn decode_morse(msg: &str, sep: &str) -> Obj {
    if sep.is_empty() {
        value_error("empty separator");
    }
    let word_sep = sep.repeat(2);
    let msg = msg.trim_matches(|c| word_sep.contains(c));
    let words: Vec<String> = msg
        .split(word_sep.as_str())
        .map(|w| {
            w.split(sep)
                .map(|m| match MORSE.iter().find(|(x, _)| *x == m) {
                    Some((_, c)) => *c,
                    None => raise(ErrorKind::KeyError, format!("'{m}'")),
                })
                .collect()
        })
        .collect();
    Obj::str(&words.join(" "))
}

// ---------------------------------------------------------------------------
// matrices

/// `encipher_hill(msg, key, symbols, pad)`, `decipher_hill(msg, key,
/// symbols)` without a pad.
fn hill(msg: Text, key: &Obj, symbols: Option<&Obj>, pad: Option<Text>) -> Obj {
    let Some(key) = matobj::matrix(key) else {
        not_ported(format!("the Hill cipher with a {}", type_name(key)));
    };
    if key.rows() != key.cols() || pad.as_ref().is_some_and(|p| p.len() != 1) {
        raise(ErrorKind::AssertionError, "");
    }
    let (msg, letter, a) = prep(msg, pad.clone().unwrap_or_default(), symbols, None);
    let place = |c: &char| a.iter().rposition(|x| x == c).expect("in the alphabet");
    let (n, k) = (a.len(), key.cols());
    let mut numbers: Vec<usize> = msg.iter().map(place).collect();
    if k == 0 {
        raise(
            ErrorKind::ZeroDivisionError,
            "integer division or modulo by zero",
        );
    }
    if !numbers.len().is_multiple_of(k) {
        let fill = match (&pad, letter.as_slice()) {
            (None, _) => 0,
            (_, [c]) => place(c),
            (_, letter) => raise(
                ErrorKind::KeyError,
                crate::parsing::pyrepr::str_repr(&letter.iter().collect::<String>()),
            ),
        };
        numbers.resize(numbers.len().next_multiple_of(k), fill);
    }
    let key = match pad {
        Some(_) => key,
        None => crate::matrices::domains::inv_mod(&key, &Int::from(n as i64)),
    };
    let mut out = Text::new();
    for part in numbers.chunks(k) {
        let column = part.iter().map(|i| Expr::integer(*i as i64)).collect();
        let v = key.matmul(&Mat::new(MatClass::Dense, k, 1, column));
        for c in v.flat() {
            // A[c % N]
            let i = dispatch::binary("%", &Obj::Expr(c), &Obj::Int(Int::from(n as i64)));
            match i {
                Obj::Expr(i) if let Some(i) = i.as_int().and_then(Int::as_usize) => out.push(a[i]),
                _ => type_error("string indices must be integers"),
            }
        }
    }
    text(out)
}

/// `bifid_square(key)`.
fn bifid_square(key: &[char]) -> Obj {
    let a = uniq(key);
    let n = a.len().isqrt();
    if n * n != a.len() {
        value_error(format!(
            "Length of alphabet ({}) is not a square number.",
            a.len()
        ));
    }
    let letters = a.iter().map(|c| symbol::symbol(&c.to_string()));
    matobj::wrap(Mat::new(MatClass::Dense, n, n, letters.collect()))
}

// ---------------------------------------------------------------------------
// shift registers

/// The modulus of the first element.
fn modulus(v: &[Obj]) -> Int {
    match v.first() {
        Some(Obj::Elem(e)) if let Dom::FF(f) = &e.0 => f.modulus.clone(),
        Some(o) => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'modulus'", type_name(o)),
        ),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    }
}

/// `lfsr_sequence(key, fill, n)`.
fn lfsr_sequence(key: &[Obj], fill: &[Obj], n: i64) -> Obj {
    let f = Dom::gf(modulus(key), true);
    let mut s = fill.to_vec();
    let mut out = vec![];
    for _ in 0..n {
        let Some(first) = s.first().cloned() else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        if key.len() < fill.len() {
            raise(ErrorKind::IndexError, "list index out of range");
        }
        let x = (key.iter().zip(&s))
            .map(|(k, x)| number(&dispatch::binary("*", k, x)))
            .fold(Int::ZERO, |a, b| &a + &b);
        out.push(first);
        s.remove(0);
        s.push(polyobj::elem(&f, f.from_int(&x)));
    }
    Obj::list(out)
}

/// The coefficients of a polynomial in `x`, the constant first:
/// `[C.subs(x, 0)] + [C.coeff(x**i) for i in range(1, dC + 1)]`.
fn coefficients(c: &Expr, x: &Expr) -> Vec<Int> {
    let x_obj = Obj::Expr(x.clone());
    let poly = eval::call_global("Poly", vec![Obj::Expr(c.clone())], vec![]);
    let degree = match dispatch::method(&poly, "degree", vec![], vec![]) {
        Obj::Int(d) => d.as_i64().expect("a small degree"),
        _ => not_ported("a connection polynomial without a degree"),
    };
    let c = Obj::Expr(c.clone());
    let int = |o: Obj| match &o {
        Obj::Expr(e) if let Some(i) = e.as_int() => i.clone(),
        _ => not_ported("a connection polynomial with other coefficients"),
    };
    let zero = dispatch::method(&c, "subs", vec![x_obj.clone(), Obj::Int(Int::ZERO)], vec![]);
    let mut out = vec![int(zero)];
    for i in 1..=degree {
        let power = dispatch::binary("**", &x_obj, &Obj::Int(Int::from(i)));
        out.push(int(dispatch::method(&c, "coeff", vec![power], vec![])));
    }
    out
}

/// `lfsr_connection_polynomial(s)`.
fn lfsr_connection_polynomial(s: &[Obj]) -> Expr {
    let p = modulus(s);
    let x = symbol::symbol("x");
    let (mut c, mut b_poly) = (Expr::integer(1), Expr::integer(1));
    let (mut m, mut b, mut l) = (1usize, Int::ONE, 0usize);
    let power = |i: usize| ops::pow(&x, &Expr::integer(i as i64));
    for n in 0..s.len() {
        let mut d = number(&s[n]);
        if l > 0 {
            let coeffs = coefficients(&c, &x);
            for (i, c) in coeffs.iter().enumerate().take(l + 1).skip(1) {
                // (s[N - i] counts from the end below zero)
                let at = (n + s.len() - i) % s.len();
                d = &d + &(c * &number(&s[at]));
            }
            d = md(&d, &p);
        }
        if d.is_zero() {
            m += 1;
            continue;
        }
        let Some(e) = (&p - 2).as_u64() else {
            not_ported("a connection polynomial with a modulus of this size");
        };
        let factor = &d * &md(&b.pow(e), &p);
        let term = crate::mul::mul(vec![Expr::integer(-&factor), power(m), b_poly.clone()]);
        let next = ops::add(&c, &term).expand(true, &crate::functions::Hints::default());
        let old = std::mem::replace(&mut c, next);
        if 2 * l > n {
            m += 1;
        } else {
            l = n + 1 - l;
            m = 1;
            b = d;
            b_poly = old;
        }
    }
    let terms: Vec<Expr> = (coefficients(&c, &x).iter().enumerate())
        .map(|(i, k)| ops::mul(&Expr::integer(md(k, &p)), &power(i)))
        .collect();
    crate::add::add(terms)
}

// ---------------------------------------------------------------------------
// integers

/// A Python int.
fn number(o: &Obj) -> Int {
    match o {
        Obj::Int(i) => i.clone(),
        // int(x)
        Obj::Elem(e) if let El::Ff(n) = &e.1 => n.clone(),
        o => not_ported(format!("cryptography with a {}", type_name(o))),
    }
}

fn numbers<const N: usize>(o: Option<Obj>) -> [Int; N] {
    let v: Vec<Int> = items(&required(o)).iter().map(number).collect();
    match v.try_into() {
        Ok(v) => v,
        Err(_) => value_error("a wrong number of values to unpack"),
    }
}

fn tuple<const N: usize>(v: [Int; N]) -> Obj {
    Obj::tuple(ints(v))
}

fn md(a: &Int, b: &Int) -> Int {
    a.py_mod(b)
        .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "integer modulo by zero"))
}

fn rsa_key(mut args: Args, public: bool) -> Obj {
    let carmichael = match args.take("totient") {
        None => false,
        Some(Obj::Str(t)) if &*t == "Euler" => false,
        Some(Obj::Str(t)) if &*t == "Carmichael" => true,
        Some(_) => value_error("The argument totient should be 'Euler' or 'Carmichael'."),
    };
    let index = given(args.take("index")).map(|i| as_int(&i));
    args.take("multipower"); // (without it there may be a warning)
    args.no_more_keywords();
    if args.pos.len() < 2 {
        return Obj::Bool(false);
    }
    if index.is_some() && !carmichael {
        value_error("Setting the 'index' keyword argument requires the Carmichael totient");
    }
    let v: Vec<Int> = args.pos.iter().map(number).collect();
    let (e, primes) = v.split_last().expect("two or more");
    let mut primes = primes.to_vec();
    if !primes.iter().all(isprime) {
        let mut new = Vec::new();
        for i in &primes {
            let f = with_nt(|nt| nt::factorint(nt, i, &FactorOpts::default()));
            for (p, k) in f.sorted() {
                new.extend(std::iter::repeat_n(p, k as usize));
            }
        }
        primes = new;
    }
    if primes.is_empty() {
        type_error("reduce() of empty iterable with no initial value");
    }
    let n = primes.iter().fold(Int::ONE, |a, b| &a * b);
    primes.sort();
    let mut phi = Int::ONE;
    for same in primes.chunk_by(|a, b| a == b) {
        let (p, k) = (&same[0], same.len() as u64);
        let mut t = &p.pow(k - 1) * &(p - 1);
        if carmichael {
            if *p == 2 && k > 2 {
                t = Int::ONE << (k - 2);
            }
            phi = phi.lcm(&t);
        } else {
            phi = &phi * &t;
        }
    }
    if !e.gcd(&phi).is_one() {
        return Obj::Bool(false);
    }
    let mut x = if public {
        e.clone()
    } else {
        ok(invert(e, &phi))
    };
    if let Some(i) = index {
        if public {
            x = md(&x, &phi);
        }
        x = &x + &(&i * &phi);
    }
    tuple([n, x])
}

fn rsa(i: &Int, [n, d]: &[Int; 2], factors: Option<Vec<Int>>) -> Int {
    let factors = factors.filter(|f| !f.is_empty()).unwrap_or_default();
    let coprime = || {
        let other = |i: usize| factors[i + 1..].iter();
        (0..factors.len()).all(|i| other(i).all(|b| factors[i].gcd(b).is_one()))
    };
    let product = factors.iter().fold(Int::ONE, |a, b| &a * b);
    if !factors.is_empty() && product == *n && coprime() {
        let r: Vec<Int> = factors.iter().map(|p| ok(pow_mod(i, d, p))).collect();
        return match ok(nt::modular::crt(&factors, &r, false, true)) {
            Some((r, _)) => r,
            None => value_error("CRT failed"),
        };
    }
    if n.is_negative() || n.is_zero() {
        not_ported("RSA with a modulus that is not positive");
    }
    ok(pow_mod(i, d, n))
}

fn kid_rsa([a, b, x, y]: [Int; 4], public: bool) -> Obj {
    let m = &(&a * &b) - 1;
    let e = &(&x * &m) + &a;
    let d = &(&y * &m) + &b;
    let n = (&(&e * &d) - 1).floor_div(&m);
    let n = n.unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "division by zero"));
    tuple([n, if public { e } else { d }])
}

/// The prime over `2**digit`, its least primitive root and a random number.
fn private_key(mut args: Args) -> [Int; 3] {
    let [digit, seed] = args.bind(["digit", "seed"], 0);
    let digit = digit.map_or(10, |d| small(&d));
    if !(0..1 << 16).contains(&digit) {
        not_ported("a key with this many digits");
    }
    let mut random = Random::new(seed.as_ref());
    let p = nt::nextprime(&(Int::ONE << digit as u64));
    let g = ok(with_nt(|nt| nt::residue::primitive_root(nt, &p, true)));
    // (nextprime and primitive_root may use the generator that was seeded)
    let r = random.randrange(&Int::from(2), &p);
    [p, g.expect("a prime has one"), r]
}

/// `_legendre(a, p)`.
fn legendre(a: &Int, p: &Int) -> i32 {
    let sig = ok(pow_mod(a, &((p - 1) >> 1), p));
    if sig.is_one() {
        1
    } else if sig.is_zero() {
        0
    } else {
        -1
    }
}

/// `gm_private_key(p, q)`.
fn gm_private_key(p: &Int, q: &Int) {
    if p == q {
        value_error("expected distinct primes, got two copies");
    }
    if !isprime(p) || !isprime(q) {
        value_error("first two arguments must be prime");
    }
    if *p == 2 || *q == 2 {
        value_error("first two arguments must not be even");
    }
}

/// `bg_private_key(p, q)`.
fn bg_private_key(p: &Int, q: &Int) {
    let four = Int::from(4);
    if !isprime(p) || !isprime(q) {
        value_error("the two arguments must be prime");
    }
    if p == q {
        value_error("the two arguments must be distinct");
    }
    if !md(&(p - 3), &four).is_zero() || !md(&(q - 3), &four).is_zero() {
        value_error("the two arguments must be congruent to 3 mod 4");
    }
}

/// The bits of a message, the highest one first.
fn bits(i: &Int) -> Vec<bool> {
    if i.is_negative() {
        value_error("message must be a non-negative integer");
    }
    (0..i.bit_length()).rev().map(|k| i.bit(k)).collect()
}

fn bit(b: bool) -> i64 {
    i64::from(b)
}

fn decipher_bg(message: Option<Obj>, key: Option<Obj>) -> Obj {
    let [p, q] = numbers::<2>(key);
    let message = items(&required(message));
    let [encrypted, y] = message.as_slice() else {
        value_error("a wrong number of values to unpack")
    };
    let encrypted: Vec<Int> = items(encrypted).iter().map(number).collect();
    let y = number(y);
    let public = &p * &q;
    // SymPy computes ((p + 1)/4)**L with floats
    let exponent = |p: &Int| {
        let x = (p + 1).to_f64().expect("a small prime") / 4.0;
        let x = x.powf(encrypted.len() as f64);
        match Int::from_f64_trunc(x) {
            Some(i) => i,
            None => raise(ErrorKind::OverflowError, "Numerical result out of range"),
        }
    };
    let r_p = ok(pow_mod(&y, &exponent(&p), &p));
    let r_q = ok(pow_mod(&y, &exponent(&q), &q));
    let part = |p: &Int, q: &Int, r: &Int| &(q * &ok(invert(q, p))) * r;
    let mut x = md(&(&part(&p, &q, &r_p) + &part(&q, &p, &r_q)), &public);
    let mut out = Int::ZERO;
    for m in &encrypted {
        if m.is_negative() || *m > 1 {
            not_ported("a message with other than bits");
        }
        out = &(&out * 2) + &Int::from(bit(m.is_odd() != x.is_odd()));
        x = md(&(&x * &x), &public);
    }
    Obj::Int(out)
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let name = &target["sympy.crypto.crypto.".len()..];
    let string = |o: Option<Obj>| match required(o) {
        Obj::Str(t) => t,
        o => not_ported(format!("a {} as text", type_name(&o))),
    };
    let decipher = name.starts_with("decipher");
    Ok(match name {
        "AZ" => {
            let [s] = args.bind(["s"], 0);
            match s.filter(|s| s.truthy()) {
                None => Obj::str(UPPER),
                Some(Obj::Str(t)) => text(az_or_all(&chars(&t))),
                Some(o) => Obj::list(items(&o).iter().map(|t| text(az(&joined(t)))).collect()),
            }
        }
        "padded_key" => {
            let [key, symbols] = args.bind(["key", "symbols"], 2).map(|o| chars(&string(o)));
            text(padded_key(&key, &symbols))
        }
        "check_and_join" => {
            let [phrase, symbols, filter] = args.bind(["phrase", "symbols", "filter"], 1);
            let symbols = given(symbols).map(|s| joined(&s));
            text(check_and_join(
                joined(&required(phrase)),
                symbols.as_deref(),
                flag(filter, false),
            ))
        }
        "cycle_list" => {
            let [k, n] = args.bind(["k", "n"], 2).map(|o| number(&required(o)));
            let k = md(&k, &n);
            let (k, n) = (small(&Obj::Int(k)), small(&Obj::Int(n)));
            int_list((k..n).chain(0..k))
        }
        "encipher_shift" | "decipher_shift" => {
            let [msg, key, symbols] = args.bind(["msg", "key", "symbols"], 2);
            let key = number(&required(key));
            let key = if decipher { -key } else { key };
            shift(joined(&required(msg)), &key, symbols.as_ref())
        }
        "encipher_rot13" | "decipher_rot13" => {
            let [msg, symbols] = args.bind(["msg", "symbols"], 1);
            let key = Int::from(if decipher { -13 } else { 13 });
            shift(joined(&required(msg)), &key, symbols.as_ref())
        }
        "encipher_affine" | "decipher_affine" => {
            let inverse = flag(args.take("_inverse"), decipher);
            let [msg, key, symbols] = args.bind(["msg", "key", "symbols"], 2);
            let msg = joined(&required(msg));
            affine(msg, numbers::<2>(key), symbols.as_ref(), inverse)
        }
        "encipher_atbash" | "decipher_atbash" => {
            let [msg, symbols] = args.bind(["msg", "symbols"], 1);
            let key = [25, 25].map(Int::from);
            affine(joined(&required(msg)), key, symbols.as_ref(), decipher)
        }
        "encipher_substitution" => {
            let [msg, old, new] = args.bind(["msg", "old", "new"], 2);
            let (Some(Obj::Str(old)), Some(Obj::Str(new))) = (&old, &new) else {
                not_ported("encipher_substitution with other than two strings");
            };
            text(translate(&chars(&string(msg)), &chars(old), &chars(new)))
        }
        "encipher_vigenere" | "decipher_vigenere" => {
            let [msg, key, symbols] = args.bind(["msg", "key", "symbols"], 2);
            let (msg, key) = (joined(&required(msg)), joined(&required(key)));
            vigenere(msg, key, symbols.as_ref(), decipher)
        }
        "encipher_bifid" | "decipher_bifid" => {
            let [msg, key, symbols] = args.bind(["msg", "key", "symbols"], 2);
            let (msg, key) = (joined(&required(msg)), joined(&required(key)));
            bifid(msg, key, symbols.as_ref(), decipher)
        }
        "encipher_bifid5" | "decipher_bifid5" => small_bifid(args, BIFID5, decipher),
        "encipher_bifid6" | "decipher_bifid6" => small_bifid(args, BIFID6, decipher),
        "bifid_square" => {
            let [key] = args.bind(["key"], 1);
            bifid_square(&joined(&required(key)))
        }
        "encipher_railfence" | "decipher_railfence" => {
            let [msg, rails] = args.bind(["message", "rails"], 2);
            let (msg, rails) = (chars(&string(msg)), small(&required(rails)));
            if rails < 1 {
                not_ported("a rail fence without rails");
            }
            let row = |i: usize| {
                let period = (2 * rails - 2).max(1);
                let i = i as i64 % period;
                i.min(period - i)
            };
            let mut order: Vec<usize> = (0..msg.len()).collect();
            order.sort_by_key(|i| row(*i));
            if decipher {
                let mut out = vec![' '; msg.len()];
                for (i, c) in order.iter().zip(&msg) {
                    out[*i] = *c;
                }
                text(out)
            } else {
                text(order.iter().map(|i| msg[*i]))
            }
        }
        "encode_morse" | "decode_morse" => {
            let [msg, sep, mapping] = args.bind(["msg", "sep", "mapping"], 1);
            if given(mapping).is_some() {
                not_ported("Morse code with a mapping");
            }
            let sep = sep.map_or_else(|| "|".into(), |s| string(Some(s)));
            if name == "encode_morse" {
                encode_morse(&string(msg), &sep)
            } else {
                decode_morse(&string(msg), &sep)
            }
        }
        // ------------------------------------------------- keys and numbers
        "rsa_public_key" | "rsa_private_key" => rsa_key(args, name == "rsa_public_key"),
        "encipher_rsa" | "decipher_rsa" => {
            let [i, key, factors] = args.bind(["i", "key", "factors"], 2);
            let factors = given(factors).map(|f| items(&f).iter().map(number).collect());
            Obj::Int(rsa(&number(&required(i)), &numbers::<2>(key), factors))
        }
        "kid_rsa_public_key" | "kid_rsa_private_key" => {
            let v = args.bind(["a", "b", "A", "B"], 4);
            kid_rsa(
                v.map(|o| number(&required(o))),
                name == "kid_rsa_public_key",
            )
        }
        "encipher_kid_rsa" | "decipher_kid_rsa" => {
            let [msg, key] = args.bind(["msg", "key"], 2);
            let [n, e] = numbers::<2>(key);
            Obj::Int(md(&(&number(&required(msg)) * &e), &n))
        }
        "elgamal_private_key" | "dh_private_key" => tuple(private_key(args)),
        "elgamal_public_key" | "dh_public_key" => {
            let [key] = args.bind(["key"], 1);
            let [p, r, e] = numbers::<3>(key);
            let x = ok(pow_mod(&r, &e, &p));
            tuple([p, r, x])
        }
        "encipher_elgamal" => {
            let [i, key, seed] = args.bind(["i", "key", "seed"], 2);
            let (i, [p, r, e]) = (number(&required(i)), numbers::<3>(key));
            if i.is_negative() || i >= p {
                value_error("Message should be in range(p)");
            }
            let a = Random::new(seed.as_ref()).randrange(&Int::from(2), &p);
            let x = md(&(&i * &ok(pow_mod(&e, &a, &p))), &p);
            tuple([ok(pow_mod(&r, &a, &p)), x])
        }
        "decipher_elgamal" => {
            let [msg, key] = args.bind(["msg", "key"], 2);
            let ([c1, c2], [p, _, d]) = (numbers::<2>(msg), numbers::<3>(key));
            Obj::Int(md(&(&ok(pow_mod(&c1, &-d, &p)) * &c2), &p))
        }
        "dh_shared_key" => {
            let [key, b] = args.bind(["key", "b"], 2);
            let ([p, _, x], b) = (numbers::<3>(key), number(&required(b)));
            if b <= 1 || b >= p {
                value_error("Value of b should be greater 1 and less than the prime");
            }
            Obj::Int(ok(pow_mod(&x, &b, &p)))
        }
        "gm_private_key" => {
            let [p, q, _] = args.bind(["p", "q", "a"], 2);
            let [p, q] = [p, q].map(|o| number(&required(o)));
            gm_private_key(&p, &q);
            tuple([p, q])
        }
        "gm_public_key" => {
            let [p, q, a, seed] = args.bind(["p", "q", "a", "seed"], 2);
            let [p, q] = [p, q].map(|o| number(&required(o)));
            gm_private_key(&p, &q);
            let n = &p * &q;
            let fits = |a: &Int| legendre(a, &p) == -1 && legendre(a, &q) == -1;
            let a = match given(a) {
                Some(a) => {
                    let a = number(&a);
                    if !fits(&a) {
                        return Ok(Obj::Bool(false));
                    }
                    a
                }
                None => {
                    let mut random = Random::new(seed.as_ref());
                    loop {
                        let a = random.randrange(&Int::ZERO, &n);
                        if fits(&a) {
                            break a;
                        }
                    }
                }
            };
            tuple([a, n])
        }
        "encipher_gm" => {
            let [i, key, seed] = args.bind(["i", "key", "seed"], 2);
            let bits = bits(&number(&required(i)));
            let [a, n] = numbers::<2>(key);
            if bits.is_empty() {
                return Ok(Obj::list(vec![]));
            }
            let mut random = Random::new(seed.as_ref());
            let encode = |b: bool| {
                let y = loop {
                    let y = random.randrange(&Int::ZERO, &n);
                    if y.gcd(&n).is_one() {
                        break y;
                    }
                };
                let y = &y * &y;
                md(&if b { &y * &a } else { y }, &n)
            };
            int_list(bits.into_iter().map(encode).collect::<Vec<_>>())
        }
        "decipher_gm" => {
            let [message, key] = args.bind(["message", "key"], 2);
            let [p, q] = numbers::<2>(key);
            let mut m = Int::ZERO;
            for x in items(&required(message)) {
                let x = number(&x);
                let zero = legendre(&x, &p) > 0 && legendre(&x, &q) > 0;
                m = &(&m * 2) + &Int::from(bit(!zero));
            }
            Obj::Int(m)
        }
        "bg_private_key" | "bg_public_key" => {
            let [p, q] = args.bind(["p", "q"], 2).map(|o| number(&required(o)));
            bg_private_key(&p, &q);
            if name == "bg_public_key" {
                Obj::Int(&p * &q)
            } else {
                tuple([p, q])
            }
        }
        "encipher_bg" => {
            let [i, key, seed] = args.bind(["i", "key", "seed"], 2);
            let bits = bits(&number(&required(i)));
            let key = number(&required(key));
            let r = Random::new(seed.as_ref()).randint(&Int::from(2), &(&key - 1));
            let mut x = md(&(&r * &r), &key);
            let last = ok(pow_mod(&x, &(Int::ONE << bits.len() as u64), &key));
            let mut out = Vec::new();
            for m in bits {
                out.push(bit(m != x.is_odd()));
                x = md(&(&x * &x), &key);
            }
            Obj::tuple(vec![int_list(out), Obj::Int(last)])
        }
        "decipher_bg" => {
            let [message, key] = args.bind(["message", "key"], 2);
            decipher_bg(message, key)
        }
        "lfsr_sequence" => {
            let [key, fill, n] = args.bind(["key", "fill", "n"], 3);
            let [key, fill] = [("key", key), ("fill", fill)].map(|(name, o)| match o {
                Some(Obj::List(v)) => v.borrow().clone(),
                _ => type_error(format!("{name} must be a list")),
            });
            lfsr_sequence(&key, &fill, small(&required(n)))
        }
        "lfsr_connection_polynomial" => {
            let [s] = args.bind(["s"], 1);
            expr(lfsr_connection_polynomial(&items(&required(s))))
        }
        "encipher_hill" | "decipher_hill" => {
            let decipher = name == "decipher_hill";
            let [msg, key, symbols, pad] = args.bind(["msg", "key", "symbols", "pad"], 2);
            let pad = match pad {
                None if decipher => None,
                None => Some(vec!['Q']),
                Some(p) => Some(joined(&p)),
            };
            hill(
                joined(&required(msg)),
                &required(key),
                given(symbols).as_ref(),
                pad,
            )
        }
        "bifid5_square" | "bifid6_square" => {
            let [key] = args.bind(["key"], 0);
            let all = if name == "bifid5_square" {
                BIFID5
            } else {
                BIFID6
            };
            let key = match given(key).filter(Obj::truthy) {
                None => chars(all),
                Some(Obj::Str(t)) => {
                    let (_, key, _) = prep(vec![], chars(&t.to_uppercase()), None, Some(all));
                    padded_key(&key, &chars(all))
                }
                Some(o) => not_ported(format!("a {} as text", type_name(&o))),
            };
            bifid_square(&key)
        }
        "lfsr_autocorrelation" => {
            let [l, p, k] = args.bind(["L", "P", "k"], 3);
            let Some(Obj::List(l)) = l else {
                type_error("L must be a list")
            };
            let odd: Vec<bool> = l.borrow().iter().map(|x| number(x).is_odd()).collect();
            let [p, k] = [p, k].map(|o| small(&required(o)));
            if p < 1 || k < 0 {
                not_ported("lfsr_autocorrelation with these numbers");
            }
            let (p, k) = (p as usize, k as usize);
            let l0 = &odd[..p.min(odd.len())];
            let l1: Vec<bool> = l0.iter().chain(&l0[..k.min(l0.len())]).copied().collect();
            let mut total = 0;
            for i in 0..p {
                let (Some(a), Some(b)) = (l1.get(i), l1.get(i + k)) else {
                    raise(ErrorKind::IndexError, "list index out of range");
                };
                total += if a == b { 1 } else { -1 };
            }
            expr(Expr::rational(total, p as i64))
        }
        _ => return Err(args),
    })
}
