//! Routes for `sympy.crypto.crypto` (see [`super::routes`]).

use rsympy_num::Int;
use rsympy_poly::{Dom, El};

use crate::crypto::lfsr;
use crate::crypto::public_key::{self as pk, Seed};
use crate::crypto::text::{self, Text};
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated_crypto::{BIFID5, BIFID6, UPPERCASE};
use crate::py::PyDict;

use super::dispatch;
use super::eval::{Args, type_error, type_name};
use super::matobj;
use super::polyobj;
use super::pyobj::Obj;
use super::routes::{as_int, flag, given};

fn int(o: &Obj) -> Int {
    match o {
        Obj::Int(i) => i.clone(),
        _ => not_ported(format!("cryptography with a {}", type_name(o))),
    }
}

/// The items of a list, tuple or iterator.
fn items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::List(l) => l.borrow().clone(),
        Obj::Tuple(t) => t.to_vec(),
        Obj::Iter(_) => dispatch::iterate(o),
        _ => not_ported(format!("cryptography with a {}", type_name(o))),
    }
}

fn int_items(o: &Obj) -> Vec<Int> {
    items(o).iter().map(int).collect()
}

/// `a, b, ... = key`.
fn unpack<const K: usize>(o: &Obj) -> [Obj; K] {
    items(o).try_into().unwrap_or_else(|_| {
        raise(
            ErrorKind::ValueError,
            format!("the key must have {K} items"),
        )
    })
}

fn numbers<const K: usize>(o: &Obj) -> [Int; K] {
    unpack(o).map(|o| int(&o))
}

fn string(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        _ => not_ported(format!("a cipher on a {}", type_name(o))),
    }
}

/// A string, or a list of strings.
fn text(o: &Obj) -> Text {
    match o {
        Obj::Str(s) => Text::from(&**s),
        o => {
            let v = items(o);
            Text {
                joined: v.iter().map(string).collect(),
                given: !v.is_empty(),
            }
        }
    }
}

fn opt_text(o: Option<Obj>) -> Option<Text> {
    given(o).map(|o| text(&o))
}

fn str(s: String) -> Obj {
    Obj::str(&s)
}

fn int_tuple<const K: usize>(v: [Int; K]) -> Obj {
    Obj::tuple(v.map(Obj::Int).to_vec())
}

fn triple((a, b, c): (Int, Int, Int)) -> Obj {
    int_tuple([a, b, c])
}

/// A pair, or `False`.
fn pair_or_false(v: Option<(Int, Int)>) -> Obj {
    v.map_or(Obj::Bool(false), |(a, b)| int_tuple([a, b]))
}

/// The `seed` of `_randrange` and `_randint`.
fn seed(o: Option<Obj>) -> Seed {
    match given(o) {
        None => Seed::None,
        Some(Obj::Int(i)) => Seed::Int(i),
        Some(o @ (Obj::List(_) | Obj::Tuple(_))) => Seed::Items(int_items(&o)),
        Some(Obj::Str(_) | Obj::Float(_)) => Seed::Bad,
        Some(o) => not_ported(format!("a random seed that is a {}", type_name(&o))),
    }
}

fn digit(o: Option<Obj>) -> u64 {
    match o.map_or(Int::from(10), |o| int(&o)).as_u64() {
        Some(d) if d < 1 << 20 => d,
        _ => not_ported("a key with this number of digits"),
    }
}

/// `_rsa_key(*args, **kwargs)`.
fn rsa_key(mut args: Args, public: bool) -> Obj {
    let totient = args.take("totient");
    let index = given(args.take("index"));
    let multipower = args.take("multipower").is_some_and(|v| v.truthy());
    args.no_more_keywords();
    if args.pos.len() < 2 {
        return Obj::Bool(false);
    }
    let carmichael = match &totient {
        None => false,
        Some(Obj::Str(t)) if &**t == "Euler" => false,
        Some(Obj::Str(t)) if &**t == "Carmichael" => true,
        Some(_) => raise(
            ErrorKind::ValueError,
            "totient should either be 'Euler' or 'Carmichael'",
        ),
    };
    let index = index.map(|i| as_int(&i));
    let v: Vec<Int> = args.pos.iter().map(int).collect();
    pair_or_false(pk::rsa_key(
        &v,
        public,
        carmichael,
        index.as_ref(),
        multipower,
    ))
}

/// The `mapping` of the Morse functions, if one was given.
fn mapping(o: &Obj) -> PyDict<String, String> {
    let Obj::Dict(d) = o else {
        not_ported("a Morse mapping that is no dict");
    };
    let d = d.borrow();
    d.iter().map(|(k, v)| (string(k), string(v))).collect()
}

fn encode_morse(mut args: Args) -> Obj {
    let [msg, sep, map] = args.bind(["msg", "sep", "mapping"], 1);
    let msg = string(&msg.expect("required"));
    let sep = sep.map_or("|".to_string(), |s| string(&s));
    let map = map.filter(Obj::truthy);
    let table = map.as_ref().map_or_else(text::char_morse, mapping);
    if map.is_none() && sep == " " {
        // char_morse[" "] is there from the second call on
        not_ported("encode_morse separated by spaces (it depends on earlier calls)");
    }
    if table.contains_key(&sep) {
        raise(ErrorKind::AssertionError, "sep not in mapping");
    }
    if let Some(Obj::Dict(d)) = &map {
        // mapping[" "] = word_sep, in the caller's dict
        let word_sep = str(sep.repeat(2));
        let mut d = d.borrow_mut();
        match d
            .iter_mut()
            .find(|(k, _)| matches!(k, Obj::Str(k) if &**k == " "))
        {
            Some((_, v)) => *v = word_sep,
            None => d.push((Obj::str(" "), word_sep)),
        }
    }
    str(text::encode_morse(&msg, &sep, &table))
}

fn is_list(o: &Option<Obj>, name: &str) {
    if !matches!(o, Some(Obj::List(_))) {
        type_error(format!("{name} must be a list"));
    }
}

/// `int(x)` of a Python int or an element of a finite field.
fn int_value(o: &Obj) -> Int {
    match o {
        Obj::Int(i) => i.clone(),
        Obj::Elem(e) => match &e.1 {
            El::Ff(v) => v.clone(),
            _ => not_ported("a shift register with elements of this domain"),
        },
        o => not_ported(format!("a shift register with a {}", type_name(o))),
    }
}

/// `v[0].modulus()`; all the elements must have it, or be ints.
fn modulus(v: &[Obj]) -> Int {
    let of = |o: &Obj| match o {
        Obj::Elem(e) => match &e.0 {
            Dom::FF(f) => Some(f.modulus.clone()),
            _ => not_ported("a shift register with elements of this domain"),
        },
        Obj::Int(_) => None,
        o => not_ported(format!("a shift register with a {}", type_name(o))),
    };
    let Some(first) = v.first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let Some(p) = of(first) else {
        raise(
            ErrorKind::AttributeError,
            "'int' object has no attribute 'modulus'",
        );
    };
    if v.iter().any(|o| of(o).as_ref() != Some(&p)) {
        not_ported("a shift register with elements of several rings");
    }
    p
}

/// `lfsr_sequence(key, fill, n)`.
fn lfsr_sequence(key: &[Obj], fill: &[Obj], n: &Obj) -> Obj {
    let p = modulus(key);
    let n = match int(n) {
        n if n.is_negative() => 0,
        n => match n.as_usize() {
            Some(n) if n < 1 << 24 => n,
            _ => not_ported("a very long lfsr_sequence"),
        },
    };
    let is_elem = |o: &&Obj| matches!(o, Obj::Elem(_));
    if n > 0 && fill.iter().any(|o| is_elem(&o)) {
        // (they multiply the elements of the key)
        let both: Vec<Obj> = key.iter().chain(fill).filter(is_elem).cloned().collect();
        modulus(&both);
    }
    let ints = |v: &[Obj]| v.iter().map(int_value).collect::<Vec<Int>>();
    let made = lfsr::lfsr_sequence(&ints(key), &ints(fill), n, &p);
    // (the first items are those of `fill`)
    let field = Dom::gf(p, true);
    let given = fill.iter().take(made.len()).cloned();
    let new = made.iter().skip(fill.len());
    let new = new.map(|x| polyobj::elem(&field, El::Ff(x.clone())));
    Obj::list(given.chain(new).collect())
}

/// Calls the function `sympy.crypto.crypto.<name>`.
pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    let req = |o: Option<Obj>| o.expect("required");
    let decipher = name.starts_with("decipher");
    Ok(match name {
        // ------------------------------------------------------- helpers
        "AZ" => {
            let [s] = args.bind(["s"], 0);
            match s.filter(Obj::truthy) {
                None => Obj::str(UPPERCASE),
                Some(Obj::Str(s)) => str(text::az(&s)),
                Some(o) => {
                    let v = items(&o);
                    Obj::list(v.iter().map(|s| str(text::letters(&string(s)))).collect())
                }
            }
        }
        "padded_key" => {
            let [key, symbols] = args.bind(["key", "symbols"], 2).map(|o| string(&req(o)));
            str(text::padded_key(&key, &symbols))
        }
        "check_and_join" => {
            let [phrase, symbols, filter] = args.bind(["phrase", "symbols", "filter"], 1);
            let symbols = opt_text(symbols).map(|t| t.joined);
            str(text::check_and_join(
                &text(&req(phrase)).joined,
                symbols.as_deref(),
                flag(filter, false),
            ))
        }
        "cycle_list" => {
            let [k, n] = args.bind(["k", "n"], 2).map(|o| int(&req(o)));
            let v = text::cycle_list(&k, &n);
            Obj::list(v.into_iter().map(Obj::Int).collect())
        }
        // ------------------------------------------------ ciphers on text
        "encipher_shift" | "decipher_shift" => {
            let [msg, key, symbols] = args.bind(["msg", "key", "symbols"], 2);
            let key = int(&req(key));
            let key = if decipher { -key } else { key };
            let symbols = opt_text(symbols);
            str(text::encipher_shift(
                &text(&req(msg)),
                &key,
                symbols.as_ref(),
            ))
        }
        "encipher_rot13" | "decipher_rot13" => {
            let [msg, symbols] = args.bind(["msg", "symbols"], 1);
            let key = Int::from(if decipher { -13 } else { 13 });
            let symbols = opt_text(symbols);
            str(text::encipher_shift(
                &text(&req(msg)),
                &key,
                symbols.as_ref(),
            ))
        }
        "encipher_affine" | "decipher_affine" => {
            let inverse = if decipher {
                None
            } else {
                args.take("_inverse")
            };
            let [msg, key, symbols] = args.bind(["msg", "key", "symbols"], 2);
            let [a, b] = numbers(&req(key));
            let symbols = opt_text(symbols);
            str(text::encipher_affine(
                &text(&req(msg)),
                (&a, &b),
                symbols.as_ref(),
                decipher || flag(inverse, false),
            ))
        }
        "encipher_atbash" | "decipher_atbash" => {
            let [msg, symbols] = args.bind(["msg", "symbols"], 1);
            let key = Int::from(25);
            let symbols = opt_text(symbols);
            str(text::encipher_affine(
                &text(&req(msg)),
                (&key, &key),
                symbols.as_ref(),
                decipher,
            ))
        }
        "encipher_substitution" => {
            let [msg, old, new] = args.bind(["msg", "old", "new"], 2);
            let (msg, old, new) = (req(msg), req(old), given(new));
            if matches!(old, Obj::Dict(_)) {
                return Ok(crate::parsing::utilities::misc::translate(
                    &msg, &old, new, None,
                ));
            }
            let msg = string(&msg);
            str(match (&old, new) {
                (Obj::None, None) => msg,
                (Obj::None, Some(delete)) => text::translate(&msg, "", "", &string(&delete)),
                (Obj::Str(_), None) => type_error("object of type 'NoneType' has no len()"),
                (old, Some(new)) => text::translate(&msg, &string(old), &string(&new), ""),
                (o, None) => not_ported(format!("encipher_substitution with a {}", type_name(o))),
            })
        }
        "encipher_vigenere" | "decipher_vigenere" => {
            let [msg, key, symbols] = args.bind(["msg", "key", "symbols"], 2);
            let (msg, key, symbols) = (text(&req(msg)), text(&req(key)), opt_text(symbols));
            str(text::vigenere(&msg, &key, symbols.as_ref(), decipher))
        }
        "encipher_railfence" => {
            let [msg, rails] = args.bind(["message", "rails"], 2).map(req);
            str(text::encipher_railfence(&string(&msg), &int(&rails)))
        }
        "decipher_railfence" => {
            let [msg, rails] = args.bind(["ciphertext", "rails"], 2).map(req);
            str(text::decipher_railfence(&string(&msg), &int(&rails)))
        }
        "encipher_hill" | "decipher_hill" => {
            let ([msg, key, symbols], pad) = if decipher {
                (args.bind(["msg", "key", "symbols"], 2), None)
            } else {
                let names = ["msg", "key", "symbols", "pad"];
                let [msg, key, symbols, pad] = args.bind(names, 2);
                let pad = pad.map_or("Q".to_string(), |p| string(&p));
                ([msg, key, symbols], Some(pad))
            };
            let Some(key) = matobj::matrix(&req(key)) else {
                not_ported("a Hill cipher whose key is no matrix");
            };
            let symbols = opt_text(symbols);
            str(text::hill(
                &text(&req(msg)),
                &key,
                symbols.as_ref(),
                pad.as_deref(),
            ))
        }
        "encipher_bifid" | "decipher_bifid" => {
            let [msg, key, symbols] = args.bind(["msg", "key", "symbols"], 2);
            let key = req(key);
            if decipher && !matches!(key, Obj::Str(_)) {
                not_ported("decipher_bifid with a list for a key");
            }
            let (msg, key, symbols) = (text(&req(msg)), text(&key), opt_text(symbols));
            str(text::bifid(&msg, &key, symbols.as_ref(), decipher))
        }
        "encipher_bifid5" | "decipher_bifid5" | "encipher_bifid6" | "decipher_bifid6" => {
            let [msg, key] = args.bind(["msg", "key"], 2).map(|o| string(&req(o)));
            let alphabet = if name.ends_with('5') { BIFID5 } else { BIFID6 };
            str(text::bifid_with_alphabet(&msg, &key, alphabet, decipher))
        }
        "bifid_square" => {
            let [key] = args.bind(["key"], 1);
            matobj::wrap(text::bifid_square(&text(&req(key)).joined))
        }
        "bifid5_square" | "bifid6_square" => {
            let [key] = args.bind(["key"], 0);
            let key = given(key).map_or(String::new(), |k| string(&k));
            let alphabet = if name.contains('5') { BIFID5 } else { BIFID6 };
            matobj::wrap(text::bifid_square(&text::bifid_square_key(&key, alphabet)))
        }
        "encode_morse" => encode_morse(args),
        "decode_morse" => {
            let [msg, sep, map] = args.bind(["msg", "sep", "mapping"], 1);
            let sep = sep.map_or("|".to_string(), |s| string(&s));
            let table = map
                .filter(Obj::truthy)
                .map_or_else(text::morse_char, |m| mapping(&m));
            str(text::decode_morse(&string(&req(msg)), &sep, &table))
        }
        // ---------------------------------------------------------- LFSRs
        "lfsr_sequence" => {
            let [key, fill, n] = args.bind(["key", "fill", "n"], 3);
            is_list(&key, "key");
            is_list(&fill, "fill");
            lfsr_sequence(&items(&req(key)), &items(&req(fill)), &req(n))
        }
        "lfsr_autocorrelation" => {
            let [l, p, k] = args.bind(["L", "P", "k"], 3);
            is_list(&l, "L");
            let (p, k) = (int(&req(p)), int(&req(k)));
            let l: Vec<Int> = items(&req(l)).iter().map(int_value).collect();
            Obj::Expr(lfsr::lfsr_autocorrelation(&l, &p, &k))
        }
        "lfsr_connection_polynomial" => {
            let [s] = args.bind(["s"], 1);
            let s = items(&req(s));
            let p = modulus(&s);
            let s: Vec<Int> = s.iter().map(int_value).collect();
            Obj::Expr(lfsr::lfsr_connection_polynomial(&s, &p))
        }
        // ----------------------------------------------- public-key systems
        "rsa_public_key" => rsa_key(args, true),
        "rsa_private_key" => rsa_key(args, false),
        "_decipher_rsa_crt" => {
            let [i, d, factors] = args.bind(["i", "d", "factors"], 3).map(req);
            let factors = int_items(&factors);
            let n: Int = factors.iter().cloned().product();
            Obj::Int(pk::rsa_crt(&int(&i), &int(&d), &n, &factors))
        }
        "encipher_rsa" | "decipher_rsa" => {
            let [i, key, factors] = args.bind(["i", "key", "factors"], 2);
            let (i, [n, d]) = (int(&req(i)), numbers(&req(key)));
            let factors = factors
                .filter(Obj::truthy)
                .map_or(vec![], |f| int_items(&f));
            Obj::Int(pk::rsa(&i, (&n, &d), &factors))
        }
        "kid_rsa_public_key" | "kid_rsa_private_key" => {
            let [a, b, c, d] = args.bind(["a", "b", "A", "B"], 4).map(|o| int(&req(o)));
            let public = name == "kid_rsa_public_key";
            let (n, e) = pk::kid_rsa_key([&a, &b, &c, &d], public);
            int_tuple([n, e])
        }
        "encipher_kid_rsa" | "decipher_kid_rsa" => {
            let [msg, key] = args.bind(["msg", "key"], 2).map(req);
            let [n, e] = numbers(&key);
            Obj::Int(pk::kid_rsa(&int(&msg), (&n, &e)))
        }
        "elgamal_private_key" | "dh_private_key" => {
            let [d, s] = args.bind(["digit", "seed"], 0);
            let make = if name.starts_with("dh") {
                pk::dh_private_key
            } else {
                pk::elgamal_private_key
            };
            triple(make(digit(d), &seed(s)))
        }
        "elgamal_public_key" | "dh_public_key" => {
            let [key] = args.bind(["key"], 1);
            let [p, r, e] = numbers(&req(key));
            triple(pk::public_key([&p, &r, &e]))
        }
        "encipher_elgamal" => {
            let [i, key, s] = args.bind(["i", "key", "seed"], 2);
            let (i, [p, r, e]) = (int(&req(i)), numbers(&req(key)));
            let (c1, c2) = pk::encipher_elgamal(&i, [&p, &r, &e], &seed(s));
            int_tuple([c1, c2])
        }
        "decipher_elgamal" => {
            let [msg, key] = args.bind(["msg", "key"], 2).map(req);
            let ([p, _, d], [c1, c2]) = (numbers(&key), numbers(&msg));
            Obj::Int(pk::decipher_elgamal((&c1, &c2), &p, &d))
        }
        "dh_shared_key" => {
            let [key, b] = args.bind(["key", "b"], 2).map(req);
            let [p, _, x] = numbers(&key);
            Obj::Int(pk::dh_shared_key(&p, &x, &int(&b)))
        }
        "gm_private_key" => {
            let [p, q, _] = args.bind(["p", "q", "a"], 2);
            let (p, q) = (int(&req(p)), int(&req(q)));
            pk::gm_check(&p, &q);
            int_tuple([p, q])
        }
        "gm_public_key" => {
            let [p, q, a, s] = args.bind(["p", "q", "a", "seed"], 2);
            let (p, q) = (int(&req(p)), int(&req(q)));
            let a = given(a).map(|a| int(&a));
            pair_or_false(pk::gm_public_key(&p, &q, a.as_ref(), &seed(s)))
        }
        "encipher_gm" => {
            let [i, key, s] = args.bind(["i", "key", "seed"], 2);
            let (i, [a, n]) = (int(&req(i)), numbers(&req(key)));
            let v = pk::encipher_gm(&i, (&a, &n), &seed(s));
            Obj::list(v.into_iter().map(Obj::Int).collect())
        }
        "decipher_gm" => {
            let [msg, key] = args.bind(["message", "key"], 2).map(req);
            let [p, q] = numbers(&key);
            Obj::Int(pk::decipher_gm(&int_items(&msg), (&p, &q)))
        }
        "bg_private_key" | "bg_public_key" => {
            let [p, q] = args.bind(["p", "q"], 2).map(|o| int(&req(o)));
            pk::bg_check(&p, &q);
            if name == "bg_public_key" {
                Obj::Int(&p * &q)
            } else {
                int_tuple([p, q])
            }
        }
        "encipher_bg" => {
            let [i, key, s] = args.bind(["i", "key", "seed"], 2);
            let (i, key) = (int(&req(i)), int(&req(key)));
            let (bits, x) = pk::encipher_bg(&i, &key, &seed(s));
            let bits = bits.into_iter().map(|b| Obj::Int(Int::from(i64::from(b))));
            Obj::tuple(vec![Obj::list(bits.collect()), Obj::Int(x)])
        }
        "decipher_bg" => {
            let [msg, key] = args.bind(["message", "key"], 2).map(req);
            let ([p, q], [bits, y]) = (numbers(&key), unpack(&msg));
            let bits: Vec<bool> = int_items(&bits)
                .iter()
                .map(|b| match b.as_i64() {
                    Some(b @ (0 | 1)) => b == 1,
                    _ => not_ported("decipher_bg of numbers that are not bits"),
                })
                .collect();
            Obj::Int(pk::decipher_bg(&bits, &int(&y), (&p, &q)))
        }
        _ => return Err(args),
    })
}
