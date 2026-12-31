//! RSA, kid RSA, ElGamal, Diffie-Hellman, Goldwasser-Micali and
//! Blum-Goldwasser, on Python ints.
//!
//! Random numbers come from `sympy.core.random.rng`, which number theory
//! uses too ([`ctx::with_nt`]), so the draws are SymPy's.

use rsympy_ntheory::{FactorOpts, NtError, NtResult};
use rsympy_num::InOrder;
use rsympy_num::Int;

use crate::ctx;
use crate::error::{ErrorKind, not_ported, raise};

fn value_error(msg: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, msg)
}

fn check<T>(r: NtResult<T>) -> T {
    r.unwrap_or_else(|e| match e {
        NtError::Value(m) => value_error(m),
        NtError::ZeroDivision(m) => raise(ErrorKind::ZeroDivisionError, m),
    })
}

/// `a % b`.
fn rem(a: &Int, b: &Int) -> Int {
    a.py_mod(b)
        .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "integer modulo by zero"))
}

/// `a // b`.
fn quo(a: &Int, b: &Int) -> Int {
    a.floor_div(b).unwrap_or_else(|_| {
        raise(
            ErrorKind::ZeroDivisionError,
            "integer division or modulo by zero",
        )
    })
}

/// `pow(b, e, m)`.
fn pow(b: &Int, e: &Int, m: &Int) -> Int {
    if m.is_zero() {
        value_error("pow() 3rd argument cannot be 0");
    }
    let power = |b: &Int, e: &Int| b.pow_mod(e, m).expect("the modulus is not 0");
    if !e.is_negative() {
        return power(b, e);
    }
    match rsympy_ntheory::invert(b, m) {
        Ok(i) => power(&i, &-e),
        Err(_) => value_error("base is not invertible for the given modulus"),
    }
}

fn isprime(n: &Int) -> bool {
    rsympy_ntheory::isprime(n)
}

fn nextprime(digit: u64) -> Int {
    rsympy_ntheory::nextprime(&Int::from(2).pow(digit))
}

fn primitive_root(p: &Int) -> Int {
    match check(ctx::with_nt(|nt| {
        rsympy_ntheory::residue::primitive_root(nt, p, true)
    })) {
        Some(g) => g,
        None => not_ported("a key without a primitive root"),
    }
}

// ---------------------------------------------------------------------------
// random numbers

/// The `seed` argument of `_randrange` and `_randint`.
#[derive(Clone, Debug)]
pub enum Seed {
    None,
    Int(Int),
    /// A sequence: the numbers to give, which the range checks filter.
    Items(Vec<Int>),
    /// Any other object, which raises `ValueError` when it is used.
    Bad,
}

/// What `_randrange(seed)` and `_randint(seed)` return.
struct Draw(Option<std::vec::IntoIter<Int>>);

impl Draw {
    fn new(seed: &Seed) -> Draw {
        match seed {
            Seed::None => Draw(None),
            Seed::Int(i) => {
                ctx::with_nt(|nt| nt.rng.seed(i));
                Draw(None)
            }
            Seed::Items(v) => Draw(Some(v.clone().into_iter())),
            Seed::Bad => value_error("_randrange got an unexpected seed"),
        }
    }

    /// `randrange(a, b)`.
    fn range(&mut self, a: &Int, b: &Int) -> Int {
        if a >= b {
            value_error("empty range for randrange()");
        }
        match &mut self.0 {
            None => ctx::with_nt(|nt| nt.rng.randrange(a, b)).expect("a < b"),
            Some(seq) => seq
                .find(|x| a <= x && x < b)
                .unwrap_or_else(|| value_error("_randrange sequence was too short")),
        }
    }
}

// ---------------------------------------------------------------------------
// RSA

/// `_rsa_key(*args, public=public, private=not public, totient=...,
/// index=index)`: `(n, e)` or `(n, d)`; `None` is SymPy's `False`.
pub fn rsa_key(
    args: &[Int],
    public: bool,
    carmichael: bool,
    index: Option<&Int>,
    multipower: bool,
) -> Option<(Int, Int)> {
    let (e, primes) = args.split_last()?;
    if primes.is_empty() {
        return None;
    }
    if index.is_some() && !carmichael {
        value_error("the 'index' keyword requires totient='Carmichael'");
    }
    let mut primes = primes.to_vec();
    let was_prime = primes.iter().all(isprime);
    if !was_prime {
        let mut new_primes = vec![];
        for i in &primes {
            if !i.is_positive() {
                not_ported("an RSA key with a factor that is not positive");
            }
            let f = ctx::with_nt(|nt| rsympy_ntheory::factorint(nt, i, &FactorOpts::default()));
            for (p, k) in f.sorted() {
                new_primes.extend(rsympy_num::limit::repeated(p, k as usize));
            }
        }
        primes = new_primes;
    }
    if primes.is_empty() {
        raise(
            ErrorKind::TypeError,
            "reduce() of empty iterable with no initial value",
        );
    }
    let n: Int = primes.iter().cloned().product();
    let given = primes.iter().map(Int::to_string).collect::<Vec<_>>();
    primes.in_order();
    let tally = primes.chunk_by(|a, b| a == b).map(|c| (&c[0], c.len()));
    if !multipower && primes.windows(2).any(|w| w[0] == w[1]) {
        // (a list, or a tuple if all were prime)
        let given = match was_prime {
            true => format!("({})", given.join(", ")),
            false => format!("[{}]", given.join(", ")),
        };
        crate::warnings::warn(
            ErrorKind::NonInvertibleCipherWarning,
            format!(
                "\n\tNon-distinctive primes found in the factors {given}. The cipher may not be \
                 decryptable for some numbers in the complete residue system Z[{n}], but the \
                 cipher can still be valid if you restrict the domain to be the reduced residue \
                 system Z*[{n}]. You can pass the flag multipower=True if you want to suppress \
                 this warning."
            ),
        );
    }
    let phi = totient(tally, carmichael);

    if !e.gcd(&phi).is_one() {
        return None;
    }
    let turns = index.map(|i| i * &phi);
    let x = match (public, &turns) {
        (true, None) => e.clone(),
        (true, Some(_)) => rem(e, &phi),
        (false, _) => check(rsympy_ntheory::invert(e, &phi)),
    };
    Some((n, turns.map_or(x.clone(), |t| &x + &t)))
}

/// `totient` or `reduced_totient` of `Dict({p: k, ...})`, for primes.
fn totient<'a>(tally: impl Iterator<Item = (&'a Int, usize)>, carmichael: bool) -> Int {
    tally.fold(Int::ONE, |t, (p, k)| {
        let k = k as u64;
        if !carmichael {
            return &t * &(&p.pow(k - 1) * &(p - 1));
        }
        let factor = if *p != 2 {
            &(p - 1) * &p.pow(k - 1)
        } else if k > 2 {
            Int::from(2).pow(k - 2)
        } else {
            Int::from(k)
        };
        t.lcm(&factor)
    })
}

/// `_encipher_decipher_rsa(i, key, factors)`.
pub fn rsa(i: &Int, (n, d): (&Int, &Int), factors: &[Int]) -> Int {
    let coprime = || {
        let mut rest = factors;
        while let Some((a, more)) = rest.split_first() {
            if more.iter().any(|b| !a.gcd(b).is_one()) {
                return false;
            }
            rest = more;
        }
        true
    };
    if factors.is_empty() || factors.iter().cloned().product::<Int>() != *n || !coprime() {
        return pow(i, d, n);
    }
    rsa_crt(i, d, n, factors)
}

/// `_decipher_rsa_crt(i, d, factors)`: `crt(factors, [pow(i, d, p) for p
/// in factors])[0]`, which also takes factors that are not coprime; `n`:
/// their product.
pub fn rsa_crt(i: &Int, d: &Int, _n: &Int, factors: &[Int]) -> Int {
    if factors.iter().any(|p| !p.is_positive()) {
        not_ported("deciphering RSA with a factor that is not positive");
    }
    let moduluses: Vec<Int> = factors.iter().map(|p| pow(i, d, p)).collect();
    match check(rsympy_ntheory::modular::crt(
        factors, &moduluses, false, true,
    )) {
        Some((r, _)) => r,
        None => raise(ErrorKind::ValueError, "CRT failed"),
    }
}

/// `kid_rsa_public_key(a, b, A, B)`, or `kid_rsa_private_key`.
pub fn kid_rsa_key([a, b, big_a, big_b]: [&Int; 4], public: bool) -> (Int, Int) {
    let m = &(a * b) - 1;
    let e = &(big_a * &m) + a;
    let d = &(big_b * &m) + b;
    let n = quo(&(&(&e * &d) - 1), &m);
    (n, if public { e } else { d })
}

/// `encipher_kid_rsa(msg, (n, e))`, and `decipher_kid_rsa`.
pub fn kid_rsa(msg: &Int, (n, e): (&Int, &Int)) -> Int {
    rem(&(msg * e), n)
}

// ---------------------------------------------------------------------------
// ElGamal and Diffie-Hellman

/// `elgamal_private_key(digit, seed)`.
pub fn elgamal_private_key(digit: u64, seed: &Seed) -> (Int, Int, Int) {
    let mut draw = Draw::new(seed);
    let p = nextprime(digit);
    let g = primitive_root(&p);
    let x = draw.range(&Int::from(2), &p);
    (p, g, x)
}

/// `dh_private_key(digit, seed)`: as `elgamal_private_key`, but it seeds
/// after it looked for the primitive root (which may draw numbers).
pub fn dh_private_key(digit: u64, seed: &Seed) -> (Int, Int, Int) {
    let p = nextprime(digit);
    let g = primitive_root(&p);
    let a = Draw::new(seed).range(&Int::from(2), &p);
    (p, g, a)
}

/// `elgamal_public_key(key)`, and `dh_public_key`.
pub fn public_key([p, r, e]: [&Int; 3]) -> (Int, Int, Int) {
    (p.clone(), r.clone(), pow(r, e, p))
}

/// `encipher_elgamal(i, key, seed)`.
pub fn encipher_elgamal(i: &Int, [p, r, e]: [&Int; 3], seed: &Seed) -> (Int, Int) {
    if i.is_negative() || i >= p {
        value_error(format!("Message ({i}) should be in range({p})"));
    }
    let a = Draw::new(seed).range(&Int::from(2), p);
    (pow(r, &a, p), rem(&(i * &pow(e, &a, p)), p))
}

/// `decipher_elgamal((c1, c2), (p, _, d))`.
pub fn decipher_elgamal((c1, c2): (&Int, &Int), p: &Int, d: &Int) -> Int {
    rem(&(&pow(c1, &-d, p) * c2), p)
}

/// `dh_shared_key((p, _, x), b)`.
pub fn dh_shared_key(p: &Int, x: &Int, b: &Int) -> Int {
    if *b <= 1 || b >= p {
        value_error(format!(
            "Value of b should be greater 1 and less than prime {p}."
        ));
    }
    pow(x, b, p)
}

// ---------------------------------------------------------------------------
// Goldwasser-Micali

/// `_legendre(a, p)`.
fn legendre(a: &Int, p: &Int) -> i32 {
    if !p.is_positive() {
        not_ported("the Goldwasser-Micali cipher with a key that is not positive");
    }
    let sig = pow(a, &(&(p - 1) >> 1), p);
    if sig.is_one() {
        1
    } else if sig.is_zero() {
        0
    } else {
        -1
    }
}

/// `gm_private_key(p, q)`: it only tests them.
pub fn gm_check(p: &Int, q: &Int) {
    if p == q {
        value_error("expected distinct primes");
    }
    if !isprime(p) || !isprime(q) {
        value_error("first two arguments must be prime");
    }
    if *p == 2 || *q == 2 {
        value_error("first two arguments must not be even");
    }
}

/// `gm_public_key(p, q, a, seed)`: `(a, N)`; `None` is SymPy's `False`.
pub fn gm_public_key(p: &Int, q: &Int, a: Option<&Int>, seed: &Seed) -> Option<(Int, Int)> {
    gm_check(p, q);
    let n = p * q;
    let non_residue = |a: &Int| legendre(a, p) == -1 && legendre(a, q) == -1;
    let a = match a {
        Some(a) if non_residue(a) => a.clone(),
        Some(_) => return None,
        None => {
            let mut draw = Draw::new(seed);
            loop {
                let a = draw.range(&Int::ZERO, &n);
                if non_residue(&a) {
                    break a;
                }
            }
        }
    };
    Some((a, n))
}

/// The binary digits of `i >= 0`, most significant first; none for 0.
fn bits(i: &Int) -> Vec<bool> {
    (0..i.bit_length()).rev().map(|k| i.bit(k)).collect()
}

fn check_message(i: &Int) {
    if i.is_negative() {
        value_error(format!(
            "message must be a non-negative integer: got {i} instead"
        ));
    }
}

/// `encipher_gm(i, (a, N), seed)`.
pub fn encipher_gm(i: &Int, (a, n): (&Int, &Int), seed: &Seed) -> Vec<Int> {
    check_message(i);
    // _random_coprime_stream is a generator: it seeds at the first bit
    let mut draw = None;
    bits(i)
        .into_iter()
        .map(|b| {
            let draw = draw.get_or_insert_with(|| Draw::new(seed));
            let y = loop {
                let y = draw.range(&Int::ZERO, n);
                if y.gcd(n).is_one() {
                    break y;
                }
            };
            let square = &y * &y;
            rem(&if b { &square * a } else { square }, n)
        })
        .collect()
}

/// `decipher_gm(message, (p, q))`.
pub fn decipher_gm(message: &[Int], (p, q): (&Int, &Int)) -> Int {
    message.iter().fold(Int::ZERO, |m, c| {
        let b = legendre(c, p) > 0 && legendre(c, q) > 0;
        &(&m << 1) + i64::from(!b)
    })
}

// ---------------------------------------------------------------------------
// Blum-Goldwasser

/// `bg_private_key(p, q)`: it only tests them.
pub fn bg_check(p: &Int, q: &Int) {
    if !isprime(p) || !isprime(q) {
        value_error("the two arguments must be prime");
    }
    if p == q {
        value_error("the two arguments must be distinct");
    }
    let four = Int::from(4);
    if rem(p, &four) != 3 || rem(q, &four) != 3 {
        value_error("the two arguments must be congruent to 3 mod 4");
    }
}

/// `(b, x)` for `L` steps of `b = x % 2; x = x**2 % n`.
fn blum_blum_shub(mut x: Int, steps: usize, n: &Int) -> Vec<bool> {
    (0..steps)
        .map(|_| {
            let b = x.is_odd();
            x = rem(&(&x * &x), n);
            b
        })
        .collect()
}

/// `encipher_bg(i, key, seed)`.
pub fn encipher_bg(i: &Int, key: &Int, seed: &Seed) -> (Vec<bool>, Int) {
    check_message(i);
    let msg = bits(i);
    // _randint(seed)(2, key - 1)
    let r = Draw::new(seed).range(&Int::from(2), key);
    let x = rem(&(&r * &r), key);
    let x_l = pow(&x, &(&Int::ONE << msg.len() as u64), key);
    let rand_bits = blum_blum_shub(x, msg.len(), key);
    let out = msg.iter().zip(rand_bits).map(|(m, b)| m ^ b).collect();
    (out, x_l)
}

/// `int(((p + 1)/4)**L)`, with Python's floats.
fn quarter_power(p: &Int, l: usize) -> Int {
    let p1 = p + 1;
    let Some(quarter) = p1.to_f64().map(|x| x / 4.0) else {
        not_ported("deciphering Blum-Goldwasser with a huge prime");
    };
    match Int::from_f64_trunc(quarter.powf(l as f64)) {
        Some(i) => i,
        None => raise(ErrorKind::OverflowError, "Numerical result out of range"),
    }
}

/// `decipher_bg((encrypt_msg, y), (p, q))`.
pub fn decipher_bg(encrypt_msg: &[bool], y: &Int, (p, q): (&Int, &Int)) -> Int {
    let public_key = p * q;
    let l = encrypt_msg.len();
    let (p_t, q_t) = (quarter_power(p, l), quarter_power(q, l));
    let (r_p, r_q) = (pow(y, &p_t, p), pow(y, &q_t, q));
    let invert = |a: &Int, m: &Int| check(rsympy_ntheory::invert(a, m));
    let x = &(&(q * &invert(q, p)) * &r_p) + &(&(p * &invert(p, q)) * &r_q);
    let orig_bits = blum_blum_shub(rem(&x, &public_key), l, &public_key);
    encrypt_msg
        .iter()
        .zip(orig_bits)
        .fold(Int::ZERO, |m, (c, b)| &(&m << 1) + i64::from(c ^ b))
}
