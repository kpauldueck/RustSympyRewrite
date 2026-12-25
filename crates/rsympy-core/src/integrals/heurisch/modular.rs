//! A quick test that the form `heurisch` tries has no solution.
//!
//! Most calls of `heurisch` end with that answer, after a linear system in
//! hundreds of unknowns whose coefficients hold parameters and square roots.
//! Here the same system is taken modulo a prime of 59 bits, with a random
//! number for every parameter and one equation for each random point. A
//! solution would remain one there, unless the prime divides one of its
//! denominators (one chance in 2**50 or so). So no solution there means that
//! there is none, but for that chance. A second prime with other random numbers
//! has to say the same: together they are wrong about once in 2**100 systems.
//! This is a bound, not a proof. In all other cases the exact way follows.
//!
//! SymPy takes unrelated constants, such as `log(2)` and `sqrt(a + 1)`, as
//! independent of each other. So the shortcut is only for those that are:
//! see [`Constants::note`].

use std::cmp::Reverse;

use rsympy_num::{HashMap, Int, Rational};

use crate::expr::Expr;
use crate::generated::ClassId as C;

/// Larger systems would take seconds here too.
const MAX_UNKNOWNS: usize = 1500;

/// The largest prime factor looked for below a root.
const MAX_FACTOR: u64 = 1 << 16;

/// How many primes have to agree that there is no solution.
const TESTS: u64 = 2;

/// The primes of different tests are at least this far from each other.
const APART: u64 = 1 << 50;

/// The sums of products that fit before a reduction: 32 of 118 bits.
const LAZY: usize = 31;

/// `sum(A[i]*monoms[i])/head + sum(B[i]*log(logs[i])) + sum(C[i]*atan(atans[i]))`
/// has to have the derivative `f`, where that of `v[i]` is `numers[i]/denom`.
pub(super) struct System<'a> {
    pub v: &'a [Expr],
    pub f: &'a Expr,
    pub numers: &'a [Expr],
    pub denom: &'a Expr,
    pub monoms: &'a [Expr],
    pub head: &'a Expr,
    pub logs: &'a [Expr],
    pub atans: &'a [Expr],
}

/// Whether two independent primes say that the system has no solution, which
/// is wrong about once in 2**100 systems.
pub(super) fn unsolvable(s: &System<'_>) -> bool {
    let n = s.monoms.len() + s.logs.len() + s.atans.len();
    n <= MAX_UNKNOWNS && (0..TESTS).all(|test| s.refuted(test) == Ok(true))
}

/// Why there is no value.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Stop {
    /// Something else than numbers, parameters and polynomials.
    Unknown,
    /// A division by zero or a root that does not exist modulo p: other
    /// numbers may do.
    Unlucky,
}

/// Random numbers, the same at each call.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        // (splitmix64)
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
}

/// The integers modulo a prime `p = order*rest + 1` a little above 2**58,
/// in Montgomery's form: `x` stands for `x/2**64`.
struct Field {
    p: u64,
    /// `-1/p` modulo 2**64.
    neg_inverse: u64,
    one: u64,
    square: u64,
    /// A multiple of 8 without a common factor with `rest`.
    order: u64,
    rest: u64,
    /// The powers `z**n` of a number of this order.
    units: Vec<u64>,
}

impl Field {
    /// The first such prime from `order*rest + 1` on.
    fn after(order: u64, mut rest: u64) -> Field {
        loop {
            rest += 1;
            if gcd(rest, order) != 1
                || [3, 5, 7, 11, 13]
                    .iter()
                    .any(|q| (order * rest + 1).is_multiple_of(*q))
            {
                continue;
            }
            let mut f = Field::modulo(order * rest + 1);
            if !f.is_prime() {
                continue;
            }
            (f.order, f.rest) = (order, rest);
            f.units = (2..)
                .map(|g| f.powers(f.pow(f.int(g), rest), order))
                .find(|units| !units[1..].contains(&f.one))
                .expect("many numbers have the full order");
            return f;
        }
    }

    /// The numbers modulo the odd number `p`.
    fn modulo(p: u64) -> Field {
        let mut inverse = p; // (to 3 bits)
        for _ in 0..5 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inverse)));
        }
        let one = ((1u128 << 64) % u128::from(p)) as u64;
        Field {
            p,
            neg_inverse: inverse.wrapping_neg(),
            one,
            square: (u128::from(one) * u128::from(one) % u128::from(p)) as u64,
            order: 0,
            rest: 0,
            units: Vec::new(),
        }
    }

    /// Miller and Rabin's test; these bases are enough below 2**64.
    fn is_prime(&self) -> bool {
        let twos = (self.p - 1).trailing_zeros();
        [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
            .iter()
            .all(|a| {
                let mut x = self.pow(self.int(*a), (self.p - 1) >> twos);
                x == self.one
                    || (0..twos).any(|_| {
                        let found = x == self.neg(self.one);
                        x = self.mul(x, x);
                        found
                    })
            })
    }

    /// `x/2**64` for `x` below `2**64*p`.
    fn reduce(&self, x: u128) -> u64 {
        let q = (x as u64).wrapping_mul(self.neg_inverse);
        let r = ((x + u128::from(q) * u128::from(self.p)) >> 64) as u64;
        if r >= self.p { r - self.p } else { r }
    }

    fn mul(&self, a: u64, b: u64) -> u64 {
        self.reduce(u128::from(a) * u128::from(b))
    }

    fn add(&self, a: u64, b: u64) -> u64 {
        let c = a + b;
        if c >= self.p { c - self.p } else { c }
    }

    fn neg(&self, a: u64) -> u64 {
        if a == 0 { 0 } else { self.p - a }
    }

    fn sub(&self, a: u64, b: u64) -> u64 {
        self.add(a, self.neg(b))
    }

    fn int(&self, n: u64) -> u64 {
        self.mul(n % self.p, self.square)
    }

    fn pow(&self, mut a: u64, mut n: u64) -> u64 {
        let mut out = self.one;
        while n > 0 {
            if n & 1 == 1 {
                out = self.mul(out, a);
            }
            a = self.mul(a, a);
            n >>= 1;
        }
        out
    }

    /// `1, a, a**2, ...`
    fn powers(&self, a: u64, count: u64) -> Vec<u64> {
        let next = |y: &u64| Some(self.mul(*y, a));
        std::iter::successors(Some(self.one), next)
            .take(count as usize)
            .collect()
    }

    /// `sqrt(-1)`.
    fn i(&self) -> u64 {
        self.units[self.units.len() / 4]
    }

    fn power(&self, a: u64, n: i64) -> Result<u64, Stop> {
        let a = if n < 0 { self.inverse(a)? } else { a };
        Ok(self.pow(a, n.unsigned_abs()))
    }

    fn inverse(&self, a: u64) -> Result<u64, Stop> {
        if a == 0 {
            return Err(Stop::Unlucky);
        }
        Ok(self.pow(a, self.p - 2))
    }

    fn rational(&self, q: &Rational) -> Result<u64, Stop> {
        let p = Int::from(self.p);
        let word = |n: &Int| {
            let n = n.py_mod(&p).ok().and_then(|n| n.as_u64());
            n.map(|n| self.int(n)).ok_or(Stop::Unknown)
        };
        let (n, d) = (word(q.numer())?, word(q.denom())?);
        if d == self.one {
            return Ok(n);
        }
        Ok(self.mul(n, self.inverse(d)?))
    }

    fn is_square(&self, a: u64) -> bool {
        self.pow(a, (self.p - 1) / 2) == self.one
    }

    /// A root of degree `q`, a divisor of `order`.
    fn root(&self, a: u64, q: u64) -> Result<u64, Stop> {
        // a**rest is z**n, and a**(q*u) is a*z**(n*k)
        let part = self.pow(a, self.rest);
        let n = self.units.iter().position(|z| *z == part);
        let n = n.ok_or(Stop::Unlucky)? as u64;
        if !n.is_multiple_of(q) {
            return Err(Stop::Unlucky);
        }
        let u = inverse_modulo(q, self.rest);
        let k = (u128::from(q) * u128::from(u) / u128::from(self.rest)) as u64;
        let back = (self.order - n / q * k % self.order) % self.order;
        Ok(self.mul(self.pow(a, u), self.units[back as usize]))
    }
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

/// `1/a` modulo `m`, which have no common factor.
fn inverse_modulo(a: u64, m: u64) -> u64 {
    let (mut r, mut s) = ((i128::from(m), i128::from(a % m)), (0i128, 1i128));
    while r.1 != 0 {
        let q = r.0 / r.1;
        r = (r.1, r.0 - q * r.1);
        s = (s.1, s.0 - q * s.1);
    }
    s.0.rem_euclid(i128::from(m)) as u64
}

/// The constants of the system.
#[derive(Default)]
struct Constants {
    /// Parameters and other numbers that stand for themselves, and whether
    /// they occur below a root.
    atoms: Vec<(Expr, bool)>,
    /// The prime numbers below roots, and the least common multiple of the
    /// degrees: all roots of one number are powers of one.
    primes: Vec<(u64, u64)>,
    /// The sums below square roots, the inner ones first.
    radicands: Vec<Expr>,
    /// `exp(..)` and powers with a symbolic exponent.
    powers: Vec<Expr>,
    /// The least common multiple of 8 and the degrees of the roots.
    order: u64,
}

impl Constants {
    fn atom(&mut self, e: &Expr, rooted: bool) {
        match self.atoms.iter_mut().find(|(a, _)| a == e) {
            Some((_, r)) => *r |= rooted,
            None => self.atoms.push((e.clone(), rooted)),
        }
    }

    /// Notes the constants of `e`. An error if they may depend on each other
    /// in a way that SymPy does or does not see: roots of roots other than
    /// square roots, two exponentials, floats, algebraic numbers.
    fn note(&mut self, e: &Expr, v: &[Expr]) -> Result<(), Stop> {
        if e.is_Rational() || e.is_cls(C::ImaginaryUnit) || v.contains(e) {
            return Ok(());
        }
        if e.is_Add() || e.is_Mul() {
            return e.args().iter().try_for_each(|a| self.note(a, v));
        }
        if !e.is_Pow() {
            return if stands_for_itself(e) && !contains(e, v) {
                self.atom(e, false);
                Ok(())
            } else if e.is_cls(C::Exp1) {
                self.power(e)
            } else {
                Err(Stop::Unknown)
            };
        }
        let (b, x) = (e.arg(0), e.arg(1));
        if x.is_Integer() && !b.is_cls(C::Exp1) {
            return self.note(b, v);
        }
        if contains(e, v) {
            return Err(Stop::Unknown);
        }
        if !x.is_Rational() || b.is_cls(C::Exp1) {
            return self.power(e);
        }
        let q = x.q().as_u64().ok_or(Stop::Unknown)?;
        self.order = self.order / gcd(self.order, q) * q;
        if self.order > 120 {
            return Err(Stop::Unknown);
        }
        if b.is_Rational() {
            for n in [b.p(), b.q()] {
                for (p, _) in factors(&n)? {
                    if let Some((_, all)) = self.primes.iter_mut().find(|(r, _)| *r == p) {
                        *all = *all / gcd(*all, q) * q;
                    } else {
                        self.primes.push((p, q));
                    }
                }
            }
            Ok(())
        } else if stands_for_itself(b) {
            self.atom(b, true);
            Ok(())
        } else if q == 2 {
            self.note(b, v)?;
            if !self.radicands.contains(b) {
                self.radicands.push(b.clone());
            }
            Ok(())
        } else {
            Err(Stop::Unknown)
        }
    }

    fn power(&mut self, e: &Expr) -> Result<(), Stop> {
        if !self.powers.contains(e) {
            self.powers.push(e.clone());
        }
        if self.powers.len() > 1 {
            return Err(Stop::Unknown);
        }
        Ok(())
    }
}

fn contains(e: &Expr, v: &[Expr]) -> bool {
    e.free_symbols().iter().any(|x| v.contains(x))
}

/// Whether `e` is taken as a number without a relation to others.
fn stands_for_itself(e: &Expr) -> bool {
    let functions = [C::Log, C::Sin, C::Cos, C::Tan, C::Pi];
    e.is_Symbol() || functions.iter().any(|c| e.is_cls(*c))
}

/// The prime factors of a positive integer, if they are small.
fn factors(n: &Int) -> Result<Vec<(u64, i64)>, Stop> {
    let mut n = n.as_u64().filter(|n| *n > 0).ok_or(Stop::Unknown)?;
    let mut found = Vec::new();
    let mut p = 2;
    while p * p <= n {
        if p > MAX_FACTOR {
            return Err(Stop::Unknown);
        }
        let mut times = 0;
        while n.is_multiple_of(p) {
            n /= p;
            times += 1;
        }
        if times > 0 {
            found.push((p, times));
        }
        p += 1;
    }
    if n > 1 {
        found.push((n, 1));
    }
    Ok(found)
}

/// Numbers for the constants.
struct Values {
    field: Field,
    /// For each prime number below roots, its root of the least degree that
    /// all others are powers of, and that degree.
    roots: HashMap<u64, (u64, u64)>,
    known: HashMap<Expr, u64>,
}

impl Values {
    /// The value of an expression without variables.
    fn constant(&mut self, e: &Expr) -> Result<u64, Stop> {
        if let Some(c) = self.known.get(e) {
            return Ok(*c);
        }
        let c = if let Some(q) = e.is_Rational().then(|| e.as_rational()).flatten() {
            self.field.rational(&q)?
        } else if e.is_cls(C::ImaginaryUnit) {
            self.field.i()
        } else if e.is_Add() || e.is_Mul() {
            let mut all = if e.is_Add() { 0 } else { self.field.one };
            for a in e.args() {
                let a = self.constant(a)?;
                all = if e.is_Add() {
                    self.field.add(all, a)
                } else {
                    self.field.mul(all, a)
                };
            }
            all
        } else if e.is_Pow() && e.arg(1).is_Rational() {
            let (b, x) = (e.arg(0), e.arg(1));
            let (Some(p), Some(q)) = (x.p().as_i64(), x.q().as_u64()) else {
                return Err(Stop::Unknown);
            };
            let root = if q == 1 {
                self.constant(b)?
            } else if b.is_Rational() {
                let mut all = self.field.one;
                for (n, sign) in [(b.p(), 1), (b.q(), -1)] {
                    for (p, times) in factors(&n)? {
                        let (r, degree) = self.roots.get(&p).ok_or(Stop::Unknown)?;
                        let r = self.field.pow(*r, degree / q);
                        all = self.field.mul(all, self.field.power(r, sign * times)?);
                    }
                }
                all
            } else {
                let b = self.constant(b)?;
                self.field.root(b, q)?
            };
            self.field.power(root, p)?
        } else {
            return Err(Stop::Unknown);
        };
        self.known.insert(e.clone(), c);
        Ok(c)
    }

    /// The value of `e` and that of its derivative, where `at` has them for
    /// the variables.
    fn dual(&mut self, e: &Expr, v: &[Expr], at: &[(u64, u64)]) -> Result<(u64, u64), Stop> {
        if let Some(i) = v.iter().position(|v| v == e) {
            return Ok(at[i]);
        }
        if e.is_Add() {
            let mut sum = (0, 0);
            for a in e.args() {
                let a = self.dual(a, v, at)?;
                sum = (self.field.add(sum.0, a.0), self.field.add(sum.1, a.1));
            }
            return Ok(sum);
        }
        if e.is_Mul() {
            let mut all = (self.field.one, 0);
            for a in e.args() {
                let a = self.dual(a, v, at)?;
                let f = &self.field;
                let slope = f.add(f.mul(all.0, a.1), f.mul(all.1, a.0));
                all = (f.mul(all.0, a.0), slope);
            }
            return Ok(all);
        }
        if e.is_Pow() && e.arg(1).is_Integer() && !e.arg(0).is_cls(C::Exp1) {
            let n = e.arg(1).p().as_i64().ok_or(Stop::Unknown)?;
            let (b, slope) = self.dual(e.arg(0), v, at)?;
            let f = &self.field;
            if slope == 0 {
                return Ok((f.power(b, n)?, 0));
            }
            let below = f.power(b, n.checked_sub(1).ok_or(Stop::Unknown)?)?;
            let n = f.rational(&Rational::from(n))?;
            return Ok((f.mul(below, b), f.mul(f.mul(n, below), slope)));
        }
        Ok((self.constant(e)?, 0))
    }
}

impl System<'_> {
    /// Whether there is no solution modulo the prime of this test.
    fn refuted(&self, test: u64) -> Result<bool, Stop> {
        let mut constants = Constants {
            order: 8,
            ..Constants::default()
        };
        let all = [self.f, self.denom, self.head].into_iter();
        let all = all.chain(self.numers).chain(self.logs).chain(self.atans);
        for e in all {
            constants.note(e, self.v)?;
        }
        let powers: Option<Vec<Vec<u64>>> = self.monoms.iter().map(|m| self.exponents(m)).collect();
        let powers = powers.ok_or(Stop::Unknown)?;

        let mut random = Random(test << 32);
        let mut values = values(&constants, test, &mut random)?;
        let mut echelon = Echelon::new(self.monoms.len() + self.logs.len() + self.atans.len());
        let mut bad = 0;
        loop {
            match self.equation(&mut values, &powers, &mut random) {
                Ok(row) => {
                    if let Some(solvable) = echelon.add(&values.field, row) {
                        return Ok(!solvable);
                    }
                }
                Err(Stop::Unlucky) if bad < 20 => bad += 1,
                Err(stop) => return Err(stop),
            }
        }
    }

    /// The exponents of a power product of the variables.
    fn exponents(&self, m: &Expr) -> Option<Vec<u64>> {
        let mut out = vec![0; self.v.len()];
        for f in m.mul_args() {
            if f.is_cls(C::One) {
                continue;
            }
            let (b, n) = f.as_base_exp();
            let i = self.v.iter().position(|v| *v == b)?;
            out[i] += n.is_Integer().then(|| n.p().as_u64())??;
        }
        Some(out)
    }

    /// The equation for the unknowns at a random point, with the constant
    /// at the end.
    fn equation(
        &self,
        values: &mut Values,
        powers: &[Vec<u64>],
        random: &mut Random,
    ) -> Result<Vec<u64>, Stop> {
        let v = self.v;
        let mut at: Vec<(u64, u64)> = v
            .iter()
            .map(|_| (random.next() % values.field.p, 0))
            .collect();
        let slopes: Vec<u64> = self
            .numers
            .iter()
            .map(|n| Ok(values.dual(n, v, &at)?.0))
            .collect::<Result<_, Stop>>()?;
        for (at, slope) in at.iter_mut().zip(slopes) {
            at.1 = slope;
        }
        let mut row = Vec::with_capacity(powers.len() + self.logs.len() + self.atans.len() + 1);

        let head = values.dual(self.head, v, &at)?;
        let f = &values.field;
        let over = f.inverse(head.0)?;
        // the logarithmic derivatives of the variables and of 1/head
        let logs: Vec<u64> = at
            .iter()
            .map(|(x, d)| Ok(f.mul(*d, f.inverse(*x)?)))
            .collect::<Result<_, Stop>>()?;
        let last = f.neg(f.mul(head.1, over));
        let degree = powers.iter().flatten().max().copied().unwrap_or(0);
        let table: Vec<Vec<u64>> = at.iter().map(|(x, _)| f.powers(*x, degree + 1)).collect();
        for m in powers {
            let (mut value, mut slope) = (over, last);
            for (i, n) in m.iter().enumerate().filter(|(_, n)| **n > 0) {
                value = f.mul(value, table[i][*n as usize]);
                slope = f.add(slope, f.mul(f.int(*n), logs[i]));
            }
            row.push(f.mul(value, slope));
        }
        for e in self.logs {
            let (x, d) = values.dual(e, v, &at)?;
            row.push(values.field.mul(d, values.field.inverse(x)?));
        }
        for e in self.atans {
            let (x, d) = values.dual(e, v, &at)?;
            let f = &values.field;
            let norm = f.add(f.one, f.mul(x, x));
            row.push(f.mul(d, f.inverse(norm)?));
        }
        let (goal, _) = values.dual(self.f, v, &at)?;
        let (denom, _) = values.dual(self.denom, v, &at)?;
        row.push(values.field.mul(goal, denom));
        Ok(row)
    }
}

/// A prime and random numbers for the constants, for which all roots exist.
///
/// Each sum below a square root must be seen not to be a square of the
/// numbers before it: with these all roots, but this one, must have existed
/// modulo some prime. Otherwise the root is a hidden sum of other constants.
fn values(constants: &Constants, test: u64, random: &mut Random) -> Result<Values, Stop> {
    let mut rest = ((1 << 58) + test * APART) / constants.order + random.next() % (1 << 30);
    let mut genuine = vec![false; constants.radicands.len()];
    let mut squares = vec![0; constants.radicands.len()];
    for _ in 0..3000 {
        let field = Field::after(constants.order, rest);
        rest = field.rest;
        let root = |(p, q): &(u64, u64)| Ok((*p, (field.root(field.int(*p), *q)?, *q)));
        let roots: Result<_, Stop> = constants.primes.iter().map(root).collect();
        let Ok(roots) = roots else {
            continue;
        };
        let mut known = HashMap::default();
        for (a, rooted) in &constants.atoms {
            let x = random.next() % field.p;
            let x = if *rooted {
                field.pow(x, field.order)
            } else {
                x
            };
            known.insert(a.clone(), x);
        }
        for a in &constants.powers {
            known.insert(a.clone(), random.next() % field.p);
        }
        let mut values = Values {
            field,
            roots,
            known,
        };
        let mut exist = true;
        for (i, e) in constants.radicands.iter().enumerate() {
            let x = match values.constant(e) {
                Ok(x) if x != 0 => x,
                Ok(_) | Err(Stop::Unlucky) => {
                    exist = false;
                    break;
                }
                Err(stop) => return Err(stop),
            };
            if !values.field.is_square(x) {
                genuine[i] = true;
                exist = false;
                break;
            }
            squares[i] += 1;
            if squares[i] == 40 && !genuine[i] {
                return Err(Stop::Unknown);
            }
            if values.field.root(x, 2).is_err() {
                exist = false;
                break;
            }
        }
        if exist && genuine.iter().all(|g| *g) {
            return Ok(values);
        }
    }
    Err(Stop::Unknown)
}

/// The equations so far in echelon form.
struct Echelon {
    /// For each unknown the equation that starts with it, from it on and
    /// divided by its coefficient.
    pivots: Vec<Option<Vec<u64>>>,
    /// The equations that followed from the ones before.
    idle: usize,
}

impl Echelon {
    fn new(unknowns: usize) -> Echelon {
        Echelon {
            pivots: vec![None; unknowns],
            idle: 0,
        }
    }

    /// Adds an equation: `Some(false)` if it contradicts the others, and
    /// `Some(true)` if the last few brought nothing new.
    fn add(&mut self, f: &Field, row: Vec<u64>) -> Option<bool> {
        let unknowns = self.pivots.len();
        // sums of products, whose reduction is the number
        let lift = |x: u64| u128::from(x) * u128::from(f.one);
        let mut sums: Vec<u128> = row.into_iter().map(lift).collect();
        let mut pending = 0;
        for column in 0..unknowns {
            let lead = f.reduce(sums[column]);
            if lead == 0 {
                continue;
            }
            let Some(pivot) = &self.pivots[column] else {
                let inverse = f.inverse(lead).expect("not zero");
                let rest = sums[column..].iter();
                let rest = rest.map(|x| f.mul(f.reduce(*x), inverse)).collect();
                self.pivots[column] = Some(rest);
                return None;
            };
            let k = u128::from(f.neg(lead));
            for (sum, c) in sums[column..].iter_mut().zip(pivot) {
                *sum += k * u128::from(*c);
            }
            pending += 1;
            if pending == LAZY {
                pending = 0;
                for sum in &mut sums[column..] {
                    *sum = lift(f.reduce(*sum));
                }
            }
        }
        if f.reduce(sums[unknowns]) != 0 {
            return Some(false);
        }
        self.idle += 1;
        (self.idle == 3).then_some(true)
    }
}

/// What primes say about the equations `sum(c*unknown) = c'` with rational
/// coefficients, where `c'` stands in the column `unknowns`.
pub(super) enum Hint {
    /// They contradict each other (wrong about once in 2**100 systems).
    Unsolvable,
    /// The unknowns that are not zero in the solution where the free ones are
    /// zero, and the numbers of equations that are enough for them.
    Needed(Vec<usize>, Vec<usize>),
}

/// Solves sparse equations modulo a prime. As in a reduced echelon form, an
/// unknown is free if the ones after it can make up for it. A contradiction
/// has to come out for each of the [`TESTS`]. `None` if a prime divides a
/// denominator or the primes disagree.
pub(super) fn hint(rows: &[Vec<(usize, Rational)>], unknowns: usize) -> Option<Hint> {
    let hint = |test: u64| {
        let f = Field::after(8, ((1 << 58) + test * APART) / 8);
        hint_modulo(&f, rows, unknowns)
    };
    let first = hint(0)?;
    let agreed = !matches!(first, Hint::Unsolvable)
        || (1..TESTS).all(|test| matches!(hint(test), Some(Hint::Unsolvable)));
    agreed.then_some(first)
}

fn hint_modulo(f: &Field, rows: &[Vec<(usize, Rational)>], unknowns: usize) -> Option<Hint> {
    let mut pivots: Vec<Option<Vec<(usize, u64)>>> = vec![None; unknowns];
    let mut used = Vec::new();
    // the row at work: its numbers, and which columns have one
    let mut work = vec![0u64; unknowns + 1];
    for (number, row) in rows.iter().enumerate() {
        let mut heap = std::collections::BinaryHeap::new();
        let mut there = vec![false; unknowns + 1];
        for (i, c) in row {
            work[*i] = f.rational(c).ok()?;
            there[*i] = true;
            heap.push(Reverse(*i));
        }
        while let Some(Reverse(column)) = heap.pop() {
            let lead = std::mem::take(&mut work[column]);
            if lead == 0 {
                there[column] = false;
                continue;
            }
            if column == unknowns {
                return Some(Hint::Unsolvable);
            }
            let Some(pivot) = &pivots[column] else {
                let inverse = f.inverse(lead).ok()?;
                let mut out = vec![(column, f.one)];
                while let Some(Reverse(i)) = heap.pop() {
                    let c = std::mem::take(&mut work[i]);
                    if c != 0 {
                        out.push((i, f.mul(c, inverse)));
                    }
                }
                pivots[column] = Some(out);
                used.push(number);
                break;
            };
            there[column] = false;
            let k = f.neg(lead);
            for (i, c) in &pivot[1..] {
                if !there[*i] {
                    there[*i] = true;
                    heap.push(Reverse(*i));
                }
                work[*i] = f.add(work[*i], f.mul(k, *c));
            }
        }
    }
    let mut values = vec![0; unknowns];
    let mut needed = Vec::new();
    for (column, row) in pivots.iter().enumerate().rev() {
        let Some(row) = row else { continue };
        let mut value = 0;
        for (i, c) in &row[1..] {
            value = if *i == unknowns {
                f.add(value, *c)
            } else {
                f.sub(value, f.mul(*c, values[*i]))
            };
        }
        values[column] = value;
        if value != 0 {
            needed.push(column);
        }
    }
    needed.reverse();
    Some(Hint::Needed(needed, used))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roots_modulo_a_prime() {
        for (order, q) in [(8, 2), (24, 2), (24, 3), (24, 6), (40, 5)] {
            let f = Field::after(order, (1 << 58) / order);
            assert_eq!(f.mul(f.i(), f.i()), f.neg(f.one));
            for n in 2..50 {
                let a = f.pow(f.int(n), q);
                let r = f.root(a, q).expect("a power");
                assert_eq!(f.pow(r, q), a, "{n}**{q}, order {order}");
            }
            let missing = (2..50).filter(|n| f.root(f.int(*n), q).is_err());
            assert!(missing.count() > 0);
        }
    }

    #[test]
    fn hints_for_rational_systems() {
        let q = |n: i64| Rational::from(n);
        // a + 2*b = 5, b + c = 0: c is free, so b = 0
        let rows = [
            vec![(0, q(1)), (1, q(2)), (3, q(5))],
            vec![(1, q(1)), (2, q(1))],
        ];
        let Some(Hint::Needed(needed, used)) = hint(&rows, 3) else {
            panic!("a solution")
        };
        assert_eq!((needed, used), (vec![0], vec![0, 1]));
        // a = 1, a = 2
        let rows = [vec![(0, q(1)), (1, q(1))], vec![(0, q(1)), (1, q(2))]];
        assert!(matches!(hint(&rows, 1), Some(Hint::Unsolvable)));
        let p = Field::after(8, (1 << 58) / 8).p as i64;
        // a = 1, (1 + p)*a = 1: a contradiction, but not modulo p
        let rows = [vec![(0, q(1)), (1, q(1))], vec![(0, q(p + 1)), (1, q(1))]];
        assert!(matches!(hint(&rows, 1), Some(Hint::Needed(..))));
        // p*a = 1: a contradiction modulo p only
        let rows = [vec![(0, q(p)), (1, q(1))]];
        assert!(hint(&rows, 1).is_none());
    }
}
