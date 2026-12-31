//! Determinants, echelon forms, characteristic polynomials and products of
//! dense matrices over ZZ, QQ and GF(p).
//!
//! The entries of the results are minors (or sums of them), which
//! Hadamard's inequality bounds. So they are computed modulo enough primes
//! below `2**31` and put together by the Chinese remainder theorem. That a
//! number is 0 modulo all these primes then means that it is 0, so the
//! same steps modulo every prime are those of the integers.

use std::cell::RefCell;

use rsympy_num::{Int, Rational};

use crate::domain::Dom;
use crate::el::El;
use crate::rings::PolyElem;

type Rows = Vec<Vec<El>>;

/// A matrix of integers, row by row.
struct Matrix {
    rows: usize,
    cols: usize,
    /// Empty if one does not fit.
    small: Vec<i64>,
    big: Vec<Int>,
}

impl Matrix {
    fn new(rows: usize, cols: usize, big: Vec<Int>) -> Matrix {
        let small: Option<Vec<i64>> = big.iter().map(Int::as_i64).collect();
        Matrix {
            rows,
            cols,
            small: small.unwrap_or_default(),
            big,
        }
    }

    /// A matrix over ZZ, or over QQ with each row times a number.
    fn of(a: &[Vec<El>], k: &Dom) -> Option<(Matrix, Vec<Int>)> {
        let cols = a.first()?.len();
        if cols == 0 {
            return None;
        }
        let mut all = Vec::with_capacity(a.len() * cols);
        let mut scale = vec![];
        for row in a {
            match k {
                Dom::ZZ => {
                    for c in row {
                        let El::Int(c) = c else { return None };
                        all.push(c.clone());
                    }
                }
                Dom::QQ => {
                    let mut den = Int::ONE;
                    for c in row {
                        let El::Rat(c) = c else { return None };
                        if !c.is_integer() {
                            den = den.lcm(c.denom());
                        }
                    }
                    for c in row {
                        let El::Rat(c) = c else { return None };
                        all.push(if *c.denom() == den {
                            c.numer().clone()
                        } else {
                            c.numer() * &den.div_exact(c.denom())
                        });
                    }
                    scale.push(den);
                }
                _ => return None,
            }
        }
        Some((Matrix::new(a.len(), cols, all), scale))
    }

    /// The matrix modulo p.
    fn modulo(&self, p: u64) -> Vec<u64> {
        if self.small.is_empty() {
            let q = Int::from(p);
            let one = |c: &Int| match c.as_i64() {
                Some(c) => c.rem_euclid(p as i64) as u64,
                None => c.py_mod(&q).expect("p > 0").as_u64().expect("less than p"),
            };
            self.big.iter().map(one).collect()
        } else {
            let one = |c: &i64| c.rem_euclid(p as i64) as u64;
            self.small.iter().map(one).collect()
        }
    }

    /// The binary logarithms of the lengths of the rows, but at least 0.
    fn row_sizes(&self) -> Vec<f64> {
        let rows = self.big.chunks(self.cols);
        rows.map(|r| length(&mut r.iter())).collect()
    }

    /// Bits that no minor needs more of (without its sign).
    fn minor_bits(&self) -> f64 {
        let by_rows: f64 = self.row_sizes().iter().sum();
        let mut columns: Vec<f64> = (0..self.cols)
            .map(|j| length(&mut self.big[j..].iter().step_by(self.cols)))
            .collect();
        columns.sort_by(|a, b| b.total_cmp(a));
        let by_columns: f64 = columns.iter().take(self.rows).sum();
        by_rows.min(by_columns) + 1.0
    }
}

/// `log2` of the Euclidean length, a little more than it is.
pub(crate) fn length(v: &mut dyn Iterator<Item = &Int>) -> f64 {
    let (mut top, mut sum) = (0i64, 0f64);
    for c in v {
        if c.is_zero() {
            continue;
        }
        let (m, e) = match c.as_i64() {
            Some(c) => (c as f64, 0),
            None => {
                let (m, e) = c.frexp_abs();
                (m, e as i64)
            }
        };
        // sum * 4**top
        if e > top {
            sum *= 0.25f64.powi((e - top).min(1000) as i32);
            top = e;
        }
        sum += m * m * 0.25f64.powi((top - e).min(1000) as i32);
    }
    if sum == 0.0 {
        return 0.0;
    }
    (sum.log2() / 2.0 + top as f64).max(0.0) + 1e-6
}

type Primes = RefCell<Vec<u64>>;

thread_local! {
    /// Primes below `2**31`, from the largest one down.
    static PRIMES: Primes = const { RefCell::new(vec![]) };
    /// Primes below `2**29`, of which 62 products can be added up.
    static SHORT: Primes = const { RefCell::new(vec![]) };
}

/// The i-th of the primes below `2**31`.
pub(crate) fn prime(i: usize) -> u64 {
    PRIMES.with(|all| below(all, 31, i))
}

/// The i-th of the primes below `2**29`.
fn short_prime(i: usize) -> u64 {
    SHORT.with(|all| below(all, 29, i))
}

fn below(all: &Primes, bits: u32, i: usize) -> u64 {
    let all = &mut *all.borrow_mut();
    {
        while all.len() <= i {
            // (2**31 - 1 divides more numbers than others do)
            let mut p = all.last().map_or((1u64 << bits) - 1, |p| *p) - 2;
            while !rsympy_ntheory::isprime(&Int::from(p)) {
                p -= 2;
            }
            all.push(p);
        }
        all[i]
    }
}

pub(crate) fn invert(a: u64, p: u64) -> u64 {
    crate::divide::invert(a, p).expect("a prime")
}

/// `r += c*b` for sums below `p**2`.
#[inline]
pub(crate) fn add_row(r: &mut [u64], c: u64, b: &[u64], square: u64) {
    for (o, &b) in r.iter_mut().zip(b) {
        let v = *o + c * b;
        *o = if v >= square { v - square } else { v };
    }
}

/// The sums of so many products of numbers below `2**29` fit a word.
const LAZY: usize = 62;

/// `r += c*b` for numbers below `2**29`, without a remainder.
#[inline]
fn add_lazily(r: &mut [u64], c: u64, b: &[u64]) {
    // (the processor multiplies halves of words several at a time)
    let half = u64::from(u32::MAX);
    for (o, &b) in r.iter_mut().zip(b) {
        *o += (c & half) * (b & half);
    }
}

/// How an elimination went: the column of each pivot and the row it was
/// found in, or the row first where the rows are taken one by one.
pub(crate) type Steps = Vec<(usize, usize)>;

/// Gauss' algorithm modulo p, with the first row that is not 0 as the next
/// pivot row: the steps and the product of the pivots. With `reduced` the
/// other entries of the pivots' columns become 0, and the matrix what
/// `ddm_irref_den` gives. For `p < 2**29`.
fn eliminate(a: &mut [u64], cols: usize, p: u64, reduced: bool) -> (Steps, u64) {
    let rows = a.len() / cols;
    let mut steps = Steps::new();
    let (mut i, mut den) = (0, 1);
    for j in 0..cols {
        if i == rows {
            break;
        }
        let mut found = None;
        for r in i..rows {
            let c = &mut a[r * cols + j];
            *c %= p;
            if *c != 0 {
                found = Some(r);
                break;
            }
        }
        let Some(r) = found else { continue };
        if r != i {
            let (x, y) = a.split_at_mut(r * cols);
            x[i * cols..(i + 1) * cols].swap_with_slice(&mut y[..cols]);
        }
        let (above, rest) = a.split_at_mut(i * cols);
        let (row, below) = rest.split_at_mut(cols);
        let inv = invert(row[j], p);
        den = den * row[j] % p;
        row[..j].fill(0);
        for c in &mut row[j..] {
            *c = *c % p * inv % p;
        }
        let row = &row[j..];
        let clear = |r: &mut [u64]| {
            let c = r[j] % p;
            if c != 0 {
                add_lazily(&mut r[j..], p - c, row);
            }
            r[j] = 0;
        };
        below.chunks_exact_mut(cols).for_each(clear);
        if reduced {
            above.chunks_exact_mut(cols).for_each(clear);
        }
        steps.push((j, r));
        i += 1;
        if i % LAZY == 0 {
            a.iter_mut().for_each(|c| *c %= p);
        }
    }
    if reduced {
        a[..i * cols].iter_mut().for_each(|c| *c = *c % p * den % p);
        a[i * cols..].fill(0);
    }
    (steps, den)
}

/// The numbers with given remainders, from `-m/2` to `m/2` for the product
/// m of the primes.
pub(crate) struct Crt {
    primes: Vec<u64>,
    /// `1/(p0*...*pi-1)` modulo pi.
    inverse: Vec<u64>,
    /// `p0*...*pj` modulo pi.
    products: Vec<Vec<u64>>,
    pub(crate) m: Int,
}

impl Crt {
    pub(crate) fn new(primes: Vec<u64>) -> Crt {
        let mut products = vec![];
        let mut inverse = vec![];
        for (i, &p) in primes.iter().enumerate() {
            let mut all = 1;
            let row: Vec<u64> = primes[..i]
                .iter()
                .map(|q| {
                    let before = all;
                    all = all * (q % p) % p;
                    before
                })
                .collect();
            products.push(row);
            inverse.push(invert(all, p));
        }
        let m = primes.iter().fold(Int::ONE, |m, &p| m * Int::from(p));
        Crt {
            primes,
            inverse,
            products,
            m,
        }
    }

    pub(crate) fn number(&self, rest: &[u64]) -> Int {
        // x = d0 + p0*(d1 + p1*(d2 + ...))
        let mut digits: Vec<u64> = Vec::with_capacity(rest.len());
        for (i, (&r, &p)) in rest.iter().zip(&self.primes).enumerate() {
            let mut have = 0;
            for (d, q) in digits.iter().zip(&self.products[i]) {
                have = (have + d % p * q) % p;
            }
            digits.push((r + p - have) % p * self.inverse[i] % p);
        }
        let mut words = vec![0u64; rest.len().div_ceil(2) + 1];
        let mut used = 0;
        for (&d, &p) in digits.iter().zip(&self.primes).rev() {
            let mut carry = u128::from(d);
            for w in &mut words[..used] {
                let t = u128::from(*w) * u128::from(p) + carry;
                (*w, carry) = (t as u64, t >> 64);
            }
            if carry != 0 {
                words[used] = carry as u64;
                used += 1;
            }
        }
        let x = Int::from_ubig(rsympy_num::limbs::of_words(&words[..used]));
        if &x + &x > self.m { x - &self.m } else { x }
    }
}

/// Runs `f` modulo enough primes and puts the numbers together.
///
/// A prime that divides a number which is not 0 may find a pivot later than
/// the integers do, never earlier: such primes are left out.
pub(crate) fn lifted(bits: f64, f: impl Fn(u64) -> (Steps, Vec<u64>)) -> (Steps, Vec<Int>) {
    // (each has more than 30.99 bits)
    lifted_from(prime, ((bits + 1.0) / 30.99).ceil() as usize, f)
}

/// The same with primes below `2**29`.
fn lifted_short(bits: f64, f: impl Fn(u64) -> (Steps, Vec<u64>)) -> (Steps, Vec<Int>) {
    lifted_from(short_prime, short_primes(bits), f)
}

/// How many primes below `2**29` numbers of so many bits need.
fn short_primes(bits: f64) -> usize {
    ((bits + 1.0) / 28.99).ceil() as usize
}

fn lifted_from(
    prime: fn(usize) -> u64,
    count: usize,
    f: impl Fn(u64) -> (Steps, Vec<u64>),
) -> (Steps, Vec<Int>) {
    let mut steps: Option<Steps> = None;
    let (mut primes, mut all) = (vec![], Vec::with_capacity(count));
    for i in 0.. {
        let p = prime(i);
        let (s, v) = f(p);
        match &steps {
            Some(best) if later(&s, best) => continue,
            Some(best) if *best == s => {}
            _ => {
                steps = Some(s);
                primes.clear();
                all.clear();
            }
        }
        primes.push(p);
        all.push(v);
        if all.len() == count {
            break;
        }
    }
    let crt = Crt::new(primes);
    let mut rest = vec![0; all.len()];
    let numbers = (0..all[0].len())
        .map(|i| {
            for (r, v) in rest.iter_mut().zip(&all) {
                *r = v[i];
            }
            if rest.iter().all(|&r| r == 0) {
                Int::ZERO
            } else {
                crt.number(&rest)
            }
        })
        .collect();
    (steps.expect("one prime or more"), numbers)
}

/// Whether the first difference of `a` is a later pivot, or a missing one.
fn later(a: &Steps, b: &Steps) -> bool {
    match a.iter().zip(b).find(|(a, b)| a != b) {
        Some((a, b)) => a > b,
        None => a.len() < b.len(),
    }
}

/// The determinant of a matrix whose minors are below `2**62` (Bareiss).
fn small_det(a: &Matrix) -> Int {
    let n = a.rows;
    let mut v = a.small.clone();
    let (mut last, mut negative) = (1i64, false);
    for c in 0..n - 1 {
        if v[c * n + c] == 0 {
            let Some(r) = (c + 1..n).find(|r| v[r * n + c] != 0) else {
                return Int::ZERO;
            };
            for j in c..n {
                v.swap(c * n + j, r * n + j);
            }
            negative = !negative;
        }
        let (head, below) = v.split_at_mut((c + 1) * n);
        let row = &head[c * n + c..];
        for r in below.chunks_exact_mut(n) {
            let r = &mut r[c..];
            let x = r[0];
            for (o, &b) in r.iter_mut().zip(row).skip(1) {
                let e = i128::from(*o) * i128::from(row[0]) - i128::from(x) * i128::from(b);
                *o = match i64::try_from(e) {
                    Ok(e) => e / last,
                    Err(_) => (e / i128::from(last)) as i64,
                };
            }
        }
        last = row[0];
    }
    let d = v[n * n - 1];
    Int::from(if negative { -d } else { d })
}

/// The determinant of a square matrix over ZZ or QQ.
pub fn det(a: &[Vec<El>], k: &Dom) -> Option<El> {
    let (a, scale) = Matrix::of(a, k)?;
    let n = a.rows;
    let bits = a.minor_bits();
    let d = if bits < 62.0 && !a.small.is_empty() {
        small_det(&a)
    } else if n < 6 {
        return None;
    } else {
        let one = |p: u64| {
            let mut v = a.modulo(p);
            let (steps, den) = eliminate(&mut v, n, p, false);
            // (each swap changes the sign)
            let swaps = steps.iter().enumerate().filter(|(i, (_, r))| i != r);
            let den = match swaps.count() % 2 {
                _ if steps.len() < n => 0,
                1 => (p - den) % p,
                _ => den,
            };
            (Steps::new(), vec![den])
        };
        lifted_short(bits, one).1.pop()?
    };
    Some(if scale.is_empty() {
        El::Int(d)
    } else {
        let den = scale.iter().fold(Int::ONE, |d, s| d * s);
        El::Rat(Rational::new(d, den).expect("not 0"))
    })
}

/// The rank of a matrix of integers, whose rows have the same length.
pub fn rank(a: &[Vec<Int>]) -> usize {
    let cols = a.first().map_or(0, Vec::len);
    if cols == 0 {
        return 0;
    }
    let a = Matrix::new(a.len(), cols, a.concat());
    // a minor of that size is not 0: it is not 0 modulo all of these primes
    let mut rank = 0;
    for i in 0..short_primes(a.minor_bits()) {
        let p = short_prime(i);
        rank = rank.max(eliminate(&mut a.modulo(p), cols, p, false).0.len());
        rsympy_num::limit::check();
        if rank == cols.min(a.rows) {
            break;
        }
    }
    rank
}

fn echelon(a: &Matrix) -> (Vec<Int>, Vec<usize>) {
    let one = |p: u64| {
        let mut v = a.modulo(p);
        let (steps, _) = eliminate(&mut v, a.cols, p, true);
        (steps, v)
    };
    let (steps, v) = lifted_short(a.minor_bits(), one);
    (v, steps.into_iter().map(|(j, _)| j).collect())
}

/// Whether the primes are worth it for a matrix of this shape.
fn worth(a: &[Vec<El>]) -> bool {
    a.len() >= 5 && a[0].len() >= 5
}

/// `ddm_irref_den` over ZZ: the matrix, the denominator and the pivots.
pub fn rref_den(a: &[Vec<El>], k: &Dom) -> Option<(Rows, El, Vec<usize>)> {
    if !k.is_zz() || a.is_empty() || !worth(a) {
        return None;
    }
    let (a, _) = Matrix::of(a, k)?;
    let (v, pivots) = echelon(&a);
    let den = pivots.first().map_or(Int::ONE, |&j| v[j].clone());
    let rows = v.chunks(a.cols);
    let rows = rows.map(|r| r.iter().cloned().map(El::Int).collect());
    Some((rows.collect(), El::Int(den), pivots))
}

/// A row of a sparse matrix: columns and entries, in the order of a dict.
pub type Entries = Vec<(usize, El)>;

/// `sdm_rref_den` over ZZ, for rows in the order it takes them: the rows by
/// their pivots without the entries for these, the denominator and the
/// pivots. Nothing for matrices that are small or mostly 0.
pub fn sparse_rref_den(rows: &[&Entries], cols: usize) -> Option<(Vec<Entries>, El, Vec<usize>)> {
    let entries: usize = rows.iter().map(|r| r.len()).sum();
    if rows.len() < 5 || cols < 5 || 4 * entries < rows.len() * cols {
        return None;
    }
    let mut all = vec![Int::ZERO; rows.len() * cols];
    for (row, r) in all.chunks_mut(cols).zip(rows) {
        for (j, c) in r.iter() {
            let El::Int(c) = c else { return None };
            row[*j] = c.clone();
        }
    }
    let a = Matrix::new(rows.len(), cols, all);
    let start = rows.iter().map(|r| r.iter().map(|(j, _)| *j).collect());
    let start: Vec<Vec<usize>> = start.collect();
    let orders = RefCell::new(None);
    let one = |p: u64| {
        let mut v = a.modulo(p);
        let mut orders = orders.borrow_mut();
        // (the first prime is nearly always one that stays)
        let track = orders.is_none();
        if let Some((steps, _)) = &*orders {
            let mut v = v.clone();
            if let Some(den) = by_steps(&mut v, cols, p, steps) {
                let mut out = Vec::with_capacity(steps.len() * cols + 1);
                out.push(den);
                for (r, _) in steps {
                    out.extend(v[r * cols..(r + 1) * cols].iter().map(|c| c * den % p));
                }
                return (steps.clone(), out);
            }
        }
        let mut order = if track { start.clone() } else { vec![] };
        let (steps, den) = by_rows(&mut v, cols, p, &mut order);
        if track {
            *orders = Some((steps.clone(), order));
        }
        let mut out = Vec::with_capacity(steps.len() * cols + 1);
        out.push(den);
        for (r, _) in &steps {
            out.extend(v[r * cols..(r + 1) * cols].iter().map(|c| c * den % p));
        }
        (steps, out)
    };
    let (steps, v) = lifted_short(a.minor_bits(), one);
    let (seen, order) = orders.into_inner().expect("a prime");
    if seen != steps {
        return None;
    }
    let mut place: Vec<usize> = (0..steps.len()).collect();
    place.sort_by_key(|&i| steps[i].1);
    let den = El::Int(v[0].clone());
    let mut out = Vec::with_capacity(steps.len());
    for &i in &place {
        let row = &v[1 + i * cols..][..cols];
        let entry = |&j: &usize| (j, El::Int(row[j].clone()));
        let entries: Entries = order[steps[i].0].iter().map(entry).collect();
        if entries.iter().any(|(_, c)| !c.truthy()) {
            return None;
        }
        // (the pivot itself is not in it)
        if row.iter().filter(|c| !c.is_zero()).count() != entries.len() + 1 {
            return None;
        }
        out.push(entries);
    }
    Some((out, den, place.iter().map(|&i| steps[i].1).collect()))
}

/// Gauss' and Jordan's algorithm modulo p that takes one row after the
/// other. Rows that are 0 in the end have no step. `order` holds the columns
/// of the entries that are not 0 as SymPy's dicts do: what is added goes
/// to the end, in ascending order; it stays empty if it was.
fn by_rows(a: &mut [u64], cols: usize, p: u64, order: &mut [Vec<usize>]) -> (Steps, u64) {
    let (rows, square) = (a.len() / cols, p * p);
    let (mut steps, mut den) = (Steps::new(), 1);
    let update = |order: &mut [Vec<usize>], r: usize, row: &[u64]| {
        if let Some(order) = order.get_mut(r) {
            order.retain(|&j| row[j] != 0);
            if order.len() < row.iter().filter(|c| **c != 0).count() {
                let mut had = vec![false; row.len()];
                order.iter().for_each(|&j| had[j] = true);
                order.extend((0..row.len()).filter(|&j| row[j] != 0 && !had[j]));
            }
        }
    };
    for r in 0..rows {
        let (before, rest) = a.split_at_mut(r * cols);
        let row = &mut rest[..cols];
        for (r, j) in &steps {
            // (a pivot's column is 0 in the other pivots' rows)
            let c = row[*j] % p;
            if c != 0 {
                add_row(row, p - c, &before[r * cols..][..cols], square);
            }
        }
        row.iter_mut().for_each(|c| *c %= p);
        update(order, r, row);
        let Some(j) = row.iter().position(|c| *c != 0) else {
            continue;
        };
        let inv = invert(row[j], p);
        den = den * row[j] % p;
        row.iter_mut().for_each(|c| *c = *c * inv % p);
        for (r, _) in &steps {
            let above = &mut before[r * cols..][..cols];
            let c = above[j];
            if c != 0 {
                add_row(above, p - c, row, square);
                above.iter_mut().for_each(|c| *c %= p);
                update(order, *r, above);
            }
        }
        steps.push((r, j));
    }
    for (r, j) in &steps {
        if let Some(order) = order.get_mut(*r) {
            order.retain(|i| i != j);
        }
    }
    (steps, den)
}

/// The same with the pivots that another prime had, and the product of the
/// pivots; nothing if this one has others. All rows are changed at once, so
/// that few remainders are taken.
fn by_steps(a: &mut [u64], cols: usize, p: u64, steps: &Steps) -> Option<u64> {
    let rows = a.len() / cols;
    let mut pivots = vec![false; rows];
    steps.iter().for_each(|(r, _)| pivots[*r] = true);
    let mut rest: Vec<usize> = (0..rows).rev().filter(|r| !pivots[*r]).collect();
    let mut den = 1;
    let zero = |a: &[u64], r: usize| a[r * cols..(r + 1) * cols].iter().all(|c| c % p == 0);
    for (n, &(r, j)) in steps.iter().enumerate() {
        // (a row that depends on those before it is 0 by now)
        while let Some(d) = rest.pop_if(|d| *d < r) {
            if !zero(a, d) {
                return None;
            }
        }
        let (above, now) = a.split_at_mut(r * cols);
        let (row, below) = now.split_at_mut(cols);
        row.iter_mut().for_each(|c| *c %= p);
        if row.iter().position(|c| *c != 0) != Some(j) {
            return None;
        }
        let inv = invert(row[j], p);
        den = den * row[j] % p;
        row.iter_mut().for_each(|c| *c = *c * inv % p);
        for other in above
            .chunks_exact_mut(cols)
            .chain(below.chunks_exact_mut(cols))
        {
            let c = other[j] % p;
            if c != 0 {
                add_lazily(other, p - c, row);
            }
        }
        if (n + 1) % LAZY == 0 {
            a.iter_mut().for_each(|c| *c %= p);
        }
    }
    a.iter_mut().for_each(|c| *c %= p);
    rest.iter().all(|r| zero(a, *r)).then_some(den)
}

/// `ddm_irref` over QQ: the reduced echelon form and the pivots.
pub fn rref(a: &[Vec<El>], k: &Dom) -> Option<(Rows, Vec<usize>)> {
    if !k.is_qq() || a.is_empty() || !worth(a) {
        return None;
    }
    let (a, _) = Matrix::of(a, k)?;
    let (v, pivots) = echelon(&a);
    let den = pivots.first().map_or(Int::ONE, |&j| v[j].clone());
    let one = |c: &Int| {
        El::Rat(if c.is_zero() {
            Rational::ZERO
        } else {
            Rational::new(c.clone(), den.clone()).expect("not 0")
        })
    };
    let rows = v.chunks(a.cols).map(|r| r.iter().map(one).collect());
    Some((rows.collect(), pivots))
}

/// Solves `A*X = B` over QQ for `[A | B]` with an invertible `A`: X, and
/// whether no leading minor of `A` is 0. Nothing if `A` is not invertible,
/// or if the primes take longer than `other` steps with fractions (each as
/// long as a thousand of theirs).
pub fn solve(a: &[Vec<El>], other: f64) -> Option<(Rows, bool)> {
    let n = a.len();
    if n == 0 || a[0].len() <= n {
        return None;
    }
    let (a, _) = Matrix::of(a, &Dom::QQ)?;
    let bits = a.minor_bits();
    let steps = (n * n) as f64 * a.cols as f64;
    if steps * short_primes(bits) as f64 > 1000.0 * other {
        return None;
    }
    let right = |v: &[u64]| -> Vec<u64> {
        let rows = v.chunks(a.cols);
        rows.flat_map(|r| &r[n..]).copied().collect()
    };
    let one = |p: u64| {
        let mut v = a.modulo(p);
        let (steps, den) = eliminate(&mut v, a.cols, p, true);
        let mut out = right(&v);
        out.push(den);
        (steps, out)
    };
    let (steps, mut x) = lifted_short(bits, one);
    if steps.len() < n || steps[n - 1].0 >= n {
        return None;
    }
    let den = x.pop()?;
    let number = |c: &Int| El::Rat(Rational::new(c.clone(), den.clone()).expect("not 0"));
    let rows = x.chunks(a.cols - n).map(|r| r.iter().map(number).collect());
    let leading = steps.iter().enumerate().all(|(i, s)| s.1 == i);
    Some((rows.collect(), leading))
}

/// The characteristic polynomial modulo p, by a Hessenberg matrix: the
/// coefficients from the leading one down.
fn charpoly_mod(a: &mut [u64], n: usize, p: u64) -> Vec<u64> {
    let square = p * p;
    for c in 0..n.saturating_sub(2) {
        let Some(r) = (c + 1..n).find(|r| a[r * n + c] != 0) else {
            continue;
        };
        if r != c + 1 {
            for j in 0..n {
                a.swap(r * n + j, (c + 1) * n + j);
            }
            for i in 0..n {
                a.swap(i * n + r, i * n + c + 1);
            }
        }
        let inv = invert(a[(c + 1) * n + c], p);
        // row r -= m*row(c+1), column(c+1) += m*column r
        let (head, below) = a.split_at_mut((c + 2) * n);
        let row = &head[(c + 1) * n..];
        let mut m = vec![0; n];
        for (r, m) in below.chunks_exact_mut(n).zip(&mut m[c + 2..]) {
            *m = r[c] * inv % p;
            if *m != 0 {
                add_row(&mut r[c..], p - *m, &row[c..], square);
                r[c..].iter_mut().for_each(|c| *c %= p);
            }
        }
        for row in a.chunks_exact_mut(n) {
            let mut s = row[c + 1];
            for (&x, &m) in row[c + 2..].iter().zip(&m[c + 2..]) {
                s += x * m;
                if s >= square {
                    s -= square;
                }
            }
            row[c + 1] = s % p;
        }
    }
    // the polynomials of the leading submatrices, from the constant term up
    let mut all: Vec<Vec<u64>> = vec![vec![1]];
    for i in 0..n {
        let mut f = vec![0; i + 2];
        f[1..].copy_from_slice(&all[i]);
        let minus = (p - a[i * n + i]) % p;
        add_row(&mut f, minus, &all[i], square);
        let mut below = 1;
        for j in (0..i).rev() {
            below = below * a[(j + 1) * n + j] % p;
            if below == 0 {
                break;
            }
            let c = below * a[j * n + i] % p;
            add_row(&mut f, (p - c) % p, &all[j], square);
        }
        f.iter_mut().for_each(|c| *c %= p);
        all.push(f);
    }
    let mut f = all.pop().expect("n + 1 polynomials");
    f.reverse();
    f
}

/// The characteristic polynomial of a square matrix over ZZ.
pub fn charpoly(a: &[Vec<El>], k: &Dom) -> Option<Vec<El>> {
    if !k.is_zz() || a.len() < 4 {
        return None;
    }
    let (a, _) = Matrix::of(a, k)?;
    // the coefficient of x**(n - i) is a sum of `n over i` minors
    let n = a.rows;
    let mut sizes = a.row_sizes();
    sizes.sort_by(|a, b| b.total_cmp(a));
    let (mut most, mut minor, mut binomial) = (0f64, 0f64, 0f64);
    for (i, size) in sizes.iter().enumerate() {
        minor += size;
        binomial += ((n - i) as f64 / (i + 1) as f64).log2();
        most = most.max(minor + binomial);
    }
    let f = charpoly_of(&a, most + 1.0);
    Some(f.into_iter().map(El::Int).collect())
}

/// The characteristic polynomial, whose coefficients have so many bits.
fn charpoly_of(a: &Matrix, bits: f64) -> Vec<Int> {
    let one = |p: u64| {
        let v = charpoly_mod(&mut a.modulo(p), a.rows, p);
        (Steps::new(), v)
    };
    lifted(bits, one).1
}

/// The characteristic polynomial of a square matrix over a polynomial ring
/// with integer coefficients.
///
/// Its generators become powers of two (Kronecker's substitution) that are
/// so far apart that the coefficients can be read from the bits of the
/// answer. So the terms of its elements are not in the order that sums and
/// products of SymPy's dicts would have.
pub fn charpoly_of_polynomials(a: &[Vec<El>], k: &Dom) -> Option<Vec<El>> {
    let Dom::Poly(ring) = k else { return None };
    let n = a.len();
    if !ring.domain.is_zz() || n < 4 {
        return None;
    }
    // No degree of the answer is above the sum over the rows, no coefficient
    // above the product of 1 + the sum of all coefficients in a row.
    let mut degrees = vec![0i64; ring.symbols.len()];
    let mut bits = 2.0;
    for row in a {
        let mut most = vec![0i64; degrees.len()];
        let mut sum = 1.0;
        for e in row {
            let El::Poly(e) = e else { return None };
            for (m, c) in e.d.iter() {
                let El::Int(c) = c else { return None };
                sum += c.as_i64()?.unsigned_abs() as f64;
                if m.iter().any(|&d| d < 0) {
                    return None;
                }
                for (most, &d) in most.iter_mut().zip(m) {
                    *most = d.max(*most);
                }
            }
        }
        bits += f64::log2(sum);
        for (all, d) in degrees.iter_mut().zip(most) {
            *all = all.checked_add(d)?;
        }
    }
    let bits = bits.ceil() as u64 + 1;
    let mut places = 1u64;
    let mut strides = vec![0; degrees.len()];
    for (stride, &d) in strides.iter_mut().zip(&degrees).rev() {
        *stride = places;
        places = places.checked_mul(d as u64 + 1)?;
    }
    if places.checked_mul(bits)? > 6000 {
        return None;
    }
    let at = |m: &[i64]| -> u64 { m.iter().zip(&strides).map(|(&d, s)| d as u64 * s).sum() };
    let mut all = Vec::with_capacity(n * n);
    for e in a.iter().flatten() {
        let El::Poly(e) = e else { return None };
        let term = |(m, c): (&Vec<i64>, &El)| match c {
            El::Int(c) => c << (at(m) * bits),
            _ => Int::ZERO, // (not there: see above)
        };
        all.push(e.d.iter().map(term).sum());
    }
    let f = charpoly_of(&Matrix::new(n, n, all), (places * bits) as f64);
    let one = Int::ONE;
    let (all, half, mask) = (&one << bits, &one << (bits - 1), (&one << bits) - &one);
    let read = |mut c: Int| {
        let mut terms = vec![];
        let mut place = 0;
        while !c.is_zero() {
            let mut digit = &c & &mask;
            if digit >= half {
                digit = digit - &all;
            }
            c = (c - &digit) >> bits;
            if !digit.is_zero() {
                let mut rest = place;
                let mut monom = Vec::with_capacity(strides.len());
                for s in &strides {
                    monom.push((rest / s) as i64);
                    rest %= s;
                }
                terms.push((monom, El::Int(digit)));
            }
            place += 1;
        }
        El::Poly(Box::new(PolyElem {
            ring: ring.clone(),
            d: terms.into_iter().rev().collect(),
        }))
    };
    Some(f.into_iter().map(read).collect())
}

/// The entries as integers over one denominator, if that is small, and the
/// bits of the largest.
fn entries(a: &[Vec<El>], k: &Dom) -> Option<(Vec<i64>, Int, u64)> {
    let mut den = Int::ONE;
    if k.is_qq() {
        for c in a.iter().flatten() {
            let El::Rat(c) = c else { return None };
            if !c.is_integer() && den != *c.denom() {
                den = den.lcm(c.denom());
                den.as_i64()?;
            }
        }
    }
    let (mut all, mut most) = (vec![], 0);
    for c in a.iter().flatten() {
        let c = match (k, c) {
            (Dom::ZZ, El::Int(c)) | (Dom::FF(_), El::Ff(c)) => c.as_i64()?,
            (Dom::QQ, El::Rat(c)) if c.is_integer() && den.is_one() => c.numer().as_i64()?,
            (Dom::QQ, El::Rat(c)) => (c.numer() * &den.div_exact(c.denom())).as_i64()?,
            _ => return None,
        };
        most |= c.unsigned_abs();
        all.push(c);
    }
    Some((all, den, u64::from(u64::BITS - most.leading_zeros())))
}

/// The product of matrices over ZZ, QQ or GF(p) with small entries.
pub fn mul(a: &[Vec<El>], b: &[Vec<El>], k: &Dom) -> Option<Rows> {
    let (inner, cols) = (b.len(), b.first()?.len());
    if a.len() * inner * cols < 8 {
        return None;
    }
    let ((x, dx, bx), (y, dy, by)) = (entries(a, k)?, entries(b, k)?);
    let den = dx * dy;
    let el = |c: Int| match k {
        Dom::ZZ => El::Int(c),
        Dom::FF(f) => El::Ff(c.py_mod(&f.modulus).expect("not 0")),
        _ if den.is_one() => El::Rat(Rational::from_int(c)),
        _ => El::Rat(Rational::new(c, den.clone()).expect("not 0")),
    };
    let bits = bx + by + u64::from(usize::BITS - inner.leading_zeros());
    if bits > 126 {
        return None;
    }
    let rows = x.chunks(inner).map(|r| {
        if bits < 63 {
            let mut out = vec![0i64; cols];
            for (&c, b) in r.iter().zip(y.chunks(cols)).filter(|(c, _)| **c != 0) {
                for (o, &b) in out.iter_mut().zip(b) {
                    *o += c * b;
                }
            }
            return out.into_iter().map(|c| el(Int::from(c))).collect();
        }
        let mut out = vec![0i128; cols];
        for (&c, b) in r.iter().zip(y.chunks(cols)).filter(|(c, _)| **c != 0) {
            for (o, &b) in out.iter_mut().zip(b) {
                *o += i128::from(c) * i128::from(b);
            }
        }
        out.into_iter().map(|c| el(Int::from(c))).collect()
    });
    Some(rows.collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::el::{Name, Obj};
    use crate::kernels::tests::Dice;
    use crate::orderings::Order;
    use crate::rings::PolyRing;

    fn matrix(d: &mut Dice, k: &Dom, m: usize, n: usize, size: u64) -> Rows {
        let mut rows: Rows = (0..m)
            .map(|_| (0..n).map(|_| d.el(k, size)).collect())
            .collect();
        // now and then rows that depend on others
        if d.below(3) == 0 && m > 2 {
            rows[1] = rows[0].iter().map(|c| k.add(c, c)).collect();
            rows[2].fill(k.zero());
        }
        rows
    }

    /// Bareiss' method with elements: what `ddm_irref_den` does.
    fn plain(a: &[Vec<El>], k: &Dom) -> (Rows, El, Vec<usize>) {
        let (mut a, n) = (a.to_vec(), a[0].len());
        let (mut d, mut pivots, mut i) = (k.one(), vec![], 0);
        for j in 0..n {
            let Some(r) = (i..a.len()).find(|&r| a[r][j].truthy()) else {
                continue;
            };
            a.swap(i, r);
            let row = a[i].clone();
            for (r, o) in a.iter_mut().enumerate() {
                if r != i {
                    let c = o[j].clone();
                    for (o, b) in o.iter_mut().zip(&row) {
                        let e = k.sub(&k.mul(o, &row[j]), &k.mul(&c, b));
                        *o = k.exquo(&e, &d);
                    }
                }
            }
            d = row[j].clone();
            pivots.push(j);
            i += 1;
            if i == a.len() {
                break;
            }
        }
        (a, d, pivots)
    }

    #[test]
    fn as_with_integers() {
        let mut dice = Dice(0x1234_5678_9abc_def1);
        for round in 0..600 {
            let k = &[Dom::ZZ, Dom::QQ][round % 2];
            let size = [2, 20, 70][dice.below(3)];
            let (m, n) = (5 + dice.below(4), 5 + dice.below(7));
            let a = matrix(&mut dice, k, m, n, size);
            let (want, den, pivots) = plain(&a, k);
            if k.is_zz() {
                assert_eq!(rref_den(&a, k), Some((want, den, pivots)), "{a:?}");
            } else {
                let one = |c: &El| k.quo(c, &den);
                let want = want.iter().map(|r| r.iter().map(one).collect()).collect();
                assert_eq!(rref(&a, k), Some((want, pivots)), "{a:?}");
            }
            let a = matrix(&mut dice, k, m, m, size);
            let (_, _, pivots) = plain(&a, k);
            // (the determinant from the characteristic polynomial, which
            // Faddeev and LeVerrier's method checks)
            let mut b = a.clone();
            let mut f = vec![k.one()];
            for i in 1..=m {
                let trace = (0..m).fold(k.zero(), |s, j| k.add(&s, &b[j][j]));
                let c = k.neg(&k.quo(&trace, &k.from_i64(i as i64)));
                (0..m).for_each(|j| b[j][j] = k.add(&b[j][j], &c));
                b = product(&a, &b, k);
                f.push(c);
            }
            let mut d = f[m].clone();
            if m % 2 == 1 {
                d = k.neg(&d);
            }
            assert_eq!(d.truthy(), pivots.len() == m);
            if let Some(got) = det(&a, k) {
                assert_eq!(got, d, "{a:?}");
            }
            if k.is_zz() {
                assert_eq!(charpoly(&a, k), Some(f), "{a:?}");
            }
            let c = matrix(&mut dice, k, m, n, size.min(20));
            if let Some(got) = mul(&a, &c, k) {
                assert_eq!(got, product(&a, &c, k));
            }
        }
    }

    /// The values at integers against the matrix of the values.
    #[test]
    fn polynomials_as_integers() {
        let mut dice = Dice(0x0fed_cba9_8765_4321);
        let mut done = 0;
        for round in 0..200 {
            let gens = 1 + dice.below(3);
            let symbols = (0..gens).map(|i| Obj::new(Name(format!("x{i}"))));
            let ring = PolyRing::new(symbols.collect(), Dom::ZZ, Order::Lex);
            let k = Dom::Poly(ring.clone());
            let n = 4 + dice.below(3);
            let mut element = || {
                let mut d = crate::densebasic::Terms::new();
                for _ in 0..dice.below(4) {
                    let monom = (0..gens).map(|_| dice.below(3) as i64).collect();
                    let c = dice.below(1 << (1 + round % 12)) as i64 - 1;
                    if c != 0 {
                        d.insert(monom, El::Int(Int::from(c)));
                    }
                }
                El::Poly(Box::new(PolyElem {
                    ring: ring.clone(),
                    d,
                }))
            };
            let a: Rows = (0..n)
                .map(|_| (0..n).map(|_| element()).collect())
                .collect();
            let Some(f) = charpoly_of_polynomials(&a, &k) else {
                continue;
            };
            done += 1;
            for at in [[2i64, 3, -5], [-7, 1, 4], [100, 91, 83]] {
                let value = |e: &El| {
                    let El::Poly(e) = e else { panic!("{e:?}") };
                    let term = |(m, c): (&Vec<i64>, &El)| {
                        let El::Int(c) = c else { panic!("{c:?}") };
                        let power = |(&d, x): (&i64, i64)| Int::from(x).pow(d as u64);
                        m.iter().zip(at).map(power).fold(c.clone(), |a, b| a * b)
                    };
                    El::Int(e.d.iter().map(term).sum())
                };
                let row = |r: &Vec<El>| r.iter().map(value).collect();
                let b: Rows = a.iter().map(row).collect();
                let want = charpoly(&b, &Dom::ZZ).expect("integers");
                assert_eq!(f.iter().map(value).collect::<Vec<_>>(), want, "{a:?}");
            }
        }
        assert!(done > 100, "{done}");
    }

    fn product(a: &Rows, b: &Rows, k: &Dom) -> Rows {
        let at = |r: &Vec<El>, j: usize| {
            let term = |(x, y): (&El, &Vec<El>)| k.mul(x, &y[j]);
            r.iter()
                .zip(b)
                .map(term)
                .fold(k.zero(), |s, c| k.add(&s, &c))
        };
        let row = |r: &Vec<El>| (0..b[0].len()).map(|j| at(r, j)).collect();
        a.iter().map(row).collect()
    }
}
