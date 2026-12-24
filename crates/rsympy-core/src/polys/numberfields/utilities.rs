//! `sympy.polys.numberfields.utilities`: `extract_fundamental_discriminant`,
//! `AlgIntPowers`, `coeff_search` and `supplement_a_subspace`.

use std::cell::RefCell;

use rsympy_num::Int;
use rsympy_poly::El;

use crate::error::{ErrorKind, not_ported, raise};
use crate::functions::combnumbers::factors;
use crate::polys::matrices::DomainMatrix;
use crate::polys::poly::Poly;

/// `a // b` for a `b` that is not 0.
pub(super) fn floor(a: &Int, b: &Int) -> Int {
    a.floor_div(b)
        .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "division by zero"))
}

/// `a % b`.
pub(super) fn modulo(a: &Int, b: &Int) -> Int {
    a.py_mod(b)
        .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "modulo by zero"))
}

/// The value of an element of ZZ.
pub(super) fn int_of(e: &El) -> Int {
    match e {
        El::Int(n) => n.clone(),
        _ => not_ported("an element that is no integer"),
    }
}

/// `f.rep.rep` of a polynomial over ZZ.
pub(super) fn int_coeffs(f: &Poly) -> Vec<Int> {
    f.rep.rep.iter().map(int_of).collect()
}

/// A dict of exponents by primes, in the order of a Python dict.
pub type Exponents = Vec<(Int, i64)>;

/// `extract_fundamental_discriminant(a)`: the prime factors of the
/// fundamental discriminant, and of the number whose square times it is `a`.
pub fn extract_fundamental_discriminant(a: &Int) -> (Exponents, Exponents) {
    let four = Int::from(4);
    if modulo(a, &four) > 1 {
        raise(
            ErrorKind::ValueError,
            "To extract fundamental discriminant, number must be 0 or 1 mod 4.",
        );
    }
    if a.is_zero() {
        return (vec![], vec![(Int::ZERO, 1)]);
    }
    if a.is_one() {
        return (vec![], vec![]);
    }
    let two = Int::from(2);
    let mut d: Exponents = vec![];
    let mut f: Exponents = vec![];
    let mut num_3_mod_4 = 0;
    for (p, e) in factors(a) {
        let e = e as i64;
        if e % 2 == 1 {
            if modulo(&p, &four) == 3 {
                num_3_mod_4 += 1;
            }
            d.push((p.clone(), 1));
            if e >= 3 {
                f.push((p, (e - 1) / 2));
            }
        } else {
            f.push((p, e / 2));
        }
    }
    let even = d.iter().position(|(p, _)| *p == two);
    if even.is_some() || num_3_mod_4 % 2 == 1 {
        let Some(at) = f.iter().position(|(p, _)| *p == two) else {
            raise(ErrorKind::KeyError, "2");
        };
        if f[at].1 == 1 {
            f.remove(at);
        } else {
            f[at].1 -= 1;
        }
        match even {
            Some(i) => d[i].1 = 3,
            None => d.push((two, 2)),
        }
    }
    (d, f)
}

/// `AlgIntPowers`: the powers of a root of a monic polynomial, as
/// combinations of the first ones.
pub struct AlgIntPowers {
    pub poly: Poly,
    pub modulus: Option<Int>,
    pub n: usize,
    /// The powers from the `n`-th on, as far as they were asked for.
    pub powers: RefCell<Vec<Vec<Int>>>,
}

impl AlgIntPowers {
    pub fn new(poly: &Poly, modulus: Option<Int>) -> AlgIntPowers {
        let n = degree(poly);
        let mut new = AlgIntPowers {
            poly: poly.clone(),
            modulus,
            n,
            powers: RefCell::default(),
        };
        let mut first: Vec<Int> = (int_coeffs(poly).iter().rev())
            .map(|c| new.reduce(-c))
            .collect();
        first.pop();
        new.powers = RefCell::new(vec![first]);
        new
    }

    fn reduce(&self, c: Int) -> Int {
        match &self.modulus {
            None => c,
            Some(m) => modulo(&c, m),
        }
    }

    pub fn max_so_far(&self) -> usize {
        self.n + self.powers.borrow().len() - 1
    }

    /// The coefficients of the `e`-th power.
    pub fn get(&self, e: i64) -> Vec<Int> {
        let Ok(e) = usize::try_from(e) else {
            raise(ErrorKind::ValueError, "Exponent must be non-negative.");
        };
        let n = self.n;
        if e < n {
            return (0..n).map(|i| Int::from(i64::from(i == e))).collect();
        }
        let mut powers = self.powers.borrow_mut();
        while powers.len() <= e - n {
            let last = &powers[powers.len() - 1];
            let (c, b) = (&powers[0], &last[n - 1]);
            let next = (0..n)
                .map(|i| match i {
                    0 => self.reduce(&c[0] * b),
                    _ => self.reduce(&last[i - 1] + &(&c[i] * b)),
                })
                .collect();
            powers.push(next);
        }
        powers[e - n].clone()
    }
}

/// `T.degree()` of a polynomial that is not 0.
pub(super) fn degree(t: &Poly) -> usize {
    match t.degree(0) {
        Some(n) if n > 0 => n as usize,
        _ => not_ported("a number field of a constant polynomial"),
    }
}

/// `coeff_search(m, R)`: lists of `m` coefficients, by their greatest.
pub struct CoeffSearch {
    start: i64,
    bound: i64,
    c: Vec<i64>,
}

impl CoeffSearch {
    pub fn new(m: usize, bound: i64) -> CoeffSearch {
        CoeffSearch {
            start: bound,
            bound,
            c: vec![bound; m],
        }
    }
}

impl Iterator for CoeffSearch {
    type Item = Vec<i64>;

    fn next(&mut self) -> Option<Vec<i64>> {
        loop {
            let (m, r) = (self.c.len(), self.bound);
            let found = (r == self.start || self.c.contains(&r) || self.c.contains(&-r))
                .then(|| self.c.clone());
            // (a list without anything but -R was followed by a new R)
            let Some(j) = (0..m).rev().find(|j| self.c[*j] != -r) else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            self.c[j] -= 1;
            self.c[j + 1..].fill(r);
            if self.c.iter().all(|x| *x == 0) {
                self.bound += 1;
                self.c.fill(self.bound);
            }
            if found.is_some() {
                return found;
            }
        }
    }
}

/// `supplement_a_subspace(M)`: a basis of the space that begins with the
/// columns of `M`.
pub fn supplement_a_subspace(m: &DomainMatrix) -> DomainMatrix {
    let (n, r) = m.shape();
    let (reduced, pivots) = m.hstack(&[&DomainMatrix::eye((n, n), m.domain())]).rref();
    if pivots.len() < r || pivots[..r].iter().enumerate().any(|(i, p)| i != *p) {
        raise(ErrorKind::DMRankError, "M was not of maximal rank");
    }
    let rows: Vec<usize> = (0..n).collect();
    let cols: Vec<usize> = (r..r + n).collect();
    reduced.extract_slice(&rows, &cols).inv()
}
