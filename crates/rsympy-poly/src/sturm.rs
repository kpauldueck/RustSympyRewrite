//! Sturm sequences for counting real roots: over ZZ, up to positive factors.
//!
//! `dup_sturm` gives the sequence itself, whose rational coefficients grow
//! fast and need a gcd each. Whoever only counts roots needs the signs of it
//! alone, and those are the signs of primitive integer polynomials too.

use rsympy_num::{Int, Rational};

/// The Sturm sequence of the square-free part of a polynomial, each member
/// a primitive integer polynomial (leading coefficient first) that is a
/// positive multiple of SymPy's, or each a negative one.
#[derive(Clone, Debug)]
pub struct Sturm {
    seq: Vec<Vec<Int>>,
}

/// Where to look at the signs of a [`Sturm`] sequence.
#[derive(Clone, Copy, Debug)]
pub enum At<'a> {
    MinusInfinity,
    Point(&'a Rational),
    Infinity,
}

/// The coefficients over their common denominator, without their content.
pub(crate) fn primitive_of(f: &[Rational]) -> Vec<Int> {
    let den = f.iter().fold(Int::ONE, |a, c| match c.is_integer() {
        true => a,
        false => a.lcm(c.denom()),
    });
    let mut f: Vec<Int> = f
        .iter()
        .map(|c| c.numer() * den.div_exact(c.denom()))
        .collect();
    make_primitive(&mut f);
    f
}

fn make_primitive(f: &mut Vec<Int>) {
    let zeros = f.iter().take_while(|c| c.is_zero()).count();
    f.drain(..zeros);
    let mut g = Int::ZERO;
    // (the short coefficients first: they make the gcd small)
    let shortest = f
        .iter()
        .filter(|c| !c.is_zero())
        .min_by_key(|c| c.bit_length());
    if let Some(c) = shortest {
        g = c.abs();
    }
    for c in f.iter() {
        if g.is_one() {
            return;
        }
        g = g.gcd(c);
    }
    if !g.is_zero() && !g.is_one() {
        for c in f.iter_mut() {
            *c = c.div_exact(&g);
        }
    }
}

fn derivative(f: &[Int]) -> Vec<Int> {
    let n = f.len().saturating_sub(1);
    let own = f[..n].iter().enumerate();
    let mut d: Vec<Int> = own.map(|(i, c)| c * &Int::from(n - i)).collect();
    make_primitive(&mut d);
    d
}

/// A positive multiple of the remainder of `f` by `g`, primitive.
fn rem(f: &[Int], g: &[Int]) -> Vec<Int> {
    let mut r = f.to_vec();
    let lead = g[0].abs();
    while r.len() >= g.len() {
        let c = r[0].gcd(&lead);
        let scale = lead.div_exact(&c);
        let mut c = r[0].div_exact(&c);
        if g[0].is_negative() {
            c = -c;
        }
        if !scale.is_one() {
            r[1..].iter_mut().for_each(|x| *x = &*x * &scale);
        }
        for (x, y) in r[1..].iter_mut().zip(&g[1..]) {
            *x = &*x - &(&c * y);
        }
        r[0] = Int::ZERO;
        let zeros = r.iter().take_while(|c| c.is_zero()).count();
        r.drain(..zeros);
    }
    make_primitive(&mut r);
    r
}

/// The quotient of `f` by `g`, which divides it; both are primitive.
fn exact_quotient(f: &[Int], g: &[Int]) -> Vec<Int> {
    let mut r = f.to_vec();
    let n = f.len() + 1 - g.len();
    for i in 0..n {
        let c = r[i].div_exact(&g[0]);
        if !c.is_zero() {
            for (x, y) in r[i + 1..].iter_mut().zip(&g[1..]) {
                *x = &*x - &(&c * y);
            }
        }
        r[i] = c;
    }
    r.truncate(n);
    r
}

/// `f, f', -rem(f, f'), ...` up to positive factors; the last is the gcd of
/// `f` and `f'`.
fn chain(f: Vec<Int>) -> Vec<Vec<Int>> {
    let mut next = derivative(&f);
    let mut seq = vec![f];
    while !next.is_empty() {
        let mut r = rem(&seq[seq.len() - 1], &next);
        r.iter_mut().for_each(|c| *c = -&*c);
        seq.push(next);
        next = r;
    }
    seq
}

/// The gcd of two polynomials over QQ (leading coefficient first), as a
/// primitive polynomial over ZZ; empty if both are 0.
pub fn primitive_gcd(f: &[Rational], g: &[Rational]) -> Vec<Int> {
    let (mut a, mut b) = (primitive_of(f), primitive_of(g));
    while !b.is_empty() {
        let r = rem(&a, &b);
        (a, b) = (b, r);
    }
    a
}

impl Sturm {
    /// For a nonzero `f` over QQ, leading coefficient first.
    pub fn new(f: &[Rational]) -> Sturm {
        Sturm::of_ints(primitive_of(f))
    }

    /// For a nonzero `f` over ZZ, leading coefficient first.
    pub fn of_ints(mut f: Vec<Int>) -> Sturm {
        make_primitive(&mut f);
        let mut seq = chain(f);
        if let Some(gcd) = seq.last()
            && gcd.len() > 1
        {
            seq = chain(exact_quotient(&seq[0], gcd));
        }
        Sturm { seq }
    }

    /// The number of sign changes at a point, zeros left out.
    pub fn changes(&self, at: At<'_>) -> usize {
        let signs = self.seq.iter().map(|f| match at {
            At::Infinity => f[0].signum(),
            At::MinusInfinity if f.len() % 2 == 0 => -f[0].signum(),
            At::MinusInfinity => f[0].signum(),
            At::Point(x) => sign_at(f, x),
        });
        let (mut last, mut n) = (0, 0);
        for s in signs.filter(|s| *s != 0) {
            n += usize::from(last != 0 && s != last);
            last = s;
        }
        n
    }

    /// Whether the polynomial is 0 at a point.
    pub fn is_root(&self, x: &Rational) -> bool {
        sign_at(&self.seq[0], x) == 0
    }
}

/// The sign of `f(p/q)`: that of `f(p/q) * q**n`.
pub fn sign_at(f: &[Int], x: &Rational) -> i32 {
    let (p, q) = (x.numer(), x.denom());
    if q.is_one() {
        return f.iter().fold(Int::ZERO, |v, c| v * p + c).signum();
    }
    let mut power = Int::ONE;
    let mut v = Int::ZERO;
    for c in f {
        v = v * p + c * &power;
        power = power * q;
    }
    v.signum()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::densetools::{dup_eval, dup_sign_variations};
    use crate::domain::Dom;
    use crate::el::El;
    use crate::rootisolation::dup_sturm;

    /// The sign changes of SymPy's own sequence, over a few hundred
    /// polynomials with repeated, rational and close roots.
    #[test]
    fn same_sign_changes_as_the_rational_sequence() {
        let mut state = 7u64;
        let mut next = |n: i64| {
            state = state
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            (state >> 33) as i64 % (2 * n + 1) - n
        };
        for round in 0..300 {
            let mut f = vec![Rational::ONE];
            for _ in 0..1 + round % 7 {
                let own = [next(6), next(9), next(4)];
                let own: Vec<Rational> = own
                    .iter()
                    .map(|n| Rational::new(Int::from(*n), Int::from(1 + round % 5)).unwrap())
                    .collect();
                for _ in 0..1 + round % 2 {
                    let mut h = vec![Rational::ZERO; f.len() + 2];
                    for (i, a) in f.iter().enumerate() {
                        for (j, b) in own.iter().enumerate() {
                            h[i + j] = &h[i + j] + &(a * b);
                        }
                    }
                    f = h;
                }
            }
            let zeros = f.iter().take_while(|c| c.is_zero()).count();
            f.drain(..zeros);
            if f.is_empty() {
                continue;
            }
            let own = Sturm::new(&f);
            let rational: Vec<El> = f.iter().cloned().map(El::Rat).collect();
            let theirs = dup_sturm(&rational, &Dom::QQ);
            for n in -9..10 {
                let x = Rational::new(Int::from(n), Int::from(3)).unwrap();
                let at = El::Rat(x.clone());
                let values: Vec<El> = theirs.iter().map(|g| dup_eval(g, &at, &Dom::QQ)).collect();
                let changes = dup_sign_variations(&values, &Dom::QQ);
                assert_eq!(own.changes(At::Point(&x)) as i64, changes, "{f:?} at {x}");
                assert_eq!(own.is_root(&x), !values[0].truthy(), "{f:?} at {x}");
            }
        }
    }
}
