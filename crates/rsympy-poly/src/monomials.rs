//! `sympy.polys.monomials`: arithmetic of exponent vectors.

/// The exponents of a monomial, one for each generator.
pub type Monom = Vec<i64>;

fn zip(a: &[i64], b: &[i64], f: impl Fn(i64, i64) -> i64) -> Monom {
    a.iter().zip(b).map(|(a, b)| f(*a, *b)).collect()
}

pub fn monomial_mul(a: &[i64], b: &[i64]) -> Monom {
    zip(a, b, |a, b| a + b)
}

/// `monomial_div(A, B)`: `None` if B does not divide A.
pub fn monomial_div(a: &[i64], b: &[i64]) -> Option<Monom> {
    a.iter()
        .zip(b)
        .map(|(a, b)| (a >= b).then_some(a - b))
        .collect()
}

/// `monomial_ldiv(A, B)`: exponents may be negative.
pub fn monomial_ldiv(a: &[i64], b: &[i64]) -> Monom {
    zip(a, b, |a, b| a - b)
}

pub fn monomial_pow(a: &[i64], n: i64) -> Monom {
    a.iter().map(|a| a * n).collect()
}

/// `MonomialOps.mulpow`: `A*B**k`.
pub fn monomial_mulpow(a: &[i64], b: &[i64], k: i64) -> Monom {
    zip(a, b, |a, b| a + b * k)
}

pub fn monomial_gcd(a: &[i64], b: &[i64]) -> Monom {
    zip(a, b, i64::min)
}

pub fn monomial_lcm(a: &[i64], b: &[i64]) -> Monom {
    zip(a, b, i64::max)
}

pub fn monomial_divides(a: &[i64], b: &[i64]) -> bool {
    a.iter().zip(b).all(|(a, b)| a <= b)
}

/// `monomial_max(*monoms)`.
pub fn monomial_max(monoms: &[Monom]) -> Monom {
    monoms[1..]
        .iter()
        .fold(monoms[0].clone(), |m, n| monomial_lcm(&m, n))
}

/// `monomial_min(*monoms)`.
pub fn monomial_min(monoms: &[Monom]) -> Monom {
    monoms[1..]
        .iter()
        .fold(monoms[0].clone(), |m, n| monomial_gcd(&m, n))
}

pub fn monomial_deg(m: &[i64]) -> i64 {
    m.iter().sum()
}
