//! `sympy/polys/matrices/rref.py`: which way to the reduced row echelon
//! form.
//!
//! `GJ` is Gauss-Jordan with division, `FF` is fraction-free, and `CD` clears
//! the denominators of the rows first. The answers are equal, but the
//! denominator of `rref_den` depends on the way.

use rsympy_num::Int;
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, raise};

use super::ddm::Ddm;
use super::{DomainMatrix, Fmt, Rep};
use crate::polys::domains::truthy;

/// `_dm_rref(M, method=method)`.
pub fn rref(m: &DomainMatrix, method: &str) -> (DomainMatrix, Vec<usize>) {
    let (method, fmt) = choose(m, method, false);
    let old = m.fmt();
    let m = m.to_fmt(fmt);
    let (out, pivots) = match method.as_str() {
        "GJ" => gauss_jordan(&to_field(&m)),
        "FF" | "CD" => {
            let m = if method == "CD" {
                m.clear_denoms_rowwise(true).1
            } else {
                m
            };
            let (r, den, pivots) = fraction_free(&m);
            (r.div(&den, m.domain()), pivots)
        }
        _ => unknown(&method),
    };
    (out.to_fmt(old), pivots)
}

/// `_dm_rref_den(M, keep_domain=keep_domain, method=method)`.
pub fn rref_den(
    m: &DomainMatrix,
    method: &str,
    keep_domain: bool,
) -> (DomainMatrix, El, Vec<usize>) {
    let (method, fmt) = choose(m, method, true);
    let old = m.fmt();
    let m = m.to_fmt(fmt);
    let pivot = |r: &DomainMatrix, pivots: &[usize]| match pivots.first() {
        Some(p) => r.get(0, *p),
        None => r.domain().one(),
    };
    let (out, den, pivots) = match method.as_str() {
        "FF" => fraction_free(&m),
        "GJ" => {
            let (f, pivots) = gauss_jordan(&to_field(&m));
            if keep_domain && f.domain() != m.domain() {
                let r = f.clear_denoms(true).1;
                let den = pivot(&r, &pivots);
                (r, den, pivots)
            } else {
                let one = f.domain().one();
                (f, one, pivots)
            }
        }
        "CD" => {
            let ring = m.clear_denoms_rowwise(true).1;
            let (r, den, pivots) = fraction_free(&ring);
            if keep_domain && r.domain() != m.domain() {
                (r.div(&den, r.domain()), m.domain().one(), pivots)
            } else {
                let den = pivot(&r, &pivots);
                (r, den, pivots)
            }
        }
        _ => unknown(&method),
    };
    (out.to_fmt(old), den, pivots)
}

/// `_to_field(M)`: over the field of the domain, if it has one.
fn to_field(m: &DomainMatrix) -> DomainMatrix {
    if m.domain().has_assoc_field() {
        m.to_field()
    } else {
        m.clone()
    }
}

fn unknown(method: &str) -> ! {
    raise(
        ErrorKind::ValueError,
        format!("Unknown method for rref: {method}"),
    )
}

fn gauss_jordan(m: &DomainMatrix) -> (DomainMatrix, Vec<usize>) {
    match &m.rep {
        Rep::Sparse(m) => {
            let (r, pivots) = m.rref();
            (r.into(), pivots)
        }
        Rep::Dense(m) => {
            let (r, pivots): (Ddm, _) = m.rref();
            (r.into(), pivots)
        }
    }
}

fn fraction_free(m: &DomainMatrix) -> (DomainMatrix, El, Vec<usize>) {
    match &m.rep {
        Rep::Sparse(m) => {
            let (r, den, pivots) = m.rref_den();
            (r.into(), den, pivots)
        }
        Rep::Dense(m) => {
            let (r, den, pivots) = m.rref_den();
            (r.into(), den, pivots)
        }
    }
}

/// `_dm_rref_choose_method(M, method, denominator)`.
fn choose(m: &DomainMatrix, method: &str, denominator: bool) -> (String, Fmt) {
    if method != "auto" {
        return match method.strip_suffix("_dense") {
            Some(name) => (name.to_string(), Fmt::Dense),
            None => (method.to_string(), Fmt::Sparse),
        };
    }
    let (method, fmt) = match m.domain() {
        Dom::ZZ => (choose_zz(m), Fmt::Sparse),
        Dom::QQ => (choose_qq(m), Fmt::Sparse),
        Dom::RR(_) | Dom::CC(_) => ("GJ", Fmt::Dense),
        Dom::EX(_) if m.fmt() == Fmt::Dense && !denominator => ("GJ", Fmt::Dense),
        _ if denominator => ("FF", Fmt::Sparse),
        _ => ("GJ", Fmt::Sparse),
    };
    (method.to_string(), fmt)
}

/// `_dm_row_density(M)`: the nonzero elements of a nonzero row on average,
/// and the number of such rows.
fn density(m: &DomainMatrix) -> (f64, usize) {
    let rows = match &m.rep {
        Rep::Dense(d) => (d.rows.iter())
            .filter(|r| r.iter().any(|e| truthy(&d.domain, e)))
            .count(),
        Rep::Sparse(s) => s.map.len(),
    };
    if rows == 0 {
        return (0.0, 0);
    }
    (m.nnz() as f64 / rows as f64, rows)
}

fn choose_qq(m: &DomainMatrix) -> &'static str {
    let (density, _) = density(m);
    if density < f64::min(5.0, m.shape().1 as f64 / 2.0) {
        return "GJ";
    }
    let (elements, _) = m.to_flat_nz();
    let rationals = elements.iter().map(|e| match e {
        El::Rat(q) => q,
        _ => unreachable!("an element of QQ"),
    });
    let bits = |n: &Int| n.bit_length();
    let numer_bits = rationals
        .clone()
        .map(|q| bits(q.numer()))
        .max()
        .unwrap_or(1);
    let mut lcm = El::Int(Int::ONE);
    let size = |e: &El| match e {
        El::Int(n) => bits(n),
        _ => unreachable!("an int"),
    };
    for q in rationals {
        lcm = Dom::ZZ.lcm(&lcm, &El::Int(q.denom().clone()));
        if size(&lcm) > 5 * numer_bits {
            return "GJ";
        }
    }
    if size(&lcm) < 50 { "CD" } else { "FF" }
}

fn choose_zz(m: &DomainMatrix) -> &'static str {
    const PARAM: f64 = 10000.0;
    let (density, rows) = density(m);
    let cols = m.shape().1 as f64;
    if rows < 10 {
        return if density < cols / 2.0 { "GJ" } else { "FF" };
    }
    let rows = rows as f64;
    if density < 5.0 {
        return "GJ";
    } else if density > 5.0 + PARAM / rows {
        return "FF";
    }
    let (elements, _) = m.to_flat_nz();
    let bits = elements
        .iter()
        .map(|e| match e {
            El::Int(n) => n.bit_length(),
            _ => unreachable!("an int"),
        })
        .max()
        .unwrap_or(1) as f64;
    let wideness = f64::max(1.0, 2.0 / 3.0 * cols / rows);
    let max_density = (5.0 + PARAM / (rows * (bits * bits))) * wideness;
    if density < max_density { "GJ" } else { "FF" }
}
