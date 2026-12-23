//! `sympy.polys.matrices.normalforms`: the Smith and Hermite normal forms.

use rsympy_num::Int;
use rsympy_poly::{Dom, El};

use super::{DDM, DomainMatrix};
use crate::error::{ErrorKind, raise};
use crate::polys::domains::name;

type Rows = Vec<Vec<El>>;

/// `smith_normal_form(m)`.
pub fn smith_normal_form(m: &DomainMatrix) -> DomainMatrix {
    let invs = invariant_factors(m);
    DomainMatrix::diag(&invs, m.domain(), Some(m.shape()))
}

/// `is_smith_normal_form(m)`.
pub fn is_smith_normal_form(m: &DomainMatrix) -> bool {
    let (k, (rows, cols)) = (m.domain(), m.shape());
    let zero = k.zero();
    let m = m.to_list();
    for (i, row) in m.iter().enumerate() {
        if row.iter().enumerate().any(|(j, e)| i != j && *e != zero) {
            return false;
        }
    }
    (1..rows.min(cols)).all(|i| {
        let (before, here) = (&m[i - 1][i - 1], &m[i][i]);
        if *before == zero {
            *here == zero
        } else {
            k.div(here, before).1 == zero
        }
    })
}

/// `invariant_factors(m)`.
pub fn invariant_factors(m: &DomainMatrix) -> Vec<El> {
    smith(m.to_list(), m.domain(), m.shape(), false).0
}

/// `smith_normal_decomp(m)`: `(a, s, t)` with `a == s * m * t`.
pub fn smith_normal_decomp(m: &DomainMatrix) -> (DomainMatrix, DomainMatrix, DomainMatrix) {
    let (k, (rows, cols)) = (m.domain(), m.shape());
    let (invs, s, t) = smith(m.to_list(), k, m.shape(), true);
    (
        DomainMatrix::diag(&invs, k, Some((rows, cols))).to_dense(),
        DomainMatrix::new(s, (rows, rows), k),
        DomainMatrix::new(t, (cols, cols), k),
    )
}

/// The coefficients of a step on two rows or columns: `(a, b, c, d)`.
type Step<'a> = [&'a El; 4];

/// `add_columns(m, i, j, a, b, c, d)`.
fn add_columns(m: &mut Rows, i: usize, j: usize, [a, b, c, d]: Step, k: &Dom) {
    for row in m {
        let e = row[i].clone();
        row[i] = k.add(&k.mul(a, &e), &k.mul(b, &row[j]));
        row[j] = k.add(&k.mul(c, &e), &k.mul(d, &row[j]));
    }
}

fn add_rows(m: &mut Rows, i: usize, j: usize, [a, b, c, d]: Step, k: &Dom) {
    for x in 0..m[0].len() {
        let e = m[i][x].clone();
        m[i][x] = k.add(&k.mul(a, &e), &k.mul(b, &m[j][x]));
        m[j][x] = k.add(&k.mul(c, &e), &k.mul(d, &m[j][x]));
    }
}

fn identity(n: usize, k: &Dom) -> Rows {
    DDM::eye((n, n), k).list
}

/// `s` with a first row and column of the identity.
fn bordered(s: Rows, k: &Dom) -> Rows {
    let mut out = identity(s.len() + 1, k);
    for (row, r) in out[1..].iter_mut().zip(s) {
        for (x, e) in row[1..].iter_mut().zip(r) {
            *x = e;
        }
    }
    out
}

fn product(a: Rows, b: Rows, k: &Dom) -> Rows {
    let own = |m: Rows| {
        let n = m.len();
        DDM::new(m, (n, n), k)
    };
    own(a).matmul(&own(b)).list
}

/// `_smith_normal_decomp(m, domain, shape, full)`: the invariant factors
/// and, with `full`, the transformations.
fn smith(mut m: Rows, k: &Dom, shape: (usize, usize), full: bool) -> (Vec<El>, Rows, Rows) {
    if !k.is_pid() {
        raise(
            ErrorKind::ValueError,
            format!(
                "The matrix entries must be over a principal ideal domain, but got {}",
                name(k)
            ),
        );
    }
    let (rows, cols) = shape;
    let (zero, one) = (k.zero(), k.one());
    let minus = k.neg(&one);
    let (mut s, mut t) = (vec![], vec![]);
    if full {
        s = identity(rows, k);
        t = identity(cols, k);
    }
    if rows == 0 || cols == 0 {
        return (vec![], s, t);
    }
    // clear_column() and clear_row(): the step for an entry below or beside
    // the pivot, and the pivot after it
    let step = |pivot: &El, e: &El| {
        let (d, r) = k.div(e, pivot);
        if r == zero {
            ([one.clone(), zero.clone(), k.neg(&d), one.clone()], None)
        } else {
            let (a, b, g) = k.gcdex(pivot, e);
            let d_0 = k.exquo(e, &g);
            let d_j = k.exquo(pivot, &g);
            ([a, b, d_0, k.neg(&d_j)], Some(g))
        }
    };
    if let Some(i) = (0..rows).find(|i| m[*i][0] != zero) {
        m.swap(0, i);
        if full {
            s.swap(0, i);
        }
    } else if let Some(j) = m[0].iter().position(|e| *e != zero) {
        for row in m.iter_mut().chain(t.iter_mut()) {
            row.swap(0, j);
        }
    }
    while m[0][1..].iter().any(|e| *e != zero) || m[1..].iter().any(|r| r[0] != zero) {
        let mut pivot = m[0][0].clone();
        for j in 1..rows {
            if m[j][0] == zero {
                continue;
            }
            let ([a, b, c, d], g) = step(&pivot, &m[j][0]);
            add_rows(&mut m, 0, j, [&a, &b, &c, &d], k);
            if full {
                add_rows(&mut s, 0, j, [&a, &b, &c, &d], k);
            }
            if let Some(g) = g {
                pivot = g;
            }
        }
        let mut pivot = m[0][0].clone();
        for j in 1..cols {
            if m[0][j] == zero {
                continue;
            }
            let ([a, b, c, d], g) = step(&pivot, &m[0][j]);
            add_columns(&mut m, 0, j, [&a, &b, &c, &d], k);
            if full {
                add_columns(&mut t, 0, j, [&a, &b, &c, &d], k);
            }
            if let Some(g) = g {
                pivot = g;
            }
        }
    }
    // (a GaussianRational is never equal to the int 0)
    if m[0][0] != zero || matches!(k, Dom::QQI) {
        let c = if k.is_field() {
            k.truediv(&one, &m[0][0])
        } else {
            k.canonical_unit(&m[0][0])
        };
        if c != one {
            m[0][0] = k.mul(&m[0][0], &c);
            if full {
                for e in &mut s[0] {
                    *e = k.mul(e, &c);
                }
            }
        }
    }
    let mut invs = vec![];
    if rows != 1 && cols != 1 {
        let lower_right = m[1..].iter().map(|r| r[1..].to_vec()).collect();
        let (small, s_small, t_small) = smith(lower_right, k, (rows - 1, cols - 1), full);
        invs = small;
        if full {
            s = product(bordered(s_small, k), s, k);
            t = product(t, bordered(t_small, k), k);
        }
    }
    if !super::is_truthy(k, &m[0][0]) {
        if full {
            s.rotate_left(1);
            for row in &mut t {
                row.rotate_left(1);
            }
        }
        invs.push(m[0][0].clone());
        return (invs, s, t);
    }
    let mut result = vec![m[0][0].clone()];
    result.extend(invs);
    for i in 0..result.len() - 1 {
        let (a, b) = (result[i].clone(), result[i + 1].clone());
        if !super::is_truthy(k, &b) || k.div(&b, &a).1 == zero {
            break;
        }
        let (x, y, d) = if full {
            k.gcdex(&a, &b)
        } else {
            (zero.clone(), zero.clone(), k.gcd(&a, &b))
        };
        let alpha = k.div(&a, &d).0;
        if full {
            let beta = k.div(&b, &d).0;
            let j = i + 1;
            add_rows(&mut s, i, j, [&one, &zero, &x, &one], k);
            add_columns(&mut t, i, j, [&one, &y, &zero, &one], k);
            add_rows(&mut s, i, j, [&one, &k.neg(&alpha), &zero, &one], k);
            add_columns(&mut t, i, j, [&one, &zero, &k.neg(&beta), &one], k);
            add_rows(&mut s, i, j, [&zero, &one, &minus, &zero], k);
        }
        result[i + 1] = k.mul(&b, &alpha);
        result[i] = d;
    }
    (result, s, t)
}

/// `_gcdex(a, b)`.
fn gcdex(a: &Int, b: &Int) -> (Int, Int, Int) {
    let (g, x, y) = rsympy_ntheory::gcdext(a, b);
    if !a.is_zero() && b.py_mod(a).expect("nonzero").is_zero() {
        let x = if a.is_negative() {
            -&Int::ONE
        } else {
            Int::ONE
        };
        return (x, Int::ZERO, g);
    }
    (x, y, g)
}

fn ints(a: &DomainMatrix) -> Vec<Vec<Int>> {
    a.to_list()
        .into_iter()
        .map(|r| r.iter().map(|e| e.as_int().clone()).collect())
        .collect()
}

fn from_ints(a: Vec<Vec<Int>>, shape: (usize, usize)) -> DomainMatrix {
    let rows = a
        .into_iter()
        .map(|r| r.into_iter().map(El::Int).collect())
        .collect();
    DomainMatrix::new(rows, shape, &Dom::ZZ)
}

fn combine_columns(
    m: &mut [Vec<Int>],
    (i, j): (usize, usize),
    [a, b, c, d]: [&Int; 4],
    reduce: impl Fn(Int) -> Int,
) {
    for row in m {
        let e = row[i].clone();
        row[i] = reduce(&(a * &e) + &(b * &row[j]));
        row[j] = reduce(&(c * &e) + &(d * &row[j]));
    }
}

fn floor_div(a: &Int, b: &Int) -> Int {
    a.floor_div(b).expect("nonzero")
}

/// `_hermite_normal_form(A)`.
fn hermite(dm: &DomainMatrix) -> DomainMatrix {
    let (m, n) = dm.shape();
    let mut a = ints(dm);
    let (zero, one) = (Int::ZERO, Int::ONE);
    let mut k = n;
    for i in (0..m).rev() {
        if k == 0 {
            break;
        }
        k -= 1;
        for j in (0..k).rev() {
            if a[i][j].is_zero() {
                continue;
            }
            let (u, v, d) = gcdex(&a[i][k], &a[i][j]);
            let (r, s) = (floor_div(&a[i][k], &d), floor_div(&a[i][j], &d));
            combine_columns(&mut a, (k, j), [&u, &v, &-&s, &r], |x| x);
        }
        let mut b = a[i][k].clone();
        if b.is_negative() {
            for row in &mut a {
                row[k] = -&row[k];
            }
            b = -&b;
        }
        if b.is_zero() {
            k += 1;
        } else {
            for j in k + 1..n {
                let q = floor_div(&a[i][j], &b);
                combine_columns(&mut a, (j, k), [&one, &-&q, &zero, &one], |x| x);
            }
        }
    }
    let rest = a.into_iter().map(|r| r[k..].to_vec()).collect();
    from_ints(rest, (m, n - k))
}

/// `symmetric_residue(a, m)`.
fn symmetric_residue(a: Int, m: &Int) -> Int {
    if a <= floor_div(m, &Int::from(2)) {
        a
    } else {
        &a - m
    }
}

/// `_hermite_normal_form_modulo_D(A, D)`.
fn hermite_modulo(dm: &DomainMatrix, d: &Int) -> DomainMatrix {
    if *d < Int::ONE {
        raise(
            ErrorKind::DMDomainError,
            "Modulus D must be positive element of domain ZZ.",
        );
    }
    let (m, n) = dm.shape();
    if n < m {
        raise(
            ErrorKind::DMShapeError,
            "Matrix must have at least as many columns as rows.",
        );
    }
    let mut a = ints(dm);
    let mut w = vec![vec![Int::ZERO; m]; m];
    let (zero, one) = (Int::ZERO, Int::ONE);
    let mut k = n;
    let mut r = d.clone();
    for i in (0..m).rev() {
        k -= 1;
        let modulo = |x: Int| symmetric_residue(x.py_mod(&r).expect("positive"), &r);
        for j in (0..k).rev() {
            if a[i][j].is_zero() {
                continue;
            }
            let (u, v, g) = gcdex(&a[i][k], &a[i][j]);
            let (p, s) = (floor_div(&a[i][k], &g), floor_div(&a[i][j], &g));
            combine_columns(&mut a, (k, j), [&u, &v, &-&s, &p], modulo);
        }
        if a[i][k].is_zero() {
            a[i][k] = r.clone();
        }
        let (u, _, g) = gcdex(&a[i][k], &r);
        for ii in 0..m {
            w[ii][i] = (&u * &a[ii][k]).py_mod(&r).expect("positive");
        }
        if w[i][i].is_zero() {
            w[i][i] = r.clone();
        }
        for j in i + 1..m {
            let q = floor_div(&w[i][j], &w[i][i]);
            combine_columns(&mut w, (j, i), [&one, &-&q, &zero, &one], |x| x);
        }
        r = floor_div(&r, &g);
    }
    from_ints(w, (m, m))
}

/// `hermite_normal_form(A, D=None, check_rank=False)`.
pub fn hermite_normal_form(a: &DomainMatrix, d: Option<&Int>, check_rank: bool) -> DomainMatrix {
    if !a.domain().is_zz() {
        raise(ErrorKind::DMDomainError, "Matrix must be over domain ZZ.");
    }
    match d {
        Some(d) if !check_rank || a.convert_to(&Dom::QQ).rank() == a.shape().0 => {
            hermite_modulo(a, d)
        }
        _ => hermite(a),
    }
}
