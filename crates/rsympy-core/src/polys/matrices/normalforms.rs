//! `sympy/polys/matrices/normalforms.py`: the Smith and Hermite normal
//! forms.

use rsympy_num::Int;
use rsympy_poly::{Dom, El};

use crate::error::{ErrorKind, raise};

use super::ddm::Rows;
use super::{DomainMatrix, Shape};

/// `smith_normal_form(m)`.
pub fn smith_normal_form(m: &DomainMatrix) -> DomainMatrix {
    DomainMatrix::diag(&invariant_factors(m), m.domain(), Some(m.shape()))
}

/// `is_smith_normal_form(m)`.
pub fn is_smith_normal_form(m: &DomainMatrix) -> bool {
    let k = m.domain();
    let zero = k.zero();
    let rows = m.to_list();
    let off = rows
        .iter()
        .enumerate()
        .any(|(i, r)| r.iter().enumerate().any(|(j, e)| i != j && *e != zero));
    if off {
        return false;
    }
    let n = m.shape().0.min(m.shape().1);
    (1..n).all(|i| {
        let (a, b) = (&rows[i - 1][i - 1], &rows[i][i]);
        if *a == zero {
            *b == zero
        } else {
            k.div(b, a).1 == zero
        }
    })
}

/// `invariant_factors(m)`.
pub fn invariant_factors(m: &DomainMatrix) -> Vec<El> {
    decompose(m.to_list(), m.domain(), m.shape(), false).0
}

/// `smith_normal_decomp(m)`: `(smf, s, t)` with `smf == s*m*t`.
pub fn smith_normal_decomp(m: &DomainMatrix) -> [DomainMatrix; 3] {
    let k = m.domain();
    let (rows, cols) = m.shape();
    let (invs, both) = decompose(m.to_list(), k, m.shape(), true);
    let (s, t) = both.expect("asked for");
    [
        DomainMatrix::diag(&invs, k, Some(m.shape())).to_dense(),
        DomainMatrix::dense(s, (rows, rows), k),
        DomainMatrix::dense(t, (cols, cols), k),
    ]
}

/// The factors `a, b, c, d` of a step on two rows or columns.
type Step = [El; 4];

/// `add_columns(m, i, j, a, b, c, d)`.
fn add_columns(m: &mut Rows, i: usize, j: usize, [a, b, c, d]: &Step, k: &Dom) {
    for row in m {
        let e = row[i].clone();
        let sum = |x: &El, y: &El, f: &El| k.add(&k.mul(x, &e), &k.mul(y, f));
        // (with i == j the second line sees what the first one wrote)
        row[i] = sum(a, b, &row[j]);
        row[j] = sum(c, d, &row[j]);
    }
}

/// `add_rows(m, i, j, a, b, c, d)`, `i != j`.
fn add_rows(m: &mut Rows, i: usize, j: usize, [a, b, c, d]: &Step, k: &Dom) {
    for col in 0..m[0].len() {
        let (e, f) = (m[i][col].clone(), m[j][col].clone());
        m[i][col] = k.add(&k.mul(a, &e), &k.mul(b, &f));
        m[j][col] = k.add(&k.mul(c, &e), &k.mul(d, &f));
    }
}

fn eye(n: usize, k: &Dom) -> Rows {
    let of = |i, j| if i == j { k.one() } else { k.zero() };
    (0..n).map(|i| (0..n).map(|j| of(i, j)).collect()).collect()
}

/// `_smith_normal_decomp(m, domain, shape, full)`: the factors, and with
/// `full` the matrices `s` and `t`.
fn decompose(mut m: Rows, k: &Dom, shape: Shape, full: bool) -> (Vec<El>, Option<(Rows, Rows)>) {
    if !k.is_pid() {
        raise(
            ErrorKind::ValueError,
            format!(
                "The matrix entries must be over a principal ideal domain, but got {}",
                crate::polys::domains::name(k)
            ),
        );
    }
    let (rows, cols) = shape;
    let (zero, one) = (k.zero(), k.one());
    let minus_one = k.neg(&one);
    let mut st = full.then(|| (eye(rows, k), eye(cols, k)));
    if rows == 0 || cols == 0 {
        return (vec![], st);
    }
    // The step that makes `e` zero with the pivot.
    let step = |pivot: &mut El, e: &El| -> Step {
        let (d, r) = k.div(e, pivot);
        if r == zero {
            return [one.clone(), zero.clone(), k.neg(&d), one.clone()];
        }
        let (a, b, g) = k.gcdex(pivot, e);
        let (d_0, d_j) = (k.exquo(e, &g), k.exquo(pivot, &g));
        *pivot = g;
        [a, b, d_0, k.neg(&d_j)]
    };
    // a nonzero element to the first place
    if let Some(i) = (0..rows).find(|i| m[*i][0] != zero).filter(|i| *i != 0) {
        m.swap(0, i);
        if let Some((s, _)) = &mut st {
            s.swap(0, i);
        }
    } else if let Some(j) = (0..cols).find(|j| m[0][*j] != zero).filter(|j| *j != 0) {
        m.iter_mut().for_each(|r| r.swap(0, j));
        if let Some((_, t)) = &mut st {
            t.iter_mut().for_each(|r| r.swap(0, j));
        }
    }
    while m[0][1..].iter().any(|e| *e != zero) || m[1..].iter().any(|r| r[0] != zero) {
        let mut pivot = m[0][0].clone();
        for j in 1..rows {
            if m[j][0] != zero {
                let e = step(&mut pivot, &m[j][0]);
                add_rows(&mut m, 0, j, &e, k);
                if let Some((s, _)) = &mut st {
                    add_rows(s, 0, j, &e, k);
                }
            }
        }
        let mut pivot = m[0][0].clone();
        for j in 1..cols {
            if m[0][j] != zero {
                let e = step(&mut pivot, &m[0][j]);
                add_columns(&mut m, 0, j, &e, k);
                if let Some((_, t)) = &mut st {
                    add_columns(t, 0, j, &e, k);
                }
            }
        }
    }
    // (`m[0][0] != 0`: the zero of these domains is not the int 0)
    let no_int = matches!(k, Dom::ZZI | Dom::QQI | Dom::Alg(_));
    if m[0][0].truthy() || no_int {
        let c = if matches!(k, Dom::Alg(_)) {
            raise(
                ErrorKind::TypeError,
                "unsupported operand type(s) for /: 'int' and 'ANP'",
            )
        } else if k.is_field() {
            if !m[0][0].truthy() {
                raise(ErrorKind::ZeroDivisionError, "1 / 0");
            }
            k.truediv(&one, &m[0][0])
        } else {
            k.canonical_unit(&m[0][0])
        };
        if c != one {
            m[0][0] = k.mul(&m[0][0], &c);
            if let Some((s, _)) = &mut st {
                s[0].iter_mut().for_each(|e| *e = k.mul(e, &c));
            }
        }
    }
    let mut invs = vec![];
    if rows != 1 && cols != 1 {
        let rest = m[1..].iter().map(|r| r[1..].to_vec()).collect();
        let (more, small) = decompose(rest, k, (rows - 1, cols - 1), full);
        invs = more;
        if let (Some((s, t)), Some((s_small, t_small))) = (&mut st, small) {
            let grow = |small: Rows, n: usize| {
                let mut big = eye(n, k);
                for (row, new) in big[1..].iter_mut().zip(small) {
                    row.splice(1.., new);
                }
                DomainMatrix::dense(big, (n, n), k)
            };
            let own = |m: &Rows, n: usize| DomainMatrix::dense(m.clone(), (n, n), k);
            *s = grow(s_small, rows).times(&own(s, rows)).to_list();
            *t = own(t, cols).times(&grow(t_small, cols)).to_list();
        }
    }
    let corner = m[0][0].clone();
    if !corner.truthy() {
        if let Some((s, t)) = &mut st {
            if rows > 1 {
                s.rotate_left(1);
            }
            if cols > 1 {
                t.iter_mut().for_each(|r| r.rotate_left(1));
            }
        }
        invs.push(corner);
        return (invs, st);
    }
    // so far, invs is only divisible by itself
    let mut result = vec![corner];
    result.extend(invs);
    for i in 0..result.len() - 1 {
        let (a, b) = (result[i].clone(), result[i + 1].clone());
        if !b.truthy() || k.div(&b, &a).1 == zero {
            break;
        }
        let d;
        match &mut st {
            None => d = k.gcd(&a, &b),
            Some((s, t)) => {
                let (x, y, g) = k.gcdex(&a, &b);
                d = g;
                let alpha = k.neg(&k.div(&a, &d).0);
                let beta = k.neg(&k.div(&b, &d).0);
                let step =
                    |a: &El, b: &El, c: &El, d: &El| [a.clone(), b.clone(), c.clone(), d.clone()];
                add_rows(s, i, i + 1, &step(&one, &zero, &x, &one), k);
                add_columns(t, i, i + 1, &step(&one, &y, &zero, &one), k);
                add_rows(s, i, i + 1, &step(&one, &alpha, &zero, &one), k);
                add_columns(t, i, i + 1, &step(&one, &zero, &beta, &one), k);
                add_rows(s, i, i + 1, &step(&zero, &one, &minus_one, &zero), k);
            }
        }
        let alpha = k.div(&a, &d).0;
        result[i + 1] = k.mul(&b, &alpha);
        result[i] = d;
    }
    (result, st)
}

/// `_gcdex(a, b)`.
fn gcdex(a: &Int, b: &Int) -> (Int, Int, Int) {
    let (x, y, g) = Dom::ZZ.gcdex(&El::Int(a.clone()), &El::Int(b.clone()));
    let int = |e: El| match e {
        El::Int(n) => n,
        _ => unreachable!("an int"),
    };
    if !a.is_zero() && b.py_mod(a).expect("not zero").is_zero() {
        let x = Int::from(if a.is_negative() { -1 } else { 1 });
        return (x, Int::ZERO, int(g));
    }
    (int(x), int(y), int(g))
}

fn floor(a: &Int, b: &Int) -> Int {
    a.floor_div(b).expect("not zero")
}

type Ints = Vec<Vec<Int>>;

fn ints(m: &DomainMatrix) -> Ints {
    let int = |e: El| match e {
        El::Int(n) => n,
        _ => unreachable!("an int"),
    };
    let rows = m.to_list().into_iter();
    rows.map(|r| r.into_iter().map(int).collect()).collect()
}

fn from_ints(m: Ints, shape: Shape) -> DomainMatrix {
    let rows = m.into_iter();
    let rows = rows.map(|r| r.into_iter().map(El::Int).collect()).collect();
    DomainMatrix::dense(rows, shape, &Dom::ZZ)
}

/// `add_columns` over the ints, each new entry through `f`.
fn int_columns(m: &mut Ints, i: usize, j: usize, s: [&Int; 4], f: impl Fn(Int) -> Int) {
    let [a, b, c, d] = s;
    for row in m {
        let e = row[i].clone();
        row[i] = f(&(a * &e) + &(b * &row[j]));
        row[j] = f(&(c * &e) + &(d * &row[j]));
    }
}

fn over_zz(m: &DomainMatrix) {
    if !m.domain().is_zz() {
        raise(ErrorKind::DMDomainError, "Matrix must be over domain ZZ.");
    }
}

/// `hermite_normal_form(A, D=D, check_rank=check_rank)`.
pub fn hermite_normal_form(m: &DomainMatrix, d: Option<&Int>, check_rank: bool) -> DomainMatrix {
    over_zz(m);
    match d {
        Some(d) if !check_rank || m.convert_to(&Dom::QQ).rank() == m.shape().0 => {
            hermite_modulo(m, d)
        }
        _ => hermite(m),
    }
}

/// `_hermite_normal_form(A)`.
pub fn hermite(mat: &DomainMatrix) -> DomainMatrix {
    over_zz(mat);
    let (m, n) = mat.shape();
    let mut a = ints(mat);
    let one = Int::ONE;
    let zero = Int::ZERO;
    let minus_one = -&one;
    let mut k = n;
    for i in (0..m).rev() {
        if k == 0 {
            break;
        }
        k -= 1;
        for j in (0..k).rev() {
            if !a[i][j].is_zero() {
                let (u, v, d) = gcdex(&a[i][k], &a[i][j]);
                let (r, s) = (floor(&a[i][k], &d), -&floor(&a[i][j], &d));
                int_columns(&mut a, k, j, [&u, &v, &s, &r], |x| x);
            }
        }
        let mut b = a[i][k].clone();
        if b.is_negative() {
            int_columns(&mut a, k, k, [&minus_one, &zero, &minus_one, &zero], |x| x);
            b = -&b;
        }
        if b.is_zero() {
            k += 1;
        } else {
            for j in k + 1..n {
                let q = -&floor(&a[i][j], &b);
                int_columns(&mut a, j, k, [&one, &q, &zero, &one], |x| x);
            }
        }
    }
    let rows: Vec<usize> = (0..m).collect();
    let cols: Vec<usize> = (k..n).collect();
    from_ints(a, (m, n)).extract_slice(&rows, &cols)
}

/// `_hermite_normal_form_modulo_D(A, D)`.
pub fn hermite_modulo(mat: &DomainMatrix, d: &Int) -> DomainMatrix {
    over_zz(mat);
    if *d < Int::ONE {
        raise(
            ErrorKind::DMDomainError,
            "Modulus D must be positive element of domain ZZ.",
        );
    }
    let (m, n) = mat.shape();
    if n < m {
        raise(
            ErrorKind::DMShapeError,
            "Matrix must have at least as many columns as rows.",
        );
    }
    let mut a = ints(mat);
    let mut w: Ints = vec![vec![Int::ZERO; m]; m];
    let modulo = |x: &Int, r: &Int| x.py_mod(r).expect("a positive modulus");
    let mut k = n;
    let mut r = d.clone();
    for i in (0..m).rev() {
        k -= 1;
        for j in (0..k).rev() {
            if !a[i][j].is_zero() {
                let (u, v, d) = gcdex(&a[i][k], &a[i][j]);
                let (p, s) = (floor(&a[i][k], &d), -&floor(&a[i][j], &d));
                int_columns(&mut a, k, j, [&u, &v, &s, &p], |x| {
                    rsympy_ntheory::modular::symmetric_residue(&modulo(&x, &r), &r)
                });
            }
        }
        if a[i][k].is_zero() {
            a[i][k] = r.clone();
        }
        let (u, _, d) = gcdex(&a[i][k], &r);
        for ii in 0..m {
            w[ii][i] = modulo(&(&u * &a[ii][k]), &r);
        }
        if w[i][i].is_zero() {
            w[i][i] = r.clone();
        }
        for j in i + 1..m {
            let q = -&floor(&w[i][j], &w[i][i]);
            int_columns(&mut w, j, i, [&Int::ONE, &q, &Int::ZERO, &Int::ONE], |x| x);
        }
        r = floor(&r, &d);
    }
    from_ints(w, (m, m))
}
