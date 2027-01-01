//! `sympy.liealgebras.weyl_group`.

use rsympy_mpf::{GammaType, Mpf, Rnd};
use rsympy_num::{Int, Rational};

use crate::error::{ErrorKind, not_ported, raise};

use super::cartan_type::{CartanType, Series, python_int};

/// `group_order()`: mpmath's factorial gives an `mpf` for types A to D.
#[derive(Clone, Debug, PartialEq)]
pub enum GroupOrder {
    Mpf(Mpf),
    Int(i64),
}

/// `element_order(...)`: a float where the formula for G2 divides.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum ElementOrder {
    Int(u64),
    Float(f64),
}

/// A square matrix, by rows.
pub type Matrix = Vec<Vec<Rational>>;

fn rat(p: i64, q: i64) -> Rational {
    Rational::new(Int::from(p), Int::from(q)).expect("q is not 0")
}

fn eye(n: usize) -> Matrix {
    let row = |i| (0..n).map(|j| rat(i64::from(i == j), 1)).collect();
    (0..n).map(row).collect()
}

fn mul(a: &Matrix, b: &Matrix) -> Matrix {
    let n = a.len();
    let entry = |i: usize, j: usize| {
        let mut sum = rat(0, 1);
        for k in 0..n {
            if !a[i][k].is_zero() && !b[k][j].is_zero() {
                sum = &sum + &(&a[i][k] * &b[k][j]);
            }
        }
        sum
    };
    (0..n)
        .map(|i| (0..n).map(|j| entry(i, j)).collect())
        .collect()
}

/// `rows / q`.
fn over<const N: usize>(q: i64, rows: [[i64; N]; N]) -> Matrix {
    rows.iter()
        .map(|r| r.iter().map(|p| rat(*p, q)).collect())
        .collect()
}

/// `m[i, j]`'s place in one direction.
fn at(n: usize, i: i64) -> usize {
    let j = if i < 0 { i + n as i64 } else { i };
    match usize::try_from(j) {
        Ok(j) if j < n => j,
        _ => raise(ErrorKind::IndexError, "Index out of range"),
    }
}

/// `eye(n)` with the rows `i` and `i + 1` exchanged, each entry checked in
/// the order in which SymPy sets it.
fn exchange(n: usize, i: i64, off_diagonal: i64) -> Matrix {
    let mut mat = eye(n);
    let (a, b) = (at(n, i), at(n, i + 1));
    mat[a][a] = rat(0, 1);
    mat[a][b] = rat(off_diagonal, 1);
    mat[b][a] = rat(off_diagonal, 1);
    mat[b][b] = rat(0, 1);
    mat
}

/// `WeylGroup(cartan_type).generators()`.
pub fn generators(t: &CartanType) -> Vec<String> {
    (1..=t.rank()).map(|i| format!("r{i}")).collect()
}

/// `group_order()`.
pub fn group_order(t: &CartanType) -> GroupOrder {
    let n = t.rank();
    // fac(n) * 2**e, at mpmath's default precision
    let fac = |n: i64, e: i64| {
        let x = rsympy_mpf::from_int(&Int::from(n), 0, Rnd::Floor);
        let f = rsympy_mpf::mpf_gamma(&x, 53, Rnd::Nearest, GammaType::Factorial)
            .unwrap_or_else(|e| crate::error::raise_mpf(e));
        GroupOrder::Mpf(rsympy_mpf::mpf_shift(&f, e))
    };
    match (t.series, n) {
        (Series::A, _) => fac(n + 1, 0),
        (Series::B | Series::C, _) => fac(n, n),
        (Series::D, _) => fac(n, n - 1),
        (Series::E, 6) => GroupOrder::Int(51840),
        (Series::E, 7) => GroupOrder::Int(2_903_040),
        (Series::E, _) => GroupOrder::Int(696_729_600),
        (Series::F, _) => GroupOrder::Int(1152),
        (Series::G, _) => GroupOrder::Int(12),
    }
}

/// `group_name()`.
pub fn group_name(t: &CartanType) -> String {
    let n = t.rank();
    match t.series {
        Series::A => format!(
            "S{}: the symmetric group acting on {} elements.",
            n + 1,
            n + 1
        ),
        Series::B | Series::C => {
            format!("The hyperoctahedral group acting on {} elements.", 2 * n)
        }
        Series::D => format!("The symmetry group of the {n}-dimensional demihypercube."),
        Series::E => format!("The symmetry group of the {n}-polytope."),
        Series::F => "The symmetry group of the 24-cell, or icositetrachoron.".to_string(),
        Series::G => {
            "D6, the dihedral group of order 12, and symmetry group of the hexagon.".to_string()
        }
    }
}

/// `list(weylelt)[1::3]`: the reflections of `'r1*r2'`. (Every third
/// character: a number of two digits is not read as one.)
fn reflections(weylelt: &str) -> Vec<char> {
    weylelt.chars().skip(1).step_by(3).collect()
}

/// `delete_doubles(reflections)`: deletes a reflection that comes twice in a
/// row, in one pass.
pub fn delete_doubles(reflections: &[char]) -> Vec<char> {
    let mut copy = reflections.to_vec();
    let mut counter = 0;
    while counter < copy.len() {
        if counter < copy.len() - 1 && copy[counter + 1] == copy[counter] {
            copy.drain(counter..counter + 2);
        }
        counter += 1;
    }
    copy
}

/// `element_order(weylelt)`.
pub fn element_order(t: &CartanType, weylelt: &str) -> ElementOrder {
    if t.series == Series::G {
        let mut refl = reflections(weylelt);
        let mut m = delete_doubles(&refl);
        while delete_doubles(&m) != m {
            m = delete_doubles(&m);
            refl = m.clone();
        }
        return match refl.len() {
            0 => ElementOrder::Int(1),
            n if n % 2 == 1 => ElementOrder::Int(2),
            n => {
                let m = (n / 2) as i64;
                let gcd = Int::from(m).gcd(&Int::from(6)).as_i64().expect("small");
                let lcm = (6 * m) as f64 / gcd as f64;
                ElementOrder::Float(lcm / m as f64)
            }
        };
    }
    let form = matrix_form(t, weylelt);
    let one = eye(form.len());
    let mut a = form.clone();
    let mut order = 1;
    while a != one {
        // (SymPy's r1 of type E is no reflection: its loop has no end)
        if order > 100_000 || a.iter().flatten().any(|x| x.denom().bit_length() > 512) {
            not_ported("the order of an element that has none");
        }
        a = mul(&a, &form);
        order += 1;
    }
    ElementOrder::Int(order)
}

/// `matrix_form(weylelt)`, by rows.
pub fn matrix_form(t: &CartanType, weylelt: &str) -> Matrix {
    let n = t.rank();
    let len = t.dimension() as usize;
    let mut matrixform = eye(len);
    for elt in reflections(weylelt) {
        let a = python_int(&elt.to_string());
        let mat = match t.series {
            Series::A => exchange(len, a - 1, 1),
            Series::D if a < n => exchange(len, a - 1, 1),
            Series::D => exchange(len, n - 2, -1),
            Series::B | Series::C => {
                if a == 1 {
                    let mut mat = eye(len);
                    mat[0][0] = rat(-1, 1);
                    mat
                } else {
                    exchange(len, a - 2, 1)
                }
            }
            Series::G if a == 1 => over(1, [[1, 0, 0], [0, 0, 1], [0, 1, 0]]),
            Series::G => over(3, [[2, 2, -1], [2, -1, 2], [-1, 2, 2]]),
            Series::F => match a {
                1 => exchange(4, 1, 1),
                2 => exchange(4, 2, 1),
                3 => {
                    let mut mat = eye(4);
                    mat[3][3] = rat(-1, 1);
                    mat
                }
                _ => over(
                    2,
                    [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]],
                ),
            },
            Series::E => match a {
                1 if rsympy_num::fixes::on() => {
                    // the reflection of the root (1, -1, ..., -1, 1)/2
                    let sign = |i: usize| if i == 0 || i == 7 { 1 } else { -1 };
                    let mut mat = eye(8);
                    for (i, row) in mat.iter_mut().enumerate() {
                        for (j, at) in row.iter_mut().enumerate() {
                            *at = rat(if i == j { 3 } else { -sign(i) * sign(j) }, 4);
                        }
                    }
                    mat
                }
                1 => over(
                    4,
                    [
                        [3, 1, 1, 1, 1, 1, 1, -1],
                        [1, 3, -1, -1, -1, -1, 1, -1],
                        [1, -1, 3, -1, -1, -1, -1, 1],
                        [1, -1, -1, 3, -1, -1, -1, 1],
                        [1, -1, -1, -1, 3, -1, -1, 1],
                        [1, -1, -1, -1, -1, 3, -1, 1],
                        [1, -1, -1, -1, -1, -1, -3, 1],
                        [1, -1, -1, -1, -1, -1, -1, 3],
                    ],
                ),
                2 => exchange(8, 0, -1),
                _ => exchange(8, a - 3, 1),
            },
        };
        matrixform = mul(&matrixform, &mat);
    }
    matrixform
}

/// `coxeter_diagram()`.
pub fn coxeter_diagram(t: &CartanType) -> String {
    match t.series {
        Series::A | Series::D | Series::E => t.dynkin_diagram(),
        Series::B | Series::C => {
            t.dynkin_diagram()
                .replacen(if t.series == Series::B { "=>=" } else { "=<=" }, "===", 1)
        }
        Series::F => t.dynkin_diagram().replacen("=>=", "===", 1),
        Series::G => "0≡≡≡0\n1   2".to_string(),
    }
}
