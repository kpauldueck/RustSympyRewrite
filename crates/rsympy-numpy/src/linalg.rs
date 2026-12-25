//! `numpy.linalg` for matrices of floats and complex numbers: elimination
//! with the largest pivot in the column, as LAPACK's `getrf` does it.

use crate::cmath::{self, C};
use crate::reduce::divide;
use crate::ufunc::complex_abs;
use crate::{Along, Buf, COMPLEX128, DType, Error, ErrorKind, FLOAT64, NdArray, Object, Result};

fn error(m: &str) -> Error {
    Error::new(ErrorKind::LinAlg, m)
}

/// The arithmetic of the numbers of a matrix.
trait Number: Copy {
    const ONE: Self;
    fn size(self) -> f64;
    fn times(self, other: Self) -> Self;
    fn minus(self, other: Self) -> Self;
    fn over(self, other: Self) -> Self;
}

impl Number for f64 {
    const ONE: f64 = 1.0;
    fn size(self) -> f64 {
        self.abs()
    }
    fn times(self, other: f64) -> f64 {
        self * other
    }
    fn minus(self, other: f64) -> f64 {
        self - other
    }
    fn over(self, other: f64) -> f64 {
        self / other
    }
}

impl Number for C {
    const ONE: C = (1.0, 0.0);
    fn size(self) -> f64 {
        // (LAPACK compares these)
        self.0.abs() + self.1.abs()
    }
    fn times(self, other: C) -> C {
        cmath::mul(self, other)
    }
    fn minus(self, other: C) -> C {
        (self.0 - other.0, self.1 - other.1)
    }
    fn over(self, other: C) -> C {
        divide(self, other)
    }
}

/// `P*L*U` in place of `a`, which has `n` rows: the order of the rows and
/// whether it is odd; `None` with a pivot that is 0.
fn factor<T: Number>(a: &mut [T], n: usize) -> (Vec<usize>, bool, bool) {
    let mut order: Vec<usize> = (0..n).collect();
    let (mut odd, mut singular) = (false, false);
    for k in 0..n {
        let mut p = k;
        for i in k + 1..n {
            if a[i * n + k].size() > a[p * n + k].size() {
                p = i;
            }
        }
        if a[p * n + k].size() == 0.0 {
            singular = true;
            continue;
        }
        if p != k {
            (0..n).for_each(|j| a.swap(p * n + j, k * n + j));
            order.swap(p, k);
            odd = !odd;
        }
        let inverse = T::ONE.over(a[k * n + k]);
        for i in k + 1..n {
            // (times the reciprocal, as in OpenBLAS)
            let f = a[i * n + k].times(inverse);
            a[i * n + k] = f;
            for j in k + 1..n {
                a[i * n + j] = a[i * n + j].minus(f.times(a[k * n + j]));
            }
        }
    }
    (order, odd, singular)
}

/// The solution of `a*x = b`, whose right side has `m` columns.
fn solved<T: Number>(mut a: Vec<T>, n: usize, b: &[T], m: usize) -> Result<Vec<T>> {
    let (order, _, singular) = factor(&mut a, n);
    if singular {
        return Err(error("Singular matrix"));
    }
    let mut x: Vec<T> = Vec::with_capacity(n * m);
    for p in order {
        x.extend(&b[p * m..(p + 1) * m]);
    }
    for c in 0..m {
        for i in 0..n {
            for k in 0..i {
                x[i * m + c] = x[i * m + c].minus(a[i * n + k].times(x[k * m + c]));
            }
        }
        for i in (0..n).rev() {
            for k in i + 1..n {
                x[i * m + c] = x[i * m + c].minus(a[i * n + k].times(x[k * m + c]));
            }
            x[i * m + c] = x[i * m + c].over(a[i * n + i]);
        }
    }
    Ok(x)
}

/// The type that numpy works with, and the number of rows.
fn square<O: Object>(a: &NdArray<O>) -> Result<(DType, usize)> {
    if a.ndim() < 2 {
        return Err(error(&format!(
            "{}-dimensional array given. Array must be at least two-dimensional",
            a.ndim()
        )));
    }
    if a.ndim() > 2 {
        return Err(Error::not_ported("numpy.linalg with a stack of matrices"));
    }
    if a.shape()[0] != a.shape()[1] {
        return Err(error("Last 2 dimensions of the array must be square"));
    }
    Ok((floating(a.dtype())?, a.shape()[0]))
}

fn floating(t: DType) -> Result<DType> {
    match t {
        DType::Object => Err(Error::type_error(
            "No loop matching the specified signature and casting was found for ufunc inv",
        )),
        DType::Float(16) => Err(Error::type_error(
            "array type float16 is unsupported in linalg",
        )),
        DType::Complex(_) | DType::Float(_) => Ok(t),
        _ => Ok(FLOAT64),
    }
}

/// `numpy.linalg.solve(a, b)`.
pub fn solve<O: Object>(a: &NdArray<O>, b: &NdArray<O>) -> Result<NdArray<O>> {
    let (t, n) = square(a)?;
    let t = t.promote(floating(b.dtype())?);
    let m = match b.shape() {
        [rows] if *rows == n => 1,
        [rows, m] if *rows == n => *m,
        [] => {
            return Err(error(
                "0-dimensional array given. Array must be at least one-dimensional",
            ));
        }
        _ => {
            return Err(Error::value(format!(
                "solve: Input operand 1 has a mismatch in its core dimension 0, with gufunc signature (m,m),(m,n)->(m,n) (size {} is different from {n})",
                b.shape()[0]
            )));
        }
    };
    let x = if matches!(t, DType::Complex(_)) {
        NdArray::new(
            b.shape().to_vec(),
            COMPLEX128,
            Buf::Complex(solved(a.to_complexes()?, n, &b.to_complexes()?, m)?),
        )
    } else {
        NdArray::floats(
            b.shape().to_vec(),
            solved(a.to_floats()?, n, &b.to_floats()?, m)?,
        )
    };
    x.as_type(t)
}

/// `numpy.linalg.inv(a)`.
pub fn inv<O: Object>(a: &NdArray<O>) -> Result<NdArray<O>> {
    let (t, n) = square(a)?;
    solve(a, &crate::eye(n, n, 0, t)?)
}

/// `numpy.linalg.det(a)`, as an array of no dimension.
pub fn det<O: Object>(a: &NdArray<O>) -> Result<NdArray<O>> {
    // (the logarithms of the pivots are added up)
    let (t, n) = square(a)?;
    let d = if matches!(t, DType::Complex(_)) {
        let mut v = a.to_complexes()?;
        let (_, odd, _) = factor(&mut v, n);
        let (mut sign, mut log) = ((if odd { -1.0 } else { 1.0 }, 0.0), 0.0);
        for i in 0..n {
            let x = v[i * n + i];
            let size = complex_abs(x);
            sign = cmath::mul(sign, (x.0 / size, x.1 / size));
            log += size.ln();
        }
        let d = cmath::mul(sign, (log.exp(), 0.0));
        NdArray::new(
            vec![],
            COMPLEX128,
            Buf::Complex(vec![if log == f64::NEG_INFINITY {
                (0.0, 0.0)
            } else {
                d
            }]),
        )
    } else {
        let mut v = a.to_floats()?;
        let (_, odd, _) = factor(&mut v, n);
        let (mut sign, mut log) = (if odd { -1.0 } else { 1.0 }, 0.0);
        for i in 0..n {
            let x = v[i * n + i];
            sign *= if x < 0.0 { -1.0 } else { 1.0 };
            log += x.abs().ln();
        }
        // (a singular matrix has the sign 0)
        let d = if log == f64::NEG_INFINITY {
            0.0
        } else {
            sign * log.exp()
        };
        NdArray::floats(vec![], vec![d])
    };
    d.as_type(t)
}

/// `numpy.linalg.matrix_power(a, n)`.
pub fn matrix_power<O: Object>(a: &NdArray<O>, n: i64) -> Result<NdArray<O>> {
    let rows = match a.shape() {
        [m, k] if m == k => *m,
        [_, _] => return Err(error("Last 2 dimensions of the array must be square")),
        _ => {
            return Err(Error::not_ported(
                "numpy.linalg.matrix_power of a stack of matrices",
            ));
        }
    };
    if n == 0 {
        return crate::eye(rows, rows, 0, a.dtype());
    }
    let a = if n < 0 { inv(a)? } else { a.clone() };
    let n = n.unsigned_abs();
    let times = |a: &NdArray<O>, b: &NdArray<O>| crate::matmul(a, b);
    match n {
        1 => return Ok(a.copy()),
        2 => return times(&a, &a),
        3 => return times(&times(&a, &a)?, &a),
        _ => {}
    }
    let (mut z, mut result, mut n) = (None::<NdArray<O>>, None::<NdArray<O>>, n);
    while n > 0 {
        let next = match &z {
            None => a.clone(),
            Some(z) => times(z, z)?,
        };
        if n % 2 == 1 {
            result = Some(match &result {
                None => next.clone(),
                Some(r) => times(r, &next)?,
            });
        }
        z = Some(next);
        n /= 2;
    }
    Ok(result.expect("n is not 0"))
}

/// `numpy.linalg.norm(a)`: the root of the sum of squares of all items.
pub fn norm<O: Object>(a: &NdArray<O>) -> Result<f64> {
    let sum: f64 = match floating(a.dtype()) {
        Ok(DType::Complex(_)) => a
            .to_complexes()?
            .iter()
            .map(|z| z.0 * z.0 + z.1 * z.1)
            .sum(),
        _ => a.to_floats()?.iter().map(|x| x * x).sum(),
    };
    Ok(sum.sqrt())
}

/// `numpy.linalg.norm(a, axis=axis)` of vectors.
pub fn norm_along<O: Object>(a: &NdArray<O>, how: &Along) -> Result<NdArray<O>> {
    use crate::{Operand, apply};
    let size = apply("absolute", &[Operand::array(a.clone())])?;
    let squares = apply("square", &[Operand::array(size)])?;
    apply("sqrt", &[Operand::array(crate::sum(&squares, how)?)])
}

/// The singular values of a matrix, the largest first, by rotations of its
/// columns (Jacobi's method on one side).
fn singular_values(mut columns: Vec<Vec<C>>) -> Vec<f64> {
    let n = columns.len();
    for _ in 0..60 {
        let mut turned = false;
        for p in 0..n {
            for q in p + 1..n {
                let square = |v: &[C]| v.iter().map(|z| z.0 * z.0 + z.1 * z.1).sum::<f64>();
                let (alpha, beta) = (square(&columns[p]), square(&columns[q]));
                let g = columns[p]
                    .iter()
                    .zip(&columns[q])
                    .fold((0.0, 0.0), |s: C, (a, b)| {
                        let z = cmath::mul((a.0, -a.1), *b);
                        (s.0 + z.0, s.1 + z.1)
                    });
                let size = complex_abs(g);
                if size <= f64::EPSILON * (alpha * beta).sqrt() || size == 0.0 {
                    continue;
                }
                turned = true;
                let zeta = (beta - alpha) / (2.0 * size);
                let t = zeta.signum() / (zeta.abs() + (1.0 + zeta * zeta).sqrt());
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = c * t;
                let phase = (g.0 / size, g.1 / size);
                for i in 0..columns[p].len() {
                    let (a, b) = (columns[p][i], columns[q][i]);
                    // (turned so that the product of the two is real)
                    let b = cmath::mul((phase.0, -phase.1), b);
                    columns[p][i] = (c * a.0 - s * b.0, c * a.1 - s * b.1);
                    columns[q][i] = (s * a.0 + c * b.0, s * a.1 + c * b.1);
                }
            }
        }
        if !turned {
            break;
        }
    }
    let mut v: Vec<f64> = columns
        .iter()
        .map(|c| c.iter().map(|z| z.0 * z.0 + z.1 * z.1).sum::<f64>().sqrt())
        .collect();
    v.sort_by(|a, b| b.total_cmp(a));
    v
}

/// The eigenvalues of a symmetric matrix, the largest first, with the unit
/// vector of each, whose first number is not positive (Jacobi's method).
pub(crate) fn symmetric_eigen(a: &[f64], n: usize) -> (Vec<f64>, Vec<Vec<f64>>) {
    let mut a = a.to_vec();
    let mut vectors: Vec<Vec<f64>> = (0..n)
        .map(|i| (0..n).map(|j| f64::from(i == j)).collect())
        .collect();
    for _ in 0..60 {
        let mut turned = false;
        for p in 0..n {
            for q in p + 1..n {
                let x = a[p * n + q];
                if x.abs() <= f64::EPSILON * (a[p * n + p] * a[q * n + q]).abs().sqrt() || x == 0.0
                {
                    continue;
                }
                turned = true;
                let theta = (a[q * n + q] - a[p * n + p]) / (2.0 * x);
                let t = theta.signum() / (theta.abs() + (1.0 + theta * theta).sqrt());
                let c = 1.0 / (1.0 + t * t).sqrt();
                let s = c * t;
                for i in 0..n {
                    let (u, v) = (a[i * n + p], a[i * n + q]);
                    a[i * n + p] = c * u - s * v;
                    a[i * n + q] = s * u + c * v;
                }
                for i in 0..n {
                    let (u, v) = (a[p * n + i], a[q * n + i]);
                    a[p * n + i] = c * u - s * v;
                    a[q * n + i] = s * u + c * v;
                }
                for i in 0..n {
                    let (u, v) = (vectors[p][i], vectors[q][i]);
                    vectors[p][i] = c * u - s * v;
                    vectors[q][i] = s * u + c * v;
                }
            }
        }
        if !turned {
            break;
        }
    }
    let mut order: Vec<usize> = (0..n).collect();
    order.sort_by(|i, j| a[j * n + j].total_cmp(&a[i * n + i]));
    let values = order.iter().map(|i| a[i * n + i]).collect();
    let vectors = order
        .iter()
        .map(|i| {
            let v = &vectors[*i];
            let sign = if v.iter().find(|x| **x != 0.0).is_some_and(|x| *x > 0.0) {
                -1.0
            } else {
                1.0
            };
            v.iter().map(|x| sign * x).collect()
        })
        .collect();
    (values, vectors)
}

/// `numpy.linalg.eigvals(a)`: by QR steps on the Hessenberg form, as LAPACK's
/// `geev` does, but always with complex numbers.
pub fn eigvals<O: Object>(a: &NdArray<O>) -> Result<NdArray<O>> {
    let (t, n) = square(a)?;
    let mut h = a.to_complexes()?;
    if h.iter().any(|z| !z.0.is_finite() || !z.1.is_finite()) {
        return Err(error("Array must not contain infs or NaNs"));
    }
    let minus = |x: C, y: C| (x.0 - y.0, x.1 - y.1);
    let conj = |z: C| (z.0, -z.1);
    // the turn of two rows (or columns) that makes y zero: (c, s, r)
    let turn = |x: C, y: C| -> (f64, C) {
        let (p, q) = (complex_abs(x), complex_abs(y));
        if q == 0.0 {
            return (1.0, (0.0, 0.0));
        }
        if p == 0.0 {
            return (0.0, (y.0 / q, -y.1 / q));
        }
        let r = p.hypot(q);
        let unit = (x.0 / p, x.1 / p);
        let s = cmath::mul(unit, conj(y));
        (p / r, (s.0 / r, s.1 / r))
    };
    // rows i and j become c*i + s*j and c*j - conj(s)*i
    let rows = |h: &mut [C], i: usize, j: usize, (c, s): (f64, C)| {
        for k in 0..n {
            let (x, y) = (h[i * n + k], h[j * n + k]);
            let (sy, sx) = (cmath::mul(s, y), cmath::mul(conj(s), x));
            h[i * n + k] = (c * x.0 + sy.0, c * x.1 + sy.1);
            h[j * n + k] = (c * y.0 - sx.0, c * y.1 - sx.1);
        }
    };
    let columns = |h: &mut [C], i: usize, j: usize, (c, s): (f64, C)| {
        for k in 0..n {
            let (x, y) = (h[k * n + i], h[k * n + j]);
            let (sy, sx) = (cmath::mul(conj(s), y), cmath::mul(s, x));
            h[k * n + i] = (c * x.0 + sy.0, c * x.1 + sy.1);
            h[k * n + j] = (c * y.0 - sx.0, c * y.1 - sx.1);
        }
    };
    for k in 0..n.saturating_sub(2) {
        for i in (k + 2..n).rev() {
            let g = turn(h[(i - 1) * n + k], h[i * n + k]);
            if g.1 != (0.0, 0.0) {
                rows(&mut h, i - 1, i, g);
                columns(&mut h, i - 1, i, g);
                h[i * n + k] = (0.0, 0.0);
            }
        }
    }
    let mut end = n;
    let mut steps = 0;
    while end > 1 {
        // the last block without a zero below its diagonal
        let mut start = end - 1;
        while start > 0 {
            let below = complex_abs(h[start * n + start - 1]);
            let beside =
                complex_abs(h[start * n + start]) + complex_abs(h[(start - 1) * n + start - 1]);
            if below <= f64::EPSILON * beside {
                h[start * n + start - 1] = (0.0, 0.0);
                break;
            }
            start -= 1;
        }
        if start == end - 1 {
            end -= 1;
            steps = 0;
            continue;
        }
        steps += 1;
        if steps > 300 {
            return Err(error("Eigenvalues did not converge"));
        }
        // the eigenvalue of the last 2x2 block next to its last number
        let (p, q) = (h[(end - 2) * n + end - 2], h[(end - 2) * n + end - 1]);
        let (r, s) = (h[(end - 1) * n + end - 2], h[(end - 1) * n + end - 1]);
        let half = minus(p, s);
        let half = (half.0 / 2.0, half.1 / 2.0);
        let (square, product) = (cmath::mul(half, half), cmath::mul(q, r));
        let root = cmath::csqrt((square.0 + product.0, square.1 + product.1));
        let far = (half.0 + root.0, half.1 + root.1);
        let near = minus(half, root);
        let step = if complex_abs(far) < complex_abs(near) {
            far
        } else {
            near
        };
        let mut shift = (s.0 + step.0, s.1 + step.1);
        if steps % 10 == 0 {
            shift = (s.0 + complex_abs(r), s.1);
        }
        for i in start..end {
            h[i * n + i] = minus(h[i * n + i], shift);
        }
        let mut turns = vec![];
        for i in start..end - 1 {
            let g = turn(h[i * n + i], h[(i + 1) * n + i]);
            rows(&mut h, i, i + 1, g);
            turns.push(g);
        }
        for (i, g) in turns.into_iter().enumerate() {
            columns(&mut h, start + i, start + i + 1, g);
        }
        for i in start..end {
            let z = h[i * n + i];
            h[i * n + i] = (z.0 + shift.0, z.1 + shift.1);
        }
    }
    let mut v: Vec<C> = (0..n).map(|i| h[i * n + i]).collect();
    if matches!(t, DType::Complex(_)) {
        return NdArray::new(vec![n], COMPLEX128, Buf::Complex(v)).as_type(t);
    }
    // (those of real numbers are real or come in pairs)
    let size = v.iter().map(|z| complex_abs(*z)).fold(0.0, f64::max);
    for z in &mut v {
        if z.1.abs() <= 8.0 * n as f64 * f64::EPSILON * size {
            z.1 = 0.0;
        }
    }
    if v.iter().all(|z| z.1 == 0.0) {
        return NdArray::floats(vec![n], v.iter().map(|z| z.0).collect()).as_type(t);
    }
    Ok(NdArray::new(vec![n], COMPLEX128, Buf::Complex(v)))
}

/// `numpy.linalg.matrix_rank(a)`.
pub fn matrix_rank<O: Object>(a: &NdArray<O>) -> Result<i64> {
    if a.ndim() < 2 {
        return Ok(i64::from(a.to_bools().into_iter().any(|x| x)));
    }
    let [m, n] = a.shape() else {
        return Err(Error::not_ported(
            "numpy.linalg.matrix_rank of a stack of matrices",
        ));
    };
    let largest = (*m).max(*n) as f64;
    // (the smaller of the two is the number of values)
    let a = if n > m { a.t() } else { a.clone() };
    let columns: Result<Vec<Vec<C>>> = a.t().rows()?.iter().map(NdArray::to_complexes).collect();
    let values = singular_values(columns?);
    let limit = values.first().unwrap_or(&0.0) * largest * f64::EPSILON;
    Ok(values.iter().filter(|x| **x > limit).count() as i64)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::NoObject;

    type A = NdArray<NoObject>;

    #[test]
    fn matrices() {
        let a = A::floats(vec![2, 2], vec![1.0, 2.0, 3.0, 4.0]);
        let i = inv(&a).unwrap().to_floats().unwrap();
        for (x, y) in i.iter().zip([-2.0, 1.0, 1.5, -0.5]) {
            assert!((x - y).abs() < 1e-15);
        }
        assert!((det(&a).unwrap().to_floats().unwrap()[0] + 2.0).abs() < 1e-15);
        assert_eq!(matrix_rank(&a).unwrap(), 2);
        let b = A::ints(vec![2, 3], vec![1, 2, 3, 2, 4, 6]);
        assert_eq!(matrix_rank(&b).unwrap(), 1);
        let p = matrix_power(&A::ints(vec![2, 2], vec![1, 1, 0, 1]), 5).unwrap();
        assert_eq!(p.to_buf(), Buf::Int(vec![1, 5, 0, 1]));
        assert!(inv(&A::ints(vec![2, 2], vec![1, 2, 2, 4])).is_err());
    }
}
