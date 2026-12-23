//! `sympy.ntheory.multinomial`.

use crate::{Int, PyDict};

/// `binomial_coefficients(n)`: `{(k1, k2): C(n, k1)}` with `k1 + k2 = n`,
/// in the dict's insertion order.
pub fn binomial_coefficients(n: i64) -> PyDict<Vec<i64>, Int> {
    let mut d = PyDict::new();
    d.insert(vec![0, n], Int::ONE);
    d.insert(vec![n, 0], Int::ONE);
    let mut a = Int::ONE;
    for k in 1..=n / 2 {
        a = (&a * &Int::from(n - k + 1))
            .floor_div(&Int::from(k))
            .expect("k > 0");
        d.insert(vec![k, n - k], a.clone());
        d.insert(vec![n - k, k], a.clone());
    }
    d
}

/// `multinomial_coefficients(m, n)`, in the dict's insertion order.
pub fn multinomial_coefficients(m: usize, n: i64) -> PyDict<Vec<i64>, Int> {
    if m == 0 {
        let mut d = PyDict::new();
        if n == 0 {
            d.insert(vec![], Int::ONE);
        }
        return d;
    }
    if m == 2 {
        return binomial_coefficients(n);
    }
    if m as i64 >= 2 * n && n > 1 {
        return multinomial_sparse(m, n);
    }
    let mut t = vec![0i64; m];
    t[0] = n;
    let mut r: PyDict<Vec<i64>, Int> = PyDict::new();
    r.insert(t.clone(), Int::ONE);
    // j will be the leftmost nonzero position
    let mut j = if n != 0 { 0 } else { m };
    // enumerate tuples in co-lex order
    while j + 1 < m {
        // compute next tuple
        let tj = t[j];
        if j != 0 {
            t[j] = 0;
            t[0] = tj;
        }
        let start;
        let mut v;
        if tj > 1 {
            t[j + 1] += 1;
            j = 0;
            start = 1;
            v = Int::ZERO;
        } else {
            j += 1;
            start = j + 1;
            v = r.get(&t).expect("an earlier tuple").clone();
            t[j] += 1;
        }
        // compute the value
        // NB: the initialization of v was done above
        for k in start..m {
            if t[k] != 0 {
                t[k] -= 1;
                v = &v + r.get(&t).expect("an earlier tuple");
                t[k] += 1;
            }
        }
        t[0] -= 1;
        let val = (&v * &Int::from(tj))
            .floor_div(&Int::from(n - t[0]))
            .expect("n > t[0]");
        r.insert(t.clone(), val);
    }
    r
}

/// `dict(multinomial_coefficients_iterator(m, n))` for `m >= 2*n`, `n > 1`.
fn multinomial_sparse(m: usize, n: i64) -> PyDict<Vec<i64>, Int> {
    let nonzero = |t: &[i64]| -> Vec<i64> { t.iter().copied().filter(|&i| i != 0).collect() };
    let mut mc: PyDict<Vec<i64>, Int> = PyDict::new();
    for (k, v) in multinomial_coefficients(n as usize, n).iter() {
        mc.insert(nonzero(k), v.clone());
    }
    let mut out = PyDict::new();
    let mut t = vec![0i64; m];
    t[0] = n;
    out.insert(
        t.clone(),
        mc.get(&nonzero(&t)).expect("coefficient").clone(),
    );
    let mut j = 0;
    while j + 1 < m {
        let tj = t[j];
        if j != 0 {
            t[j] = 0;
            t[0] = tj;
        }
        if tj > 1 {
            t[j + 1] += 1;
            j = 0;
        } else {
            j += 1;
            t[j] += 1;
        }
        t[0] -= 1;
        out.insert(
            t.clone(),
            mc.get(&nonzero(&t)).expect("coefficient").clone(),
        );
    }
    out
}
