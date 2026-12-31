//! The singular values and right singular vectors of a square matrix, by the
//! steps of LAPACK's `dgesdd` for small ones (`dgebd2`, then `dbdsqr`), as
//! their signs depend on them.

/// `sign(|a|, b)` of Fortran.
fn sign(a: f64, b: f64) -> f64 {
    a.abs().copysign(b)
}

/// `dlartg`: `(c, s, r)` with `c*f + s*g = r` and `c*g - s*f = 0`.
fn turn(f: f64, g: f64) -> (f64, f64, f64) {
    if g == 0.0 {
        (1.0, 0.0, f)
    } else if f == 0.0 {
        (0.0, sign(1.0, g), g.abs())
    } else {
        let d = (f * f + g * g).sqrt();
        let r = sign(d, f);
        (f.abs() / d, g / r, r)
    }
}

/// `dlas2`: the smaller singular value of `[[f, g], [0, h]]`.
fn smaller(f: f64, g: f64, h: f64) -> f64 {
    let (f, g, h) = (f.abs(), g.abs(), h.abs());
    let (least, most) = (f.min(h), f.max(h));
    if least == 0.0 {
        return 0.0;
    }
    let (a, t) = (least / most + 1.0, (most - least) / most);
    if g < most {
        let u = (g / most) * (g / most);
        return least * (2.0 / ((a * a + u).sqrt() + (t * t + u).sqrt()));
    }
    let u = most / g;
    if u == 0.0 {
        return least * most / g;
    }
    let (a, t) = (a * u, t * u);
    let c = 1.0 / ((a * a + 1.0).sqrt() + (t * t + 1.0).sqrt());
    2.0 * (least * c * u)
}

/// `dlasv2`: the singular values of `[[f, g], [0, h]]`, the smaller one
/// first, and the sine and cosine for the right vectors.
fn two_by_two(f: f64, g: f64, h: f64) -> (f64, f64, f64, f64) {
    let swap = h.abs() > f.abs();
    let (ft, ht) = if swap { (h, f) } else { (f, h) };
    let (fa, ha, ga) = (ft.abs(), ht.abs(), g.abs());
    let mut largest = if swap { 3 } else { 1 };
    let (low, high, clt, crt, slt, srt);
    if ga == 0.0 {
        (low, high, clt, crt, slt, srt) = (ha, fa, 1.0, 1.0, 0.0, 0.0);
    } else {
        if ga > fa {
            largest = 2;
        }
        if ga > fa && fa / ga < f64::EPSILON / 2.0 {
            high = ga;
            low = if ha > 1.0 {
                fa / (ga / ha)
            } else {
                fa / ga * ha
            };
            (clt, slt, srt, crt) = (1.0, ht / g, 1.0, ft / g);
        } else {
            let d = fa - ha;
            let l = if d == fa { 1.0 } else { d / fa };
            let m = g / ft;
            let t = 2.0 - l;
            let mm = m * m;
            let s = (t * t + mm).sqrt();
            let r = if l == 0.0 {
                m.abs()
            } else {
                (l * l + mm).sqrt()
            };
            let a = (s + r) * 0.5;
            (low, high) = (ha / a, fa * a);
            let t = if mm != 0.0 {
                (m / (s + t) + m / (r + l)) * (a + 1.0)
            } else if l == 0.0 {
                sign(2.0, ft) * sign(1.0, g)
            } else {
                g / sign(d, ft) + m / t
            };
            let l = (t * t + 4.0).sqrt();
            (crt, srt) = (2.0 / l, t / l);
            clt = (crt + srt * m) / a;
            slt = ht / ft * srt / a;
        }
    }
    let (csl, snl, csr, snr) = if swap {
        (srt, crt, slt, clt)
    } else {
        (clt, slt, crt, srt)
    };
    let s = match largest {
        1 => sign(1.0, csr) * sign(1.0, csl) * sign(1.0, f),
        2 => sign(1.0, snr) * sign(1.0, csl) * sign(1.0, g),
        _ => sign(1.0, snr) * sign(1.0, snl) * sign(1.0, h),
    };
    let low = sign(low, s * sign(1.0, f) * sign(1.0, h));
    (low, sign(high, s), snr, csr)
}

/// `dlarfg`: makes `x` a multiple of the first unit vector. Gives that first
/// number; `x` becomes the vector `v` with `v[0] = 1`, and tau is returned.
fn reflector(x: &mut [f64]) -> (f64, f64) {
    let norm = x[1..].iter().fold(0f64, |n, y| n.hypot(*y));
    let alpha = x[0];
    x[0] = 1.0;
    if norm == 0.0 {
        return (alpha, 0.0);
    }
    let beta = -sign(alpha.hypot(norm), alpha);
    x[1..].iter_mut().for_each(|y| *y /= alpha - beta);
    (beta, (beta - alpha) / beta)
}

/// The rows `i` and `j` turned (`drot`).
fn rotate(rows: &mut [Vec<f64>], i: usize, j: usize, (c, s): (f64, f64)) {
    rsympy_num::limit::tick();
    for k in 0..rows[i].len() {
        let (x, y) = (rows[i][k], rows[j][k]);
        rows[i][k] = c * x + s * y;
        rows[j][k] = c * y - s * x;
    }
}

/// The singular values of the `n` by `n` matrix, the largest first, and
/// the rows of `V^T`.
pub(crate) fn right(a: &[f64], n: usize) -> (Vec<f64>, Vec<Vec<f64>>) {
    let mut a: Vec<Vec<f64>> = a.chunks_exact(n.max(1)).map(<[f64]>::to_vec).collect();
    let mut vt: Vec<Vec<f64>> = (0..n)
        .map(|i| (0..n).map(|j| f64::from(i == j)).collect())
        .collect();
    if n <= 1 {
        return (a.iter().map(|r| r[0].abs()).collect(), vt);
    }
    // dgebd2: to two diagonals
    let (mut d, mut e, mut kept) = (vec![0.0; n], vec![0.0; n - 1], vec![]);
    for i in 0..n {
        let mut v: Vec<f64> = (i..n).map(|r| a[r][i]).collect();
        let (beta, tau) = reflector(&mut v);
        d[i] = beta;
        for c in i + 1..n {
            rsympy_num::limit::tick();
            let dot: f64 = v.iter().zip(&a[i..]).map(|(v, r)| v * r[c]).sum();
            for (v, r) in v.iter().zip(&mut a[i..]) {
                r[c] -= tau * dot * v;
            }
        }
        if i + 1 < n {
            let mut v = a[i][i + 1..].to_vec();
            let (beta, tau) = reflector(&mut v);
            e[i] = beta;
            for r in &mut a[i + 1..] {
                rsympy_num::limit::tick();
                let dot: f64 = v.iter().zip(&r[i + 1..]).map(|(v, x)| v * x).sum();
                for (v, x) in v.iter().zip(&mut r[i + 1..]) {
                    *x -= tau * dot * v;
                }
            }
            kept.push((v, tau));
        }
    }
    diagonalize(&mut d, &mut e, &mut vt);
    for (i, (v, tau)) in kept.iter().enumerate().rev() {
        for r in &mut vt {
            rsympy_num::limit::tick();
            let dot: f64 = v.iter().zip(&r[i + 1..]).map(|(v, x)| v * x).sum();
            for (v, x) in v.iter().zip(&mut r[i + 1..]) {
                *x -= tau * dot * v;
            }
        }
    }
    (d, vt)
}

/// `dbdsqr` for an upper bidiagonal matrix and `V^T`.
fn diagonalize(d: &mut [f64], e: &mut [f64], vt: &mut [Vec<f64>]) {
    let n = d.len();
    let eps = f64::EPSILON / 2.0;
    let tol = eps.powf(-0.125).clamp(10.0, 100.0) * eps;
    let mut least = d[0].abs();
    let mut mu = least;
    for i in 1..n {
        if least == 0.0 {
            break;
        }
        mu = d[i].abs() * (mu / (mu + e[i - 1].abs()));
        least = least.min(mu);
    }
    let most = 6 * n * n;
    let thresh = (tol * least / (n as f64).sqrt()).max(most as f64 * f64::MIN_POSITIVE);
    let (mut steps, mut m, mut down) = (0, n - 1, true);
    // (the block of the step before)
    let mut old: Option<(usize, usize)> = None;
    'blocks: while m > 0 && steps <= most {
        let mut largest = d[m].abs();
        let mut start = 0;
        for l in (0..m).rev() {
            if e[l].abs() <= thresh {
                e[l] = 0.0;
                start = l + 1;
                break;
            }
            largest = largest.max(d[l].abs()).max(e[l].abs());
        }
        let l = start;
        if l == m {
            m -= 1;
            continue;
        }
        if l + 1 == m {
            let (low, high, s, c) = two_by_two(d[l], e[l], d[m]);
            (d[l], e[l], d[m]) = (high, 0.0, low);
            rotate(vt, l, m, (c, s));
            if m < 2 {
                break;
            }
            m -= 2;
            continue;
        }
        if old.is_none_or(|(ol, om)| l > om || m < ol) {
            down = d[l].abs() >= d[m].abs();
        }
        // small elements off the diagonal
        let (last, at) = if down { (m - 1, m) } else { (l, l) };
        if e[last].abs() <= tol * d[at].abs() {
            e[last] = 0.0;
            continue;
        }
        let mut mu = d[if down { l } else { m }].abs();
        let mut low = mu;
        for k in 0..m - l {
            let (i, next) = if down {
                (l + k, l + k + 1)
            } else {
                (m - 1 - k, m - 1 - k)
            };
            if e[i].abs() <= tol * mu {
                e[i] = 0.0;
                continue 'blocks;
            }
            mu = d[next].abs() * (mu / (mu + e[i].abs()));
            low = low.min(mu);
        }
        old = Some((l, m));
        let mut shift = 0.0;
        if n as f64 * tol * (low / largest) > eps.max(tol * 0.01) {
            let first;
            (first, shift) = if down {
                (d[l].abs(), smaller(d[m - 1], e[m - 1], d[m]))
            } else {
                (d[m].abs(), smaller(d[l], e[l], d[l + 1]))
            };
            if first > 0.0 && (shift / first) * (shift / first) < eps {
                shift = 0.0;
            }
        }
        steps += m - l;
        let mut turns = vec![];
        if shift == 0.0 && down {
            let (mut c, mut oc, mut os) = (1.0, 1.0, 0.0);
            for i in l..m {
                let (c1, s, r) = turn(d[i] * c, e[i]);
                c = c1;
                if i > l {
                    e[i - 1] = os * r;
                }
                (oc, os, d[i]) = turn(oc * r, d[i + 1] * s);
                turns.push((i, c, s));
            }
            let h = d[m] * c;
            (d[m], e[m - 1]) = (h * oc, h * os);
        } else if shift == 0.0 {
            let (mut c, mut oc, mut os) = (1.0, 1.0, 0.0);
            for i in (l + 1..=m).rev() {
                let (c1, s, r) = turn(d[i] * c, e[i - 1]);
                c = c1;
                if i < m {
                    e[i] = os * r;
                }
                (oc, os, d[i]) = turn(oc * r, d[i - 1] * s);
                turns.push((i - 1, oc, -os));
            }
            let h = d[l] * c;
            (d[l], e[l]) = (h * oc, h * os);
        } else if down {
            let mut f = (d[l].abs() - shift) * (sign(1.0, d[l]) + shift / d[l]);
            let mut g = e[l];
            for i in l..m {
                let (c, s, r) = turn(f, g);
                if i > l {
                    e[i - 1] = r;
                }
                f = c * d[i] + s * e[i];
                e[i] = c * e[i] - s * d[i];
                g = s * d[i + 1];
                d[i + 1] *= c;
                let (cl, sl, r) = turn(f, g);
                d[i] = r;
                f = cl * e[i] + sl * d[i + 1];
                d[i + 1] = cl * d[i + 1] - sl * e[i];
                if i + 1 < m {
                    g = sl * e[i + 1];
                    e[i + 1] *= cl;
                }
                turns.push((i, c, s));
            }
            e[m - 1] = f;
        } else {
            let mut f = (d[m].abs() - shift) * (sign(1.0, d[m]) + shift / d[m]);
            let mut g = e[m - 1];
            for i in (l + 1..=m).rev() {
                let (c, s, r) = turn(f, g);
                if i < m {
                    e[i] = r;
                }
                f = c * d[i] + s * e[i - 1];
                e[i - 1] = c * e[i - 1] - s * d[i];
                g = s * d[i - 1];
                d[i - 1] *= c;
                let (cl, sl, r) = turn(f, g);
                d[i] = r;
                f = cl * e[i - 1] + sl * d[i - 1];
                d[i - 1] = cl * d[i - 1] - sl * e[i - 1];
                if i > l + 1 {
                    g = sl * e[i - 2];
                    e[i - 2] *= cl;
                }
                turns.push((i - 1, cl, -sl));
            }
            e[l] = f;
        }
        for (i, c, s) in turns {
            rotate(vt, i, i + 1, (c, s));
        }
        let edge = if down { m - 1 } else { l };
        if e[edge].abs() <= thresh {
            e[edge] = 0.0;
        }
    }
    for (d, row) in d.iter_mut().zip(vt.iter_mut()) {
        if *d < 0.0 {
            *d = -*d;
            row.iter_mut().for_each(|x| *x = -*x);
        }
    }
    for last in (1..n).rev() {
        let mut least = 0;
        for j in 1..=last {
            if d[j] <= d[least] {
                least = j;
            }
        }
        d.swap(least, last);
        vt.swap(least, last);
    }
}
