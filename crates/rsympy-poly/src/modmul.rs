//! `c - (s1*b1 + s2*b2 + ...)` truncated modulo `m` (to `-m/2 < x <= m/2`)
//! for dense polynomials over ZZ in several variables, when `m` fits in a
//! word: the step of Wang's Diophantine equations that takes most of the
//! time. The same as `dmp_sub_mul` then `dmp_ground_trunc`: only the
//! residues modulo `m` count.

use rsympy_num::Int;

use crate::densebasic::dmp_strip;
use crate::el::{Dmp, El};

/// The terms of a polynomial, modulo `m`: exponents and residue.
pub(crate) struct Terms {
    exps: Vec<u32>,
    values: Vec<u64>,
    /// The degree in each variable (-1 for the zero polynomial).
    degrees: Vec<i64>,
}

impl Terms {
    pub(crate) fn new(f: &[El], u: usize, m: u64) -> Terms {
        let mut t = Terms {
            exps: vec![],
            values: vec![],
            degrees: vec![-1; u + 1],
        };
        let mut at = vec![0u32; u + 1];
        t.collect(f, 0, u, m, &mut at);
        t
    }

    fn len(&self) -> usize {
        self.values.len()
    }

    fn collect(&mut self, f: &[El], level: usize, u: usize, m: u64, at: &mut [u32]) {
        let n = f.len();
        for (i, c) in f.iter().enumerate() {
            at[level] = (n - 1 - i) as u32;
            if level == u {
                let r = residue(c.as_int(), m);
                if r != 0 {
                    for (d, e) in self.degrees.iter_mut().zip(at.iter()) {
                        *d = (*d).max(i64::from(*e));
                    }
                    self.exps.extend_from_slice(at);
                    self.values.push(r);
                }
            } else {
                self.collect(c.list(), level + 1, u, m, at);
            }
        }
    }
}

fn residue(c: &Int, m: u64) -> u64 {
    match c.as_i64() {
        Some(c) => i128::from(c).rem_euclid(i128::from(m)) as u64,
        None => {
            let r = c.py_mod(&Int::from(m)).expect("m > 0");
            r.as_u64().expect("below m")
        }
    }
}

/// The largest dense result this makes, in coefficients.
const MOST: usize = 1 << 22;

/// `trunc(c - sum(s*b), m)`, or `None` if `m` or the result is too large
/// for words.
pub(crate) fn sub_mul_trunc(c: &[El], pairs: &[(&[El], &Terms)], u: usize, m: &Int) -> Option<Dmp> {
    let m64 = m.as_u64().filter(|m| *m > 1 && *m < 1 << 62)?;
    let ct = Terms::new(c, u, m64);
    let ss: Vec<Terms> = pairs.iter().map(|(s, _)| Terms::new(s, u, m64)).collect();
    // the shape of the result
    let mut deg = ct.degrees.clone();
    for (s, (_, b)) in ss.iter().zip(pairs) {
        if s.len() == 0 || b.len() == 0 {
            continue;
        }
        for (j, d) in deg.iter_mut().enumerate() {
            *d = (*d).max(s.degrees[j] + b.degrees[j]);
        }
    }
    if deg.iter().any(|d| *d < 0) {
        // (nothing at all)
        return Some(crate::densebasic::dmp_zero(u));
    }
    let dims: Vec<usize> = deg.iter().map(|d| *d as usize + 1).collect();
    let size = dims.iter().try_fold(1usize, |a, d| a.checked_mul(*d))?;
    // (dmp_sub_mul skips empty rows: a sparse result is not for this)
    let work: usize = ct.len()
        + ss.iter()
            .zip(pairs)
            .map(|(s, (_, b))| s.len() * b.len())
            .sum::<usize>();
    if size > MOST || size > 16 * work + 4096 {
        return None;
    }
    // (products below 2**124 each; reduce when the sum might pass 2**128)
    let bits = 64 - m64.leading_zeros();
    let room: u64 = 1u64 << (127 - 2 * bits).min(40);
    let mut strides = vec![1usize; u + 1];
    for j in (0..u).rev() {
        strides[j] = strides[j + 1] * dims[j + 1];
    }
    let index = |e: &[u32]| -> usize { e.iter().zip(&strides).map(|(e, s)| *e as usize * s).sum() };
    let mut acc = vec![0u128; size];
    let mut count = 0u64;
    let w = u + 1;
    for (s, (_, b)) in ss.iter().zip(pairs) {
        let bi: Vec<usize> = (0..b.len())
            .map(|k| index(&b.exps[k * w..k * w + w]))
            .collect();
        for i in 0..s.len() {
            let si = index(&s.exps[i * w..i * w + w]);
            let x = u128::from(s.values[i]);
            if count + 1 >= room {
                for a in acc.iter_mut() {
                    *a %= u128::from(m64);
                }
                count = 0;
            }
            count += 1;
            for (k, v) in b.values.iter().enumerate() {
                acc[si + bi[k]] += x * u128::from(*v);
            }
        }
    }
    let mut out = vec![0u64; size];
    for (o, a) in out.iter_mut().zip(&acc) {
        // -(sum) modulo m
        let r = (*a % u128::from(m64)) as u64;
        *o = if r == 0 { 0 } else { m64 - r };
    }
    for k in 0..ct.len() {
        let i = index(&ct.exps[k * w..k * w + w]);
        out[i] = ((u128::from(out[i]) + u128::from(ct.values[k])) % u128::from(m64)) as u64;
    }
    let half = m64 / 2;
    let value = |r: u64| -> El {
        El::Int(if r > half {
            -Int::from(m64 - r)
        } else {
            Int::from(r)
        })
    };
    Some(build(&out, &dims, &strides, 0, 0, &value))
}

fn build(
    out: &[u64],
    dims: &[usize],
    strides: &[usize],
    level: usize,
    at: usize,
    value: &dyn Fn(u64) -> El,
) -> Dmp {
    let u = dims.len() - 1 - level;
    let rows: Dmp = (0..dims[level])
        .rev()
        .map(|e| {
            let i = at + e * strides[level];
            if u == 0 {
                value(out[i])
            } else {
                El::List(build(out, dims, strides, level + 1, i, value))
            }
        })
        .collect();
    dmp_strip(rows, u)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::densearith::dmp_sub_mul;
    use crate::densetools::dmp_ground_trunc;
    use crate::domain::Dom;
    use crate::kernels::tests::Dice;

    fn poly(d: &mut Dice, u: usize, deg: usize, bits: u64) -> Dmp {
        let n = d.below(deg + 1) + usize::from(d.below(3) == 0);
        let rows: Dmp = (0..n)
            .map(|_| {
                if d.below(4) == 0 {
                    return if u == 0 {
                        El::Int(Int::ZERO)
                    } else {
                        El::List(crate::densebasic::dmp_zero(u - 1))
                    };
                }
                if u == 0 {
                    let x = d.int(bits);
                    El::Int(if d.below(2) == 0 { -x } else { x })
                } else {
                    El::List(poly(d, u - 1, deg, bits))
                }
            })
            .collect();
        dmp_strip(rows, u)
    }

    #[test]
    fn like_sub_mul_then_trunc() {
        let k = &Dom::ZZ;
        let mut d = Dice(0x5eed_0bad_cafe_f00d);
        let mut compared = 0;
        for round in 0..3000 {
            let u = d.below(4);
            let deg = 1 + d.below(5);
            let m = match d.below(4) {
                0 => Int::from(3u64.pow(1 + d.below(30) as u32)),
                1 => Int::from((1u64 << 61) - 1),
                2 => Int::from(2u64 + d.below(100) as u64),
                _ => Int::from(1 + (d.next() >> (2 + d.below(60)))),
            };
            let bits = [8, 40, 64, 120][d.below(4)];
            let c = poly(&mut d, u, deg, bits);
            let pairs: Vec<(Dmp, Dmp)> = (0..1 + d.below(3))
                .map(|_| (poly(&mut d, u, deg, bits), poly(&mut d, u, deg, bits)))
                .collect();
            let pe = El::Int(m.clone());
            let mut want = c.clone();
            for (s, b) in &pairs {
                want = dmp_sub_mul(&want, s, b, u, k);
            }
            let want = dmp_ground_trunc(&want, &pe, u, k);
            let Some(m64) = m.as_u64().filter(|m| *m > 1 && *m < 1 << 62) else {
                continue;
            };
            let terms: Vec<Terms> = pairs.iter().map(|(_, b)| Terms::new(b, u, m64)).collect();
            let given: Vec<(&[El], &Terms)> =
                pairs.iter().map(|(s, _)| &s[..]).zip(&terms).collect();
            let Some(got) = sub_mul_trunc(&c, &given, u, &m) else {
                continue;
            };
            assert_eq!(got, want, "round {round}, u {u}, m {m}");
            compared += 1;
        }
        assert!(compared > 1500, "only {compared} compared");
    }
}
