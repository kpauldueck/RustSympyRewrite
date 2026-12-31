//! `numpy.random`: the old functions (`numpy.random.seed`, `rand`, `normal`,
//! ... of the hidden `RandomState`) and `numpy.random.default_rng`.
//!
//! The same seed gives numpy's own numbers. Translated from
//! `numpy/random/src/distributions/distributions.c`,
//! `src/distributions/random_hypergeometric.c`,
//! `src/legacy/legacy-distributions.c`, `src/pcg64/pcg64.h` and
//! `bit_generator.pyx` (BSD licence).

use rsympy_num::PyRandom;

use crate::ziggurat::{FE, FI, KE, KI, LOG_FACTORIALS, WE, WI};
use crate::{DType, Error, FLOAT64, INT64, NdArray, Object, Result, broadcast_shapes};

const NORMAL_R: f64 = 3.654_152_885_361_009;
const NORMAL_INVERSE_R: f64 = 0.273_661_237_329_758_3;
const EXPONENTIAL_R: f64 = 7.697_117_470_131_05;

/// Where the random bits come from.
#[derive(Clone)]
enum Bits {
    /// MT19937, as `RandomState` has it, with the second number of its last
    /// pair of normal ones.
    Twister {
        words: Box<PyRandom>,
        spare: Option<f64>,
    },
    /// PCG64 with the other half of the last 64 bits.
    Pcg {
        state: u128,
        increment: u128,
        half: Option<u32>,
    },
}

/// `numpy.random.RandomState` or `numpy.random.Generator`.
#[derive(Clone)]
pub struct Generator {
    bits: Bits,
}

/// What a distribution draws.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Draw {
    Float(f64),
    Int(i64),
}

/// `SeedSequence(entropy).generate_state(4, numpy.uint64)`.
fn seed_sequence(entropy: &[u32]) -> [u64; 4] {
    fn hash(value: u32, constant: &mut u32) -> u32 {
        let value = value ^ *constant;
        *constant = constant.wrapping_mul(0x931e_8875);
        let value = value.wrapping_mul(*constant);
        value ^ (value >> 16)
    }
    fn mix(x: u32, y: u32) -> u32 {
        let r = 0xca01_f9dd_u32
            .wrapping_mul(x)
            .wrapping_sub(0x4973_f715_u32.wrapping_mul(y));
        r ^ (r >> 16)
    }
    let mut constant = 0x43b0_d7e5;
    let mut pool = [0u32; 4];
    for (i, word) in pool.iter_mut().enumerate() {
        *word = hash(entropy.get(i).copied().unwrap_or(0), &mut constant);
    }
    for source in 0..4 {
        for target in 0..4 {
            if source != target {
                pool[target] = mix(pool[target], hash(pool[source], &mut constant));
            }
        }
    }
    for &word in entropy.iter().skip(4) {
        for target in &mut pool {
            *target = mix(*target, hash(word, &mut constant));
        }
    }
    let mut constant = 0x8b51_f9dd_u32;
    let mut words = pool.iter().cycle().map(|&word| {
        let word = word ^ constant;
        constant = constant.wrapping_mul(0x58f3_8ded);
        let word = word.wrapping_mul(constant);
        u64::from(word ^ (word >> 16))
    });
    std::array::from_fn(|_| {
        let low = words.next().unwrap_or(0);
        low | words.next().unwrap_or(0) << 32
    })
}

/// The 32-bit words of a seed, lowest first (`_int_to_uint32_array`).
fn words_of(mut n: u128) -> Vec<u32> {
    let mut out = vec![n as u32];
    n >>= 32;
    while n > 0 {
        out.push(n as u32);
        n >>= 32;
    }
    out
}

/// Some bits for a generator without a seed.
fn entropy() -> u128 {
    use std::hash::{BuildHasher, Hasher};
    let word = || {
        u128::from(
            std::collections::hash_map::RandomState::new()
                .build_hasher()
                .finish(),
        )
    };
    word() << 64 | word()
}

/// `log(k!)`.
fn log_factorial(k: i64) -> f64 {
    const HALF_LN_2PI: f64 = 0.918_938_533_204_672_8;
    if let Some(x) = usize::try_from(k).ok().and_then(|k| LOG_FACTORIALS.get(k)) {
        return *x;
    }
    let x = k as f64;
    (x + 0.5) * x.ln() - x + (HALF_LN_2PI + (1.0 / x) * (1.0 / 12.0 - 1.0 / (360.0 * x * x)))
}

/// `random_loggam`.
fn log_gamma(x: f64) -> f64 {
    const A: [f64; 10] = [
        8.333_333_333_333_333e-2,
        -2.777_777_777_777_778e-3,
        7.936_507_936_507_937e-4,
        -5.952_380_952_380_952e-4,
        8.417_508_417_508_418e-4,
        -1.917_526_917_526_918e-3,
        6.410_256_410_256_41e-3,
        -2.955_065_359_477_124e-2,
        1.796_443_723_688_307e-1,
        -1.392_432_216_905_9,
    ];
    if x == 1.0 || x == 2.0 {
        return 0.0;
    }
    let n = if x < 7.0 { (7.0 - x) as i64 } else { 0 };
    let mut x0 = x + n as f64;
    let x2 = (1.0 / x0) * (1.0 / x0);
    let mut series = A[9];
    for a in A[..9].iter().rev() {
        series *= x2;
        series += a;
    }
    let mut out = series / x0 + 0.5 * 1.837_877_066_409_345_3 + (x0 - 0.5) * x0.ln() - x0;
    if x < 7.0 {
        for _ in 0..n {
            out -= (x0 - 1.0).ln();
            x0 -= 1.0;
        }
    }
    out
}

impl Generator {
    /// `numpy.random.default_rng(seed)`.
    pub fn new(seed: Option<u128>) -> Generator {
        const MULTIPLIER: u128 = 0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645;
        let [a, b, c, d] = seed_sequence(&words_of(seed.unwrap_or_else(entropy)));
        let increment = (u128::from(c) << 64 | u128::from(d)) << 1 | 1;
        let state = increment.wrapping_add(u128::from(a) << 64 | u128::from(b));
        Generator {
            bits: Bits::Pcg {
                state: state.wrapping_mul(MULTIPLIER).wrapping_add(increment),
                increment,
                half: None,
            },
        }
    }

    /// `numpy.random.RandomState(seed)`.
    pub fn legacy(seed: Option<u32>) -> Generator {
        let mut word = seed.unwrap_or_else(|| entropy() as u32);
        let mut state = Vec::with_capacity(625);
        for i in 1..=624u32 {
            state.push(word);
            word = 1_812_433_253_u32
                .wrapping_mul(word ^ (word >> 30))
                .wrapping_add(i);
        }
        state.push(624);
        Generator {
            bits: Bits::Twister {
                words: Box::new(PyRandom::from_state(&state).expect("624 words and the position")),
                spare: None,
            },
        }
    }

    pub fn is_legacy(&self) -> bool {
        matches!(self.bits, Bits::Twister { .. })
    }

    fn next_u64(&mut self) -> u64 {
        rsympy_num::limit::tick();
        match &mut self.bits {
            Bits::Twister { words, .. } => {
                let high = u64::from(words.next_u32());
                high << 32 | u64::from(words.next_u32())
            }
            Bits::Pcg {
                state, increment, ..
            } => {
                const MULTIPLIER: u128 = 0x2360_ed05_1fc6_5da4_4385_df64_9fcc_f645;
                *state = state.wrapping_mul(MULTIPLIER).wrapping_add(*increment);
                (((*state >> 64) as u64) ^ (*state as u64)).rotate_right((*state >> 122) as u32)
            }
        }
    }

    fn next_u32(&mut self) -> u32 {
        rsympy_num::limit::tick();
        match &mut self.bits {
            Bits::Twister { words, .. } => words.next_u32(),
            Bits::Pcg { half, .. } => {
                if let Some(x) = half.take() {
                    return x;
                }
                let next = self.next_u64();
                if let Bits::Pcg { half, .. } = &mut self.bits {
                    *half = Some((next >> 32) as u32);
                }
                next as u32
            }
        }
    }

    /// A number in `[0, 1)`.
    pub fn random(&mut self) -> f64 {
        rsympy_num::limit::tick();
        match &mut self.bits {
            Bits::Twister { words, .. } => words.random(),
            Bits::Pcg { .. } => (self.next_u64() >> 11) as f64 * (1.0 / 9_007_199_254_740_992.0),
        }
    }

    pub fn standard_exponential(&mut self) -> f64 {
        if self.is_legacy() {
            return -(1.0 - self.random()).ln();
        }
        loop {
            let bits = self.next_u64() >> 3;
            let i = (bits & 0xff) as usize;
            let bits = bits >> 8;
            let x = bits as f64 * WE[i];
            if bits < KE[i] {
                return x;
            }
            if i == 0 {
                return EXPONENTIAL_R - (-self.random()).ln_1p();
            }
            if (FE[i - 1] - FE[i]) * self.random() + FE[i] < (-x).exp() {
                return x;
            }
        }
    }

    pub fn standard_normal(&mut self) -> f64 {
        if let Bits::Twister { words, spare } = &mut self.bits {
            if let Some(x) = spare.take() {
                return x;
            }
            loop {
                rsympy_num::limit::tick();
                let x1 = 2.0 * words.random() - 1.0;
                let x2 = 2.0 * words.random() - 1.0;
                let r2 = x1 * x1 + x2 * x2;
                if r2 < 1.0 && r2 != 0.0 {
                    let f = (-2.0 * r2.ln() / r2).sqrt();
                    *spare = Some(f * x1);
                    return f * x2;
                }
            }
        }
        loop {
            let r = self.next_u64();
            let i = (r & 0xff) as usize;
            let r = r >> 8;
            let size = (r >> 1) & 0x000f_ffff_ffff_ffff;
            let x = size as f64 * WI[i];
            let x = if r & 1 == 1 { -x } else { x };
            if size < KI[i] {
                return x;
            }
            if i == 0 {
                loop {
                    let a = -NORMAL_INVERSE_R * (-self.random()).ln_1p();
                    let b = -(-self.random()).ln_1p();
                    if b + b > a * a {
                        let out = NORMAL_R + a;
                        return if (size >> 8) & 1 == 1 { -out } else { out };
                    }
                }
            }
            if (FI[i - 1] - FI[i]) * self.random() + FI[i] < (-0.5 * x * x).exp() {
                return x;
            }
        }
    }

    pub fn standard_gamma(&mut self, shape: f64) -> f64 {
        if shape == 1.0 {
            return self.standard_exponential();
        }
        if shape == 0.0 {
            return 0.0;
        }
        if shape < 1.0 {
            loop {
                let u = self.random();
                let v = self.standard_exponential();
                if u <= 1.0 - shape {
                    let x = u.powf(1.0 / shape);
                    if x <= v {
                        return x;
                    }
                } else {
                    let y = -((1.0 - u) / shape).ln();
                    let x = (1.0 - shape + shape * y).powf(1.0 / shape);
                    if x <= v + y {
                        return x;
                    }
                }
            }
        }
        let b = shape - 1.0 / 3.0;
        let c = 1.0 / (9.0 * b).sqrt();
        loop {
            let (x, v) = loop {
                let x = self.standard_normal();
                let v = 1.0 + c * x;
                // (a shape that is not a number gives none here, as in numpy)
                if v > 0.0 || v.is_nan() {
                    break (x, v);
                }
            };
            let v = v * v * v;
            let u = self.random();
            if u < 1.0 - 0.0331 * (x * x) * (x * x) || u.ln() < 0.5 * x * x + b * (1.0 - v + v.ln())
            {
                return b * v;
            }
            if v.is_nan() {
                return f64::NAN;
            }
        }
    }

    fn chisquare(&mut self, df: f64) -> f64 {
        2.0 * self.standard_gamma(df / 2.0)
    }

    fn beta(&mut self, a: f64, b: f64) -> f64 {
        let legacy = self.is_legacy();
        if a > 1.0 || b > 1.0 {
            let x = self.standard_gamma(a);
            let y = self.standard_gamma(b);
            return x / (x + y);
        }
        if !legacy && a < 3e-103 && b < 3e-103 {
            return f64::from((a + b) * self.random() < a);
        }
        loop {
            let u = self.random();
            let v = self.random();
            let x = u.powf(1.0 / a);
            let y = v.powf(1.0 / b);
            if x + y > 1.0 || (!legacy && u + v <= 0.0) {
                continue;
            }
            if legacy {
                if x + y > 0.0 {
                    return x / (x + y);
                }
                let (x, y) = (u.ln() / a, v.ln() / b);
                let most = if x > y { x } else { y };
                let (x, y) = (x - most, y - most);
                return (x - (x.exp() + y.exp()).ln()).exp();
            }
            if x > 0.0 && y > 0.0 {
                return x / (x + y);
            }
            let delta = u.ln() / a - v.ln() / b;
            return if delta > 0.0 {
                (-(-delta).exp().ln_1p()).exp()
            } else {
                (delta - delta.exp().ln_1p()).exp()
            };
        }
    }

    fn poisson(&mut self, lam: f64) -> i64 {
        if lam == 0.0 {
            return 0;
        }
        if lam < 10.0 {
            let least = (-lam).exp();
            let mut n = 0;
            let mut product = 1.0;
            loop {
                product *= self.random();
                if product <= least {
                    return n;
                }
                n += 1;
            }
        }
        let slam = lam.sqrt();
        let loglam = lam.ln();
        let b = 0.931 + 2.53 * slam;
        let a = -0.059 + 0.02483 * b;
        let inverse_alpha = 1.1239 + 1.1328 / (b - 3.4);
        let vr = 0.9277 - 3.6224 / (b - 2.0);
        loop {
            let u = self.random() - 0.5;
            let v = self.random();
            let us = 0.5 - u.abs();
            let k = ((2.0 * a / us + b) * u + lam + 0.43).floor() as i64;
            if us >= 0.07 && v <= vr {
                return k;
            }
            if k < 0 || (us < 0.013 && v > us) {
                continue;
            }
            if v.ln() + inverse_alpha.ln() - (a / (us * us) + b).ln()
                <= -lam + k as f64 * loglam - log_gamma(k as f64 + 1.0)
            {
                return k;
            }
        }
    }

    fn binomial(&mut self, n: i64, p: f64) -> i64 {
        if !self.is_legacy() && (n == 0 || p == 0.0) {
            return 0;
        }
        let small = if p <= 0.5 { p } else { 1.0 - p };
        let out = if small * n as f64 <= 30.0 {
            self.binomial_inversion(n, small)
        } else {
            self.binomial_btpe(n, small)
        };
        if p <= 0.5 { out } else { n - out }
    }

    fn binomial_inversion(&mut self, n: i64, p: f64) -> i64 {
        let count = n as f64;
        let q = 1.0 - p;
        let first = if self.is_legacy() {
            (count * q.ln()).exp()
        } else {
            (count * (-p).ln_1p()).exp()
        };
        let np = count * p;
        let bound = count.min(np + 10.0 * (np * q + 1.0).sqrt()) as i64;
        let mut x = 0;
        let mut px = first;
        let mut u = self.random();
        while u > px {
            rsympy_num::limit::tick();
            x += 1;
            if x > bound {
                x = 0;
                px = first;
                u = self.random();
            } else {
                u -= px;
                px = ((n - x + 1) as f64 * p * px) / (x as f64 * q);
            }
        }
        x
    }

    /// Kachitvichyanukul and Schmeiser's method, for `p <= 0.5`.
    fn binomial_btpe(&mut self, n: i64, p: f64) -> i64 {
        let legacy = self.is_legacy();
        let count = n as f64;
        let r = p.min(1.0 - p);
        let q = 1.0 - r;
        let fm = count * r + r;
        let m = fm.floor() as i64;
        let mode = m as f64;
        let p1 = (2.195 * (count * r * q).sqrt() - 4.6 * q).floor() + 0.5;
        let xm = mode + 0.5;
        let xl = xm - p1;
        let xr = xm + p1;
        let c = 0.134 + 20.5 / (15.3 + mode);
        let a = (fm - xl) / (fm - xl * r);
        let laml = a * (1.0 + a / 2.0);
        let a = (xr - fm) / (xr * q);
        let lamr = a * (1.0 + a / 2.0);
        let p2 = p1 * (1.0 + 2.0 * c);
        let p3 = p2 + c / laml;
        let p4 = p3 + c / lamr;
        let nrq = count * r * q;
        loop {
            let u = self.random() * p4;
            let mut v = self.random();
            let y;
            if u <= p1 {
                return (xm - p1 * v + u).floor() as i64;
            } else if u <= p2 {
                let x = xl + (u - p1) / c;
                v = v * c + 1.0 - (mode - x + 0.5).abs() / p1;
                if v > 1.0 {
                    continue;
                }
                y = x.floor() as i64;
            } else if u <= p3 {
                y = (xl + v.ln() / laml).floor() as i64;
                if y < 0 || v == 0.0 {
                    continue;
                }
                v = v * (u - p2) * laml;
            } else {
                y = (xr - v.ln() / lamr).floor() as i64;
                if y > n || v == 0.0 {
                    continue;
                }
                v = v * (u - p3) * lamr;
            }
            let k = (y - m).abs();
            let distance = k as f64;
            if !(k > 20 && distance < nrq / 2.0 - 1.0) {
                let s = r / q;
                let a = s * (n + 1) as f64;
                let mut f = 1.0;
                for i in m + 1..=y {
                    rsympy_num::limit::tick();
                    f *= a / i as f64 - s;
                }
                for i in y + 1..=m {
                    rsympy_num::limit::tick();
                    f /= a / i as f64 - s;
                }
                if v > f {
                    continue;
                }
                return y;
            }
            let rho = (distance / nrq)
                * ((distance * (distance / 3.0 + 0.625) + 0.166_666_666_666_666_66) / nrq + 0.5);
            let t = (-k * k) as f64 / (2.0 * nrq);
            let log_v = v.ln();
            if log_v < t - rho {
                return y;
            }
            if log_v > t + rho {
                continue;
            }
            // (the old functions keep a mistake of numpy's: another constant,
            // and the last two terms added)
            let (first, sign) = if legacy {
                (13680.0, 1.0)
            } else {
                (13860.0, -1.0)
            };
            let term = |x: f64| {
                let x2 = x * x;
                (first - (462.0 - (132.0 - (99.0 - 140.0 / x2) / x2) / x2) / x2) / x / 166_320.0
            };
            let x1 = y as f64 + 1.0;
            let f1 = mode + 1.0;
            let z = count + 1.0 - mode;
            let w = count - y as f64 + 1.0;
            let bound = xm * (f1 / x1).ln()
                + (count - mode + 0.5) * (z / w).ln()
                + (y - m) as f64 * (w * r / (x1 * q)).ln()
                + term(f1)
                + term(z)
                + sign * term(x1)
                + sign * term(w);
            if log_v <= bound {
                return y;
            }
        }
    }

    fn geometric(&mut self, p: f64) -> i64 {
        if p >= 0.333_333_333_333_333_3 {
            let mut x = 1;
            let q = 1.0 - p;
            let mut product = p;
            let mut sum = p;
            let u = self.random();
            while u > sum {
                product *= q;
                sum += product;
                x += 1;
            }
            return x;
        }
        if self.is_legacy() {
            return ((-self.random()).ln_1p() / (1.0 - p).ln()).ceil() as i64;
        }
        (-self.standard_exponential() / (-p).ln_1p()).ceil() as i64
    }

    fn zipf(&mut self, a: f64) -> i64 {
        let legacy = self.is_legacy();
        if !legacy && a >= 1025.0 {
            return 1;
        }
        let am1 = a - 1.0;
        let b = 2f64.powf(am1);
        let most = i64::MAX as f64;
        let least = most.powf(-am1);
        loop {
            let u = self.random();
            let u = if legacy {
                1.0 - u
            } else {
                u * least + (1.0 - u)
            };
            let v = self.random();
            let x = u.powf(-1.0 / am1).floor();
            if !(1.0..=most).contains(&x) {
                continue;
            }
            let t = (1.0 + 1.0 / x).powf(am1);
            if v * x * (t - 1.0) / (b - 1.0) <= t / b {
                return x as i64;
            }
        }
    }

    fn logseries(&mut self, p: f64) -> i64 {
        let legacy = self.is_legacy();
        let r = if legacy { (1.0 - p).ln() } else { (-p).ln_1p() };
        loop {
            let v = self.random();
            if v >= p {
                return 1;
            }
            let u = self.random();
            let q = if legacy {
                1.0 - (r * u).exp()
            } else {
                -(r * u).exp_m1()
            };
            if v <= q * q {
                let out = (1.0 + v.ln() / q.ln()).floor() as i64;
                if out < 1 || v == 0.0 {
                    continue;
                }
                return out;
            }
            return if v >= q { 1 } else { 2 };
        }
    }

    fn vonmises(&mut self, mu: f64, kappa: f64) -> f64 {
        use std::f64::consts::PI;
        if kappa.is_nan() {
            return f64::NAN;
        }
        if kappa < 1e-8 {
            return PI * (2.0 * self.random() - 1.0);
        }
        let s = if kappa < 1e-5 {
            1.0 / kappa + kappa
        } else if kappa <= 1e6 || self.is_legacy() {
            let r = 1.0 + (1.0 + 4.0 * kappa * kappa).sqrt();
            let rho = (r - (2.0 * r).sqrt()) / (2.0 * kappa);
            (1.0 + rho * rho) / (2.0 * rho)
        } else {
            let mut out = mu + (1.0 / kappa).sqrt() * self.standard_normal();
            if out < -PI {
                out += 2.0 * PI;
            }
            if out > PI {
                out -= 2.0 * PI;
            }
            return out;
        };
        let w = loop {
            let z = (PI * self.random()).cos();
            let w = (1.0 + s * z) / (s + z);
            let y = kappa * (s - w);
            let v = self.random();
            if y * (2.0 - y) - v >= 0.0 || (y / v).ln() + 1.0 - y >= 0.0 {
                break w;
            }
        };
        let u = self.random();
        let angle = if u < 0.5 { -w.acos() } else { w.acos() } + mu;
        let size = (angle.abs() + PI) % (2.0 * PI) - PI;
        if angle < 0.0 { -size } else { size }
    }

    fn hypergeometric(&mut self, good: i64, bad: i64, sample: i64) -> i64 {
        if self.is_legacy() {
            return match sample {
                ..=0 => 0,
                1..=10 => {
                    let d1 = bad + good - sample;
                    let d2 = bad.min(good) as f64;
                    let mut y = d2;
                    let mut k = sample;
                    while y > 0.0 {
                        let u = self.random();
                        y -= (u + y / (d1 + k) as f64).floor();
                        k -= 1;
                        if k == 0 {
                            break;
                        }
                    }
                    let z = (d2 - y) as i64;
                    if good > bad { sample - z } else { z }
                }
                _ => self.hypergeometric_hrua(good, bad, sample),
            };
        }
        if sample >= 10 && sample <= good + bad - 10 {
            return self.hypergeometric_hrua(good, bad, sample);
        }
        let total = good + bad;
        let rest = sample > total / 2;
        let mut count = if rest { total - sample } else { sample };
        let (mut remaining, mut remaining_good) = (total, good);
        while count > 0 && remaining_good > 0 && remaining > remaining_good {
            remaining -= 1;
            if (self.interval(remaining as u64) as i64) < remaining_good {
                remaining_good -= 1;
            }
            count -= 1;
        }
        if remaining == remaining_good {
            remaining_good -= count;
        }
        if rest {
            remaining_good
        } else {
            good - remaining_good
        }
    }

    /// Stadlober's ratio of uniforms.
    fn hypergeometric_hrua(&mut self, good: i64, bad: i64, sample: i64) -> i64 {
        const D1: f64 = 1.715_527_769_921_413_5;
        const D2: f64 = 0.898_916_162_058_898_8;
        let legacy = self.is_legacy();
        let size = good + bad;
        let count = sample.min(size - sample);
        let (least, most) = (good.min(bad), good.max(bad));
        let p = least as f64 / size as f64;
        let (a, c);
        if legacy {
            a = count as f64 * p + 0.5;
            c = ((size - count) as f64 * sample as f64 * p * (1.0 - p) / (size - 1) as f64 + 0.5)
                .sqrt();
        } else {
            let q = most as f64 / size as f64;
            a = count as f64 * p + 0.5;
            c = ((size - count) as f64 * count as f64 * p * q / (size - 1) as f64 + 0.5).sqrt();
        }
        let h = D1 * c + D2;
        let m = ((count + 1) as f64 * (least + 1) as f64 / (size + 2) as f64).floor() as i64;
        let logs = |k: i64| {
            let f = |k: i64| {
                if legacy {
                    log_gamma((k + 1) as f64)
                } else {
                    log_factorial(k)
                }
            };
            f(k) + f(least - k) + f(count - k) + f(most - count + k)
        };
        let g = logs(m);
        let b = (count.min(least) as f64 + 1.0).min((a + 16.0 * c).floor());
        let k = loop {
            let u = self.random();
            let v = self.random();
            let x = a + h * (v - 0.5) / u;
            if x < 0.0 || x >= b {
                continue;
            }
            let k = x.floor() as i64;
            let t = g - logs(k);
            if u * (4.0 - u) - 3.0 <= t {
                break k;
            }
            if u * (u - t) >= 1.0 {
                continue;
            }
            if 2.0 * u.ln() <= t {
                break k;
            }
        };
        let k = if good > bad { count - k } else { k };
        if count < sample { good - k } else { k }
    }

    /// A number in `0..=max` (`random_interval`).
    fn interval(&mut self, max: u64) -> u64 {
        if max == 0 {
            return 0;
        }
        let mask = u64::MAX >> max.leading_zeros();
        loop {
            let x = if max <= 0xffff_ffff {
                u64::from(self.next_u32()) & mask
            } else {
                self.next_u64() & mask
            };
            if x <= max {
                return x;
            }
        }
    }

    /// `randint(low, high)` and `integers(low, high)` of 64 bits, with
    /// `range = high - 1 - low`.
    fn bounded(&mut self, range: u64) -> u64 {
        match range {
            0 => 0,
            0xffff_ffff => u64::from(self.next_u32()),
            u64::MAX => self.next_u64(),
            _ if self.is_legacy() => self.interval(range),
            1..0xffff_ffff => {
                let count = range as u32 + 1;
                let mut m = u64::from(self.next_u32()) * u64::from(count);
                if (m as u32) < count {
                    let threshold = (u32::MAX - range as u32) % count;
                    while (m as u32) < threshold {
                        m = u64::from(self.next_u32()) * u64::from(count);
                    }
                }
                m >> 32
            }
            _ => {
                let count = range + 1;
                let mut m = u128::from(self.next_u64()) * u128::from(count);
                if (m as u64) < count {
                    let threshold = (u64::MAX - range) % count;
                    while (m as u64) < threshold {
                        m = u128::from(self.next_u64()) * u128::from(count);
                    }
                }
                (m >> 64) as u64
            }
        }
    }

    /// One number of the distribution, whose parameters were checked.
    fn draw(&mut self, name: &str, p: &[f64]) -> Draw {
        let legacy = self.is_legacy();
        Draw::Float(match name {
            "beta" => self.beta(p[0], p[1]),
            "chisquare" => self.chisquare(p[0]),
            "exponential" => p[0] * self.standard_exponential(),
            "standard_exponential" => self.standard_exponential(),
            "f" => {
                let x = self.chisquare(p[0]) * p[1];
                x / (self.chisquare(p[1]) * p[0])
            }
            "gamma" => p[1] * self.standard_gamma(p[0]),
            "standard_gamma" => self.standard_gamma(p[0]),
            "gumbel" => loop {
                let u = 1.0 - self.random();
                if u < 1.0 {
                    break p[0] - p[1] * (-u.ln()).ln();
                }
            },
            "laplace" => loop {
                let u = self.random();
                if u >= 0.5 {
                    break p[0] - p[1] * (2.0 - u - u).ln();
                } else if u > 0.0 {
                    break p[0] + p[1] * (u + u).ln();
                }
            },
            "logistic" => loop {
                let u = self.random();
                if u > 0.0 {
                    break p[0] + p[1] * (u / (1.0 - u)).ln();
                }
            },
            "lognormal" => (p[0] + p[1] * self.standard_normal()).exp(),
            "normal" => p[0] + p[1] * self.standard_normal(),
            "standard_normal" => self.standard_normal(),
            "pareto" if legacy => (self.standard_exponential() / p[0]).exp() - 1.0,
            "pareto" => (self.standard_exponential() / p[0]).exp_m1(),
            "power" if legacy => (1.0 - (-self.standard_exponential()).exp()).powf(1.0 / p[0]),
            "power" => (-(-self.standard_exponential()).exp_m1()).powf(1.0 / p[0]),
            "rayleigh" if legacy => p[0] * (-2.0 * (-self.random()).ln_1p()).sqrt(),
            "rayleigh" => p[0] * (2.0 * self.standard_exponential()).sqrt(),
            "standard_cauchy" => {
                let x = self.standard_normal();
                x / self.standard_normal()
            }
            "standard_t" => {
                let x = self.standard_normal();
                let y = self.standard_gamma(p[0] / 2.0);
                (p[0] / 2.0).sqrt() * x / y.sqrt()
            }
            "triangular" => {
                let (left, mode, right) = (p[0], p[1], p[2]);
                let base = right - left;
                let left_base = mode - left;
                let u = self.random();
                if u <= left_base / base {
                    left + (u * (left_base * base)).sqrt()
                } else {
                    right - ((1.0 - u) * ((right - mode) * base)).sqrt()
                }
            }
            "uniform" => p[0] + (p[1] - p[0]) * self.random(),
            "vonmises" => self.vonmises(p[0], p[1]),
            "wald" => {
                let (mean, scale) = (p[0], p[1]);
                let y = self.standard_normal();
                let y = mean * y * y;
                let x = if legacy {
                    let half = mean / (2.0 * scale);
                    mean + half * (y - (4.0 * scale * y + y * y).sqrt())
                } else {
                    mean * (1.0 - 2.0 / (1.0 + (1.0 + 4.0 * scale / y).sqrt()))
                };
                if self.random() <= mean / (mean + x) {
                    x
                } else {
                    mean * mean / x
                }
            }
            "weibull" if p[0] == 0.0 => 0.0,
            "weibull" => self.standard_exponential().powf(1.0 / p[0]),
            "noncentral_chisquare" => self.noncentral_chisquare(p[0], p[1]),
            "noncentral_f" => {
                let t = self.noncentral_chisquare(p[0], p[2]) * p[1];
                t / (self.chisquare(p[1]) * p[0])
            }
            "binomial" => return Draw::Int(self.binomial(p[0] as i64, p[1])),
            "geometric" => return Draw::Int(self.geometric(p[0])),
            "hypergeometric" => {
                return Draw::Int(self.hypergeometric(p[0] as i64, p[1] as i64, p[2] as i64));
            }
            "logseries" => return Draw::Int(self.logseries(p[0])),
            "negative_binomial" => {
                let y = (1.0 - p[1]) / p[1] * self.standard_gamma(p[0]);
                return Draw::Int(self.poisson(y));
            }
            "poisson" => return Draw::Int(self.poisson(p[0])),
            "zipf" => return Draw::Int(self.zipf(p[0])),
            // `random`, `random_sample`, `rand`
            _ => self.random(),
        })
    }

    fn noncentral_chisquare(&mut self, df: f64, nonc: f64) -> f64 {
        if nonc.is_nan() {
            return f64::NAN;
        }
        if nonc == 0.0 {
            return self.chisquare(df);
        }
        if df > 1.0 {
            let x = self.chisquare(df - 1.0);
            let n = self.standard_normal() + nonc.sqrt();
            return x + n * n;
        }
        let i = self.poisson(nonc / 2.0);
        self.chisquare(df + 2.0 * i as f64)
    }

    /// The array (or, without a size and with plain parameters, the one
    /// number, as an array without dimensions) of `name(*parameters,
    /// size=size)`. The parameters are in the order of [`parameters`].
    pub fn array<O: Object>(
        &mut self,
        name: &str,
        given: &[NdArray<O>],
        size: Option<&[usize]>,
    ) -> Result<NdArray<O>> {
        let mut values = Vec::with_capacity(given.len());
        let names =
            parameters(name).ok_or_else(|| Error::not_ported(format!("numpy.random: {name}")))?;
        let plain = given.iter().all(|a| a.ndim() == 0);
        for (a, (parameter, _)) in given.iter().zip(names) {
            let v = a.to_floats()?;
            check(name, parameter, &v, self.is_legacy(), plain)?;
            values.push(v);
        }
        let mut shapes: Vec<&[usize]> = given.iter().map(NdArray::shape).collect();
        if name == "uniform" {
            // (numpy works out `high - low`)
            shapes.reverse();
        }
        if name != "uniform" || !self.is_legacy() {
            check_together(name, &values)?;
        }
        let own = broadcast_shapes(&shapes)?;
        let shape = size.map_or_else(|| own.clone(), <[usize]>::to_vec);
        if !own.is_empty() {
            let mut all = shapes.clone();
            all.push(&shape);
            if broadcast_shapes(&all)? != shape {
                return Err(Error::value(format!(
                    "Output size {} is not compatible with broadcast dimensions of inputs {}.",
                    tuple(&shape),
                    tuple(&own)
                )));
            }
        }
        let mut columns = Vec::with_capacity(given.len());
        for a in given {
            columns.push(a.broadcast_to(&shape)?.to_floats()?);
        }
        let n = crate::total(&shape, crate::FLOAT64);
        let mut floats = Vec::new();
        let mut ints = Vec::new();
        let mut row = vec![0.0; columns.len()];
        for i in 0..n {
            for (x, column) in row.iter_mut().zip(&columns) {
                *x = column[i];
            }
            match self.draw(name, &row) {
                Draw::Float(x) => floats.push(x),
                Draw::Int(x) => ints.push(x),
            }
        }
        Ok(if is_discrete(name) {
            NdArray::ints(shape, ints)
        } else {
            NdArray::floats(shape, floats)
        })
    }

    /// `randint(low, high, size)` and `integers(low, high, size, endpoint)`
    /// of the type `int64`.
    pub fn integers<O: Object>(
        &mut self,
        low: i128,
        high: i128,
        endpoint: bool,
        shape: &[usize],
    ) -> Result<NdArray<O>> {
        let last = if endpoint { high } else { high - 1 };
        if low < i128::from(i64::MIN) {
            return Err(Error::value("low is out of bounds for int64"));
        }
        if last > i128::from(i64::MAX) {
            return Err(Error::value("high is out of bounds for int64"));
        }
        if low > last {
            return Err(Error::value(if endpoint {
                "low > high"
            } else {
                "low >= high"
            }));
        }
        let range = (last - low) as u64;
        let n = crate::total(shape, crate::INT64);
        let v = (0..n)
            .map(|_| (low as i64).wrapping_add(self.bounded(range) as i64))
            .collect();
        Ok(NdArray::ints(shape.to_vec(), v))
    }

    /// `multinomial(n, pvals, size)`.
    pub fn multinomial<O: Object>(
        &mut self,
        n: i64,
        pvals: &[f64],
        size: &[usize],
    ) -> Result<NdArray<O>> {
        if n < 0 {
            return Err(Error::value("n < 0"));
        }
        if pvals.iter().any(|p| !(0.0..=1.0).contains(p)) {
            return Err(Error::value("pvals < 0, pvals > 1 or pvals contains NaNs"));
        }
        let Some((_, first)) = pvals.split_last() else {
            return Err(Error::value(
                "pvals must have at least 1 dimension and the last dimension of pvals must be greater than 0.",
            ));
        };
        if first.iter().sum::<f64>() > 1.0 + 1e-12 {
            return Err(Error::value("sum(pvals[:-1]) > 1.0"));
        }
        let count = crate::room::product(size);
        let mut out = Vec::with_capacity(crate::total(&[count, pvals.len()], crate::INT64));
        for _ in 0..count {
            let mut rest = 1.0;
            let mut left = n;
            let mut row = vec![0; pvals.len()];
            for (x, p) in row.iter_mut().zip(first) {
                *x = self.binomial(left, p / rest);
                left -= *x;
                if left <= 0 {
                    break;
                }
                rest -= p;
            }
            if left > 0 {
                row[first.len()] = left;
            }
            out.extend(row);
        }
        let mut shape = size.to_vec();
        shape.push(pvals.len());
        Ok(NdArray::ints(shape, out))
    }

    /// `dirichlet(alpha, size)`.
    pub fn dirichlet<O: Object>(&mut self, alpha: &[f64], size: &[usize]) -> Result<NdArray<O>> {
        if self.is_legacy() {
            if alpha.iter().any(|a| *a <= 0.0) {
                return Err(Error::value("alpha <= 0"));
            }
        } else if alpha.iter().any(|a| *a < 0.0) {
            return Err(Error::value("alpha < 0"));
        }
        let count = crate::room::product(size);
        let small = !self.is_legacy()
            && !alpha.is_empty()
            && alpha.iter().copied().fold(f64::NEG_INFINITY, f64::max) < 0.1;
        // the sums from the right
        let mut sums = alpha.to_vec();
        for i in (0..alpha.len().saturating_sub(1)).rev() {
            sums[i] += sums[i + 1];
        }
        let mut out = Vec::with_capacity(crate::total(&[count, alpha.len()], crate::FLOAT64));
        for _ in 0..count {
            if small {
                let mut row = vec![0.0; alpha.len()];
                if sums[0] > 0.0 {
                    let last = alpha.len() - 1;
                    let mut rest = 1.0;
                    for j in 0..last {
                        let v = self.beta(alpha[j], sums[j + 1]);
                        row[j] = rest * v;
                        rest *= 1.0 - v;
                        if sums[j + 1] == 0.0 {
                            break;
                        }
                    }
                    row[last] = rest;
                }
                out.extend(row);
            } else {
                let row: Vec<f64> = alpha.iter().map(|a| self.standard_gamma(*a)).collect();
                let inverse = 1.0 / row.iter().fold(0.0, |s, x| s + x);
                out.extend(row.iter().map(|x| x * inverse));
            }
        }
        let mut shape = size.to_vec();
        shape.push(alpha.len());
        Ok(NdArray::floats(shape, out))
    }

    /// `multivariate_normal(mean, cov, size)`.
    ///
    /// NumPy multiplies normal numbers by the singular vectors that LAPACK
    /// finds, whose signs follow from LAPACK's steps. Here every vector
    /// begins with a negative number, as LAPACK's mostly do: the numbers are
    /// from the right distribution, and not always numpy's own.
    pub fn multivariate_normal<O: Object>(
        &mut self,
        mean: &NdArray<O>,
        cov: &NdArray<O>,
        size: &[usize],
    ) -> Result<NdArray<O>> {
        if matches!(mean.dtype(), DType::Complex(_)) || matches!(cov.dtype(), DType::Complex(_)) {
            return Err(Error::type_error("mean and cov must not be complex"));
        }
        if mean.ndim() != 1 {
            return Err(Error::value("mean must be 1 dimensional"));
        }
        let n = mean.shape()[0];
        if cov.ndim() != 2 || cov.shape()[0] != cov.shape()[1] {
            return Err(Error::value("cov must be 2 dimensional and square"));
        }
        if cov.shape()[0] != n {
            return Err(Error::value("mean and cov must have same length"));
        }
        let count = crate::room::product(size);
        let normal: Vec<f64> = (0..crate::total(&[count, n], crate::FLOAT64))
            .map(|_| self.standard_normal())
            .collect();
        let (values, vectors) = crate::svd::right(&cov.to_floats()?, n);
        let mean = mean.to_floats()?;
        let mut out = Vec::with_capacity(count * n);
        for row in normal.chunks_exact(n.max(1)) {
            for (j, m) in mean.iter().enumerate() {
                let sum: f64 = row
                    .iter()
                    .enumerate()
                    .map(|(i, x)| x * values[i].sqrt() * vectors[i][j])
                    .sum();
                out.push(m + sum);
            }
        }
        let mut shape = size.to_vec();
        shape.push(n);
        Ok(NdArray::floats(shape, out))
    }
}

fn tuple(shape: &[usize]) -> String {
    match shape {
        [n] => format!("({n},)"),
        _ => format!(
            "({})",
            shape
                .iter()
                .map(ToString::to_string)
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

/// The parameters of a distribution with their defaults, in numpy's order.
pub fn parameters(name: &str) -> Option<&'static [(&'static str, Option<f64>)]> {
    Some(match name {
        "beta" => &[("a", None), ("b", None)],
        "chisquare" | "standard_t" => &[("df", None)],
        "exponential" | "rayleigh" => &[("scale", Some(1.0))],
        "f" => &[("dfnum", None), ("dfden", None)],
        "gamma" => &[("shape", None), ("scale", Some(1.0))],
        "standard_gamma" => &[("shape", None)],
        "gumbel" | "laplace" | "logistic" | "normal" => &[("loc", Some(0.0)), ("scale", Some(1.0))],
        "lognormal" => &[("mean", Some(0.0)), ("sigma", Some(1.0))],
        "pareto" | "power" | "weibull" | "zipf" => &[("a", None)],
        "triangular" => &[("left", None), ("mode", None), ("right", None)],
        "uniform" => &[("low", Some(0.0)), ("high", Some(1.0))],
        "vonmises" => &[("mu", None), ("kappa", None)],
        "wald" => &[("mean", None), ("scale", None)],
        "noncentral_chisquare" => &[("df", None), ("nonc", None)],
        "noncentral_f" => &[("dfnum", None), ("dfden", None), ("nonc", None)],
        "binomial" | "negative_binomial" => &[("n", None), ("p", None)],
        "geometric" | "logseries" => &[("p", None)],
        "hypergeometric" => &[("ngood", None), ("nbad", None), ("nsample", None)],
        "poisson" => &[("lam", Some(1.0))],
        "random"
        | "random_sample"
        | "standard_cauchy"
        | "standard_exponential"
        | "standard_normal" => &[],
        _ => return None,
    })
}

/// Whether a distribution draws whole numbers.
pub fn is_discrete(name: &str) -> bool {
    matches!(
        name,
        "binomial"
            | "geometric"
            | "hypergeometric"
            | "logseries"
            | "negative_binomial"
            | "poisson"
            | "zipf"
    )
}

/// The type of the numbers of a distribution.
pub fn dtype(name: &str) -> DType {
    if is_discrete(name) { INT64 } else { FLOAT64 }
}

/// `check_array_constraint` (`_common.pyx`) for one parameter.
fn check(name: &str, parameter: &str, v: &[f64], legacy: bool, plain: bool) -> Result<()> {
    let nan = if plain { "is NaN" } else { "contains NaNs" };
    let wrong = |f: fn(f64) -> bool| v.iter().any(|x| f(*x));
    let message = match (name, parameter) {
        ("standard_exponential" | "random" | "uniform", _)
        | (_, "loc" | "left" | "mode" | "right" | "mu")
        | ("lognormal", "mean") => return Ok(()),
        (_, "scale" | "sigma" | "kappa" | "nonc")
        | ("weibull", "a")
        | ("gamma" | "standard_gamma", "shape")
        | ("binomial", "n")
            if name != "wald" =>
        {
            // CONS_NON_NEGATIVE
            if !wrong(|x| x.is_nan() || x.is_sign_negative()) {
                return Ok(());
            }
            format!("{parameter} < 0")
        }
        (_, "p") if name == "binomial" => {
            if !wrong(|x| !(0.0..=1.0).contains(&x)) {
                return Ok(());
            }
            format!("p < 0, p > 1 or p {nan}")
        }
        (_, "p") if name == "logseries" => {
            if !wrong(|x| !(0.0..1.0).contains(&x)) {
                return Ok(());
            }
            format!("p < 0, p >= 1 or p {nan}")
        }
        (_, "p") => {
            if !wrong(|x| !(x > 0.0 && x <= 1.0)) {
                return Ok(());
            }
            "p <= 0, p > 1 or p contains NaNs".into()
        }
        ("zipf", _) => {
            if !wrong(|x| x.is_nan() || x <= 1.0) {
                return Ok(());
            }
            format!("a <= 1 or a {nan}")
        }
        ("poisson", _) => {
            if wrong(|x| x.is_nan() || x < 0.0) {
                format!("lam < 0 or lam {nan}")
            } else if wrong(|x| x > 9.223_372_006_484_771e18) {
                "lam value too large".into()
            } else {
                return Ok(());
            }
        }
        ("hypergeometric", _) => {
            if !wrong(|x| x < 0.0) {
                return Ok(());
            }
            format!("{parameter} < 0")
        }
        // CONS_POSITIVE (the old functions let a number pass that is none)
        _ => {
            if !v.iter().any(|x| (x.is_nan() && !legacy) || *x <= 0.0) {
                return Ok(());
            }
            format!("{parameter} <= 0")
        }
    };
    Err(Error::value(message))
}

/// What numpy asks of several parameters at once.
fn check_together(name: &str, v: &[Vec<f64>]) -> Result<()> {
    let any = |a: &[f64], b: &[f64], f: fn(f64, f64) -> bool| {
        (0..a.len().max(b.len())).any(|i| f(a[i.min(a.len() - 1)], b[i.min(b.len() - 1)]))
    };
    if v.iter().any(Vec::is_empty) {
        return Ok(());
    }
    match (name, v) {
        ("triangular", [left, mode, right]) => {
            if any(left, mode, |a, b| a > b) {
                return Err(Error::value("left > mode"));
            }
            if any(mode, right, |a, b| a > b) {
                return Err(Error::value("mode > right"));
            }
            if any(left, right, |a, b| a == b) {
                return Err(Error::value("left == right"));
            }
        }
        ("uniform", [low, high]) => {
            if any(low, high, |a, b| !(b - a).is_finite()) {
                return Err(Error::overflow("high - low range exceeds valid bounds"));
            }
            if any(low, high, |a, b| (b - a).is_sign_negative()) {
                return Err(Error::value("high - low < 0"));
            }
        }
        ("hypergeometric", [good, bad, sample]) => {
            let all: Vec<f64> = good.iter().zip(bad.iter()).map(|(a, b)| a + b).collect();
            if any(&all, sample, |a, b| a < b) {
                return Err(Error::value("ngood + nbad < nsample"));
            }
        }
        _ => {}
    }
    Ok(())
}
