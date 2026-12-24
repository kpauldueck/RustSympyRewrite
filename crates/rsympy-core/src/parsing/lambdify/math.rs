//! The functions of Python's `math` module.
//!
//! Most of them call the platform's C library, as Rust's `f64::sin` and the
//! others do; the rest is code of CPython (`gamma`, `hypot`), or of glibc
//! where Rust has no function for it or one of its own (`erf`, `asinh`).

use std::f64::consts::{LN_2, PI};

use rsympy_num::Int;

use super::super::dispatch;
use super::super::eval::{Args, int_to_float, type_name};
use super::super::namespace::{builtin, default_global_obj};
use super::super::pyobj::Obj;
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::Tag;

fn domain() -> ! {
    raise(ErrorKind::ValueError, "math domain error")
}

fn range() -> ! {
    raise(ErrorKind::OverflowError, "math range error")
}

fn type_error(message: String) -> ! {
    raise(ErrorKind::TypeError, message)
}

/// `PyFloat_AsDouble(o)`.
pub(super) fn double(o: &Obj) -> f64 {
    match o {
        Obj::Float(x) => *x,
        Obj::Int(i) => int_to_float(i),
        Obj::Bool(b) => f64::from(u8::from(*b)),
        Obj::Str(_)
        | Obj::Complex(..)
        | Obj::None
        | Obj::List(_)
        | Obj::Tuple(_)
        | Obj::Dict(_)
        | Obj::Set(_)
        | Obj::FrozenSet(_)
        | Obj::Lambda(_)
        | Obj::Entry(_)
        | Obj::Matrix(_) => type_error(format!("must be real number, not {}", type_name(o))),
        o => {
            let float = Obj::from_entry(builtin("float").expect("a builtin"));
            match dispatch::call(&float, vec![o.clone()], vec![]) {
                Obj::Float(x) => x,
                o => not_ported(format!("float() giving a {}", type_name(&o))),
            }
        }
    }
}

fn int(o: &Obj) -> Int {
    super::super::eval::index(o).unwrap_or_else(|| {
        type_error(format!(
            "'{}' object cannot be interpreted as an integer",
            type_name(o)
        ))
    })
}

/// `FUNC1(name, func, can_overflow)`.
fn checked(x: f64, r: f64, can_overflow: bool) -> f64 {
    if r.is_nan() && !x.is_nan() {
        domain();
    }
    if r.is_infinite() && x.is_finite() {
        if can_overflow {
            range();
        }
        domain();
    }
    r
}

// ---------------------------------------------------------------------------
// glibc

/// `asinh` (sysdeps/ieee754/dbl-64/s_asinh.c).
pub(super) fn asinh(x: f64) -> f64 {
    let ix = (x.to_bits() >> 32) as u32 & 0x7fff_ffff;
    if ix < 0x3e30_0000 {
        return x;
    }
    let xa = x.abs();
    let w = if ix > 0x41b0_0000 {
        if ix >= 0x7ff0_0000 {
            return x + x;
        }
        xa.ln() + LN_2
    } else if ix > 0x4000_0000 {
        (2.0 * xa + 1.0 / ((xa * xa + 1.0).sqrt() + xa)).ln()
    } else {
        let t = xa * xa;
        (xa + t / (1.0 + (1.0 + t).sqrt())).ln_1p()
    };
    w.copysign(x)
}

/// `acosh` (sysdeps/ieee754/dbl-64/e_acosh.c).
fn acosh(x: f64) -> f64 {
    if x > 2.0 {
        if x >= 268_435_456.0 {
            return if x.is_finite() { x.ln() + LN_2 } else { x };
        }
        let t = x * x;
        (2.0 * x - 1.0 / (x + (t - 1.0).sqrt())).ln()
    } else if x > 1.0 {
        let t = x - 1.0;
        (t + (2.0 * t + t * t).sqrt()).ln_1p()
    } else if x == 1.0 {
        0.0
    } else {
        f64::NAN
    }
}

/// `atanh` (sysdeps/ieee754/dbl-64/e_atanh.c).
fn atanh(x: f64) -> f64 {
    let xa = x.abs();
    let t = if xa < 0.5 {
        if xa < 2.0f64.powi(-28) {
            return x;
        }
        let t = xa + xa;
        0.5 * (t + t * xa / (1.0 - xa)).ln_1p()
    } else if xa < 1.0 {
        0.5 * ((xa + xa) / (1.0 - xa)).ln_1p()
    } else if xa > 1.0 {
        return f64::NAN;
    } else {
        return x / 0.0;
    };
    t.copysign(x)
}

/// `cbrt` (sysdeps/ieee754/dbl-64/s_cbrt.c).
fn cbrt(x: f64) -> f64 {
    const CBRT2: f64 = 1.259_921_049_894_873_2;
    const SQR_CBRT2: f64 = 1.587_401_051_968_199_6;
    const FACTOR: [f64; 5] = [1.0 / SQR_CBRT2, 1.0 / CBRT2, 1.0, CBRT2, SQR_CBRT2];
    if x == 0.0 || !x.is_finite() {
        return x + x;
    }
    let (xm, xe) = frexp(x.abs());
    let u = 3.548_957_650_439_198_4e-1
        + ((1.508_191_937_815_849
            - ((2.114_994_941_673_713
                - ((2.446_931_225_635_344_3
                    - ((1.834_692_774_836_130_8
                        - (7.849_323_449_766_392e-1 - 1.452_638_993_854_863_7e-1 * xm) * xm)
                        * xm))
                    * xm))
                * xm))
            * xm);
    let t2 = u * u * u;
    let ym = u * (t2 + 2.0 * xm) / (2.0 * t2 + xm) * FACTOR[(2 + xe % 3) as usize];
    let ym = if x > 0.0 { ym } else { -ym };
    ym * 2.0f64.powi(xe / 3)
}

const EFX: f64 = 1.283_791_670_955_126e-1;
const ERX: f64 = 8.450_629_115_104_675e-1;
const PP: [f64; 5] = [
    1.283_791_670_955_125_6e-1,
    -3.250_421_072_470_015e-1,
    -2.848_174_957_559_851e-2,
    -5.770_270_296_489_442e-3,
    -2.376_301_665_665_016_3e-5,
];
const QQ: [f64; 6] = [
    0.0,
    3.979_172_239_591_553_5e-1,
    6.502_224_998_876_73e-2,
    5.081_306_281_875_766e-3,
    1.324_947_380_043_216_4e-4,
    -3.960_228_278_775_368e-6,
];
const PA: [f64; 7] = [
    -2.362_118_560_752_659_4e-3,
    4.148_561_186_837_483_3e-1,
    -3.722_078_760_357_013e-1,
    3.183_466_199_011_617_5e-1,
    -1.108_946_942_823_966_8e-1,
    3.547_830_432_561_823_6e-2,
    -2.166_375_594_868_791e-3,
];
const QA: [f64; 7] = [
    0.0,
    1.064_208_804_008_442_3e-1,
    5.403_979_177_021_71e-1,
    7.182_865_441_419_627e-2,
    1.261_712_198_087_616_4e-1,
    1.363_708_391_202_905e-2,
    1.198_449_984_679_910_7e-2,
];
const RA: [f64; 8] = [
    -9.864_944_034_847_148e-3,
    -6.938_585_727_071_818e-1,
    -1.055_862_622_532_329_1e1,
    -6.237_533_245_032_600_6e1,
    -1.623_966_694_625_734_7e2,
    -1.846_050_929_067_110_4e2,
    -8.128_743_550_630_66e1,
    -9.814_329_344_169_145,
];
const SA: [f64; 9] = [
    0.0,
    1.965_127_166_743_925_7e1,
    1.376_577_541_435_190_4e2,
    4.345_658_774_752_292_3e2,
    6.453_872_717_332_679e2,
    4.290_081_400_275_678_3e2,
    1.086_350_055_417_794_4e2,
    6.570_249_770_319_282,
    -6.042_441_521_485_81e-2,
];
const RB: [f64; 7] = [
    -9.864_942_924_700_1e-3,
    -7.992_832_376_805_23e-1,
    -1.775_795_491_775_475_2e1,
    -1.606_363_848_558_219_2e2,
    -6.375_664_433_683_896e2,
    -1.025_095_131_611_077_2e3,
    -4.835_191_916_086_514e2,
];
const SB: [f64; 8] = [
    0.0,
    3.033_806_074_348_246e1,
    3.257_925_129_965_739e2,
    1.536_729_586_084_437e3,
    3.199_858_219_508_595_5e3,
    2.553_050_406_433_164_4e3,
    4.745_285_412_069_553_7e2,
    -2.244_095_244_658_582e1,
];

/// `erfc(x)` for `|x|` from 1.25 to 28, of the absolute value.
fn erfc_tail(ax: f64) -> f64 {
    let s = 1.0 / (ax * ax);
    let (s2, r, d);
    if ax < 1.0 / 0.35 {
        s2 = s * s;
        let (s4, s6, s8) = (s2 * s2, s2 * s2 * s2, s2 * s2 * (s2 * s2));
        let (r1, r2) = (RA[0] + s * RA[1], RA[2] + s * RA[3]);
        let (r3, r4) = (RA[4] + s * RA[5], RA[6] + s * RA[7]);
        r = r1 + s2 * r2 + s4 * r3 + s6 * r4;
        let (d1, d2) = (1.0 + s * SA[1], SA[2] + s * SA[3]);
        let (d3, d4) = (SA[4] + s * SA[5], SA[6] + s * SA[7]);
        d = d1 + s2 * d2 + s4 * d3 + s6 * d4 + s8 * SA[8];
    } else {
        s2 = s * s;
        let (s4, s6) = (s2 * s2, s2 * s2 * s2);
        let (r1, r2) = (RB[0] + s * RB[1], RB[2] + s * RB[3]);
        let r3 = RB[4] + s * RB[5];
        r = r1 + s2 * r2 + s4 * r3 + s6 * RB[6];
        let (d1, d2) = (1.0 + s * SB[1], SB[2] + s * SB[3]);
        let (d3, d4) = (SB[4] + s * SB[5], SB[6] + s * SB[7]);
        d = d1 + s2 * d2 + s4 * d3 + s6 * d4;
    }
    let z = f64::from_bits(ax.to_bits() & 0xffff_ffff_0000_0000);
    (-z * z - 0.5625).exp() * ((z - ax) * (z + ax) + r / d).exp()
}

/// `P/Q` of both functions for `|x| < 0.84375`.
fn erf_small(z: f64) -> f64 {
    let (r1, z2) = (PP[0] + z * PP[1], z * z);
    let (r2, z4) = (PP[2] + z * PP[3], z2 * z2);
    let s1 = 1.0 + z * QQ[1];
    let (s2, s3) = (QQ[2] + z * QQ[3], QQ[4] + z * QQ[5]);
    let r = r1 + z2 * r2 + z4 * PP[4];
    r / (s1 + z2 * s2 + z4 * s3)
}

/// `P/Q` of both functions for `0.84375 <= |x| < 1.25`.
fn erf_middle(ax: f64) -> f64 {
    let s = ax - 1.0;
    let (r1, s2) = (PA[0] + s * PA[1], s * s);
    let s4 = s2 * s2;
    let s6 = s4 * s2;
    let (r2, r3) = (PA[2] + s * PA[3], PA[4] + s * PA[5]);
    let (q1, q2, q3) = (1.0 + s * QA[1], QA[2] + s * QA[3], QA[4] + s * QA[5]);
    let p = r1 + s2 * r2 + s4 * r3 + s6 * PA[6];
    p / (q1 + s2 * q2 + s4 * q3 + s6 * QA[6])
}

/// `erf` (sysdeps/ieee754/dbl-64/s_erf.c).
fn erf(x: f64) -> f64 {
    let ax = x.abs();
    if x.is_nan() {
        return x;
    }
    if ax < 0.84375 {
        if ax < 2.0f64.powi(-28) {
            if ax < 2.0f64.powi(-1015) {
                // Avoid spurious underflow.
                return 0.0625 * (16.0 * x + (16.0 * EFX) * x);
            }
            return x + EFX * x;
        }
        return x + x * erf_small(x * x);
    }
    let v = if ax < 1.25 {
        ERX + erf_middle(ax)
    } else if ax >= 6.0 {
        1.0
    } else {
        1.0 - erfc_tail(ax) / ax
    };
    v.copysign(x)
}

/// `erfc` (the same file).
fn erfc(x: f64) -> f64 {
    let ax = x.abs();
    if x.is_nan() {
        return x;
    }
    if ax < 0.84375 {
        if ax < 2.0f64.powi(-56) {
            return 1.0 - x;
        }
        let y = erf_small(x * x);
        return if x < 0.25 {
            1.0 - (x + x * y)
        } else {
            0.5 - (x - 0.5 + x * y)
        };
    }
    if ax < 1.25 {
        let y = erf_middle(ax);
        return if x >= 0.0 {
            1.0 - ERX - y
        } else {
            1.0 + (ERX + y)
        };
    }
    if ax < 28.0 && !(x < 0.0 && ax >= 6.0) {
        let r = erfc_tail(ax);
        return if x > 0.0 { r / x } else { 2.0 - r / ax };
    }
    if x > 0.0 { 0.0 } else { 2.0 }
}

// ---------------------------------------------------------------------------
// CPython's Modules/mathmodule.c

const LANCZOS_G: f64 = 6.024_680_040_776_73;
const LANCZOS_G_MINUS_HALF: f64 = 5.524_680_040_776_73;
const LANCZOS_NUM: [f64; 13] = [
    2.353_137_688_041_076e10,
    4.291_980_364_264_91e10,
    3.571_195_923_735_567e10,
    1.792_103_442_603_721e10,
    6.039_542_586_352_028e9,
    1.439_720_407_311_721_6e9,
    2.488_745_578_620_541_7e8,
    3.142_641_558_540_019_4e7,
    2.876_370_628_935_372_5e6,
    1.860_562_653_952_234_8e5,
    8.071_672_002_365_816e3,
    2.108_242_777_515_793_6e2,
    2.506_628_274_631_000_2,
];
const LANCZOS_DEN: [f64; 13] = [
    0.0,
    39916800.0,
    120543840.0,
    150917976.0,
    105258076.0,
    45995730.0,
    13339535.0,
    2637558.0,
    357423.0,
    32670.0,
    1925.0,
    66.0,
    1.0,
];

fn sinpi(x: f64) -> f64 {
    let y = x.abs() % 2.0;
    let r = match (2.0 * y).round() as i32 {
        0 => (PI * y).sin(),
        1 => (PI * (y - 0.5)).cos(),
        // -sin(pi*(y-1.0)) is *not* equivalent
        2 => (PI * (1.0 - y)).sin(),
        3 => -(PI * (y - 1.5)).cos(),
        _ => (PI * (y - 2.0)).sin(),
    };
    1.0f64.copysign(x) * r
}

fn lanczos_sum(x: f64) -> f64 {
    let (mut num, mut den) = (0.0, 0.0);
    if x < 5.0 {
        for i in (0..13).rev() {
            num = num * x + LANCZOS_NUM[i];
            den = den * x + LANCZOS_DEN[i];
        }
    } else {
        for i in 0..13 {
            num = num / x + LANCZOS_NUM[i];
            den = den / x + LANCZOS_DEN[i];
        }
    }
    num / den
}

/// `m_tgamma(x)`.
fn gamma(x: f64) -> f64 {
    if !x.is_finite() {
        if x.is_nan() || x > 0.0 {
            return x;
        }
        domain();
    }
    if x == 0.0 {
        domain();
    }
    if x == x.floor() {
        if x < 0.0 {
            domain();
        }
        if x <= 23.0 {
            let exact: u128 = (1..x as u128).product();
            return exact as f64;
        }
    }
    let absx = x.abs();
    if absx < 1e-20 {
        let r = 1.0 / x;
        if r.is_infinite() {
            range();
        }
        return r;
    }
    if absx > 200.0 {
        if x < 0.0 {
            return 0.0 / sinpi(x);
        }
        range();
    }
    let y = absx + LANCZOS_G_MINUS_HALF;
    // compute error in sum
    let z = if absx > LANCZOS_G_MINUS_HALF {
        let q = y - absx;
        q - LANCZOS_G_MINUS_HALF
    } else {
        let q = y - LANCZOS_G_MINUS_HALF;
        q - absx
    };
    let z = z * LANCZOS_G / y;
    let r = if x < 0.0 {
        let mut r = -PI / sinpi(absx) / absx * y.exp() / lanczos_sum(absx);
        r -= z * r;
        if absx < 140.0 {
            r / y.powf(absx - 0.5)
        } else {
            let sqrtpow = y.powf(absx / 2.0 - 0.25);
            r / sqrtpow / sqrtpow
        }
    } else {
        let mut r = lanczos_sum(absx) / y.exp();
        r += z * r;
        if absx < 140.0 {
            r * y.powf(absx - 0.5)
        } else {
            let sqrtpow = y.powf(absx / 2.0 - 0.25);
            r * sqrtpow * sqrtpow
        }
    };
    if r.is_infinite() {
        range();
    }
    r
}

/// `m_lgamma(x)`.
fn lgamma(x: f64) -> f64 {
    if !x.is_finite() {
        return if x.is_nan() { x } else { f64::INFINITY };
    }
    if x == x.floor() && x <= 2.0 {
        if x <= 0.0 {
            domain();
        }
        return 0.0;
    }
    let absx = x.abs();
    if absx < 1e-20 {
        return -absx.ln();
    }
    let mut r = lanczos_sum(absx).ln() - LANCZOS_G;
    r += (absx - 0.5) * ((absx + LANCZOS_G - 0.5).ln() - 1.0);
    if x < 0.0 {
        // Use reflection formula to get value for negative x.
        const LOGPI: f64 = 1.144_729_885_849_400_2;
        r = LOGPI - sinpi(absx).abs().ln() - absx.ln() - r;
    }
    if r.is_infinite() {
        range();
    }
    r
}

/// The binary exponent of `frexp`.
fn frexp(x: f64) -> (f64, i32) {
    if x == 0.0 || !x.is_finite() {
        return (x, 0);
    }
    let bits = x.to_bits();
    let e = (bits >> 52 & 0x7ff) as i32;
    if e == 0 {
        let (m, e) = frexp(x * 2.0f64.powi(64));
        return (m, e - 64);
    }
    let m = f64::from_bits(bits & !(0x7ff << 52) | 1022 << 52);
    (m, e - 1022)
}

/// `vector_norm`.
fn vector_norm(vec: &mut [f64]) -> f64 {
    let max = vec
        .iter()
        .fold(0.0, |m: f64, x| if *x > m { *x } else { m });
    if max.is_infinite() {
        return max;
    }
    if vec.iter().any(|x| x.is_nan()) {
        return f64::NAN;
    }
    if max == 0.0 || vec.len() <= 1 {
        return max;
    }
    let (_, max_e) = frexp(max);
    if max_e < -1023 {
        // When max_e < -1023, ldexp(1.0, -max_e) would overflow.
        vec.iter_mut().for_each(|x| *x /= f64::MIN_POSITIVE);
        return f64::MIN_POSITIVE * vector_norm(vec);
    }
    let scale = f64::from_bits(((1023 - i64::from(max_e)) as u64) << 52);
    let scale = if max_e == 1024 {
        2.0f64.powi(-1024)
    } else {
        scale
    };
    let (mut csum, mut frac1, mut frac2) = (1.0, 0.0, 0.0);
    let mut add = |x: f64, y: f64| -> f64 {
        let hi = x * y;
        let lo = x.mul_add(y, -hi);
        let s = csum + hi;
        frac2 += (csum - s) + hi;
        csum = s;
        frac1 += lo;
        csum - 1.0 + (frac1 + frac2)
    };
    let mut total = 0.0;
    for x in vec.iter() {
        let x = x * scale;
        total = add(x, x);
    }
    let h = total.sqrt();
    let x = add(-h, h);
    (h + x / (2.0 * h)) / scale
}

/// `_PyLong_Frexp` of a positive int past the floats: its digits rounded
/// to an even float from 0.5 to 1, and the exponent.
fn long_frexp(i: &Int) -> (f64, u64) {
    let e = i.bit_length();
    let (q, r) = i
        .div_mod(&Int::from(2).pow(e - 55))
        .expect("a power of two");
    let q = q.as_i64().expect("55 bits");
    // (two bits past a float's; the lower one says that there is more)
    let x = (q | i64::from(!r.is_zero())) as f64 / 2.0f64.powi(55);
    if x == 1.0 { (0.5, e + 1) } else { (x, e) }
}

/// `math.log(o)` with a C function: also of ints that are no floats.
fn loghelper(o: &Obj, func: fn(f64) -> f64) -> f64 {
    if let Obj::Int(i) = o {
        if *i <= Int::ZERO {
            domain();
        }
        return match i.to_f64() {
            Some(x) if x.is_finite() => func(x),
            _ => {
                let (x, e) = long_frexp(i);
                func(x) + func(2.0) * e as f64
            }
        };
    }
    let x = double(o);
    if x.is_nan() || x > 0.0 {
        func(x)
    } else {
        domain()
    }
}

fn pow(x: f64, y: f64) -> f64 {
    let r = x.powf(y);
    if x.is_finite() && y.is_finite() {
        if r.is_nan() {
            domain();
        }
        if r.is_infinite() {
            if x == 0.0 {
                domain();
            }
            range();
        }
    }
    r
}

/// `math.fsum(seq)`.
fn fsum(seq: Vec<Obj>) -> f64 {
    let mut p: Vec<f64> = vec![];
    for o in &seq {
        let mut x = double(o);
        if !x.is_finite() {
            not_ported("math.fsum of numbers that are not finite");
        }
        let mut i = 0;
        for j in 0..p.len() {
            let mut y = p[j];
            if x.abs() < y.abs() {
                std::mem::swap(&mut x, &mut y);
            }
            let hi = x + y;
            let lo = y - (hi - x);
            if lo != 0.0 {
                p[i] = lo;
                i += 1;
            }
            x = hi;
        }
        p.truncate(i);
        if x != 0.0 {
            if !x.is_finite() {
                raise(ErrorKind::OverflowError, "intermediate overflow in fsum");
            }
            p.push(x);
        }
    }
    let Some(mut hi) = p.pop() else { return 0.0 };
    let mut lo = 0.0;
    while let Some(y) = p.pop() {
        let x = hi;
        hi = x + y;
        lo = y - (hi - x);
        if lo != 0.0 {
            break;
        }
    }
    if let Some(next) = p.last()
        && (lo < 0.0 && *next < 0.0 || lo > 0.0 && *next > 0.0)
    {
        let y = lo * 2.0;
        let x = hi + y;
        if y == x - hi {
            hi = x;
        }
    }
    hi
}

/// `math.floor`, `math.ceil` and `math.trunc`.
fn rounded(name: &str, o: &Obj) -> Obj {
    let x = match o {
        Obj::Int(_) => return o.clone(),
        Obj::Bool(b) => return Obj::Int(Int::from(i64::from(*b))),
        Obj::Expr(e) if e.is_a(Tag::Number) => {
            let f = if name == "ceil" { "ceiling" } else { "floor" };
            let f = default_global_obj(f).expect("a function of SymPy");
            return dispatch::call(&f, vec![o.clone()], vec![]);
        }
        Obj::Inst(_) if name == "trunc" => type_error(format!(
            "type {} doesn't define __trunc__ method",
            type_name(o)
        )),
        o => double(o),
    };
    let r = match name {
        "floor" => x.floor(),
        "ceil" => x.ceil(),
        _ => x.trunc(),
    };
    if r.is_nan() {
        raise(ErrorKind::ValueError, "cannot convert float NaN to integer");
    }
    if r.is_infinite() {
        raise(
            ErrorKind::OverflowError,
            "cannot convert float infinity to integer",
        );
    }
    // (every float past 2**53 is an int's)
    let (m, e) = frexp(r);
    let m = Int::from((m * 2.0f64.powi(53)) as i64);
    Obj::Int(if e >= 53 {
        m * Int::from(2).pow((e - 53) as u64)
    } else {
        Int::from(r as i64)
    })
}

/// The names that [`unary`] knows.
const UNARY: [&str; 30] = [
    "acos", "acosh", "asin", "asinh", "atan", "atanh", "cbrt", "cos", "cosh", "degrees", "erf",
    "erfc", "exp", "exp2", "expm1", "fabs", "frexp", "gamma", "isfinite", "isinf", "isnan",
    "lgamma", "log1p", "modf", "radians", "sin", "sinh", "sqrt", "tan", "tanh",
];

/// The functions of one float.
fn unary(name: &str, x: f64) -> Option<Obj> {
    let (r, can_overflow) = match name {
        "acos" => (x.acos(), false),
        "acosh" => (acosh(x), false),
        "asin" => (x.asin(), false),
        "asinh" => (asinh(x), false),
        "atan" => (x.atan(), false),
        "atanh" => (atanh(x), false),
        "cbrt" => (cbrt(x), false),
        "cos" => (x.cos(), false),
        "cosh" => (x.cosh(), true),
        "erf" => return Some(Obj::Float(erf(x))),
        "erfc" => return Some(Obj::Float(erfc(x))),
        "exp" => (x.exp(), true),
        "exp2" => (x.exp2(), true),
        "expm1" => (x.exp_m1(), true),
        "fabs" => (x.abs(), false),
        "gamma" => return Some(Obj::Float(gamma(x))),
        "lgamma" => return Some(Obj::Float(lgamma(x))),
        "log1p" => (x.ln_1p(), false),
        "sin" => (x.sin(), false),
        "sinh" => (x.sinh(), true),
        "sqrt" => (x.sqrt(), false),
        "tan" => (x.tan(), false),
        "tanh" => (x.tanh(), false),
        "degrees" => return Some(Obj::Float(x * (180.0 / PI))),
        "radians" => return Some(Obj::Float(x * (PI / 180.0))),
        "isnan" => return Some(Obj::Bool(x.is_nan())),
        "isinf" => return Some(Obj::Bool(x.is_infinite())),
        "isfinite" => return Some(Obj::Bool(x.is_finite())),
        "frexp" => {
            let (m, e) = frexp(x);
            return Some(Obj::tuple(vec![Obj::Float(m), Obj::Int(e.into())]));
        }
        "modf" => {
            let parts = if x.is_infinite() {
                (0.0f64.copysign(x), x)
            } else {
                ((x % 1.0).copysign(x), x.trunc())
            };
            return Some(Obj::tuple(vec![Obj::Float(parts.0), Obj::Float(parts.1)]));
        }
        _ => return None,
    };
    Some(Obj::Float(checked(x, r, can_overflow)))
}

/// The functions of two floats.
fn binary(name: &str, x: f64, y: f64) -> Option<f64> {
    Some(match name {
        "atan2" => x.atan2(y),
        "copysign" => x.copysign(y),
        "pow" => pow(x, y),
        "fmod" => {
            if x.is_finite() && y.is_infinite() {
                return Some(x);
            }
            let r = x % y;
            if r.is_nan() && !x.is_nan() && !y.is_nan() {
                domain();
            }
            r
        }
        _ => return None,
    })
}

fn factorial(n: &Int) -> Int {
    if *n < Int::ZERO {
        raise(
            ErrorKind::ValueError,
            "factorial() not defined for negative values",
        );
    }
    let n = n
        .as_i64()
        .filter(|n| *n <= 20_000)
        .unwrap_or_else(|| not_ported("math.factorial of a large number"));
    (2..=n).fold(Int::ONE, |a, i| a * Int::from(i))
}

/// `math.perm(n, k)`, over `k!` for `math.comb`.
fn choose(name: &str, n: &Int, k: &Int) -> Int {
    if *n < Int::ZERO || *k < Int::ZERO {
        raise(ErrorKind::ValueError, "n must be a non-negative integer");
    }
    if k > n {
        return Int::ZERO;
    }
    let k = k
        .as_i64()
        .filter(|k| *k <= 20_000)
        .unwrap_or_else(|| not_ported(format!("math.{name} of large numbers")));
    let mut out = Int::ONE;
    for i in 0..k {
        out = out * (n - &Int::from(i));
        if name == "comb" {
            out = out.div_exact(&Int::from(i + 1));
        }
    }
    out
}

/// `float(s)`.
pub(in crate::parsing) fn float_of_str(s: &str) -> f64 {
    let t = s.trim();
    let digits = t.strip_prefix(['+', '-']).unwrap_or(t).to_lowercase();
    let number = digits.starts_with(|c: char| c.is_ascii_digit() || c == '.');
    let known = matches!(&*digits, "inf" | "infinity" | "nan");
    match t.parse::<f64>() {
        Ok(x) if number || known => x,
        _ if t.contains('_') || !t.is_ascii() => not_ported("float() of such a string"),
        _ => raise(
            ErrorKind::ValueError,
            format!("could not convert string to float: '{s}'"),
        ),
    }
}

/// `math.<name>(*args)`.
pub(in crate::parsing) fn call(name: &str, args: Args) -> Result<Obj, Args> {
    if matches!(
        name,
        "isclose" | "prod" | "sumprod" | "nextafter" | "ulp" | "ldexp"
    ) || !args.kw.is_empty()
    {
        return Err(args);
    }
    let v = &args.pos;
    let wrong =
        |n: &str| -> ! { type_error(format!("{name}() takes {n} argument ({} given)", v.len())) };
    let two = || match v.as_slice() {
        [a, b] => (int(a), int(b)),
        _ => wrong("exactly 2"),
    };
    Ok(match (name, v.as_slice()) {
        ("trunc", [Obj::Expr(_)]) => return Err(args),
        ("floor" | "ceil" | "trunc", [x]) => rounded(name, x),
        ("log", [x]) => Obj::Float(loghelper(x, f64::ln)),
        ("log", [x, b]) => {
            let (x, b) = (loghelper(x, f64::ln), loghelper(b, f64::ln));
            if b == 0.0 {
                raise(ErrorKind::ZeroDivisionError, "division by zero");
            }
            Obj::Float(x / b)
        }
        ("log2", [x]) => Obj::Float(loghelper(x, f64::log2)),
        ("log10", [x]) => Obj::Float(loghelper(x, f64::log10)),
        ("fma", [x, y, z]) => {
            let (x, y, z) = (double(x), double(y), double(z));
            let r = x.mul_add(y, z);
            if r.is_nan() && !x.is_nan() && !y.is_nan() && !z.is_nan() {
                raise(ErrorKind::ValueError, "invalid operation in fma");
            }
            if r.is_infinite() && x.is_finite() && y.is_finite() && z.is_finite() {
                raise(ErrorKind::OverflowError, "overflow in fma");
            }
            Obj::Float(r)
        }
        ("hypot", v) => {
            let mut v: Vec<f64> = v.iter().map(|x| double(x).abs()).collect();
            Obj::Float(vector_norm(&mut v))
        }
        ("dist", [p, q]) => {
            let (p, q) = (dispatch::iterate(p), dispatch::iterate(q));
            if p.len() != q.len() {
                raise(
                    ErrorKind::ValueError,
                    "both points must have the same number of dimensions",
                );
            }
            let d = p.iter().zip(&q).map(|(a, b)| (double(a) - double(b)).abs());
            Obj::Float(vector_norm(&mut d.collect::<Vec<_>>()))
        }
        ("fsum", [seq]) => Obj::Float(fsum(dispatch::iterate(seq))),
        ("isqrt", [n]) => match int(n).isqrt() {
            Some(r) => Obj::Int(r),
            None => raise(
                ErrorKind::ValueError,
                "isqrt() argument must be nonnegative",
            ),
        },
        ("factorial", [n]) => Obj::Int(factorial(&int(n))),
        ("gcd", v) => Obj::Int(v.iter().fold(Int::ZERO, |a, b| a.gcd(&int(b)))),
        ("lcm", v) => Obj::Int(v.iter().fold(Int::ONE, |a, b| {
            let b = int(b);
            if a.is_zero() || b.is_zero() {
                return Int::ZERO;
            }
            (a.div_exact(&a.gcd(&b)) * b).abs()
        })),
        ("perm", [n]) => Obj::Int(factorial(&int(n))),
        ("perm", [n, Obj::None]) => Obj::Int(factorial(&int(n))),
        ("perm" | "comb", _) => {
            let (n, k) = two();
            Obj::Int(choose(name, &n, &k))
        }
        (_, [x]) if UNARY.contains(&name) => unary(name, double(x)).expect("one of them"),
        (_, [x, y]) if binary(name, 1.0, 1.0).is_some() => {
            Obj::Float(binary(name, double(x), double(y)).expect("one of them"))
        }
        _ if UNARY.contains(&name) => wrong("exactly one"),
        _ if binary(name, 1.0, 1.0).is_some() => wrong("exactly 2"),
        _ => return Err(args),
    })
}
