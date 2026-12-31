//! `lpmv` (`specfun.h`, `specfun/specfun.h`).

use std::f64::consts::PI;

use super::{INF, NAN};

const EL: f64 = 0.577_215_664_901_532_9;
/// What specfun has for infinity.
const HUGE: f64 = 1e300;

fn whole(x: f64) -> bool {
    x == f64::from(x as i32)
}

fn alternating(m: i32) -> f64 {
    if m % 2 == 0 { 1.0 } else { -1.0 }
}

fn psi_spec(x: f64) -> f64 {
    const A: [f64; 8] = [
        -0.8333333333333e-01,
        0.833_333_333_333_333_3e-2,
        -0.396_825_396_825_396_8e-2,
        0.416_666_666_666_666_7e-2,
        -0.757_575_757_575_757_6e-2,
        0.210_927_960_927_960_93e-1,
        -0.833_333_333_333_333_3e-1,
        0.4432598039215686,
    ];
    let mut xa = x.abs();
    let mut s = 0.0;
    let mut ps;
    if whole(x) && x <= 0.0 {
        return HUGE;
    } else if whole(xa) {
        for k in 1..xa as i32 {
            rsympy_num::limit::tick();
            s += 1.0 / f64::from(k);
        }
        ps = -EL + s;
    } else if whole(xa + 0.5) {
        for k in 1..=(xa - 0.5) as i32 {
            rsympy_num::limit::tick();
            s += 1.0 / (2.0 * f64::from(k) - 1.0);
        }
        ps = -EL + 2.0 * s - 1.386294361119891;
    } else {
        if xa < 10.0 {
            let n = 10 - xa as i32;
            for k in 0..n {
                rsympy_num::limit::tick();
                s += 1.0 / (xa + f64::from(k));
            }
            xa += f64::from(n);
        }
        let x2 = 1.0 / (xa * xa);
        ps = xa.ln() - 0.5 / xa;
        ps += x2 * A[..7].iter().rev().fold(A[7], |p, a| p * x2 + a);
        ps -= s;
    }
    if x < 0.0 {
        ps -= PI * (PI * x).cos() / (PI * x).sin() + 1.0 / x;
    }
    ps
}

fn gamma2(x: f64) -> f64 {
    const G: [f64; 26] = [
        1.0,
        0.5772156649015329,
        -0.6558780715202538,
        -0.4200263503409520e-01,
        0.1665386113822915,
        -0.4219773455554430e-01,
        -0.9621971527877000e-02,
        0.7218943246663000e-02,
        -0.1165167591859100e-02,
        -0.2152416741149000e-03,
        0.1280502823882000e-03,
        -0.2013485478070000e-04,
        -0.1250493482100000e-05,
        0.1133027232000000e-05,
        -0.2056338417000000e-06,
        0.6116095000000000e-08,
        0.5002007500000000e-08,
        -0.1181274600000000e-08,
        0.1043427000000000e-09,
        0.7782300000000000e-11,
        -0.3696800000000000e-11,
        0.5100000000000000e-12,
        -0.2060000000000000e-13,
        -0.5400000000000000e-14,
        0.1400000000000000e-14,
        0.1000000000000000e-15,
    ];
    if whole(x) {
        if x <= 0.0 {
            return HUGE;
        }
        return (2..x as i32).fold(1.0, |ga, k| ga * f64::from(k));
    }
    let far = x.abs() > 1.0;
    let (mut r, mut z) = (1.0, x);
    if far {
        z = x.abs();
        let m = z as i32;
        for k in 1..=m {
            rsympy_num::limit::tick();
            r *= z - f64::from(k);
        }
        z -= f64::from(m);
    }
    let gr = G[..25].iter().rev().fold(G[25], |gr, g| gr * z + g);
    let mut ga = 1.0 / (gr * z);
    if far {
        ga *= r;
        if x < 0.0 {
            ga = -PI / (x * ga * (PI * x).sin());
        }
    }
    ga
}

fn lpmv0(v: f64, m: i32, x: f64) -> f64 {
    const EPS: f64 = 1e-14;
    let nv = v as i32;
    let v0 = v - f64::from(nv);
    if x == -1.0 && v0 != 0.0 {
        return if m == 0 { -HUGE } else { HUGE };
    }
    let fm = f64::from(m);
    let mut c0 = 1.0;
    if m != 0 {
        let mut rg = v * (v + fm);
        for j in 1..m {
            rsympy_num::limit::tick();
            // (`j * j` is an int there)
            rg *= v * v - f64::from(j.wrapping_mul(j));
        }
        let xq = (1.0 - x * x).sqrt();
        let mut r0 = 1.0;
        for j in 1..=m {
            rsympy_num::limit::tick();
            r0 = 0.5 * r0 * xq / f64::from(j);
        }
        c0 = r0 * rg;
    }
    let (mut pmv, mut r) = (1.0, 1.0);
    if v0 == 0.0 {
        for k in 1..=nv - m {
            rsympy_num::limit::tick();
            r = 0.5 * r * (f64::from(-nv + m + k) - 1.0) * f64::from(nv + m + k)
                / f64::from(k * (k + m))
                * (1.0 + x);
            pmv += r;
        }
        return alternating(nv) * c0 * pmv;
    }
    if x >= -0.35 {
        for k in 1..=100 {
            rsympy_num::limit::tick();
            let fk = f64::from(k);
            r = 0.5 * r * (-v + fm + fk - 1.0) * (v + fm + fk) / f64::from(k * (m + k)) * (1.0 - x);
            pmv += r;
            if k > 12 && f64::abs(r / pmv) < EPS {
                break;
            }
        }
        return alternating(m) * c0 * pmv;
    }
    let vs = (v * PI).sin() / PI;
    let mut pv0 = 0.0;
    if m != 0 {
        let qr = ((1.0 - x) / (1.0 + x)).sqrt();
        let r2 = (1..=m).fold(1.0, |r2, j| r2 * (qr * f64::from(j)));
        let (mut s0, mut r1) = (1.0, 1.0);
        for k in 1..m {
            rsympy_num::limit::tick();
            let fk = f64::from(k);
            r1 = 0.5 * r1 * (-v + fk - 1.0) * (v + fk) / f64::from(k * (k - m)) * (1.0 + x);
            s0 += r1;
        }
        pv0 = -vs * r2 / fm * s0;
    }
    let ends = (0.5 * (1.0 + x)).ln();
    let pa = 2.0 * (psi_spec(v) + EL) + PI / (PI * v).tan() + 1.0 / v;
    let mut s1 = 0.0;
    for j in 1..=m {
        rsympy_num::limit::tick();
        let (j, jj) = (f64::from(j), f64::from(j.wrapping_mul(j)));
        s1 += (jj + v * v) / (j * (jj - v * v));
    }
    pmv = pa + s1 - 1.0 / (fm - v) + ends;
    for k in 1..=100 {
        rsympy_num::limit::tick();
        let fk = f64::from(k);
        r = 0.5 * r * (-v + fm + fk - 1.0) * (v + fm + fk) / f64::from(k * (k + m)) * (1.0 + x);
        let mut s = 0.0;
        for j in 1..=m {
            rsympy_num::limit::tick();
            let kj = f64::from((k + j) * (k + j));
            s += (kj + v * v) / (f64::from(k + j) * (kj - v * v));
        }
        let mut s2 = 0.0;
        for j in 1..=k {
            rsympy_num::limit::tick();
            s2 += 1.0 / (f64::from(j) * (f64::from(j.wrapping_mul(j)) - v * v));
        }
        let pss = pa + s + 2.0 * v * v * s2 - 1.0 / (fm + fk - v) + ends;
        let r2 = pss * r;
        pmv += r2;
        if f64::abs(r2 / pmv) < EPS {
            break;
        }
    }
    pv0 + pmv * vs * c0
}

/// `specfun::lpmv(x, m, v)`.
fn associated(x: f64, m: i32, v: f64) -> f64 {
    if x == -1.0 && !whole(v) {
        let below = m == 0 && (v * PI).sin() / (v * PI) > 0.0;
        return if below { -HUGE } else { HUGE };
    }
    let vx = if v < 0.0 { -v - 1.0 } else { v };
    let mut mx = m;
    let mut negative = false;
    if m < 0 {
        if vx + f64::from(m) + 1.0 > 0.0 || !whole(vx) {
            negative = true;
            mx = -m;
        } else {
            return NAN;
        }
    }
    let nv = vx as i32;
    let v0 = vx - f64::from(nv);
    let fm = f64::from(mx);
    let mut pmv;
    if nv > 2 && nv > mx {
        let mut p0 = lpmv0(v0 + fm, mx, x);
        let mut p1 = lpmv0(v0 + fm + 1.0, mx, x);
        pmv = p1;
        for j in mx + 2..=nv {
            rsympy_num::limit::tick();
            let j = f64::from(j);
            pmv = ((2.0 * (v0 + j) - 1.0) * x * p1 - (v0 + j - 1.0 + fm) * p0) / (v0 + j - fm);
            p0 = p1;
            p1 = pmv;
        }
    } else {
        pmv = lpmv0(vx, mx, x);
    }
    if negative && pmv.abs() < HUGE {
        let g1 = gamma2(vx - fm + 1.0);
        let g2 = gamma2(vx + fm + 1.0);
        pmv = pmv * g1 / g2 * alternating(mx);
    }
    pmv
}

/// `lpmv(m, v, x)`: the associated Legendre function of real degree.
pub fn lpmv(m: f64, v: f64, x: f64) -> f64 {
    if m != m.floor() {
        return NAN;
    }
    let out = associated(x, m as i32, v);
    if out.abs() == HUGE {
        INF.copysign(out)
    } else {
        out
    }
}
