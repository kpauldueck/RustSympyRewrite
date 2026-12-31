//! Where the ticks of an axis are and what they say (`matplotlib.ticker`).

use crate::geom::nonsingular;

/// Python's `a // b` and `a % b` of floats.
pub(crate) fn divmod(a: f64, b: f64) -> (f64, f64) {
    let mut m = a % b;
    let mut d = (a - m) / b;
    if m != 0.0 {
        if (b < 0.0) != (m < 0.0) {
            m += b;
            d -= 1.0;
        }
    } else {
        m = 0f64.copysign(b);
    }
    let floor = d.floor();
    let d = if d - floor > 0.5 { floor + 1.0 } else { floor };
    (d, m)
}

/// `numpy.round(x, n)`.
fn round_to(x: f64, n: i32) -> f64 {
    let p = 10f64.powi(n);
    (x * p).round_ties_even() / p
}

/// The magnitude `10**e`.
fn ten(e: f64) -> f64 {
    10f64.powf(e)
}

/// `"%g" % x`, or with another number of digits.
pub fn general(x: f64, digits: usize) -> String {
    if x == 0.0 {
        return if x.is_sign_negative() { "-0" } else { "0" }.into();
    }
    if !x.is_finite() {
        return format!("{x}").to_lowercase();
    }
    let digits = digits.max(1);
    let text = format!("{:.*e}", digits - 1, x);
    let (mantissa, exponent) = text.split_once('e').expect("an exponent");
    let e: i32 = exponent.parse().expect("a number");
    let trim = |s: &str| {
        if s.contains('.') {
            s.trim_end_matches('0').trim_end_matches('.').to_string()
        } else {
            s.to_string()
        }
    };
    if e < -4 || e >= digits as i32 {
        let sign = if e < 0 { '-' } else { '+' };
        format!("{}e{sign}{:02}", trim(mantissa), e.abs())
    } else {
        trim(&format!(
            "{:.*}",
            (digits as i32 - 1 - e).max(0) as usize,
            x
        ))
    }
}

/// `-` as the sign that labels have.
pub(crate) fn fix_minus(s: &str) -> String {
    s.replace('-', "\u{2212}")
}

/// `MaxNLocator` with the steps of `AutoLocator` or its own.
#[derive(Clone, Copy, Debug)]
pub struct MaxN {
    pub nbins: usize,
    pub steps: &'static [f64],
    pub min_n_ticks: usize,
    /// (an axis of a plot in 3D has fewer)
    pub three_d: bool,
}

pub(crate) const AUTO_STEPS: &[f64] = &[1.0, 2.0, 2.5, 5.0, 10.0];
pub(crate) const MAXN_STEPS: &[f64] = &[1.0, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0, 6.0, 8.0, 10.0];

impl MaxN {
    pub fn tick_values(&self, vmin: f64, vmax: f64) -> Vec<f64> {
        let (vmin, vmax) = nonsingular(vmin, vmax, 1e-13, 1e-14);
        let n = self.nbins as f64;
        // scale_range
        let dv = (vmax - vmin).abs();
        let mean = (vmax + vmin) / 2.0;
        let offset = if mean.abs() / dv < 100.0 {
            0.0
        } else {
            ten(mean.abs().log10().floor()).copysign(mean)
        };
        let scale = ten((dv / n).log10().floor());
        let (lo, hi) = (vmin - offset, vmax - offset);
        let s = self.steps;
        let staircase = s[..s.len() - 1].iter().map(|x| 0.1 * x);
        let steps: Vec<f64> = staircase
            .chain(s.iter().copied())
            .chain([10.0 * s[1]])
            .map(|x| x * scale)
            .collect();
        let mut raw_step = (hi - lo) / n;
        if self.three_d {
            raw_step = raw_step * 23.0 / 24.0;
        }
        let first = steps
            .iter()
            .position(|x| *x >= raw_step)
            .unwrap_or(steps.len() - 1);
        let mut ticks = vec![];
        for &step in steps[..=first].iter().rev() {
            let best = divmod(lo, step).0 * step;
            let edge = Edge {
                step,
                offset: offset.abs(),
            };
            let (low, high) = (edge.le(lo - best), edge.ge(hi - best));
            ticks = (0..)
                .map(|i| low + f64::from(i))
                .take_while(|x| *x < high + 1.0)
                .inspect(|_| rsympy_num::limit::tick())
                .map(|x| x * step + best)
                .collect();
            let there = ticks.iter().filter(|t| **t <= hi && **t >= lo).count();
            if there >= self.min_n_ticks {
                break;
            }
        }
        ticks.into_iter().map(|t| t + offset).collect()
    }
}

/// `_Edge_integer`.
struct Edge {
    step: f64,
    offset: f64,
}

impl Edge {
    fn close_to(&self, ms: f64, edge: f64) -> bool {
        let tol = if self.offset > 0.0 {
            let digits = (self.offset / self.step).log10();
            1e-10f64.max(ten(digits - 12.0)).min(0.4999)
        } else {
            1e-10
        };
        (ms - edge).abs() < tol
    }

    fn le(&self, x: f64) -> f64 {
        let (d, m) = divmod(x, self.step);
        if self.close_to(m / self.step, 1.0) {
            d + 1.0
        } else {
            d
        }
    }

    fn ge(&self, x: f64) -> f64 {
        let (d, m) = divmod(x, self.step);
        if self.close_to(m / self.step, 0.0) {
            d
        } else {
            d + 1.0
        }
    }
}

/// `ScalarFormatter`: the labels of the ticks, and the text at the end of the
/// axis (`1e6`).
pub fn scalar_labels(locs: &[f64], view: (f64, f64)) -> (Vec<String>, String) {
    if locs.is_empty() {
        return (vec![], String::new());
    }
    let (vmin, vmax) = (view.0.min(view.1), view.0.max(view.1));
    let inside: Vec<f64> = (locs.iter().copied())
        .filter(|x| vmin <= *x && *x <= vmax)
        .collect();
    let offset = compute_offset(&inside);
    let oom = if inside.is_empty() {
        0
    } else {
        let oom = if offset != 0.0 {
            (vmax - vmin).log10().floor()
        } else {
            let val = inside.iter().fold(0f64, |a, x| a.max(x.abs()));
            if val == 0.0 { 0.0 } else { val.log10().floor() }
        } as i32;
        if oom <= -5 || oom >= 6 { oom } else { 0 }
    };
    let scale = ten(f64::from(oom));
    let mut all = locs.to_vec();
    if locs.len() < 2 {
        all.extend([view.0, view.1]);
    }
    let mut scaled: Vec<f64> = all.iter().map(|x| (x - offset) / scale).collect();
    let most = scaled.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let least = scaled.iter().copied().fold(f64::INFINITY, f64::min);
    let mut range = most - least;
    if range == 0.0 {
        range = scaled.iter().fold(0f64, |a, x| a.max(x.abs()));
    }
    if range == 0.0 {
        range = 1.0;
    }
    if locs.len() < 2 {
        scaled.truncate(locs.len());
    }
    let range_oom = range.log10().floor() as i32;
    let mut digits = 0.max(3 - range_oom);
    let thresh = 1e-3 * 10f64.powi(range_oom);
    while digits >= 0 {
        let worst = (scaled.iter())
            .map(|x| (x - round_to(*x, digits)).abs())
            .fold(0f64, f64::max);
        if worst < thresh {
            digits -= 1;
        } else {
            break;
        }
    }
    let digits = (digits + 1) as usize;
    let labels = locs
        .iter()
        .map(|x| {
            let mut xp = (x - offset) / scale;
            if xp.abs() < 1e-8 {
                xp = 0.0;
            }
            fix_minus(&format!("{xp:.digits$}"))
        })
        .collect();
    let mut text = String::new();
    if oom != 0 {
        text = format!("1e{oom}");
    }
    if offset != 0.0 {
        if offset > 0.0 {
            text.push('+');
        }
        text += &format_data(offset);
    }
    (labels, fix_minus(&text))
}

/// `ScalarFormatter.format_data`.
fn format_data(value: f64) -> String {
    let e = value.abs().log10().floor();
    let s = round_to(value / ten(e), 10);
    let significand = if s % 1.0 == 0.0 {
        format!("{s:.0}")
    } else {
        general(s, 10)
    };
    if e == 0.0 {
        significand
    } else {
        format!("{significand}e{e:.0}")
    }
}

/// `ScalarFormatter._compute_offset`, of the ticks in view.
fn compute_offset(locs: &[f64]) -> f64 {
    let most = locs.iter().copied().fold(f64::NEG_INFINITY, f64::max);
    let least = locs.iter().copied().fold(f64::INFINITY, f64::min);
    if locs.is_empty() || least == most || (least <= 0.0 && 0.0 <= most) {
        return 0.0;
    }
    let (a, b) = (least.abs().min(most.abs()), least.abs().max(most.abs()));
    let sign = 1f64.copysign(least);
    let start = b.log10().ceil();
    let whole = |x: f64, oom: f64| divmod(x, ten(oom)).0;
    let search = |found: &dyn Fn(f64) -> bool| {
        let mut oom = start;
        while !found(oom) && oom > -400.0 {
            oom -= 1.0;
        }
        1.0 + oom
    };
    let mut oom = search(&|o| whole(a, o) != whole(b, o));
    if (b - a) / ten(oom) <= 1e-2 {
        oom = search(&|o| whole(b, o) - whole(a, o) > 1.0);
    }
    let w = whole(b, oom);
    // (axes.formatter.offset_threshold: 4)
    if w >= 1e3 { sign * w * ten(oom) } else { 0.0 }
}

/// `LogLocator(10, subs)`: the powers of ten, or (`minor`) what lies between
/// them.
pub fn log_ticks(view: (f64, f64), minpos: f64, tick_space: usize, minor: bool) -> Vec<f64> {
    let n_request = tick_space.clamp(2, 9) as i64;
    let (mut vmin, mut vmax) = view;
    if vmin <= 0.0 {
        vmin = minpos;
    }
    if vmax < vmin {
        (vmin, vmax) = (vmax, vmin);
    }
    let (efmin, efmax) = (vmin.log10(), vmax.log10());
    let (emin, emax) = (efmin.ceil() as i64, efmax.floor() as i64);
    let n_avail = emax - emin + 1;
    if minor && n_avail >= 10 {
        return vec![];
    }
    let mut stride = n_avail.div_euclid(n_request + 1) + 1;
    let nr = (n_avail as f64 / stride as f64).ceil() as i64;
    let n_request = nr.min(n_request);
    let decades: Vec<i64> = if n_request == 0 {
        stride = emax + 1 - (emin - 1);
        vec![emin - 1, emax + 1]
    } else if n_request == 1 {
        let mid = f64::midpoint(efmin, efmax).round_ties_even() as i64;
        stride = (mid - (emin - 1)).max(emax + 1 - mid);
        vec![mid - stride, mid, mid + stride]
    } else {
        stride = (n_avail - 1).div_euclid(n_request - 1);
        if (stride as f64) < n_avail as f64 / n_request as f64 {
            stride = n_avail.div_euclid(n_request);
        }
        let olo = (n_avail - stride * n_request).max(0);
        let ohi = (n_avail - stride * (n_request - 1)).min(stride);
        let mut offset = (-emin).rem_euclid(stride);
        if !(olo <= offset && offset < ohi) {
            offset = olo;
        }
        (0..)
            .map(|i| emin + offset - stride + i * stride)
            .take_while(|d| *d < emax + stride + 1)
            .inspect(|_| rsympy_num::limit::tick())
            .collect()
    };
    if !minor {
        return decades.iter().map(|d| ten(*d as f64)).collect();
    }
    let ticks: Vec<f64> = if stride == 1 || n_avail <= 1 {
        (emin - 1..=emax)
            .flat_map(|d| (2..10).map(move |s| f64::from(s) * ten(d as f64)))
            .collect()
    } else {
        vec![]
    };
    let inside = ticks.iter().filter(|t| vmin <= **t && **t <= vmax).count();
    if stride == 1 && decades.len() as i64 - 2 + inside as i64 <= 1 {
        return MaxN {
            nbins: 9,
            steps: AUTO_STEPS,
            min_n_ticks: 2,
            three_d: false,
        }
        .tick_values(vmin, vmax);
    }
    ticks
}

fn close_to_int(x: f64) -> bool {
    let r = x.round_ties_even();
    (x - r).abs() <= 1e-9 * x.abs().max(r.abs())
}

/// `LogFormatterSciNotation(10)`: what the ticks say, as formulas.
pub fn log_labels(locs: &[f64], view: (f64, f64)) -> Vec<String> {
    let (vmin, vmax) = (view.0.min(view.1), view.0.max(view.1));
    // which multiples of a power of ten have a label
    let shown: Vec<f64> = if vmin <= 0.0 {
        vec![1.0]
    } else {
        // (`math.log(x, 10)`)
        let log = |x: f64| x.ln() / 10f64.ln();
        let (lmin, lmax) = (log(vmin), log(vmax));
        let ticks = lmax.floor() - lmin.next_down().floor();
        if ticks > 1.0 {
            vec![1.0]
        } else if (lmax - lmin).abs() > 0.4 {
            // geomspace(1, 10, 6), rounded
            (0..6)
                .map(|i| ten(f64::from(i) / 5.0).round_ties_even())
                .collect()
        } else {
            (1..=10).map(f64::from).collect()
        }
    };
    let label = |x: &f64| {
        let x = x.abs();
        if x == 0.0 {
            return r"$\mathdefault{0}$".to_string();
        }
        let fx = x.ln() / 10f64.ln();
        let decade = close_to_int(fx);
        let exponent = if decade {
            fx.round_ties_even()
        } else {
            fx.floor()
        };
        let coeff = ten(fx - exponent).round_ties_even();
        if !shown.contains(&coeff) {
            return String::new();
        }
        if decade {
            return format!(r"$\mathdefault{{10^{{{exponent:.0}}}}}$");
        }
        let c = ten(fx - exponent);
        let c = if close_to_int(c) {
            c.round_ties_even()
        } else {
            c
        };
        format!(
            r"$\mathdefault{{{}\times10^{{{exponent:.0}}}}}$",
            general(c, 6)
        )
    };
    locs.iter().map(label).collect()
}
