//! Colours (`matplotlib.colors`).

use crate::generated::{JET, NAMED, VIRIDIS};

/// Red, green, blue, opacity: 0 to 1.
pub type Rgba = [f64; 4];

pub const NONE: Rgba = [0.0; 4];
pub const BLACK: Rgba = [0.0, 0.0, 0.0, 1.0];
pub const WHITE: Rgba = [1.0; 4];

/// The colours that lines take in turn (`C0`, `C1`, ...).
pub(crate) const CYCLE: [&str; 10] = [
    "#1f77b4", "#ff7f0e", "#2ca02c", "#d62728", "#9467bd", "#8c564b", "#e377c2", "#7f7f7f",
    "#bcbd22", "#17becf",
];

/// `to_rgba(name)`; `None` where that is no colour.
pub fn parse(name: &str) -> Option<Rgba> {
    if name.eq_ignore_ascii_case("none") {
        return Some(NONE);
    }
    if let Some(n) = name.strip_prefix('C')
        && !n.is_empty()
        && n.bytes().all(|b| b.is_ascii_digit())
    {
        return parse(CYCLE[n.parse::<usize>().ok()? % 10]);
    }
    let hex = |v: u32| [16, 8, 0].map(|s| f64::from((v >> s) & 0xff) / 255.0);
    let short = |c| {
        Some(match c {
            "b" => [0.0, 0.0, 1.0],
            "g" => [0.0, 0.5, 0.0],
            "r" => [1.0, 0.0, 0.0],
            "c" => [0.0, 0.75, 0.75],
            "m" => [0.75, 0.0, 0.75],
            "y" => [0.75, 0.75, 0.0],
            "k" => [0.0; 3],
            "w" => [1.0; 3],
            _ => return None,
        })
    };
    let named = |n: &str| {
        let i = NAMED.binary_search_by_key(&n, |(k, _)| k).ok()?;
        Some(hex(NAMED[i].1))
    };
    if let Some([r, g, b]) = short(name)
        .or_else(|| named(name))
        .or_else(|| named(&name.to_lowercase()))
    {
        return Some([r, g, b, 1.0]);
    }
    if let Some(h) = name.strip_prefix('#') {
        let digits: Option<Vec<u32>> = h.chars().map(|c| c.to_digit(16)).collect();
        let digits = match digits? {
            d if matches!(d.len(), 3 | 4) => d.iter().flat_map(|x| [*x, *x]).collect(),
            d if matches!(d.len(), 6 | 8) => d,
            _ => return None,
        };
        let mut out = BLACK;
        for (o, pair) in out.iter_mut().zip(digits.chunks(2)) {
            *o = f64::from(pair[0] * 16 + pair[1]) / 255.0;
        }
        return Some(out);
    }
    // a grey level
    let level: f64 = name.trim().parse().ok()?;
    let plain = !name.contains(['i', 'n', 'I', 'N']);
    (plain && (0.0..=1.0).contains(&level)).then_some([level, level, level, 1.0])
}

/// `to_rgba(c, alpha)`: the opacity of `none` stays 0.
pub(crate) fn with_alpha(c: Rgba, alpha: Option<f64>) -> Rgba {
    match alpha {
        Some(a) if c != NONE => [c[0], c[1], c[2], a],
        _ => c,
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum Colormap {
    Viridis,
    Jet,
    /// `ListedColormap`.
    Listed(Vec<Rgba>),
}

impl Colormap {
    /// It has one colour only (`monochrome`).
    pub fn is_plain(&self) -> bool {
        matches!(self, Colormap::Listed(v) if v.iter().all(|c| *c == v[0]))
    }

    /// The colour of a number from 0 to 1.
    pub fn at(&self, x: f64) -> Rgba {
        if x.is_nan() {
            return NONE;
        }
        let n = match self {
            Colormap::Listed(v) => v.len(),
            _ => 256,
        };
        let x = x * n as f64;
        let i = if x == n as f64 {
            n - 1
        } else {
            (x.max(0.0) as usize).min(n - 1)
        };
        let rgb = match self {
            Colormap::Viridis => VIRIDIS[i],
            Colormap::Jet => JET[i],
            Colormap::Listed(v) => return v[i],
        };
        [rgb[0], rgb[1], rgb[2], 1.0]
    }

    /// The colour of a number between two others, which are the ends.
    pub fn between(&self, x: f64, vmin: f64, vmax: f64) -> Rgba {
        if vmin == vmax {
            return self.at(if x.is_nan() { x } else { 0.0 });
        }
        self.at((x - vmin) / (vmax - vmin))
    }
}
