//! The outlines of the DejaVu fonts (and of some symbols of the STIX fonts),
//! scaled as FreeType does it without hinting, and the layout of plain text.

use std::collections::HashMap;
use std::sync::OnceLock;

use crate::geom::{Code, Path, Point};

/// (compressed with zlib)
static DATA: &[u8] = include_bytes!("fonts.bin");

pub(crate) struct Glyph {
    /// In units of the font.
    pub advance: i64,
    ends: Vec<usize>,
    points: Vec<(i64, i64, bool)>,
}

pub(crate) struct Font {
    pub name: String,
    units: i64,
    ascender: i64,
    descender: i64,
    line_gap: i64,
    glyphs: HashMap<u32, Glyph>,
    kern: HashMap<(u32, u32), i64>,
}

/// What a glyph measures, in pixels.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Metrics {
    pub advance: f64,
    pub xmin: f64,
    pub xmax: f64,
    pub ymin: f64,
    pub ymax: f64,
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take<const N: usize>(&mut self) -> [u8; N] {
        let (head, rest) = self.0.split_first_chunk().expect("enough data");
        self.0 = rest;
        *head
    }

    fn u16(&mut self) -> usize {
        usize::from(u16::from_le_bytes(self.take()))
    }

    fn i16(&mut self) -> i64 {
        i64::from(i16::from_le_bytes(self.take()))
    }

    fn u32(&mut self) -> u32 {
        u32::from_le_bytes(self.take())
    }

    fn u8(&mut self) -> usize {
        usize::from(self.take::<1>()[0])
    }

    fn slice(&mut self, n: usize) -> &'a [u8] {
        let (head, rest) = self.0.split_at(n);
        self.0 = rest;
        head
    }
}

fn load() -> Vec<Font> {
    let data = miniz_oxide::inflate::decompress_to_vec_zlib(DATA).expect("the fonts");
    let mut r = Reader(&data);
    (0..r.u8())
        .map(|_| {
            let n = r.u8();
            let name = String::from_utf8(r.slice(n).to_vec()).expect("a name");
            let units = r.u16() as i64;
            let [ascender, descender, line_gap, _underline] = [0; 4].map(|_| r.i16());
            let glyphs = (0..r.u16())
                .map(|_| {
                    let c = r.u32();
                    let advance = r.u16() as i64;
                    let (n, contours) = (r.u16(), r.u8());
                    let ends = (0..contours).map(|_| r.u16()).collect();
                    let xy: Vec<(i64, i64)> = (0..n).map(|_| (r.i16(), r.i16())).collect();
                    let bits = r.slice(n.div_ceil(8));
                    let points = xy
                        .into_iter()
                        .enumerate()
                        .map(|(i, (x, y))| (x, y, bits[i / 8] >> (i % 8) & 1 == 1))
                        .collect();
                    let glyph = Glyph {
                        advance,
                        ends,
                        points,
                    };
                    (c, glyph)
                })
                .collect();
            let kern = (0..r.u32())
                .map(|_| ((r.u16() as u32, r.u16() as u32), r.i16()))
                .collect();
            Font {
                name,
                units,
                ascender,
                descender,
                line_gap,
                glyphs,
                kern,
            }
        })
        .collect()
}

/// The font of a name of `mathtext`: `rm`, `it`, `bf`, `ex`, ...
pub(crate) fn font(name: &str) -> &'static Font {
    static FONTS: OnceLock<Vec<Font>> = OnceLock::new();
    let all = FONTS.get_or_init(load);
    all.iter().find(|f| f.name == name).unwrap_or(&all[0])
}

/// `FT_MulFix`.
fn mul_fix(a: i64, scale: i64) -> i64 {
    let p = a * scale;
    (p + 0x8000 - i64::from(p < 0)) >> 16
}

impl Font {
    pub fn has(&self, c: u32) -> bool {
        self.glyphs.contains_key(&c)
    }

    /// The scale of FreeType, for a size in pixels.
    fn scale(&self, size: f64) -> i64 {
        let size = (size * 64.0) as i64;
        ((size << 16) + self.units / 2) / self.units
    }

    /// (a character that is not in the font has the box of U+FFFD)
    fn glyph(&self, c: u32) -> &Glyph {
        let there = self.glyphs.get(&c);
        there.unwrap_or_else(|| &font("rm").glyphs[&0xFFFD])
    }

    /// The points in 1/64 pixel.
    fn scaled(&self, g: &Glyph, size: f64) -> Vec<(i64, i64, bool)> {
        let s = self.scale(size);
        (g.points.iter())
            .map(|(x, y, on)| (mul_fix(*x, s), mul_fix(*y, s), *on))
            .collect()
    }

    pub fn metrics(&self, c: u32, size: f64) -> Metrics {
        let g = self.glyph(c);
        let points = self.scaled(g, size);
        let ends = |f: fn(&(i64, i64, bool)) -> i64| {
            let least = points.iter().map(f).min().unwrap_or(0);
            let most = points.iter().map(f).max().unwrap_or(0);
            (least as f64 / 64.0, most as f64 / 64.0)
        };
        let (xmin, xmax) = ends(|p| p.0);
        let (ymin, ymax) = ends(|p| p.1);
        // linearHoriAdvance, 16.16
        let advance = (g.advance * self.scale(size) + 32) / 64;
        Metrics {
            advance: advance as f64 / 65536.0,
            xmin,
            xmax,
            ymin,
            ymax,
        }
    }

    /// The kerning of two characters, in 1/64 pixel.
    pub fn kerning(&self, a: u32, b: u32, size: f64) -> i64 {
        let k = self.kern.get(&(a, b)).copied().unwrap_or(0);
        // (HarfBuzz rounds halves up)
        (k * self.scale(size) + 0x8000) >> 16
    }

    /// `get_kerning(a, b, Kerning.DEFAULT)`, in pixels: whole ones.
    pub fn fitted_kerning(&self, a: u32, b: u32, size: f64) -> f64 {
        let k = self.kern.get(&(a, b)).copied().unwrap_or(0);
        let mut x = mul_fix(k, self.scale(size));
        let ppem = size.round_ties_even() as i64;
        if ppem < 25 {
            x = (x * ppem + 12 * x.signum()) / 25;
        }
        ((x + 32) >> 6) as f64
    }

    pub fn outline(&self, c: u32, size: f64) -> Path {
        let g = self.glyph(c);
        let points = self.scaled(g, size);
        let mut path = Path::default();
        let mut start = 0;
        for &end in &g.ends {
            contour(&points[start..=end], &mut path);
            start = end + 1;
        }
        path
    }

    /// The least ascent and descent of a line and the gap between lines, in
    /// pixels.
    pub fn line(&self, size: f64) -> (f64, f64, f64) {
        let scale = 1.0 / self.units as f64 * size;
        (
            self.ascender as f64 * scale,
            -self.descender as f64 * scale,
            self.line_gap as f64 * scale,
        )
    }
}

/// `FT_Outline_Decompose` of one contour.
fn contour(p: &[(i64, i64, bool)], out: &mut Path) {
    let at = |x: i64, y: i64| -> Point { [x as f64 / 64.0, y as f64 / 64.0] };
    let half = |a: (i64, i64, bool), b: (i64, i64, bool)| ((a.0 + b.0) / 2, (a.1 + b.1) / 2, true);
    let Some(&first) = p.first() else { return };
    let last = p[p.len() - 1];
    let (start, rest) = if first.2 {
        (first, &p[1..])
    } else if last.2 {
        (last, &p[..p.len() - 1])
    } else {
        (half(first, last), p)
    };
    out.push(Code::Move, at(start.0, start.1));
    let mut control: Option<(i64, i64, bool)> = None;
    for &q in rest {
        match (control, q.2) {
            (None, true) => out.push(Code::Line, at(q.0, q.1)),
            (None, false) => control = Some(q),
            (Some(c), true) => {
                out.push(Code::Curve3, at(c.0, c.1));
                out.push(Code::Curve3, at(q.0, q.1));
                control = None;
            }
            (Some(c), false) => {
                let m = half(c, q);
                out.push(Code::Curve3, at(c.0, c.1));
                out.push(Code::Curve3, at(m.0, m.1));
                control = Some(q);
            }
        }
    }
    if let Some(c) = control {
        out.push(Code::Curve3, at(c.0, c.1));
        out.push(Code::Curve3, at(start.0, start.1));
    } else {
        out.push(Code::Line, at(start.0, start.1));
    }
    out.push(Code::Close, [0.0, 0.0]);
}

/// A character at its place on the line, in pixels.
pub(crate) struct Placed {
    pub c: u32,
    pub x: f64,
}

/// The characters of a line of text: ligatures, kerning.
pub(crate) fn layout(f: &Font, text: &str, size: f64) -> Vec<Placed> {
    let mut text = text.to_string();
    for (from, to) in [
        ("ffi", "\u{fb03}"),
        ("ffl", "\u{fb04}"),
        ("ff", "\u{fb00}"),
        ("fi", "\u{fb01}"),
        ("fl", "\u{fb02}"),
    ] {
        if f.has(to.chars().next().expect("a letter") as u32) {
            text = text.replace(from, to);
        }
    }
    let scale = f.scale(size);
    let mut x = 0i64;
    let mut before = None;
    text.chars()
        .map(|c| {
            rsympy_num::limit::tick();
            let c = c as u32;
            if let Some(b) = before {
                x += f.kerning(b, c, size);
            }
            before = Some(c);
            let placed = Placed {
                c,
                x: x as f64 / 64.0,
            };
            x += mul_fix(f.glyph(c).advance, scale);
            placed
        })
        .collect()
}

/// `get_text_width_height_descent` of plain text.
pub(crate) fn measure(f: &Font, text: &str, size: f64) -> (f64, f64, f64) {
    let placed = layout(f, text, size);
    let Some(last) = placed.last() else {
        return (0.0, 0.0, 0.0);
    };
    let advance = mul_fix(f.glyph(last.c).advance, f.scale(size));
    let (mut low, mut high) = (f64::MAX, f64::MIN);
    for p in &placed {
        let m = f.metrics(p.c, size);
        low = low.min(m.ymin);
        high = high.max(m.ymax);
    }
    (last.x + advance as f64 / 64.0, high - low, -low)
}
