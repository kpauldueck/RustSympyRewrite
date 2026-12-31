//! Pictures made of pixels.
//!
//! Draws as Matplotlib's Agg renderer does (`_backend_agg.h`,
//! `path_converters.h`; the outlines of lines as in `agg_math_stroke.h`), but
//! letters are not fitted to the pixels.

use crate::color::Rgba;
use crate::draw::{Cap, Drawing, Join, Op, Stroke};
use crate::geom::{Affine, Bbox, Path, Point};

/// Red, green, blue and opacity of each pixel, line by line from the top.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Image {
    pub width: usize,
    pub height: usize,
    pub pixels: Vec<[u8; 4]>,
}

type Lines = Vec<Vec<Point>>;

impl Drawing {
    pub fn image(&self) -> Image {
        let (width, height) = (self.width as usize, self.height as usize);
        let text = || format!("a picture of {width} x {height} pixels");
        rsympy_num::limit::before_items(width.saturating_mul(height), 4, text);
        let mut out = Image {
            width,
            height,
            pixels: vec![[255, 255, 255, 0]; width * height],
        };
        for op in &self.ops {
            rsympy_num::limit::tick();
            match op {
                Op::Text { color, clip, .. } => {
                    let lines = down(&op.text_outline().expect("a text"), self.height);
                    out.fill(&lines, *color, *clip, true);
                }
                Op::Path {
                    path,
                    fill,
                    stroke,
                    clip,
                    snap,
                    smooth,
                } => {
                    let mut lines = down(path, self.height);
                    if snap.unwrap_or_else(|| straight(&lines)) {
                        let width = stroke.as_ref().map_or(0.0, |s| s.width);
                        snap_to_pixels(&mut lines, width);
                    }
                    if let Some(c) = fill {
                        out.fill(&lines, *c, *clip, *smooth);
                    }
                    if let Some(s) = stroke {
                        out.fill(&outlines(&lines, s), s.color, *clip, true);
                    }
                }
            }
        }
        out
    }

    /// The same as the file of a PNG picture.
    pub fn png(&self, dpi: f64) -> Vec<u8> {
        self.image().png(dpi)
    }
}

impl Op {
    /// The shapes of the letters of a text, where they stand.
    pub(crate) fn text_outline(&self) -> Option<Path> {
        let Op::Text {
            at,
            text,
            size,
            angle,
            bold,
            ..
        } = self
        else {
            return None;
        };
        let map = Affine::rotate_deg(*angle).then(Affine::translate(at[0], at[1]));
        Some(crate::text::outline(text, *size, *bold).transformed(map))
    }
}

/// The lines of a path with y downwards, without what is no number.
fn down(path: &Path, height: f64) -> Lines {
    let mut out = vec![];
    for line in path.flattened() {
        let good = |p: &Point| p[0].is_finite() && p[1].is_finite();
        for part in line.split(|p| !good(p)).filter(|p| !p.is_empty()) {
            // (far away is as good as further away)
            let end = |x: f64| x.clamp(-1e6, 1e6);
            out.push(
                part.iter()
                    .map(|p| [end(p[0]), end(height - p[1])])
                    .collect(),
            );
        }
    }
    out
}

/// All of it is horizontal or vertical (`PathSnapper::should_snap`).
fn straight(lines: &Lines) -> bool {
    if lines.iter().map(Vec::len).sum::<usize>() > 1024 {
        return false;
    }
    let mut pairs = lines.iter().flat_map(|l| l.windows(2));
    pairs.all(|w| (w[0][0] - w[1][0]).abs() < 1e-4 || (w[0][1] - w[1][1]).abs() < 1e-4)
}

fn snap_to_pixels(lines: &mut Lines, width: f64) {
    let odd = (width + 0.5).floor() as i64 % 2 != 0;
    let half = if odd { 0.5 } else { 0.0 };
    for p in lines.iter_mut().flatten() {
        *p = p.map(|x| (x + 0.5).floor() + half);
    }
}

// ---------------------------------------------------------------------------
// filling

/// How much of each pixel of a box a shape covers.
struct Cover {
    x0: usize,
    y0: usize,
    width: usize,
    /// Per pixel: what the lines in it add to it and to all to its right.
    cells: Vec<f64>,
}

impl Cover {
    /// Adds the line between two points, relative to the box.
    fn line(&mut self, a: Point, b: Point) {
        if a[1] == b[1] {
            return;
        }
        let rows = self.cells.len() / (self.width + 1);
        let (sign, a, b) = if a[1] < b[1] {
            (1.0, a, b)
        } else {
            (-1.0, b, a)
        };
        let slope = (b[0] - a[0]) / (b[1] - a[1]);
        let last = self.width as f64;
        let first_row = a[1].max(0.0) as usize;
        let mut y = a[1].max(0.0);
        for row in first_row..rows {
            let end = b[1].min((row + 1) as f64);
            if end <= y {
                break;
            }
            let at = |y: f64| a[0] + (y - a[1]) * slope;
            let (p, q) = (at(y), at(end));
            let (p, q) = if p <= q { (p, q) } else { (q, p) };
            let dy = (end - y) * sign;
            y = end;
            let cells = &mut self.cells[row * (self.width + 1)..][..=self.width];
            if q <= 0.0 {
                // left of the box: it covers all of the line
                cells[0] += dy;
                continue;
            }
            let mut add = |x: f64, next: f64, piece: f64| {
                let i = x as usize;
                let middle = f64::midpoint(x, next) - i as f64;
                cells[i] += piece * (1.0 - middle);
                cells[i + 1] += piece * middle;
            };
            if q - p < 1e-12 {
                if p >= 0.0 && p < last {
                    add(p, p, dy);
                }
                continue;
            }
            let per = dy / (q - p);
            let mut x = p.max(0.0);
            while x < q.min(last) {
                let next = q.min((x as usize + 1) as f64);
                add(x, next, per * (next - x));
                x = next;
            }
            if p < 0.0 {
                cells[0] += per * -p;
            }
        }
    }
}

impl Image {
    fn fill(&mut self, lines: &Lines, color: Rgba, clip: Option<Bbox>, smooth: bool) {
        // the pixels that can be reached
        let (mut x0, mut x1) = (0.0, self.width as f64);
        let (mut y0, mut y1) = (0.0, self.height as f64);
        if let Some(b) = clip {
            let round = |x: f64| (x + 0.5).floor();
            let h = self.height as f64;
            (x0, x1) = (f64::max(x0, round(b.x0)), f64::min(x1, round(b.x1)));
            (y0, y1) = (f64::max(y0, round(h - b.y1)), f64::min(y1, round(h - b.y0)));
        }
        let ends = |k: usize| {
            let all = lines.iter().flatten().map(|p| p[k]);
            all.fold((f64::INFINITY, f64::NEG_INFINITY), |(a, b), x| {
                (a.min(x), b.max(x))
            })
        };
        let ((a, b), (c, d)) = (ends(0), ends(1));
        (x0, x1) = (x0.max(a.floor()), x1.min(b.ceil()));
        (y0, y1) = (y0.max(c.floor()), y1.min(d.ceil()));
        if x1 <= x0 || y1 <= y0 {
            return;
        }
        let (width, height) = ((x1 - x0) as usize, (y1 - y0) as usize);
        rsympy_num::limit::before_items((width + 1).saturating_mul(height), 8, String::new);
        let mut cover = Cover {
            x0: x0 as usize,
            y0: y0 as usize,
            width,
            cells: vec![0.0; (width + 1) * height],
        };
        for line in lines {
            let to = |p: Point| [p[0] - x0, p[1] - y0];
            for w in line.windows(2) {
                rsympy_num::limit::tick();
                cover.line(to(w[0]), to(w[1]));
            }
            cover.line(to(line[line.len() - 1]), to(line[0]));
        }
        for (j, cells) in cover.cells.chunks(width + 1).enumerate() {
            let mut sum = 0.0;
            for (i, c) in cells[..width].iter().enumerate() {
                sum += c;
                let mut part = f64::min(f64::abs(sum), 1.0);
                if !smooth {
                    part = f64::from(part >= 0.5);
                }
                if part > 1e-3 {
                    let at = (cover.y0 + j) * self.width + cover.x0 + i;
                    blend(&mut self.pixels[at], color, part);
                }
            }
        }
    }
}

/// Puts a colour over a pixel (`fixed_blender_rgba_plain`).
fn blend(pixel: &mut [u8; 4], color: Rgba, part: f64) {
    let byte = |x: f64| (x * 255.0 + 0.5) as u32;
    let alpha = byte(color[3]) * byte(part);
    let alpha = (alpha + 127) / 255;
    if alpha == 0 {
        return;
    }
    let below = u32::from(pixel[3]);
    let all = alpha + below - (alpha * below + 127) / 255;
    for k in 0..3 {
        let old = f64::from(pixel[k]) * f64::from(below) / 255.0;
        let new = f64::from(byte(color[k]));
        let a = f64::from(alpha) / 255.0;
        let mixed = (old + (new - old) * a) * 255.0 / f64::from(all);
        pixel[k] = (mixed + 0.5) as u8;
    }
    pixel[3] = all as u8;
}

// ---------------------------------------------------------------------------
// lines

/// The outlines of lines with a width.
pub(crate) fn outlines(lines: &Lines, s: &Stroke) -> Lines {
    let mut out = vec![];
    for line in lines {
        let mut line: Vec<Point> = line.clone();
        let closed = line.len() > 2 && line[0] == line[line.len() - 1];
        line.dedup_by(|a, b| (a[0] - b[0]).hypot(a[1] - b[1]) < 1e-9);
        if line.len() < 2 {
            if closed || s.cap == Cap::Butt {
                continue;
            }
            // (a point: only its ends are there)
            let p = line[0];
            line = vec![p, [p[0] + 1e-6, p[1]]];
        }
        match &s.dash {
            Some((offset, dashes)) if dashes.iter().sum::<f64>() > 0.0 => {
                for part in dashed(&line, *offset, dashes) {
                    outline(&part, false, s, &mut out);
                }
            }
            _ => outline(&line, closed, s, &mut out),
        }
    }
    out
}

/// The parts of a line that dashes leave.
fn dashed(line: &[Point], offset: f64, dashes: &[f64]) -> Lines {
    let mut dashes = dashes.to_vec();
    if dashes.len() % 2 == 1 {
        dashes.extend(dashes.clone());
    }
    let all: f64 = dashes.iter().sum();
    let mut left = offset.rem_euclid(all);
    let mut k = 0;
    while left >= dashes[k] {
        rsympy_num::limit::tick();
        left -= dashes[k];
        k = (k + 1) % dashes.len();
    }
    let mut rest = dashes[k] - left;
    let mut out: Lines = vec![];
    let mut now = vec![line[0]];
    for w in line.windows(2) {
        let long = (w[1][0] - w[0][0]).hypot(w[1][1] - w[0][1]);
        let mut at = 0.0;
        while long - at > rest {
            rsympy_num::limit::tick();
            at += rest;
            let t = at / long;
            let p = [
                w[0][0] + (w[1][0] - w[0][0]) * t,
                w[0][1] + (w[1][1] - w[0][1]) * t,
            ];
            now.push(p);
            if k % 2 == 0 {
                out.push(std::mem::take(&mut now));
            }
            now = vec![p];
            k = (k + 1) % dashes.len();
            rest = dashes[k];
        }
        rest -= long - at;
        now.push(w[1]);
    }
    if k % 2 == 0 {
        out.push(now);
    }
    for line in &mut out {
        line.dedup_by(|a, b| (a[0] - b[0]).hypot(a[1] - b[1]) < 1e-9);
    }
    out.retain(|l| l.len() > 1);
    out
}

struct Side<'a> {
    /// Half of the width.
    half: f64,
    join: Join,
    out: &'a mut Vec<Point>,
}

fn outline(line: &[Point], closed: bool, s: &Stroke, out: &mut Lines) {
    let half = s.width / 2.0;
    let line = if closed {
        &line[..line.len() - 1]
    } else {
        line
    };
    let back: Vec<Point> = line.iter().rev().copied().collect();
    let n = line.len();
    if closed && n > 2 {
        for l in [line, &back] {
            let mut ring = vec![];
            let mut side = Side {
                half,
                join: s.join,
                out: &mut ring,
            };
            for i in 0..n {
                side.corner(l[(i + n - 1) % n], l[i], l[(i + 1) % n]);
            }
            out.push(ring);
        }
        return;
    }
    let mut ring = vec![];
    for l in [line, &back] {
        let mut side = Side {
            half,
            join: s.join,
            out: &mut ring,
        };
        side.start(l[0], l[1], s.cap);
        for w in l.windows(3) {
            side.corner(w[0], w[1], w[2]);
        }
    }
    out.push(ring);
}

fn cross(a: Point, b: Point, p: Point) -> f64 {
    (p[0] - b[0]) * (b[1] - a[1]) - (p[1] - b[1]) * (b[0] - a[0])
}

/// Where two lines meet.
fn meet(a: Point, b: Point, c: Point, d: Point) -> Option<Point> {
    let num = (a[1] - c[1]) * (d[0] - c[0]) - (a[0] - c[0]) * (d[1] - c[1]);
    let den = (b[0] - a[0]) * (d[1] - c[1]) - (b[1] - a[1]) * (d[0] - c[0]);
    if den.abs() < 1e-30 {
        return None;
    }
    let t = num / den;
    Some([a[0] + t * (b[0] - a[0]), a[1] + t * (b[1] - a[1])])
}

impl Side<'_> {
    /// From `a` to `b`: the step to the side, and the length.
    fn step(&self, a: Point, b: Point) -> (Point, f64) {
        let (x, y) = (b[0] - a[0], b[1] - a[1]);
        let long = x.hypot(y);
        ([self.half * y / long, -self.half * x / long], long)
    }

    /// The end of a line at `a`, before it goes to `b`.
    fn start(&mut self, a: Point, b: Point, cap: Cap) {
        let ([x, y], _) = self.step(a, b);
        if cap == Cap::Round {
            self.arc(a, [-x, -y], [x, y]);
            return;
        }
        // (backwards along the line)
        let [bx, by] = if cap == Cap::Projecting {
            [y, -x]
        } else {
            [0.0, 0.0]
        };
        self.out.push([a[0] - x + bx, a[1] - y + by]);
        self.out.push([a[0] + x + bx, a[1] + y + by]);
    }

    /// Around `p`, from one step to the side to another.
    fn arc(&mut self, p: Point, from: Point, to: Point) {
        let a = from[1].atan2(from[0]);
        let mut b = to[1].atan2(to[0]);
        if b < a {
            b += std::f64::consts::TAU;
        }
        let each = (self.half / (self.half + 0.125)).acos() * 2.0;
        let n = ((b - a) / each) as usize;
        self.out.push([p[0] + from[0], p[1] + from[1]]);
        for i in 1..=n {
            let t = a + (b - a) * i as f64 / (n + 1) as f64;
            self.out
                .push([p[0] + t.cos() * self.half, p[1] + t.sin() * self.half]);
        }
        self.out.push([p[0] + to[0], p[1] + to[1]]);
    }

    /// Past `b`, on the way from `a` to `c`.
    fn corner(&mut self, a: Point, b: Point, c: Point) {
        let ((d1, long1), (d2, long2)) = (self.step(a, b), self.step(b, c));
        let turn = cross(a, b, c);
        let side = |p: Point, d: Point| [p[0] + d[0], p[1] + d[1]];
        let both = |s: &mut Self| s.out.extend([side(b, d1), side(b, d2)]);
        let met = meet(side(a, d1), side(b, d1), side(b, d2), side(c, d2));
        let straight = || {
            let p = side(b, d1);
            (cross(a, b, p) < 0.0) == (cross(b, c, p) < 0.0)
        };
        let far = |p: Point| (p[0] - b[0]).hypot(p[1] - b[1]);
        if turn > 0.0 {
            // the inner side of the corner
            let limit = (long1.min(long2) / self.half).max(1.01) * self.half;
            match met {
                Some(p) if far(p) <= limit => self.out.push(p),
                None if straight() => self.out.push(side(b, d1)),
                _ => both(self),
            }
            return;
        }
        if self.join != Join::Miter {
            let middle = [f64::midpoint(d1[0], d2[0]), f64::midpoint(d1[1], d2[1])];
            if self.half - middle[0].hypot(middle[1]) < self.half / 1024.0 {
                self.out.push(met.unwrap_or(side(b, d1)));
                return;
            }
        }
        match self.join {
            Join::Miter => match met {
                Some(p) if far(p) <= 4.0 * self.half => self.out.push(p),
                None if straight() => self.out.push(side(b, d1)),
                _ => both(self),
            },
            Join::Round => self.arc(b, d1, d2),
            Join::Bevel => both(self),
        }
    }
}
