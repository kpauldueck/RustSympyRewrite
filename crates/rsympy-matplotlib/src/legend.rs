//! `matplotlib.legend`: one column, where it covers least.

use crate::artist::{Line, Patch, Shape, Sort};
use crate::axes::{Artist, Axes, Page};
use crate::color::{NONE, Rgba, parse};
use crate::draw::{Cap, Join, Op, Stroke};
use crate::geom::{Bbox, Code, Path, Piece, Point};
use crate::text::{Text, measure};

/// What stands before a label.
#[derive(Clone, Debug)]
pub enum Sample {
    Line(Box<Line>),
    Box(Box<Patch>),
}

#[derive(Clone, Debug)]
pub struct Legend {
    pub entries: Vec<(Sample, String)>,
    /// 0: where it covers least; else as `Legend.codes`.
    pub loc: usize,
    pub visible: bool,
    pub size: f64,
}

/// `Legend.codes`.
pub fn location(name: &str) -> Option<usize> {
    const NAMES: [&str; 11] = [
        "best",
        "upper right",
        "upper left",
        "lower left",
        "lower right",
        "right",
        "center left",
        "center right",
        "lower center",
        "upper center",
        "center",
    ];
    NAMES.iter().position(|n| *n == name)
}

impl Legend {
    /// `_get_legend_handles_labels`: what has a label without `_` before it.
    pub fn of(axes: &Axes) -> Legend {
        let mut entries = vec![];
        let mut add = |label: &str, sample: Sample| {
            if !label.is_empty() && !label.starts_with('_') {
                entries.push((sample, label.to_string()));
            }
        };
        for a in &axes.children {
            match a {
                Artist::Line(l) => {
                    let l = l.borrow();
                    add(&l.label, Sample::Line(Box::new(l.clone())));
                }
                Artist::Patch(p) => {
                    let p = p.borrow();
                    add(&p.label, Sample::Box(Box::new(p.clone())));
                }
                Artist::Collection(c) => {
                    let c = c.borrow();
                    let (faces, edges) = c.colors();
                    if c.sort == Sort::Lines {
                        let line = Line {
                            color: *edges.first().unwrap_or(&c.edges[0]),
                            width: c.widths[0],
                            style: c.styles[0].clone(),
                            ..Line::new(vec![], vec![])
                        };
                        add(&c.label, Sample::Line(Box::new(line)));
                    } else if c.sort == Sort::Polygons {
                        let first = |v: &[Rgba]| v.first().copied().unwrap_or(NONE);
                        let patch = Patch {
                            face: first(&faces),
                            edge: Some(first(&edges)),
                            width: c.widths[0],
                            ..Patch::new(Shape::Rectangle, Path::default())
                        };
                        add(&c.label, Sample::Box(Box::new(patch)));
                    }
                }
                Artist::Text(_) => {}
            }
        }
        Legend {
            entries,
            loc: 0,
            visible: true,
            size: 10.0,
        }
    }

    /// The boxes of the rows: `(y of the baseline, text)`, the width, the
    /// height and how far the lowest is below the first baseline.
    fn rows(&self, dpi: f64) -> (Vec<(f64, Text)>, f64, f64, f64) {
        let fs = self.size * dpi / 72.0;
        let (_, lp_h, lp_d) = measure("lp", self.size, dpi, false);
        let (mut rows, mut width, mut height) = (vec![], 0f64, 0.0);
        let mut first = 0.0;
        for (i, (_, label)) in self.entries.iter().enumerate() {
            let text = Text {
                text: label.clone(),
                size: self.size,
                ..Text::default()
            };
            let layout = text.layout(dpi);
            let last = layout.lines.last().expect("a line").1[2];
            let h = layout.bbox.height();
            let mut text = text;
            let (up, down) = if layout.lines.len() > 1 {
                let down = 0.5 * h - 0.5 * (lp_h - lp_d);
                // (the baseline goes to the middle of the lines)
                text.offset[1] = last - down;
                (h - down, down)
            } else {
                ((lp_h - lp_d).max(h - last), last)
            };
            let (up, down) = (up.max(0.7 * fs), down.max(0.0));
            if i > 0 {
                height += 0.5 * fs;
            }
            // (measured from the top; turned round below)
            if i == 0 {
                first = up;
            }
            rows.push((height + up, text));
            height += up + down;
            width = width.max(2.8 * fs + layout.bbox.width());
        }
        for r in &mut rows {
            r.0 = height - r.0;
        }
        (rows, width, height, height - first)
    }

    /// The box of the legend, and the left end of the first baseline.
    pub(crate) fn place(&self, axes: &Axes, page: Page) -> (Bbox, Point) {
        let fs = self.size * page.dpi / 72.0;
        let (_, w, h, _) = self.rows(page.dpi);
        let pad = 0.4 * fs;
        let (w, h) = (w + 2.0 * pad, h + 2.0 * pad);
        let b = axes.pixels_box(page);
        let gap = 0.5 * fs;
        let inside = Bbox::new(b.x0 + gap, b.y0 + gap, b.x1 - gap, b.y1 - gap);
        let corner = |loc: usize| {
            let (cx, cy) = match loc {
                1 => (1.0, 1.0),
                2 => (0.0, 1.0),
                3 => (0.0, 0.0),
                4 => (1.0, 0.0),
                5 | 7 => (1.0, 0.5),
                6 => (0.0, 0.5),
                8 => (0.5, 0.0),
                9 => (0.5, 1.0),
                _ => (0.5, 0.5),
            };
            Bbox::from_bounds(
                inside.x0 + cx * (inside.width() - w),
                inside.y0 + cy * (inside.height() - h),
                w,
                h,
            )
        };
        let place = if self.loc == 0 {
            best(axes, page, &corner)
        } else {
            corner(self.loc)
        };
        (place, [place.x0 + pad, place.y0 + pad])
    }

    pub(crate) fn draw(&self, axes: &Axes, page: Page, out: &mut Vec<Op>) {
        let dpi = page.dpi;
        let fs = self.size * dpi / 72.0;
        let (b, [x, y]) = self.place(axes, page);
        let fade = |c: &str| {
            let mut c = parse(c).expect("a colour");
            c[3] = 0.8;
            c
        };
        out.push(Op::Path {
            path: rounded(b, 0.2 * fs),
            fill: Some(fade("w")),
            stroke: Some(Stroke {
                color: fade("0.8"),
                width: dpi / 72.0,
                cap: Cap::Butt,
                join: Join::Miter,
                dash: None,
            }),
            clip: None,
            snap: Some(true),
            smooth: true,
        });
        let rows = self.rows(dpi).0;
        for ((sample, _), (up, text)) in self.entries.iter().zip(rows) {
            let base = y + up;
            match sample {
                Sample::Line(l) => {
                    let at = |k: f64| [x + k * fs, base + 0.35 * fs];
                    let line = Line {
                        visible: true,
                        clip: false,
                        ..(**l).clone()
                    };
                    line.draw(&[at(0.0), at(1.0), at(2.0)], &[at(1.0)], dpi, None, out);
                }
                Sample::Box(p) => {
                    let to = Bbox::from_bounds(x, base, 2.0 * fs, 0.7 * fs).transform_to();
                    let p = Patch {
                        visible: true,
                        clip: false,
                        ..(**p).clone()
                    };
                    p.draw(Path::unit_rectangle().transformed(to), dpi, None, out);
                }
            }
            text.draw([x + 2.8 * fs, base + text.offset[1]], dpi, None, out);
        }
    }
}

/// `BoxStyle.Round`.
fn rounded(b: Bbox, r: f64) -> Path {
    let (x0, y0, x1, y1) = (b.x0, b.y0, b.x1, b.y1);
    let mut p = Path::default();
    p.push(Code::Move, [x0 + r, y0]);
    p.push(Code::Line, [x1 - r, y0]);
    p.push(Code::Curve3, [x1, y0]);
    p.push(Code::Curve3, [x1, y0 + r]);
    p.push(Code::Line, [x1, y1 - r]);
    p.push(Code::Curve3, [x1, y1]);
    p.push(Code::Curve3, [x1 - r, y1]);
    p.push(Code::Line, [x0 + r, y1]);
    p.push(Code::Curve3, [x0, y1]);
    p.push(Code::Curve3, [x0, y1 - r]);
    p.push(Code::Line, [x0, y0 + r]);
    p.push(Code::Curve3, [x0, y0]);
    p.push(Code::Curve3, [x0 + r, y0]);
    p.push(Code::Close, [x0 + r, y0]);
    p
}

/// `_find_best_position`.
fn best(axes: &Axes, page: Page, corner: &dyn Fn(usize) -> Bbox) -> Bbox {
    let mut boxes = vec![];
    let mut lines: Vec<Path> = vec![];
    for a in &axes.children {
        match a {
            Artist::Line(l) => {
                let l = l.borrow();
                let points = l.x.iter().zip(&l.y);
                let pixels = points.map(|(x, y)| axes.pixel([*x, *y], l.place, page));
                lines.push(Path::line(pixels.collect()));
            }
            Artist::Patch(p) => {
                let p = p.borrow();
                let path = axes.patch_path(&p, page);
                if p.shape == Shape::Rectangle {
                    boxes.extend(path.extents());
                } else {
                    lines.push(path);
                }
            }
            Artist::Collection(c) => {
                let c = c.borrow();
                if c.sort == Sort::Polygons {
                    lines.extend(axes.collection_paths(&c, page));
                }
            }
            Artist::Text(t) => boxes.push(axes.text_extent(&t.borrow(), page)),
        }
    }
    let mut found: Option<(usize, Bbox)> = None;
    for loc in 1..=10 {
        let b = corner(loc);
        let inside = |p: &&Point| b.x0 < p[0] && p[0] < b.x1 && b.y0 < p[1] && p[1] < b.y1;
        let bad = lines
            .iter()
            .map(|l| l.points.iter().filter(inside).count() + usize::from(crosses(l, &b)))
            .sum::<usize>()
            + boxes.iter().filter(|o| overlaps(o, &b)).count();
        if found.as_ref().is_none_or(|f| bad < f.0) {
            found = Some((bad, b));
        }
        if bad == 0 {
            break;
        }
    }
    found.expect("a place").1
}

fn overlaps(a: &Bbox, b: &Bbox) -> bool {
    a.x0.min(a.x1) < b.x1 && b.x0 < a.x0.max(a.x1) && a.y0.min(a.y1) < b.y1 && b.y0 < a.y0.max(a.y1)
}

/// `path.intersects_bbox(b, filled=False)`.
fn crosses(path: &Path, b: &Bbox) -> bool {
    let (cx, cy) = (f64::midpoint(b.x0, b.x1), f64::midpoint(b.y0, b.y1));
    let (w, h) = (b.width(), b.height());
    let segment = |p: Point, q: Point| {
        let ([x1, y1], [x2, y2]) = (p, q);
        (x1 + x2 - 2.0 * cx).abs() < (x1 - x2).abs() + w
            && (y1 + y2 - 2.0 * cy).abs() < (y1 - y2).abs() + h
            && 2.0 * ((x1 - cx) * (y1 - y2) - (y1 - cy) * (x1 - x2)).abs()
                < w * (y1 - y2).abs() + h * (x1 - x2).abs()
    };
    let lines = path.flattened();
    lines
        .iter()
        .any(|l| l.windows(2).any(|s| segment(s[0], s[1])))
}

impl Path {
    /// The lines of the path, curves in short pieces.
    pub(crate) fn flattened(&self) -> Vec<Vec<Point>> {
        let mut out: Vec<Vec<Point>> = vec![];
        let mix = |a: Point, b: Point, t: f64| [a[0] + (b[0] - a[0]) * t, a[1] + (b[1] - a[1]) * t];
        for piece in self.pieces() {
            if let Piece::Move(p) = piece {
                out.push(vec![p]);
                continue;
            }
            let Some(line) = out.last_mut() else { continue };
            let at = *line.last().expect("a point");
            let steps = |points: &[Point]| {
                let mut long = 0.0;
                for w in points.windows(2) {
                    long += (w[1][0] - w[0][0]).hypot(w[1][1] - w[0][1]);
                }
                ((long / 2.0).sqrt().ceil() as usize * 2).clamp(4, 200)
            };
            match piece {
                Piece::Line(p) => line.push(p),
                Piece::Close => {
                    let first = line[0];
                    line.push(first);
                }
                Piece::Curve3(c, p) => {
                    let n = steps(&[at, c, p]);
                    line.extend((1..=n).map(|i| {
                        let t = i as f64 / n as f64;
                        mix(mix(at, c, t), mix(c, p, t), t)
                    }));
                }
                Piece::Curve4(c, d, p) => {
                    let n = steps(&[at, c, d, p]);
                    line.extend((1..=n).map(|i| {
                        let t = i as f64 / n as f64;
                        let (a, b, e) = (mix(at, c, t), mix(c, d, t), mix(d, p, t));
                        mix(mix(a, b, t), mix(b, e, t), t)
                    }));
                }
                Piece::Move(_) => unreachable!(),
            }
        }
        out
    }
}
