//! Labels (`matplotlib.text.Text`): their size and where they stand.

use crate::color::{BLACK, Rgba};
use crate::draw::Op;
use crate::font::{self, Font};
use crate::geom::{Affine, Bbox, Path, Point};
use crate::mathtext;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HAlign {
    Left,
    Center,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VAlign {
    Bottom,
    Top,
    Center,
    Baseline,
    CenterBaseline,
}

/// What the coordinates of something are.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Data,
    Axes,
    /// x of the data, y of the axes; and the other way round.
    XData,
    YData,
    Pixels,
    /// x of the axes, y in pixels; and the other way round.
    XAxes,
    YAxes,
    /// Parts of the whole figure.
    Figure,
}

#[derive(Clone, Debug)]
pub struct Text {
    pub text: String,
    pub at: Point,
    pub place: Place,
    /// Moved by that much, in points.
    pub offset: Point,
    /// In points.
    pub size: f64,
    pub angle: f64,
    /// `rotation_mode="anchor"`.
    pub anchor: bool,
    pub ha: HAlign,
    pub va: VAlign,
    pub color: Rgba,
    pub bold: bool,
    pub visible: bool,
    pub clip: bool,
    pub zorder: f64,
    /// The box behind the text: fill, edge, width of the edge, padding.
    pub frame: Option<Frame>,
    /// Only drawn where this point of the data is inside of the axes.
    pub only_with: Option<Point>,
}

/// `bbox=dict(...)` of a text: a square box.
#[derive(Clone, Debug)]
pub struct Frame {
    pub fill: Option<Rgba>,
    pub edge: Option<Rgba>,
    pub width: f64,
    /// In parts of the size of the text.
    pub pad: f64,
}

impl Default for Text {
    fn default() -> Text {
        Text {
            text: String::new(),
            at: [0.0, 0.0],
            place: Place::Data,
            offset: [0.0, 0.0],
            size: 10.0,
            angle: 0.0,
            anchor: false,
            ha: HAlign::Left,
            va: VAlign::Baseline,
            color: BLACK,
            bold: false,
            visible: true,
            clip: false,
            zorder: 3.0,
            frame: None,
            only_with: None,
        }
    }
}

/// `cbook.is_math_text`: an even number of dollar signs, not none.
pub fn is_math(s: &str) -> bool {
    let n = s.matches('$').count() - s.matches(r"\$").count();
    n > 0 && n.is_multiple_of(2)
}

/// The size in pixels that FreeType makes of one in points.
pub(crate) fn pixels(points: f64, dpi: f64) -> f64 {
    let size = (points * 64.0).trunc();
    ((size * dpi + 36.0) / 72.0).floor() / 64.0
}

fn face(bold: bool) -> &'static Font {
    font::font(if bold { "bf" } else { "rm" })
}

/// Width, height and descent of a line.
pub(crate) fn measure(line: &str, size: f64, dpi: f64, bold: bool) -> (f64, f64, f64) {
    if is_math(line) {
        let m = mathtext::parse(line, size, dpi).unwrap_or_default();
        return (m.width, m.height, m.descent);
    }
    let line = line.replace(r"\$", "$");
    font::measure(face(bold), &line, pixels(size, dpi))
}

/// The outline of a line of text from the left end of its baseline, for a
/// size in pixels.
pub fn outline(line: &str, size: f64, bold: bool) -> Path {
    if is_math(line) {
        return mathtext::parse(line, size, 72.0)
            .unwrap_or_default()
            .outline();
    }
    let f = face(bold);
    let mut out = Path::default();
    for p in font::layout(f, line, size) {
        rsympy_num::limit::tick();
        out.extend(
            &f.outline(p.c, size)
                .transformed(Affine::translate(p.x, 0.0)),
        );
    }
    out
}

/// `_get_layout`.
pub(crate) struct Layout {
    pub bbox: Bbox,
    /// Each line, its width, ascent and descent, and where it begins.
    pub lines: Vec<(String, [f64; 3], Point)>,
    corner: Point,
    size: Point,
}

impl Text {
    pub(crate) fn layout(&self, dpi: f64) -> Layout {
        let turn = Affine::rotate_deg(self.angle);
        let rotate = |x: f64, y: f64| {
            if self.angle == 0.0 {
                [x, y]
            } else {
                turn.apply([x, y])
            }
        };
        let texts: Vec<&str> = self.text.split('\n').collect();
        let (ascent, descent, gap) = face(self.bold).line(self.size * dpi / 72.0);
        let gap = if texts.len() == 1 { 0.0 } else { gap };
        let mut y = 0.0;
        let mut lines = vec![];
        let mut baseline = 0.0;
        for t in &texts {
            rsympy_num::limit::tick();
            let (w, h, d) = if t.is_empty() {
                (0.0, 0.0, 0.0)
            } else {
                measure(t, self.size, dpi, self.bold)
            };
            let a = (h - d).max(ascent) + gap / 2.0;
            let d = d.max(descent) + gap / 2.0;
            baseline = a - y;
            y -= a;
            lines.push(((*t).to_string(), [w, a, d], [0.0, y]));
            y -= d;
        }
        let last = lines.last().expect("a line");
        let last_descent = last.1[2];
        let (width, low) = (
            lines.iter().map(|l| l.1[0]).fold(0f64, f64::max),
            last.2[1] - last_descent,
        );
        for l in &mut lines {
            let rest = width - l.1[0];
            l.2[0] = match self.ha {
                HAlign::Left => 0.0,
                HAlign::Center => width / 2.0 - l.1[0] / 2.0,
                HAlign::Right => rest,
            };
        }
        let corners = [
            rotate(0.0, low),
            rotate(0.0, 0.0),
            rotate(width, 0.0),
            rotate(width, low),
        ];
        let ends = |k: usize| {
            corners
                .iter()
                .fold((f64::INFINITY, f64::NEG_INFINITY), |(a, b), c| {
                    (a.min(c[k]), b.max(c[k]))
                })
        };
        let ((x0, x1), (y0, y1)) = (ends(0), ends(1));
        let offset = |x0: f64, x1: f64, y0: f64, y1: f64| {
            let x = match self.ha {
                HAlign::Left => x0,
                HAlign::Right => x1,
                HAlign::Center => f64::midpoint(x0, x1),
            };
            let y = match self.va {
                VAlign::Bottom => y0,
                VAlign::Top => y1,
                VAlign::Center => f64::midpoint(y0, y1),
                VAlign::Baseline if self.anchor => y1 - baseline,
                VAlign::Baseline => y0 + last_descent,
                VAlign::CenterBaseline if self.anchor => y1 - baseline / 2.0,
                VAlign::CenterBaseline => y0 + (y1 - y0) - baseline / 2.0,
            };
            [x, y]
        };
        let [ox, oy] = if self.anchor {
            let [x, y] = offset(0.0, width, low, 0.0);
            rotate(x, y)
        } else {
            offset(x0, x1, y0, y1)
        };
        for l in &mut lines {
            let [x, y] = rotate(l.2[0], l.2[1]);
            l.2 = [x - ox, y - oy];
        }
        Layout {
            bbox: Bbox::from_bounds(x0 - ox, y0 - oy, x1 - x0, y1 - y0),
            lines,
            corner: [corners[0][0] - ox, corners[0][1] - oy],
            size: [width, -low],
        }
    }

    /// `get_window_extent`, for a text that stands at a pixel.
    pub(crate) fn extent(&self, at: Point, dpi: f64) -> Bbox {
        if !self.visible {
            return Bbox::UNIT;
        }
        if self.text.is_empty() {
            return Bbox::from_bounds(at[0], at[1], 0.0, 0.0);
        }
        self.layout(dpi).bbox.translated(at[0], at[1])
    }

    pub(crate) fn draw(&self, at: Point, dpi: f64, clip: Option<Bbox>, out: &mut Vec<Op>) {
        if !self.visible || self.text.is_empty() || !at[0].is_finite() || !at[1].is_finite() {
            return;
        }
        let layout = self.layout(dpi);
        let clip = clip.filter(|_| self.clip);
        if let Some(f) = &self.frame {
            let pad = f.pad * self.size * dpi / 72.0;
            let [w, h] = layout.size;
            let map = Affine::rotate_deg(self.angle).then(Affine::translate(
                at[0] + layout.corner[0],
                at[1] + layout.corner[1],
            ));
            let path = Path::closed(vec![
                [-pad, -pad],
                [w + pad, -pad],
                [w + pad, h + pad],
                [-pad, h + pad],
            ]);
            out.push(Op::Path {
                path: path.transformed(map),
                fill: f.fill,
                stroke: f.edge.map(|color| crate::draw::Stroke {
                    color,
                    width: f.width * dpi / 72.0,
                    cap: crate::draw::Cap::Butt,
                    join: crate::draw::Join::Miter,
                    dash: None,
                }),
                clip,
                snap: None,
                smooth: true,
            });
        }
        for (text, _, [x, y]) in layout.lines {
            if text.trim().is_empty() {
                continue;
            }
            let text = if is_math(&text) {
                text
            } else {
                text.replace(r"\$", "$")
            };
            out.push(Op::Text {
                at: [x + at[0], y + at[1]],
                text,
                size: self.size * dpi / 72.0,
                angle: self.angle,
                color: self.color,
                bold: self.bold,
                clip,
            });
        }
    }
}
