//! What stands in axes: lines, patches, collections.

use crate::color::{BLACK, Colormap, NONE, Rgba, WHITE, with_alpha};
use crate::draw::{Cap, Join, Op, Stroke};
use crate::geom::{Affine, Bbox, Path, Point};
use crate::marker::marker;
use crate::text::Place;

/// How a line is broken.
#[derive(Clone, Debug, PartialEq)]
pub enum LineStyle {
    None,
    Solid,
    /// The offset and the lengths, in widths of the line.
    Dashed(f64, Vec<f64>),
}

impl LineStyle {
    /// `-`, `--`, `dotted`, ...
    pub fn parse(name: &str) -> Option<LineStyle> {
        Some(match name {
            "-" | "solid" => LineStyle::Solid,
            "--" | "dashed" => LineStyle::Dashed(0.0, vec![3.7, 1.6]),
            "-." | "dashdot" => LineStyle::Dashed(0.0, vec![6.4, 1.6, 1.0, 1.6]),
            ":" | "dotted" => LineStyle::Dashed(0.0, vec![1.0, 1.65]),
            "" | " " | "None" | "none" => LineStyle::None,
            _ => return None,
        })
    }

    pub(crate) fn dash(&self, width: f64) -> Option<(f64, Vec<f64>)> {
        match self {
            LineStyle::Dashed(offset, d) if width > 0.0 => {
                Some((offset * width, d.iter().map(|x| x * width).collect()))
            }
            _ => None,
        }
    }
}

/// `Line2D`.
#[derive(Clone, Debug)]
pub struct Line {
    pub x: Vec<f64>,
    pub y: Vec<f64>,
    /// In 3D.
    pub z: Option<Vec<f64>>,
    pub place: Place,
    pub color: Rgba,
    pub width: f64,
    pub style: LineStyle,
    pub marker: Option<String>,
    pub marker_size: f64,
    pub marker_edge_width: f64,
    /// `None`: as the line.
    pub marker_face: Option<Rgba>,
    pub marker_edge: Option<Rgba>,
    pub alpha: Option<f64>,
    pub label: String,
    pub visible: bool,
    pub clip: bool,
    pub zorder: f64,
}

impl Line {
    pub fn new(x: Vec<f64>, y: Vec<f64>) -> Line {
        Line {
            x,
            y,
            z: None,
            place: Place::Data,
            color: crate::color::parse("C0").expect("a colour"),
            width: 1.5,
            style: LineStyle::Solid,
            marker: None,
            marker_size: 6.0,
            marker_edge_width: 1.0,
            marker_face: None,
            marker_edge: None,
            alpha: None,
            label: String::new(),
            visible: true,
            clip: true,
            zorder: 2.0,
        }
    }

    /// Through these pixels; `marks` are the points that have the marker.
    pub(crate) fn draw(
        &self,
        points: &[Point],
        marks: &[Point],
        dpi: f64,
        clip: Option<Bbox>,
        out: &mut Vec<Op>,
    ) {
        if !self.visible {
            return;
        }
        let clip = clip.filter(|_| self.clip);
        let px = dpi / 72.0;
        let color = with_alpha(self.color, self.alpha);
        if self.style != LineStyle::None && !points.is_empty() {
            let dash = self.style.dash(self.width * px);
            let stroke = Stroke {
                color,
                width: self.width * px,
                cap: if self.style == LineStyle::Solid {
                    Cap::Projecting
                } else {
                    Cap::Butt
                },
                join: Join::Round,
                dash,
            };
            out.push(Op::Path {
                path: Path::line(points.to_vec()),
                fill: None,
                stroke: Some(stroke).filter(|s| s.width > 0.0),
                clip,
                snap: None,
                smooth: true,
            });
        }
        let Some(m) = self.marker.as_deref().and_then(marker) else {
            return;
        };
        if self.marker_size <= 0.0 {
            return;
        }
        let size = self.marker_size * px;
        let face = with_alpha(self.marker_face.unwrap_or(self.color), self.alpha);
        let mut edge = with_alpha(self.marker_edge.unwrap_or(self.color), self.alpha);
        if self.marker_edge.is_none() && self.marker_face != Some(NONE) {
            edge[3] = face[3];
        }
        let shape = m.path.transformed(Affine::scale(size, size));
        for p in marks {
            if !(p[0].is_finite() && p[1].is_finite()) {
                continue;
            }
            out.push(Op::Path {
                path: shape.transformed(Affine::translate(p[0], p[1])),
                fill: Some(face).filter(|f| f[3] > 0.0),
                stroke: Some(Stroke {
                    color: edge,
                    width: self.marker_edge_width * px,
                    cap: Cap::Butt,
                    join: m.join,
                    dash: None,
                })
                .filter(|s| s.width > 0.0),
                clip,
                snap: m.snap.map(|s| size >= s),
                smooth: true,
            });
        }
    }
}

/// What a patch is, where that matters.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Shape {
    Polygon,
    Rectangle,
    Circle,
}

/// `Patch`: a filled path.
#[derive(Clone, Debug)]
pub struct Patch {
    pub shape: Shape,
    pub path: Path,
    pub place: Place,
    pub face: Rgba,
    /// `None`: black where the patch is not filled, else none.
    pub edge: Option<Rgba>,
    pub fill: bool,
    pub width: f64,
    pub style: LineStyle,
    pub alpha: Option<f64>,
    pub label: String,
    pub visible: bool,
    pub clip: bool,
    pub zorder: f64,
}

impl Patch {
    pub fn new(shape: Shape, path: Path) -> Patch {
        Patch {
            shape,
            path,
            place: Place::Data,
            face: crate::color::parse("C0").expect("a colour"),
            edge: None,
            fill: true,
            width: 1.0,
            style: LineStyle::Solid,
            alpha: None,
            label: String::new(),
            visible: true,
            clip: true,
            zorder: 1.0,
        }
    }

    /// `Rectangle((x, y), w, h, angle)`.
    pub fn rectangle(x: f64, y: f64, w: f64, h: f64, angle: f64) -> Patch {
        let map = Affine::translate(-x, -y)
            .then(Affine::rotate_deg(angle))
            .then(Affine::translate(x, y));
        let to = Bbox::from_bounds(x, y, w, h).transform_to();
        let to = if angle == 0.0 { to } else { to.then(map) };
        Patch::new(Shape::Rectangle, Path::unit_rectangle().transformed(to))
    }

    /// `Circle((x, y), radius)`.
    pub fn circle(x: f64, y: f64, r: f64) -> Patch {
        let to = Affine::scale(r, r).then(Affine::translate(x, y));
        Patch::new(Shape::Circle, Path::unit_circle().transformed(to))
    }

    /// What it is filled with, and the colour of its edge.
    pub fn colors(&self) -> (Rgba, Rgba) {
        let edge = self.edge.unwrap_or(if self.fill { NONE } else { BLACK });
        let face = if self.fill { self.face } else { NONE };
        (with_alpha(face, self.alpha), with_alpha(edge, self.alpha))
    }

    pub(crate) fn draw(&self, path: Path, dpi: f64, clip: Option<Bbox>, out: &mut Vec<Op>) {
        if !self.visible {
            return;
        }
        let px = dpi / 72.0;
        let (face, edge) = self.colors();
        let edged = edge[3] > 0.0 && self.width > 0.0 && self.style != LineStyle::None;
        out.push(Op::Path {
            path,
            fill: Some(face).filter(|f| f[3] > 0.0),
            stroke: Some(edge).filter(|_| edged).map(|color| Stroke {
                color,
                width: self.width * px,
                cap: Cap::Butt,
                join: Join::Miter,
                dash: self.style.dash(self.width * px),
            }),
            clip: clip.filter(|_| self.clip),
            snap: None,
            smooth: true,
        });
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sort {
    /// `LineCollection`.
    Lines,
    /// `PolyCollection`.
    Polygons,
    /// `ContourSet`.
    Contour,
}

/// `Collection`: paths with colours in turn.
#[derive(Clone, Debug)]
pub struct Collection {
    pub sort: Sort,
    pub paths: Vec<Path>,
    /// In 3D: the points of each path.
    pub points: Option<Vec<Vec<[f64; 3]>>>,
    pub faces: Vec<Rgba>,
    pub edges: Vec<Rgba>,
    pub widths: Vec<f64>,
    pub styles: Vec<LineStyle>,
    pub alpha: Option<f64>,
    /// The numbers that the colours come from.
    pub(crate) array: Option<Vec<f64>>,
    pub cmap: Colormap,
    /// The numbers of the first and of the last colour.
    pub limits: Option<(f64, f64)>,
    /// `contourf`: the numbers are for the faces, not for the lines.
    pub filled: bool,
    /// Margins end here: the lowest and the highest point (`sticky_edges`).
    pub smooth: bool,
    pub sticky: Option<[Point; 2]>,
    pub label: String,
    pub visible: bool,
    pub clip: bool,
    pub zorder: f64,
}

impl Collection {
    pub fn new(sort: Sort, paths: Vec<Path>) -> Collection {
        let c0 = crate::color::parse("C0").expect("a colour");
        let lines = sort == Sort::Lines;
        Collection {
            sort,
            paths,
            points: None,
            faces: if lines { vec![] } else { vec![c0] },
            edges: if lines { vec![c0] } else { vec![] },
            widths: vec![if lines { 1.5 } else { 1.0 }],
            styles: vec![LineStyle::Solid],
            alpha: None,
            array: None,
            cmap: Colormap::Viridis,
            limits: None,
            filled: !lines,
            smooth: true,
            sticky: None,
            label: String::new(),
            visible: true,
            clip: true,
            zorder: if lines { 2.0 } else { 1.0 },
        }
    }

    /// `set_array`: the first numbers also set the limits.
    pub fn set_array(&mut self, array: Option<Vec<f64>>) {
        if let (Some(a), None) = (&array, self.limits) {
            let finite = || a.iter().copied().filter(|x| !x.is_nan());
            let low = finite().fold(f64::INFINITY, f64::min);
            let high = finite().fold(f64::NEG_INFINITY, f64::max);
            self.limits = Some((low, high));
        }
        self.array = array;
    }

    /// The colours, where they come from numbers.
    fn mapped(&self) -> Option<Vec<Rgba>> {
        let array = self.array.as_ref()?;
        let (a, b) = self.limits?;
        let color = |x: &f64| with_alpha(self.cmap.between(*x, a, b), self.alpha);
        Some(array.iter().map(color).collect())
    }

    pub fn array(&self) -> Option<&[f64]> {
        self.array.as_deref()
    }

    pub fn colors(&self) -> (Vec<Rgba>, Vec<Rgba>) {
        let own = |c: &[Rgba]| c.iter().map(|c| with_alpha(*c, self.alpha)).collect();
        match self.mapped() {
            Some(m) if !self.filled => (own(&self.faces), m),
            Some(m) => (m, own(&self.edges)),
            None => (own(&self.faces), own(&self.edges)),
        }
    }

    pub(crate) fn draw(&self, paths: Vec<Path>, dpi: f64, clip: Option<Bbox>, out: &mut Vec<Op>) {
        if !self.visible {
            return;
        }
        let px = dpi / 72.0;
        let (faces, edges) = self.colors();
        let turn = |v: &[Rgba], i: usize| v.get(i % v.len().max(1)).copied();
        for (i, path) in paths.into_iter().enumerate() {
            let width = self.widths[i % self.widths.len()] * px;
            let style = &self.styles[i % self.styles.len()];
            if path.points.is_empty() {
                continue;
            }
            out.push(Op::Path {
                path,
                fill: turn(&faces, i).filter(|c| c[3] > 0.0),
                stroke: turn(&edges, i)
                    .filter(|c| c[3] > 0.0 && width > 0.0)
                    .map(|color| Stroke {
                        color,
                        width,
                        cap: Cap::Butt,
                        join: Join::Round,
                        dash: style.dash(width),
                    }),
                clip: clip.filter(|_| self.clip),
                snap: None,
                smooth: self.smooth,
            });
        }
    }
}

/// The white background.
pub(crate) fn background(path: Path) -> Op {
    Op::Path {
        path,
        fill: Some(WHITE),
        stroke: None,
        clip: None,
        snap: None,
        smooth: true,
    }
}
