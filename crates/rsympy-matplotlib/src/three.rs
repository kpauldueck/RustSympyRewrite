//! Axes in three dimensions (`mpl_toolkits.mplot3d`), with z upwards.

use crate::artist::{Collection, Line, Patch, Shape, Sort};
use crate::axes::{Artist, Axes, Axis, Grid, Limits, Page, Shared, Tick};
use crate::color::{BLACK, Rgba};
use crate::draw::Op;
use crate::geom::{Bbox, Path, Point};
use crate::text::{HAlign, Place, Text, VAlign};

type Point3 = [f64; 3];
type Matrix = [[f64; 4]; 4];

/// Where the plot is seen from.
#[derive(Clone, Debug)]
pub struct View {
    pub elev: f64,
    pub azim: f64,
    /// `M`: from the data to the screen, known once the plot was measured or
    /// drawn.
    matrix: Option<Matrix>,
}

/// How far away the eye is.
const DIST: f64 = 10.0;
/// What of the screen the axes show, in x and in y.
const SCREEN: (f64, f64) = (-0.95 / DIST, 0.9 / DIST);
/// `_view_margin`: the empty part at each end of an axis.
const MARGIN: f64 = 1.0 / 48.0;

/// The corners of the sides of the box: two for each of x, y, z.
const PLANES: [[usize; 4]; 6] = [
    [0, 3, 7, 4],
    [1, 2, 6, 5],
    [0, 1, 5, 4],
    [3, 2, 6, 7],
    [0, 1, 2, 3],
    [4, 5, 6, 7],
];
/// The axes across each one: the one on which its line is moved to the other
/// side, and the axis itself.
const JUGGLED: [[usize; 2]; 3] = [[1, 0], [0, 1], [0, 2]];
/// Along which axis the ticks of each one point.
const TICK_DIR: [usize; 3] = [1, 0, 0];

pub(crate) fn prepare(axes: &mut Axes) {
    axes.axis.push(Axis::new());
    axes.axis[2].margin = 0.0;
    for axis in &mut axes.axis {
        axis.grid = Some(Grid::default());
        axis.label = Text {
            ha: HAlign::Center,
            va: VAlign::Center,
            anchor: true,
            ..Text::default()
        };
    }
    let m = 0.05 * 10.0 / 11.0;
    let limits = |low, high| Limits {
        low,
        high,
        minpos: f64::INFINITY,
    };
    axes.data = [limits(m, 1.0 - m), limits(m, 1.0 - m), limits(0.0, 1.0)];
    axes.three = Some(View {
        elev: 30.0,
        azim: -60.0,
        matrix: None,
    });
    autoscale(axes, [true; 3]);
}

/// `autoscale_view`.
pub(crate) fn autoscale(axes: &mut Axes, wanted: [bool; 3]) {
    for (k, wanted) in wanted.into_iter().enumerate() {
        axes.stale[k] &= !wanted;
        if !wanted || !axes.axis[k].autoscale {
            continue;
        }
        let d = axes.data[k];
        let (a, b) = crate::geom::nonsingular(d.low, d.high, 0.05, 1e-15);
        let delta = (b - a) * axes.axis[k].margin;
        let delta = if delta.is_finite() { delta } else { 0.0 };
        let (mut a, mut b) = (a - delta, b + delta);
        if !axes.tight {
            (a, b) = crate::geom::nonsingular(a, b, 1e-12, 1e-13);
        }
        if axes.view[k].0 > axes.view[k].1 {
            (a, b) = (b, a);
        }
        let delta = (b - a) * MARGIN;
        axes.set_view(k, a - delta, b + delta, None);
    }
}

impl Axes {
    /// `auto_scale_xyz`. `first`: nothing was in the axes before.
    pub fn add_points(&mut self, x: &[f64], y: &[f64], z: &[f64], first: bool) {
        if first {
            self.data = [Limits::NONE; 3];
        }
        let points: Vec<Point> = x.iter().zip(y).map(|(x, y)| [*x, *y]).collect();
        self.add_data(&points, true, true);
        for z in z.iter().filter(|z| z.is_finite()) {
            self.data[2].add(*z);
        }
        self.autoscale_view(true, true);
    }
}

// ---------------------------------------------------------------------------
// the view

fn cross(a: Point3, b: Point3) -> Point3 {
    [
        a[1] * b[2] - a[2] * b[1],
        a[2] * b[0] - a[0] * b[2],
        a[0] * b[1] - a[1] * b[0],
    ]
}

fn unit(a: Point3) -> Point3 {
    let n = (a[0] * a[0] + a[1] * a[1] + a[2] * a[2]).sqrt();
    a.map(|x| x / n)
}

fn times(a: &Matrix, b: &Matrix) -> Matrix {
    let mut out = [[0.0; 4]; 4];
    for (i, row) in out.iter_mut().enumerate() {
        for (j, x) in row.iter_mut().enumerate() {
            *x = (0..4).map(|k| a[i][k] * b[k][j]).sum();
        }
    }
    out
}

/// `get_proj`.
fn projection(axes: &Axes, view: &View) -> Matrix {
    // (the box is 4 by 4 by 3)
    let size = 1.829_464_072_162_043_4 * 25.0 / 24.0 / 41f64.sqrt();
    let aspect = [4.0 * size, 4.0 * size, 3.0 * size];
    let mut world = [[0.0; 4]; 4];
    for k in 0..3 {
        let (a, b) = axes.view[k];
        let d = (b - a) / aspect[k];
        world[k][k] = 1.0 / d;
        world[k][3] = -a / d;
    }
    world[3][3] = 1.0;
    let middle = aspect.map(|x| 0.5 * x);
    let (elev, azim) = (view.elev.to_radians(), view.azim.to_radians());
    let from = [elev.cos() * azim.cos(), elev.cos() * azim.sin(), elev.sin()];
    let eye: Point3 = std::array::from_fn(|k| middle[k] + DIST * from[k]);
    let mut turned = (view.elev + 360.0).rem_euclid(360.0);
    if turned > 180.0 {
        turned -= 360.0;
    }
    let up = if turned.to_radians().abs() > std::f64::consts::FRAC_PI_2 {
        -1.0
    } else {
        1.0
    };
    let w = unit(std::array::from_fn(|k| eye[k] - middle[k]));
    let u = unit(cross([0.0, 0.0, up], w));
    let v = cross(w, u);
    let mut to_eye = [[0.0; 4]; 4];
    for (row, axis) in to_eye.iter_mut().zip([u, v, w]) {
        row[..3].copy_from_slice(&axis);
        row[3] = -(0..3).map(|k| axis[k] * eye[k]).sum::<f64>();
    }
    to_eye[3][3] = 1.0;
    let persp = [
        [1.0, 0.0, 0.0, 0.0],
        [0.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, -DIST],
        [0.0, 0.0, -1.0, 0.0],
    ];
    times(&persp, &times(&to_eye, &world))
}

/// `proj_transform`.
fn project(m: &Matrix, p: Point3) -> Point3 {
    let row = |r: &[f64; 4]| r[0] * p[0] + r[1] * p[1] + r[2] * p[2] + r[3];
    let w = row(&m[3]);
    [row(&m[0]) / w, row(&m[1]) / w, row(&m[2]) / w]
}

fn matrix(axes: &Axes, view: &View) -> Matrix {
    view.matrix.unwrap_or_else(|| projection(axes, view))
}

/// A place on the screen in pixels.
fn pixel(axes: &Axes, page: Page, x: f64, y: f64) -> Point {
    let b = axes.pixels_box(page);
    let part = |v: f64| (v - SCREEN.0) / (SCREEN.1 - SCREEN.0);
    [b.x0 + part(x) * b.width(), b.y0 + part(y) * b.height()]
}

/// The points of a line in pixels; those out of sight are left out.
pub(crate) fn line_points(axes: &Axes, view: &View, l: &Line, page: Page) -> Vec<Point> {
    let m = matrix(axes, view);
    let Some(z) = &l.z else { return vec![] };
    let points = l.x.iter().zip(&l.y).zip(z);
    points
        .map(|((x, y), z)| {
            let [x, y, z] = project(&m, [*x, *y, *z]);
            let near = |v: f64| (-1.0..=1.0).contains(&v);
            if near(x) && near(y) && z <= 0.0 {
                pixel(axes, page, x, y)
            } else {
                [f64::NAN; 2]
            }
        })
        .collect()
}

fn project_all(m: &Matrix, c: &Collection) -> Vec<Vec<Point3>> {
    let paths = c.points.iter().flatten();
    paths
        .map(|p| p.iter().map(|q| project(m, *q)).collect())
        .collect()
}

/// The far polygons come first.
fn order(paths: &[Vec<Point3>], sort: Sort) -> Vec<usize> {
    let mut out: Vec<usize> = (0..paths.len()).collect();
    if sort == Sort::Polygons {
        let mean = |p: &Vec<Point3>| p.iter().map(|q| q[2]).sum::<f64>() / p.len() as f64;
        let depth: Vec<f64> = paths.iter().map(mean).collect();
        out.sort_by(|a, b| depth[*a].total_cmp(&depth[*b]));
        out.reverse();
    }
    out
}

pub(crate) fn collection_paths(axes: &Axes, view: &View, c: &Collection, page: Page) -> Vec<Path> {
    let paths = project_all(&matrix(axes, view), c);
    let most = paths.iter().map(Vec::len).max().unwrap_or(0);
    let one = |i: usize| {
        let points = (paths[i].iter()).map(|p| pixel(axes, page, p[0], p[1]));
        let mut points: Vec<Point> = points.collect();
        if c.sort == Sort::Polygons {
            // (all have as many points, some of them masked)
            points.resize(most, [f64::NAN; 2]);
            Path::closed(points)
        } else {
            Path::line(points)
        }
    };
    order(&paths, c.sort).into_iter().map(one).collect()
}

/// The least depth of the points of a collection.
fn depth(m: &Matrix, c: &Collection) -> f64 {
    let all = project_all(m, c);
    let least = all.iter().flatten().map(|p| p[2]).fold(f64::NAN, f64::min);
    if c.sort == Sort::Lines {
        least.min(1e9)
    } else {
        least
    }
}

/// The colours of a collection, in the order that its paths are drawn in.
fn painted(m: &Matrix, c: &Collection) -> Collection {
    let mut out = c.clone();
    if c.sort != Sort::Polygons {
        return out;
    }
    let (faces, edges) = c.colors();
    let order = order(&project_all(m, c), c.sort);
    let turn = |v: Vec<Rgba>| {
        if v.len() == order.len() {
            order.iter().map(|i| v[*i]).collect()
        } else {
            v
        }
    };
    // (as `repeat` does it: with a wrong number of colours all get the first)
    let faces = if faces.len() == order.len() {
        faces
    } else {
        faces.into_iter().take(1).collect()
    };
    out.array = None;
    out.alpha = None;
    out.faces = turn(faces);
    out.edges = turn(edges);
    out
}

// ---------------------------------------------------------------------------
// the axes

/// What the three axes have in common.
struct Box3 {
    matrix: Matrix,
    low: Point3,
    high: Point3,
    corners: Vec<Point3>,
    /// Which of the two sides is away from the eye.
    highs: [bool; 3],
    centers: Point3,
    deltas: Point3,
    per_point: f64,
}

/// An axis, ready to be drawn.
struct Parts {
    line: [Point; 2],
    ticks: Vec<([Point; 2], Text, Point)>,
    offset: (Text, Point),
    label: (Text, Point),
}

fn text_angle(dx: f64, dy: f64) -> f64 {
    let a = (dy.atan2(dx).to_degrees() + 180.0).rem_euclid(180.0);
    (if a > 90.0 { a - 180.0 } else { a }).rem_euclid(360.0)
}

impl Box3 {
    /// `_get_coord_info`.
    fn new(axes: &Axes, view: &View, page: Page) -> Box3 {
        let matrix = matrix(axes, view);
        let low: Point3 = std::array::from_fn(|k| axes.view[k].0.min(axes.view[k].1));
        let high: Point3 = std::array::from_fn(|k| axes.view[k].0.max(axes.view[k].1));
        let corners: Vec<Point3> = (0..8)
            .map(|i| {
                let x = [low[0], high[0]][usize::from(matches!(i % 4, 1 | 2))];
                let y = [low[1], high[1]][usize::from(i % 4 >= 2)];
                project(&matrix, [x, y, [low[2], high[2]][i / 4]])
            })
            .collect();
        let mean = |plane: [usize; 4]| {
            let [a, b, c, d] = plane.map(|i| corners[i][2]);
            (a + b + c + d) / 4.0
        };
        let sides: [(f64, f64); 3] =
            std::array::from_fn(|k| (mean(PLANES[2 * k]), mean(PLANES[2 * k + 1])));
        let mut highs = sides.map(|(a, b)| a < b);
        let equal = sides.map(|(a, b)| (a - b).abs() <= f64::EPSILON);
        highs = match equal {
            [true, true, false] => [true, true, highs[2]],
            [true, false, true] => [true, highs[1], false],
            [false, true, true] => [highs[0], false, false],
            _ => highs,
        };
        let b = axes.pixels_box(page);
        let points = 72.0 * (b.width() / page.dpi) + 72.0 * (b.height() / page.dpi);
        Box3 {
            matrix,
            centers: std::array::from_fn(|k| 0.5 * (high[k] + low[k])),
            deltas: std::array::from_fn(|k| (high[k] - low[k]) * 0.08),
            low,
            high,
            corners,
            highs,
            per_point: 48.0 / points,
        }
    }

    /// The corner away from the eye (`near = false`) or its opposite.
    fn corner(&self, near: bool) -> Point3 {
        std::array::from_fn(|k| {
            if self.highs[k] == near {
                self.low[k]
            } else {
                self.high[k]
            }
        })
    }

    /// `_move_from_center`, but not along axis `k`.
    fn away(&self, k: usize, mut p: Point3, points: f64) -> Point3 {
        for i in (0..3).filter(|i| *i != k) {
            let far = 1f64.copysign(p[i] - self.centers[i]);
            p[i] += far * points * self.per_point * self.deltas[i];
        }
        p
    }

    fn at(&self, axes: &Axes, page: Page, p: Point3) -> Point {
        let [x, y, _] = project(&self.matrix, p);
        pixel(axes, page, x, y)
    }

    fn ticks(&self, axes: &Axes, k: usize, page: Page) -> (Vec<Tick>, String) {
        let space = axes.tick_space(0, page);
        axes.axis[k].ticks_in(axes.view[k], 1e-300, space, true)
    }

    /// `_update_all_positions`.
    fn parts(&self, axes: &Axes, k: usize, page: Page) -> Parts {
        let axis = &axes.axis[k];
        let near = self.corner(true);
        let [j0, j1] = JUGGLED[k];
        let mut start = self.corner(false);
        start[j0] = near[j0];
        let mut end = start;
        end[j1] = near[j1];
        let pep = [start, end].map(|p| project(&self.matrix, p));
        let b = axes.pixels_box(page);
        let angle = text_angle(
            (pep[1][0] - pep[0][0]) * b.width(),
            (pep[1][1] - pep[0][1]) * b.height(),
        );
        let (ticks, offset) = self.ticks(axes, k, page);
        let dir = TICK_DIR[k];
        let delta = if self.highs[dir] {
            self.deltas[dir]
        } else {
            -self.deltas[dir]
        };
        let ticks = ticks.into_iter().map(|t| {
            let mut p = start;
            p[k] = t.loc;
            let side = |by: f64| {
                let mut q = p;
                q[dir] += by * delta;
                self.at(axes, page, q)
            };
            let mark = [side(0.1), side(-0.2)];
            let text = Text {
                text: t.label,
                visible: axis.tick_labels,
                ha: HAlign::Center,
                va: VAlign::Top,
                ..Text::default()
            };
            let at = self.at(axes, page, self.away(k, p, 3.5 + 8.0));
            (mark, text, at)
        });
        let ticks = ticks.collect();
        let far = axis.pad + 21.0;
        // the text at the end
        let (outer, o) = if k == 2 { (end, 1) } else { (start, 0) };
        let centre = project(&self.matrix, self.centers);
        let even = self.highs.iter().filter(|h| **h).count() % 2 == 0;
        let own = TICK_DIR[k];
        let right = if centre[own] > pep[o][own] {
            centre[k] <= pep[o][k]
                && even
                && !(self.highs == [false, true, true] && (k == 1 || k == 2))
        } else {
            !(centre[k] > pep[o][k] && even) || k == 2
        };
        let offset = Text {
            text: offset,
            angle,
            anchor: true,
            va: VAlign::Center,
            ha: if right { HAlign::Right } else { HAlign::Left },
            ..Text::default()
        };
        let offset_at = self.at(axes, page, self.away(k, outer, far));
        let mut label = axis.label.clone();
        label.place = Place::Pixels;
        label.ha = HAlign::Center;
        label.va = VAlign::Center;
        label.anchor = true;
        if label.text.chars().count() > 4 {
            label.angle = angle;
        }
        let middle = std::array::from_fn(|i| 0.5 * (start[i] + end[i]));
        let label_at = self.at(axes, page, self.away(k, middle, far));
        Parts {
            line: pep.map(|p| pixel(axes, page, p[0], p[1])),
            ticks,
            offset: (offset, offset_at),
            label: (label, label_at),
        }
    }

    fn draw_pane(&self, axes: &Axes, k: usize, page: Page, out: &mut Vec<Op>) {
        let plane = PLANES[2 * k + usize::from(self.highs[k])];
        let points = plane.map(|i| pixel(axes, page, self.corners[i][0], self.corners[i][1]));
        let grey = [0.95, 0.90, 0.925][k];
        let color = [grey, grey, grey, 0.5];
        let mut p = Patch::new(Shape::Polygon, Path::default());
        p.face = color;
        p.edge = Some(color);
        p.draw(Path::line(points.to_vec()), page.dpi, None, out);
    }

    fn draw_grid(&self, axes: &Axes, k: usize, page: Page, out: &mut Vec<Op>) {
        let Some(grid) = &axes.axis[k].grid else {
            return;
        };
        let (far, near) = (self.corner(false), self.corner(true));
        let lines = self.ticks(axes, k, page).0.into_iter().map(|t| {
            let mut middle = far;
            middle[k] = t.loc;
            let (mut a, mut b) = (middle, middle);
            let (i, j) = ((k + 1) % 3, (k + 2) % 3);
            a[i] = near[i];
            b[j] = near[j];
            Path::line([a, middle, b].map(|p| self.at(axes, page, p)).to_vec())
        });
        let mut c = Collection::new(Sort::Lines, vec![]);
        c.edges = vec![grid.color];
        c.widths = vec![grid.width];
        c.styles = vec![grid.style.clone()];
        c.draw(lines.collect(), page.dpi, None, out);
    }

    fn draw_axis(&self, axes: &Axes, k: usize, page: Page, out: &mut Vec<Op>) {
        let parts = self.parts(axes, k, page);
        let mut line = Line::new(vec![], vec![]);
        line.color = BLACK;
        line.width = 0.8;
        line.draw(&parts.line, &[], page.dpi, None, out);
        for (mark, text, at) in &parts.ticks {
            line.draw(mark, &[], page.dpi, None, out);
            text.draw(*at, page.dpi, None, out);
        }
        for (text, at) in [parts.offset, parts.label] {
            text.draw(at, page.dpi, None, out);
        }
    }
}

/// `Axis.get_tightbbox(for_layout_only=True)` of the axes.
pub(crate) fn axis_boxes(axes: &mut Axes, page: Page) -> Vec<Bbox> {
    let Some(mut view) = axes.three.clone() else {
        return vec![];
    };
    view.matrix = Some(matrix(axes, &view));
    axes.three = Some(view.clone());
    if !axes.axison {
        return vec![];
    }
    let b = Box3::new(axes, &view, page);
    let mut out = vec![];
    for k in (0..3).filter(|k| axes.axis[*k].visible) {
        let parts = b.parts(axes, k, page);
        for (_, text, at) in &parts.ticks {
            if text.visible {
                out.push(text.extent(*at, page.dpi));
            }
        }
        let [p, q] = parts.line;
        out.push(Bbox::new(
            p[0].min(q[0]),
            p[1].min(q[1]),
            p[0].max(q[0]),
            p[1].max(q[1]),
        ));
        if !parts.offset.0.text.is_empty() {
            out.push(parts.offset.0.extent(parts.offset.1, page.dpi));
        }
    }
    out
}

/// The box of the text at the end of the y axis.
pub(crate) fn offset_box(axes: &Axes, page: Page) -> Option<Bbox> {
    let b = Box3::new(axes, axes.three.as_ref()?, page);
    let (text, at) = b.parts(axes, 1, page).offset;
    (!text.text.is_empty()).then(|| text.extent(at, page.dpi))
}

pub(crate) fn draw(axes: &mut Axes, page: Page, out: &mut Vec<Op>) {
    axes.apply_aspect(page);
    let area = axes.pixels_box(page);
    out.push(crate::artist::background(
        Path::unit_rectangle().transformed(area.transform_to()),
    ));
    let Some(mut view) = axes.three.clone() else {
        return;
    };
    let m = projection(axes, &view);
    view.matrix = Some(m);
    axes.three = Some(view.clone());
    axes.place_title(page);
    // the far ones first, above the lines
    let mut far: Vec<(f64, &Shared<Collection>)> = vec![];
    for a in &axes.children {
        if let Artist::Collection(c) = a
            && c.borrow().visible
        {
            far.push((depth(&m, &c.borrow()), c));
        }
    }
    far.sort_by(|a, b| b.0.partial_cmp(&a.0).unwrap_or(std::cmp::Ordering::Equal));
    for (i, (_, c)) in far.iter().enumerate() {
        c.borrow_mut().zorder = 2.5 + i as f64;
    }
    if axes.axison {
        let b = Box3::new(axes, &view, page);
        for k in 0..3 {
            b.draw_pane(axes, k, page, out);
        }
        for k in 0..3 {
            b.draw_grid(axes, k, page, out);
        }
        for k in (0..3).filter(|k| axes.axis[*k].visible) {
            b.draw_axis(axes, k, page, out);
        }
    }
    let mut items: Vec<&Artist> = axes.children.iter().collect();
    items.sort_by(|a, b| a.zorder().total_cmp(&b.zorder()));
    let title = |out: &mut Vec<Op>| {
        let at = axes.pixel(axes.title.at, axes.title.place, page);
        let px = page.dpi / 72.0;
        let at = [
            at[0] + axes.title.offset[0] * px,
            at[1] + axes.title.offset[1] * px,
        ];
        axes.title.draw(at, page.dpi, None, out);
    };
    let mut titled = false;
    let legend = axes.legend.as_ref().filter(|l| l.visible);
    let mut legend_left = legend;
    for a in items {
        if !titled && a.zorder() > 3.0 {
            title(out);
            titled = true;
        }
        if a.zorder() > 5.0
            && let Some(l) = legend_left.take()
        {
            l.draw(axes, page, out);
        }
        if let Artist::Collection(c) = a {
            let c = c.borrow();
            painted(&m, &c).draw(axes.collection_paths(&c, page), page.dpi, Some(area), out);
        } else {
            axes.draw_child(a, page, area, out);
        }
    }
    if !titled {
        title(out);
    }
    if let Some(l) = legend_left {
        l.draw(axes, page, out);
    }
}
