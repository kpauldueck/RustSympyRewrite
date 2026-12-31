//! Axes in two dimensions: limits, axes, spines, labels (`matplotlib.axes`,
//! `matplotlib.axis`, `matplotlib.spines`).

use std::cell::RefCell;
use std::rc::Rc;

use crate::artist::{Collection, Line, LineStyle, Patch, Shape, background};
use crate::color::{BLACK, Rgba, parse};
use crate::draw::{Cap, Join, Op, Stroke};
use crate::geom::{Bbox, Path, Point, nonsingular};
use crate::legend::Legend;
use crate::marker::{TICK_DOWN, TICK_LEFT};
use crate::text::{HAlign, Place, Text, VAlign};
use crate::three::View;
use crate::ticker::{AUTO_STEPS, MaxN, log_labels, log_ticks, scalar_labels};

pub type Shared<T> = Rc<RefCell<T>>;

#[derive(Clone, Debug)]
pub enum Artist {
    Line(Shared<Line>),
    Patch(Shared<Patch>),
    Collection(Shared<Collection>),
    Text(Shared<Text>),
}

impl Artist {
    pub fn zorder(&self) -> f64 {
        match self {
            Artist::Line(a) => a.borrow().zorder,
            Artist::Patch(a) => a.borrow().zorder,
            Artist::Collection(a) => a.borrow().zorder,
            Artist::Text(a) => a.borrow().zorder,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Scale {
    Linear,
    Log,
}

impl Scale {
    pub(crate) fn apply(self, x: f64) -> f64 {
        match self {
            Scale::Linear => x,
            Scale::Log if x <= 0.0 => -1000.0,
            Scale::Log => x.log10(),
        }
    }

    fn undo(self, x: f64) -> f64 {
        match self {
            Scale::Linear => x,
            Scale::Log => (x * std::f64::consts::LN_10).exp(),
        }
    }
}

/// Where a spine is.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Position {
    /// So many points outside of the axes.
    Outward(f64),
    /// At a part of the width or height.
    Axes(f64),
    Data(f64),
}

/// The spines, in the order of drawing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Side {
    Left,
    Right,
    Bottom,
    Top,
}

pub const SIDES: [Side; 4] = [Side::Left, Side::Right, Side::Bottom, Side::Top];

#[derive(Clone, Copy, Debug)]
pub struct Spine {
    pub position: Position,
    /// `None`: not drawn.
    pub color: Option<Rgba>,
    pub visible: bool,
}

/// The lines of a grid.
#[derive(Clone, Debug)]
pub struct Grid {
    pub color: Rgba,
    pub width: f64,
    pub style: LineStyle,
    pub alpha: Option<f64>,
}

impl Default for Grid {
    fn default() -> Grid {
        Grid {
            color: parse("#b0b0b0").expect("a colour"),
            width: 0.8,
            style: LineStyle::Solid,
            alpha: None,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Axis {
    pub scale: Scale,
    pub autoscale: bool,
    pub margin: f64,
    pub label: Text,
    /// `labelpad`, in points.
    pub pad: f64,
    pub grid: Option<Grid>,
    pub minor_grid: Option<Grid>,
    /// Ticks at the bottom or left; at the top or right.
    pub ticks: (bool, bool),
    pub tick_labels: bool,
    /// Own positions of ticks, with their labels.
    pub fixed: Option<(Vec<f64>, Option<Vec<String>>)>,
    pub visible: bool,
}

/// A tick in view.
#[derive(Clone, Debug)]
pub(crate) struct Tick {
    pub loc: f64,
    pub label: String,
    pub minor: bool,
}

impl Axis {
    pub(crate) fn new() -> Axis {
        Axis {
            scale: Scale::Linear,
            autoscale: true,
            margin: 0.05,
            label: Text::default(),
            pad: 4.0,
            grid: None,
            minor_grid: None,
            ticks: (true, false),
            tick_labels: true,
            fixed: None,
            visible: true,
        }
    }

    /// The ticks between two numbers, and the text at the end of the axis.
    /// `space`: how many labels fit.
    pub(crate) fn ticks_in(
        &self,
        view: (f64, f64),
        minpos: f64,
        space: usize,
        three_d: bool,
    ) -> (Vec<Tick>, String) {
        let mut out = vec![];
        let mut offset = String::new();
        let mut add = |locs: &[f64], labels: Vec<String>, minor: bool| {
            let ticks = locs.iter().zip(labels);
            out.extend(ticks.map(|(loc, label)| Tick {
                loc: *loc,
                label,
                minor,
            }));
        };
        match (&self.fixed, self.scale) {
            (Some((locs, labels)), _) => {
                let labels = labels.clone().unwrap_or_else(|| {
                    let (l, o) = scalar_labels(locs, view);
                    offset = o;
                    l
                });
                add(locs, labels, false);
            }
            (None, Scale::Linear) => {
                let steps = MaxN {
                    nbins: space.clamp(1, 9),
                    steps: AUTO_STEPS,
                    min_n_ticks: 2,
                    three_d,
                };
                let low = view.0.min(view.1);
                let locs = steps.tick_values(low, view.0.max(view.1));
                let (labels, o) = scalar_labels(&locs, view);
                offset = o;
                add(&locs, labels, false);
            }
            (None, Scale::Log) => {
                for minor in [false, true] {
                    let locs = log_ticks(view, minpos, space, minor);
                    let labels = log_labels(&locs, view);
                    add(&locs, labels, minor);
                }
            }
        }
        let (a, b) = (view.0.min(view.1), view.0.max(view.1));
        let (a, b) = (self.scale.apply(a), self.scale.apply(b));
        let tol = (b - a) * 1e-10;
        out.retain(|t| {
            let x = self.scale.apply(t.loc);
            a - tol <= x && x <= b + tol
        });
        (out, offset)
    }
}

/// `dataLim`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Limits {
    pub low: f64,
    pub high: f64,
    /// The least number above 0.
    pub minpos: f64,
}

impl Limits {
    pub const NONE: Limits = Limits {
        low: f64::INFINITY,
        high: f64::NEG_INFINITY,
        minpos: f64::INFINITY,
    };

    pub fn add(&mut self, x: f64) {
        self.low = self.low.min(x);
        self.high = self.high.max(x);
        if x > 0.0 {
            self.minpos = self.minpos.min(x);
        }
    }
}

/// The place of axes in a grid: rows, columns, the first and last row and
/// column that they fill.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Spec {
    pub grid: [usize; 2],
    pub rows: [usize; 2],
    pub cols: [usize; 2],
}

#[derive(Clone, Debug)]
pub struct Axes {
    pub spec: Spec,
    /// In parts of the figure: as given, and with the aspect applied.
    pub(crate) original: Bbox,
    pub(crate) active: Bbox,
    pub(crate) view: [(f64, f64); 3],
    pub(crate) data: [Limits; 3],
    pub(crate) stale: [bool; 3],
    /// The view ends at the margins.
    pub tight: bool,
    /// x and y (and z, in 3D).
    pub axis: Vec<Axis>,
    pub spines: [Spine; 4],
    pub children: Vec<Artist>,
    pub title: Text,
    pub legend: Option<Legend>,
    /// `None`: `auto`.
    pub aspect: Option<f64>,
    pub axison: bool,
    pub frame: bool,
    pub visible: bool,
    /// How many colours of the cycle lines and patches have taken.
    pub cycle: [usize; 2],
    pub three: Option<View>,
}

/// The figure that axes are drawn in.
#[derive(Clone, Copy, Debug)]
pub struct Page {
    pub width: f64,
    pub height: f64,
    pub dpi: f64,
}

impl Axes {
    pub fn new(spec: Spec, three: bool) -> Axes {
        let title = Text {
            at: [0.5, 1.0],
            place: Place::Axes,
            offset: [0.0, 6.0],
            size: 12.0,
            ha: HAlign::Center,
            ..Text::default()
        };
        let mut axes = Axes {
            spec,
            original: Bbox::UNIT,
            active: Bbox::UNIT,
            view: [(0.0, 1.0); 3],
            data: [Limits::NONE; 3],
            stale: [false; 3],
            tight: false,
            axis: vec![Axis::new(), Axis::new()],
            spines: [Spine {
                position: Position::Outward(0.0),
                color: Some(BLACK),
                visible: true,
            }; 4],
            children: vec![],
            title,
            legend: None,
            aspect: None,
            axison: true,
            frame: true,
            visible: true,
            cycle: [0; 2],
            three: None,
        };
        axes.axis[0].label = Text {
            at: [0.5, 0.0],
            place: Place::XAxes,
            ha: HAlign::Center,
            va: VAlign::Top,
            ..Text::default()
        };
        axes.axis[1].label = Text {
            at: [0.0, 0.5],
            place: Place::YAxes,
            ha: HAlign::Center,
            va: VAlign::Bottom,
            angle: 90.0,
            anchor: true,
            ..Text::default()
        };
        if three {
            crate::three::prepare(&mut axes);
        }
        axes
    }

    /// The next colour for a line (0) or a patch (1).
    pub fn next_color(&mut self, which: usize) -> Rgba {
        let n = self.cycle[which];
        self.cycle[which] += 1;
        parse(crate::color::CYCLE[n % 10]).expect("a colour")
    }

    // ---- limits

    pub(crate) fn add_data(&mut self, points: &[Point], x: bool, y: bool) {
        for p in points {
            if p[0].is_finite() && p[1].is_finite() {
                if x {
                    self.data[0].add(p[0]);
                }
                if y {
                    self.data[1].add(p[1]);
                }
            }
        }
    }

    fn add_limits_of(&mut self, a: &Artist) {
        let free = |place: Place| {
            let x = matches!(place, Place::Data | Place::XData);
            let y = matches!(place, Place::Data | Place::YData);
            (x, y)
        };
        match a {
            Artist::Line(l) => {
                let l = l.borrow();
                let (x, y) = free(l.place);
                let points: Vec<Point> = l.x.iter().zip(&l.y).map(|(x, y)| [*x, *y]).collect();
                self.add_data(&points, x, y);
            }
            Artist::Patch(p) => {
                let p = p.borrow();
                let (x, y) = free(p.place);
                let empty = p.shape == Shape::Rectangle
                    && p.path.points.iter().all(|q| *q == p.path.points[0]);
                if !empty {
                    self.add_data(&p.path.extreme_points(), x, y);
                }
            }
            Artist::Collection(c) => {
                let c = c.borrow();
                for p in &c.paths {
                    self.add_data(&p.extreme_points(), true, true);
                }
            }
            Artist::Text(_) => {}
        }
    }

    /// `add_line`, `add_patch`, `add_collection`, without a new view.
    pub fn add(&mut self, a: Artist) {
        if self.three.is_none() {
            self.add_limits_of(&a);
        }
        self.children.push(a);
    }

    /// `_request_autoscale_view`.
    pub fn request_view(&mut self, x: bool, y: bool) {
        self.stale[0] |= x;
        self.stale[1] |= y;
    }

    fn view_limits(&self, k: usize, a: f64, b: f64) -> (f64, f64) {
        match self.axis[k].scale {
            Scale::Linear => nonsingular(a, b, 1e-12, 1e-13),
            Scale::Log => self.not_singular(k, a, b),
        }
    }

    /// `locator.nonsingular`.
    fn not_singular(&self, k: usize, a: f64, b: f64) -> (f64, f64) {
        if self.axis[k].scale == Scale::Linear {
            return nonsingular(a, b, 0.05, 1e-15);
        }
        let (mut a, mut b) = if a > b { (b, a) } else { (a, b) };
        if !a.is_finite() || !b.is_finite() || b <= 0.0 {
            return (1.0, 10.0);
        }
        if a <= 0.0 {
            a = self.minpos(k);
        }
        if a == b {
            // (the powers of ten around it)
            let e = a.log10();
            let below = if e.floor() == e { e - 1.0 } else { e.floor() };
            let above = if e.ceil() == e { e + 1.0 } else { e.ceil() };
            a = 10f64.powf(below);
            b = 10f64.powf(above);
        }
        (a, b)
    }

    fn minpos(&self, k: usize) -> f64 {
        let m = self.data[k].minpos;
        if m.is_finite() { m } else { 1e-300 }
    }

    /// `limit_range_for_scale`.
    fn for_scale(&self, k: usize, a: f64, b: f64) -> (f64, f64) {
        if self.axis[k].scale == Scale::Linear {
            return (a, b);
        }
        let m = self.minpos(k);
        let fix = |x: f64| if x <= 0.0 { m } else { x };
        (fix(a), fix(b))
    }

    /// `autoscale_view`.
    pub fn autoscale_view(&mut self, x: bool, y: bool) {
        if self.three.is_some() {
            crate::three::autoscale(self, [x, y, true]);
            return;
        }
        for (k, wanted) in [x, y].into_iter().enumerate() {
            if !wanted || !self.axis[k].autoscale {
                continue;
            }
            let d = self.data[k];
            let ends: Vec<f64> = [d.low, d.high]
                .into_iter()
                .filter(|x| x.is_finite())
                .collect();
            let (a, b) = if let (Some(a), Some(b)) = (ends.first(), ends.last()) {
                (*a, *b)
            } else if self.view[k] == (0.0, 1.0) {
                (f64::NEG_INFINITY, f64::INFINITY)
            } else {
                continue;
            };
            let scale = self.axis[k].scale;
            let within = self.not_singular(k, a, b);
            let (a, b) = self.for_scale(k, within.0, within.1);
            let (ta, tb) = (scale.apply(a), scale.apply(b));
            let mut delta = (tb - ta) * self.axis[k].margin;
            if !delta.is_finite() {
                delta = 0.0;
            }
            let (mut a, mut b) = (scale.undo(ta - delta), scale.undo(tb + delta));
            if self.axis[k].margin != 0.0 {
                // (the lines of a contour plot fill the axes)
                let tol = 1e-5 * (within.1 - within.0).abs();
                for e in self.sticky(k) {
                    if scale == Scale::Log && e <= 0.0 {
                        continue;
                    }
                    if e < within.0 + tol {
                        a = a.max(e);
                    }
                    if e >= within.1 - tol {
                        b = b.min(e);
                    }
                }
            }
            if !self.tight {
                (a, b) = self.view_limits(k, a, b);
            }
            // (an axis that is turned round stays so)
            if self.view[k].0 > self.view[k].1 {
                (a, b) = (b, a);
            }
            self.set_view(k, a, b, None);
        }
    }

    /// The ends that margins do not pass, along x (0) or y (1).
    fn sticky(&self, k: usize) -> Vec<f64> {
        let ends = |a: &Artist| match a {
            Artist::Collection(c) => c.borrow().sticky,
            _ => None,
        };
        let all = self.children.iter().filter_map(ends);
        all.flat_map(|e| [e[0][k], e[1][k]]).collect()
    }

    /// Adds lines or areas of a contour plot, which fill the axes.
    pub fn add_contours(&mut self, c: Shared<Collection>, ends: [Point; 2]) {
        c.borrow_mut().sticky = Some(ends);
        self.children.push(Artist::Collection(c));
        self.add_data(&ends, true, true);
        self.tight = true;
        self.autoscale_view(true, true);
    }

    /// `_set_lim`.
    pub fn set_view(&mut self, k: usize, a: f64, b: f64, auto: Option<bool>) {
        let (mut a, mut b) = (a, b);
        if self.axis[k].scale == Scale::Log {
            if a <= 0.0 {
                a = self.view[k].0;
            }
            if b <= 0.0 {
                b = self.view[k].1;
            }
        }
        let turned = a > b;
        let (a, b) = self.not_singular(k, a, b);
        let (a, b) = self.for_scale(k, a, b);
        self.view[k] = if turned {
            (a.max(b), a.min(b))
        } else {
            (a.min(b), a.max(b))
        };
        self.stale[k] = false;
        if let Some(auto) = auto {
            self.axis[k].autoscale = auto;
        }
    }

    fn unstale(&mut self) {
        let [x, y, z] = std::mem::take(&mut self.stale);
        if x || y || z {
            self.autoscale_view(x, y);
        }
    }

    /// `get_xlim`, `get_ylim`.
    pub fn view(&mut self, k: usize) -> (f64, f64) {
        self.unstale();
        self.view[k]
    }

    /// `set_xscale`, `set_yscale`.
    pub fn set_scale(&mut self, k: usize, scale: Scale) {
        let changed = self.axis[k].scale != scale;
        self.axis[k].scale = scale;
        if changed {
            self.autoscale_view(k == 0, k == 1);
        }
    }

    pub fn set_margin(&mut self, k: usize, m: f64) {
        self.axis[k].margin = m;
        self.request_view(k == 0, k == 1);
    }

    // ---- places

    /// Something besides text is in it.
    pub fn has_data(&self) -> bool {
        self.children.iter().any(|a| !matches!(a, Artist::Text(_)))
    }

    pub(crate) fn pixels_box(&self, page: Page) -> Bbox {
        let (b, w, h) = (self.active, page.width, page.height);
        Bbox::new(b.x0 * w, b.y0 * h, b.x1 * w, b.y1 * h)
    }

    /// `apply_aspect`.
    pub(crate) fn apply_aspect(&mut self, page: Page) {
        self.active = self.original;
        let fig = page.height / page.width;
        if self.three.is_some() {
            let pb = self.original;
            self.active = pb.shrunk_to_aspect(1.0, fig).centred_in(&pb);
            return;
        }
        let Some(aspect) = self.aspect else { return };
        let size = |k: usize| {
            let s = self.axis[k].scale;
            let (a, b) = self.view[k];
            (s.apply(b) - s.apply(a)).abs().max(1e-30)
        };
        let pb = self.original;
        self.active = pb
            .shrunk_to_aspect(aspect * (size(1) / size(0)), fig)
            .centred_in(&pb);
    }

    /// A coordinate of the data (`k`: 0 for x, 1 for y) in pixels.
    fn data_pixel(&self, k: usize, x: f64, b: &Bbox) -> f64 {
        let s = self.axis[k].scale;
        let (v0, v1) = (s.apply(self.view[k].0), s.apply(self.view[k].1));
        let (p0, p1) = if k == 0 { (b.x0, b.x1) } else { (b.y0, b.y1) };
        let scale = 1.0 / (v1 - v0);
        (s.apply(x) * scale - v0 * scale) * (p1 - p0) + p0
    }

    pub(crate) fn pixel(&self, p: Point, place: Place, page: Page) -> Point {
        let b = self.pixels_box(page);
        let axes = |k: usize| {
            if k == 0 {
                b.x0 + p[0] * b.width()
            } else {
                b.y0 + p[1] * b.height()
            }
        };
        let data = |k: usize| self.data_pixel(k, p[k], &b);
        match place {
            Place::Data if p[0].is_nan() || p[1].is_nan() => [f64::NAN; 2],
            Place::Data => [data(0), data(1)],
            Place::Axes => [axes(0), axes(1)],
            Place::XData => [data(0), axes(1)],
            Place::YData => [axes(0), data(1)],
            Place::Pixels => p,
            Place::XAxes => [axes(0), p[1]],
            Place::YAxes => [p[0], axes(1)],
            Place::Figure => [p[0] * page.width, p[1] * page.height],
        }
    }

    fn text_at(&self, t: &Text, page: Page) -> Point {
        let [x, y] = self.pixel(t.at, t.place, page);
        let px = page.dpi / 72.0;
        [x + t.offset[0] * px, y + t.offset[1] * px]
    }

    pub(crate) fn text_extent(&self, t: &Text, page: Page) -> Bbox {
        t.extent(self.text_at(t, page), page.dpi)
    }

    /// The pixel of a spine: x for the left and the right one, else y.
    fn spine_pixel(&self, side: Side, page: Page) -> f64 {
        let b = self.pixels_box(page);
        let k = usize::from(matches!(side, Side::Bottom | Side::Top));
        let (low, size) = if k == 0 {
            (b.x0, b.width())
        } else {
            (b.y0, b.height())
        };
        let second = matches!(side, Side::Right | Side::Top);
        match self.spines[side as usize].position {
            Position::Outward(d) => {
                let sign = if second { 1.0 } else { -1.0 };
                low + if second { size } else { 0.0 } + sign * d * page.dpi / 72.0
            }
            Position::Axes(x) => low + x * size,
            Position::Data(x) => self.data_pixel(k, x, &b),
        }
    }

    fn spine_ends(&self, side: Side, page: Page) -> [Point; 2] {
        let p = self.spine_pixel(side, page);
        let b = self.pixels_box(page);
        let k = usize::from(matches!(side, Side::Left | Side::Right));
        let (a, z) = self.view[k];
        let (a, z) = (self.data_pixel(k, a, &b), self.data_pixel(k, z, &b));
        if k == 1 {
            [[p, a], [p, z]]
        } else {
            [[a, p], [z, p]]
        }
    }

    // ---- ticks

    /// `get_tick_space`: how many labels fit.
    pub(crate) fn tick_space(&self, k: usize, page: Page) -> usize {
        let b = self.pixels_box(page);
        let points = if k == 0 {
            b.width() / 30.0
        } else {
            b.height() / 20.0
        };
        (points / page.dpi * 72.0).floor() as usize
    }

    pub(crate) fn ticks(&self, k: usize, page: Page) -> (Vec<Tick>, String) {
        let axis = &self.axis[k];
        axis.ticks_in(
            self.view[k],
            self.minpos(k),
            self.tick_space(k, page),
            false,
        )
    }

    /// The label of a tick, where it stands.
    fn tick_label(&self, k: usize, t: &Tick, page: Page) -> (Text, Point) {
        let b = self.pixels_box(page);
        let (size, pad) = if t.minor { (2.0, 3.4) } else { (3.5, 3.5) };
        let away = (size + pad) * page.dpi / 72.0;
        let along = self.data_pixel(k, t.loc, &b);
        let mut text = Text {
            text: t.label.clone(),
            visible: self.axis[k].tick_labels,
            ..Text::default()
        };
        let at = if k == 0 {
            text.ha = HAlign::Center;
            text.va = VAlign::Top;
            [along, self.spine_pixel(Side::Bottom, page) - away]
        } else {
            text.ha = HAlign::Right;
            text.va = VAlign::CenterBaseline;
            [self.spine_pixel(Side::Left, page) - away, along]
        };
        (text, at)
    }

    /// `_get_ticklabel_bboxes`.
    fn tick_boxes(&self, k: usize, ticks: &[Tick], page: Page) -> Vec<Bbox> {
        if !self.axis[k].tick_labels {
            return vec![];
        }
        (ticks.iter())
            .map(|t| {
                let (text, at) = self.tick_label(k, t, page);
                text.extent(at, page.dpi)
            })
            .collect()
    }

    /// The box of a spine with the ticks at it.
    fn spine_extent(&self, side: Side, ticks: &[Tick], page: Page) -> Bbox {
        let [a, z] = self.spine_ends(side, page);
        let line = Bbox::new(a[0], a[1], z[0], z[1]);
        let k = usize::from(matches!(side, Side::Left | Side::Right));
        let axis = &self.axis[k];
        let mut boxes = vec![line];
        for minor in [false, true] {
            if !ticks.iter().any(|t| t.minor == minor) {
                continue;
            }
            let out = if minor { 2.0 } else { 3.5 } * page.dpi / 72.0;
            let mut b = line;
            match side {
                Side::Left if axis.ticks.0 => b.x0 -= out,
                Side::Bottom if axis.ticks.0 => b.y0 -= out,
                Side::Right if axis.ticks.1 => b.x1 += out,
                Side::Top if axis.ticks.1 => {
                    b.y1 += out;
                    b.y0 -= out;
                }
                _ => {}
            }
            boxes.push(b);
        }
        Bbox::union(&boxes).expect("a box")
    }

    /// The label of an axis where it stands, and the text of the offset.
    fn labels(&self, k: usize, ticks: &[Tick], offset: String, page: Page) -> [(Text, Point); 2] {
        let px = page.dpi / 72.0;
        let mut boxes = self.tick_boxes(k, ticks, page);
        let axes = self.pixels_box(page);
        let tick_box = Bbox::union(&boxes);
        let side = if k == 0 { Side::Bottom } else { Side::Left };
        boxes.push(self.spine_extent(side, ticks, page));
        let all = Bbox::union(&boxes).expect("a box");
        let axis = &self.axis[k];
        let mut label = axis.label.clone();
        let mut end = Text {
            text: offset,
            ..Text::default()
        };
        let end_at = if k == 0 {
            label.at[1] = all.y0 - axis.pad * px;
            end.ha = HAlign::Right;
            end.va = VAlign::Top;
            [axes.x1, tick_box.map_or(axes.y0, |b| b.y0) - 3.0 * px]
        } else {
            label.at[0] = all.x0 - axis.pad * px;
            [axes.x0, axes.y1 + 3.0 * px]
        };
        let at = self.text_at(&label, page);
        [(label, at), (end, end_at)]
    }

    fn draw_axis(&self, k: usize, page: Page, out: &mut Vec<Op>) {
        let axis = &self.axis[k];
        if !axis.visible {
            return;
        }
        let axes = self.pixels_box(page);
        let (ticks, offset) = self.ticks(k, page);
        let px = page.dpi / 72.0;
        for t in &ticks {
            let along = self.data_pixel(k, t.loc, &axes);
            let grid = if t.minor {
                &axis.minor_grid
            } else {
                &axis.grid
            };
            if let Some(g) = grid {
                let points = if k == 0 {
                    vec![[along, axes.y0], [along, axes.y1]]
                } else {
                    vec![[axes.x0, along], [axes.x1, along]]
                };
                let line = Line {
                    color: g.color,
                    width: g.width,
                    style: g.style.clone(),
                    alpha: g.alpha,
                    ..Line::new(vec![], vec![])
                };
                line.draw(&points, &[], page.dpi, Some(axes), out);
            }
            let (size, width) = if t.minor { (2.0, 0.6) } else { (3.5, 0.8) };
            let (near, far, name, turn) = if k == 0 {
                (Side::Bottom, Side::Top, TICK_DOWN, [0.0, 1.0])
            } else {
                (Side::Left, Side::Right, TICK_LEFT, [1.0, 0.0])
            };
            for (on, side, sign) in [(axis.ticks.0, near, 0.0), (axis.ticks.1, far, 1.0)] {
                if !on {
                    continue;
                }
                let across = self.spine_pixel(side, page);
                let mut at = if k == 0 {
                    [along, across]
                } else {
                    [across, along]
                };
                // (the far ticks point the other way)
                let long = sign * size * px;
                at = [at[0] + turn[0] * long, at[1] + turn[1] * long];
                let tick = Line {
                    color: BLACK,
                    style: LineStyle::None,
                    marker: Some(name.into()),
                    marker_size: size,
                    marker_edge_width: width,
                    clip: false,
                    ..Line::new(vec![], vec![])
                };
                tick.draw(&[], &[at], page.dpi, None, out);
            }
            let (text, at) = self.tick_label(k, t, page);
            text.draw(at, page.dpi, None, out);
        }
        for (text, at) in self.labels(k, &ticks, offset, page) {
            text.draw(at, page.dpi, None, out);
        }
    }

    /// `Axis.get_tightbbox(for_layout_only=True)`.
    fn axis_tight(&self, k: usize, page: Page) -> Option<Bbox> {
        let (ticks, offset) = self.ticks(k, page);
        let mut boxes = self.tick_boxes(k, &ticks, page);
        let [(label, at), (end, end_at)] = self.labels(k, &ticks, offset, page);
        boxes.push(end.extent(end_at, page.dpi));
        if label.visible {
            let mut b = label.extent(at, page.dpi);
            if k == 0 && b.width() > 0.0 {
                b.x0 = f64::midpoint(b.x0, b.x1) - 0.5;
                b.x1 = b.x0 + 1.0;
            }
            if k == 1 && b.height() > 0.0 {
                b.y0 = f64::midpoint(b.y0, b.y1) - 0.5;
                b.y1 = b.y0 + 1.0;
            }
            boxes.push(b);
        }
        let some = |x: f64| x.is_finite() && x > 0.0;
        boxes.retain(|b| some(b.width()) && some(b.height()));
        Bbox::union(&boxes)
    }

    /// `_update_title_position`.
    pub(crate) fn place_title(&mut self, page: Page) {
        if self.title.text.is_empty() {
            return;
        }
        let axes = self.pixels_box(page);
        let mut top = axes.y1;
        self.title.at[1] = 1.0;
        if self.three.is_some() {
            if let Some(b) = crate::three::offset_box(self, page)
                && b.intersects(&self.text_extent(&self.title, page))
            {
                top = b.y1;
            }
        } else {
            let (ticks, offset) = self.ticks(1, page);
            let [_, (end, at)] = self.labels(1, &ticks, offset, page);
            if !end.text.is_empty() {
                let b = end.extent(at, page.dpi);
                if b.intersects(&self.text_extent(&self.title, page)) {
                    top = b.y1;
                }
            }
        }
        if top < 0.0 {
            return;
        }
        let up = |y: f64| (y - axes.y0) / axes.height();
        if self.text_extent(&self.title, page).y0 < top {
            self.title.at[1] = up(top);
            let low = self.text_extent(&self.title, page).y0;
            if low < top {
                self.title.at[1] = up(2.0 * top - low);
            }
        }
    }

    /// `get_tightbbox(for_layout_only=True)`.
    pub(crate) fn tight_box(&mut self, page: Page) -> Bbox {
        self.unstale();
        self.apply_aspect(page);
        let mut boxes = vec![];
        if self.three.is_some() {
            boxes.extend(crate::three::axis_boxes(self, page));
        } else if self.axison {
            boxes.extend([0, 1].into_iter().filter_map(|k| self.axis_tight(k, page)));
        }
        self.place_title(page);
        let axes = self.pixels_box(page);
        boxes.push(axes);
        let mut t = self.text_extent(&self.title, page);
        if t.width() > 0.0 {
            t.x0 = f64::midpoint(t.x0, t.x1) - 0.5;
            t.x1 = t.x0 + 1.0;
        }
        boxes.push(t);
        if self.axison && self.three.is_none() {
            for side in SIDES {
                if self.spines[side as usize].visible {
                    let k = usize::from(matches!(side, Side::Left | Side::Right));
                    let ticks = self.ticks(k, page).0;
                    boxes.push(self.spine_extent(side, &ticks, page));
                }
            }
        }
        for a in &self.children {
            match a {
                Artist::Text(t) if !t.borrow().clip && t.borrow().visible => {
                    boxes.push(self.text_extent(&t.borrow(), page));
                }
                Artist::Line(l) if !l.borrow().clip && l.borrow().visible => {
                    let l = l.borrow();
                    let mut b: Option<Bbox> = None;
                    for (x, y) in l.x.iter().zip(&l.y) {
                        let [x, y] = self.pixel([*x, *y], l.place, page);
                        let p = Bbox::new(x, y, x, y);
                        b = Bbox::union(&[b.unwrap_or(p), p]);
                    }
                    boxes.extend(b);
                }
                Artist::Patch(p) if !p.borrow().clip && p.borrow().visible => {
                    boxes.extend(self.patch_path(&p.borrow(), page).extents());
                }
                _ => {}
            }
        }
        if let Some(l) = self.legend.as_ref().filter(|l| l.visible) {
            boxes.push(l.place(self, page).0);
        }
        boxes.retain(|b| b.width() != 0.0 || b.height() != 0.0);
        Bbox::union(&boxes).expect("a box")
    }

    // ---- drawing

    pub(crate) fn line_points(&self, l: &Line, page: Page) -> Vec<Point> {
        if let Some(view) = &self.three {
            return crate::three::line_points(self, view, l, page);
        }
        let n = l.x.len().min(l.y.len());
        let mut range = 0..n;
        // (of a long sorted line only the part in view)
        let sorted = || l.x.windows(2).all(|w| w[0] <= w[1]);
        if n > 1000
            && l.place == Place::Data
            && self.axis[0].scale == Scale::Linear
            && l.clip
            && sorted()
        {
            let (a, b) = self.view[0];
            let i0 = l.x.partition_point(|x| *x < a.min(b));
            let i1 = l.x.partition_point(|x| *x <= a.max(b));
            range = i0.saturating_sub(1)..(i1 + 1).min(n);
        }
        range
            .map(|i| self.pixel([l.x[i], l.y[i]], l.place, page))
            .collect()
    }

    pub(crate) fn patch_path(&self, p: &Patch, page: Page) -> Path {
        Path {
            points: (p.path.points.iter())
                .map(|q| self.pixel(*q, p.place, page))
                .collect(),
            codes: p.path.codes.clone(),
        }
    }

    pub(crate) fn collection_paths(&self, c: &Collection, page: Page) -> Vec<Path> {
        if let Some(view) = &self.three {
            return crate::three::collection_paths(self, view, c, page);
        }
        (c.paths.iter())
            .map(|p| Path {
                points: (p.points.iter())
                    .map(|q| self.pixel(*q, Place::Data, page))
                    .collect(),
                codes: p.codes.clone(),
            })
            .collect()
    }

    fn draw_spine(&self, side: Side, page: Page, out: &mut Vec<Op>) {
        let s = self.spines[side as usize];
        if !s.visible {
            return;
        }
        out.push(Op::Path {
            path: Path::line(self.spine_ends(side, page).to_vec()),
            fill: None,
            stroke: s.color.filter(|c| c[3] > 0.0).map(|color| Stroke {
                color,
                width: 0.8 * page.dpi / 72.0,
                cap: Cap::Projecting,
                join: Join::Miter,
                dash: None,
            }),
            clip: None,
            snap: None,
            smooth: true,
        });
    }

    pub(crate) fn draw(&mut self, page: Page, out: &mut Vec<Op>) {
        if !self.visible {
            return;
        }
        if self.three.is_some() {
            crate::three::draw(self, page, out);
            return;
        }
        self.unstale();
        self.apply_aspect(page);
        self.place_title(page);
        let axes = self.pixels_box(page);
        if self.axison && self.frame {
            out.push(background(
                Path::unit_rectangle().transformed(axes.transform_to()),
            ));
        }
        // what is drawn, by its height; what is as high keeps the order
        enum Item<'a> {
            Child(&'a Artist),
            Spine(Side),
            Axis(usize),
            Title,
            Legend,
        }
        let mut items: Vec<(f64, Item)> = vec![];
        items.extend(self.children.iter().map(|a| (a.zorder(), Item::Child(a))));
        if self.axison && self.frame {
            items.extend(SIDES.map(|s| (2.5, Item::Spine(s))));
        }
        if self.axison {
            items.extend([(1.5, Item::Axis(0)), (1.5, Item::Axis(1))]);
        }
        items.push((3.0, Item::Title));
        items.push((5.0, Item::Legend));
        items.sort_by(|a, b| a.0.total_cmp(&b.0));
        for (_, item) in items {
            match item {
                Item::Spine(s) => self.draw_spine(s, page, out),
                Item::Axis(k) => self.draw_axis(k, page, out),
                Item::Title => {
                    let at = self.text_at(&self.title, page);
                    self.title.draw(at, page.dpi, None, out);
                }
                Item::Legend => {
                    if let Some(l) = self.legend.as_ref().filter(|l| l.visible) {
                        l.draw(self, page, out);
                    }
                }
                Item::Child(a) => self.draw_child(a, page, axes, out),
            }
        }
    }

    pub(crate) fn draw_child(&self, a: &Artist, page: Page, axes: Bbox, out: &mut Vec<Op>) {
        match a {
            Artist::Line(l) => {
                let l = l.borrow();
                let points = self.line_points(&l, page);
                l.draw(&points, &points, page.dpi, Some(axes), out);
            }
            Artist::Patch(p) => {
                let p = p.borrow();
                p.draw(self.patch_path(&p, page), page.dpi, Some(axes), out);
            }
            Artist::Collection(c) => {
                let c = c.borrow();
                c.draw(self.collection_paths(&c, page), page.dpi, Some(axes), out);
            }
            Artist::Text(t) => {
                let t = t.borrow();
                if let Some(p) = t.only_with {
                    let [x, y] = self.pixel(p, Place::Data, page);
                    // (`contains_point`: with half a pixel around)
                    let near = |a: f64, x: f64, b: f64| a - 0.5 < x && x < b + 0.5;
                    let inside = near(axes.x0, x, axes.x1) && near(axes.y0, y, axes.y1);
                    if !inside {
                        return;
                    }
                }
                t.draw(self.text_at(&t, page), page.dpi, Some(axes), out);
            }
        }
    }
}
