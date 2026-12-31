//! Contour lines, and the areas between two of them.
//!
//! Follows `mpl2014.cpp` of ContourPy 1.4 (see `LICENSE-MATPLOTLIB`), the way
//! that matplotlib uses unless told otherwise, with the whole grid as one
//! chunk and `corner_mask`. A quad is known by its lower left point; what is
//! known about it, that point and the edges to the left and below is in the
//! bits of `cache`. Compass directions stand for the sides of a quad.

use crate::geom::{Code, Path, Point};
use crate::ticker::{MAXN_STEPS, MaxN};

const Z_LEVEL: u32 = 0x3;
const VISITED: [u32; 3] = [0, 0x4, 0x8];
const SADDLE: [u32; 3] = [0, 0x10, 0x20];
const SADDLE_LEFT: [u32; 3] = [0, 0x40, 0x80];
const SADDLE_START_SW: [u32; 3] = [0, 0x100, 0x200];
const BOUNDARY_S: u32 = 0x400;
const BOUNDARY_W: u32 = 0x800;
const QUAD: u32 = 0x1000;
const SW_CORNER: u32 = 0x2000;
const SE_CORNER: u32 = 0x3000;
const NW_CORNER: u32 = 0x4000;
const NE_CORNER: u32 = 0x5000;
const EXISTS: u32 = 0x7000;
const VISITED_S: u32 = 0x10000;
const VISITED_W: u32 = 0x20000;
const VISITED_CORNER: u32 = 0x40000;

/// An edge of a quad. The slanted ones are those of a corner, where one of
/// the four points is left out.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Edge {
    E,
    N,
    W,
    S,
    NE,
    NW,
    SW,
    SE,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct At {
    quad: usize,
    edge: Edge,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Dir {
    Right,
    Straight,
    Left,
}

/// A polygon: its points, and for a hole the number of the one around it.
#[derive(Debug, Default)]
struct Ring {
    points: Vec<Point>,
    hole_in: Option<usize>,
    children: Vec<usize>,
}

/// `_autolev`: about `n` round levels from `low` to `high`, and one beyond
/// each of them.
pub fn auto_levels(low: f64, high: f64, n: usize) -> Vec<f64> {
    let steps = MaxN {
        nbins: n + 1,
        steps: MAXN_STEPS,
        min_n_ticks: 1,
        three_d: false,
    };
    let all = steps.tick_values(low, high);
    let first = all.iter().rposition(|x| *x < low).unwrap_or(0);
    let last = all.iter().position(|x| *x > high);
    let last = last.map_or(all.len(), |i| i + 1);
    if last < first + 3 {
        return all;
    }
    all[first..last].to_vec()
}

/// Numbers on a grid of `nx` columns.
pub struct Grid {
    x: Vec<f64>,
    y: Vec<f64>,
    z: Vec<f64>,
    nx: usize,
    ny: usize,
    cache: Vec<u32>,
    /// The last polygon that went through each quad.
    parents: Vec<Option<usize>>,
    rings: Vec<Ring>,
}

impl Grid {
    /// Points where `z` is no number are left out.
    pub fn new(x: Vec<f64>, y: Vec<f64>, z: Vec<f64>, nx: usize) -> Grid {
        let ny = z.len() / nx;
        let mut g = Grid {
            cache: vec![0; z.len()],
            parents: vec![],
            rings: vec![],
            x,
            y,
            z,
            nx,
            ny,
        };
        g.init();
        g
    }

    fn init(&mut self) {
        let (nx, ny) = (self.nx, self.ny);
        let masked = |q: usize| usize::from(!self.z[q].is_finite());
        for j in 0..ny - 1 {
            rsympy_num::limit::tick();
            for i in 0..nx - 1 {
                let q = i + j * nx;
                let config =
                    masked(q + nx) << 3 | masked(q + nx + 1) << 2 | masked(q) << 1 | masked(q + 1);
                self.cache[q] = match config {
                    0 => QUAD,
                    1 => NW_CORNER,
                    2 => NE_CORNER,
                    4 => SW_CORNER,
                    8 => SE_CORNER,
                    _ => 0,
                };
            }
        }
        for j in 0..ny {
            rsympy_num::limit::tick();
            for i in 0..nx {
                let q = i + j * nx;
                let w_none = i == 0 || self.exists(q - 1) == 0;
                let s_none = j == 0 || self.exists(q - nx) == 0;
                let w_e_edge = i > 0 && matches!(self.exists(q - 1), QUAD | SE_CORNER | NE_CORNER);
                let s_n_edge = j > 0 && matches!(self.exists(q - nx), QUAD | NW_CORNER | NE_CORNER);
                let here = self.exists(q);
                let (w_edge, s_edge) = (self.w_edge(q), self.s_edge(q));
                if w_edge && w_none || here == 0 && w_e_edge || i == 0 && w_edge && w_e_edge {
                    self.cache[q] |= BOUNDARY_W;
                }
                if s_edge && s_none || here == 0 && s_n_edge || j == 0 && s_edge && s_n_edge {
                    self.cache[q] |= BOUNDARY_S;
                }
            }
        }
    }

    fn exists(&self, q: usize) -> u32 {
        self.cache[q] & EXISTS
    }

    fn any_corner(&self, q: usize) -> bool {
        !matches!(self.exists(q), 0 | QUAD)
    }

    fn w_edge(&self, q: usize) -> bool {
        matches!(self.exists(q), QUAD | SW_CORNER | NW_CORNER)
    }

    fn s_edge(&self, q: usize) -> bool {
        matches!(self.exists(q), QUAD | SW_CORNER | SE_CORNER)
    }

    fn n_edge(&self, q: usize) -> bool {
        matches!(self.exists(q), QUAD | NW_CORNER | NE_CORNER)
    }

    fn has(&self, q: usize, bit: u32) -> bool {
        self.cache[q] & bit != 0
    }

    /// Between which levels the number at a point is: 0, 1, 2.
    fn level(&self, p: usize) -> u32 {
        self.cache[p] & Z_LEVEL
    }

    /// The levels at the corners SW, SE, NW, NE.
    fn corners(&self, q: usize) -> [u32; 4] {
        [q, q + 1, q + self.nx, q + self.nx + 1].map(|p| self.level(p))
    }

    fn init_levels(&mut self, lower: f64, upper: f64) {
        let two = lower.to_bits() != upper.to_bits();
        for (c, z) in self.cache.iter_mut().zip(&self.z) {
            *c &= EXISTS | BOUNDARY_S | BOUNDARY_W;
            if two && *z > upper {
                *c |= 2;
            } else if *z > lower {
                *c |= 1;
            }
        }
    }

    /// The first or last point of an edge, counterclockwise around the quad.
    fn end_of(&self, at: At, start: bool) -> usize {
        let q = at.quad;
        let (sw, se, nw, ne) = (q, q + 1, q + self.nx, q + self.nx + 1);
        let (a, b) = match at.edge {
            Edge::E => (se, ne),
            Edge::N => (ne, nw),
            Edge::W => (nw, sw),
            Edge::S => (sw, se),
            Edge::NE => (se, nw),
            Edge::NW => (ne, sw),
            Edge::SW => (nw, se),
            Edge::SE => (sw, ne),
        };
        if start { a } else { b }
    }

    fn interp(&self, at: At, level: f64) -> Point {
        let (p1, p2) = (self.end_of(at, true), self.end_of(at, false));
        let f = (self.z[p2] - level) / (self.z[p2] - self.z[p1]);
        let mix = |v: &[f64]| v[p1] * f + v[p2] * (1.0 - f);
        [mix(&self.x), mix(&self.y)]
    }

    fn is_boundary(&self, at: At) -> bool {
        let q = at.quad;
        match at.edge {
            Edge::E => self.has(q + 1, BOUNDARY_W),
            Edge::N => self.has(q + self.nx, BOUNDARY_S),
            Edge::W => self.has(q, BOUNDARY_W),
            Edge::S => self.has(q, BOUNDARY_S),
            Edge::NE => self.exists(q) == SW_CORNER,
            Edge::NW => self.exists(q) == SE_CORNER,
            Edge::SW => self.exists(q) == NE_CORNER,
            Edge::SE => self.exists(q) == NW_CORNER,
        }
    }

    fn exit_edge(&self, at: At, dir: Dir) -> Edge {
        use Edge::{E, N, NE, NW, S, SE, SW, W};
        let here = self.exists(at.quad);
        let left = dir == Dir::Left;
        let right = dir == Dir::Right;
        let pick = |c: bool, a: Edge, b: Edge| if c { a } else { b };
        if self.any_corner(at.quad) {
            return match at.edge {
                E if here == SE_CORNER => pick(left, S, NW),
                E => pick(right, N, SW),
                N if here == NW_CORNER => pick(right, W, SE),
                N => pick(left, E, SW),
                W if here == SW_CORNER => pick(right, S, NE),
                W => pick(left, N, SE),
                S if here == SW_CORNER => pick(left, W, NE),
                S => pick(right, E, NW),
                NE => pick(left, S, W),
                NW => pick(left, E, S),
                SW => pick(left, N, E),
                SE => pick(left, W, N),
            };
        }
        let [to_left, to_right, straight] = match at.edge {
            E => [S, N, W],
            N => [E, W, S],
            W => [N, S, E],
            _ => [W, E, N],
        };
        match dir {
            Dir::Left => to_left,
            Dir::Right => to_right,
            Dir::Straight => straight,
        }
    }

    fn next_quad(&self, at: &mut At) {
        let (quad, edge) = match at.edge {
            Edge::E => (at.quad + 1, Edge::W),
            Edge::N => (at.quad + self.nx, Edge::S),
            Edge::W => (at.quad - 1, Edge::E),
            _ => (at.quad - self.nx, Edge::N),
        };
        *at = At { quad, edge };
    }

    fn next_boundary(&self, at: &mut At) {
        let q = self.end_of(*at, false);
        let mut index = match at.edge {
            Edge::E => 0,
            Edge::SE => 1,
            Edge::S => 2,
            Edge::SW => 3,
            Edge::W => 4,
            Edge::NW => 5,
            Edge::N => 6,
            Edge::NE => 7,
        };
        let nx = self.nx;
        // (a quad that would be outside of the grid)
        let exists = |back: usize, what: u32| q >= back && self.exists(q - back) == what;
        for _ in 0..8 {
            let found = match index {
                0 if exists(nx + 1, SE_CORNER) => Some((q - nx - 1, Edge::NW)),
                1 if q > nx && self.has(q - 1, BOUNDARY_S) => Some((q - nx - 1, Edge::N)),
                2 if exists(1, SW_CORNER) => Some((q - 1, Edge::NE)),
                3 if q >= 1 && self.has(q, BOUNDARY_W) => Some((q - 1, Edge::E)),
                4 if exists(0, NW_CORNER) => Some((q, Edge::SE)),
                5 if self.has(q, BOUNDARY_S) => Some((q, Edge::S)),
                6 if exists(nx, NE_CORNER) => Some((q - nx, Edge::SW)),
                7 if q >= nx && self.has(q - nx, BOUNDARY_W) => Some((q - nx, Edge::W)),
                _ => None,
            };
            if let Some((quad, edge)) = found {
                *at = At { quad, edge };
                return;
            }
            index = (index + 1) % 8;
        }
        unreachable!("a boundary goes on");
    }

    /// Where a line starts in a quad.
    fn start_edge(&self, q: usize, li: u32) -> Option<Edge> {
        use Edge::{E, N, NE, NW, S, SE, SW, W};
        let [sw, se, nw, ne] = self.corners(q).map(|z| usize::from((z >= li) != (li == 2)));
        if self.any_corner(q) {
            let (points, [e12, e23, e31]) = match self.exists(q) {
                SW_CORNER => ([se, sw, nw], [S, W, NE]),
                SE_CORNER => ([ne, se, sw], [E, S, NW]),
                NW_CORNER => ([sw, nw, ne], [W, N, SE]),
                _ => ([nw, ne, se], [N, E, SW]),
            };
            return match points[0] << 2 | points[1] << 1 | points[2] {
                1 | 5 => Some(e23),
                2 | 3 => Some(e12),
                4 | 6 => Some(e31),
                _ => None,
            };
        }
        let l = li as usize;
        let first = !self.has(q, SADDLE[l]) || self.has(q, SADDLE_START_SW[l]);
        Some(match nw << 3 | ne << 2 | sw << 1 | se {
            0 | 15 => return None,
            1 | 3 | 11 => E,
            2 | 10 | 14 => S,
            4 | 5 | 7 => N,
            6 => [N, S][usize::from(first)],
            9 => [E, W][usize::from(first)],
            _ => W,
        })
    }

    fn set_parent(&mut self, q: usize, ring: usize) {
        if self.parents[q].is_none() {
            self.parents[q] = Some(self.rings[ring].hole_in.unwrap_or(ring));
        }
    }

    /// Follows a level through the inside. `ring`: the polygon that this is
    /// part of.
    fn follow_interior(
        &mut self,
        points: &mut Vec<Point>,
        at: &mut At,
        li: u32,
        level: f64,
        stop: Option<(At, u32)>,
        ring: Option<usize>,
    ) {
        let l = li as usize;
        loop {
            rsympy_num::limit::tick();
            let q = at.quad;
            let above = |p: usize| (self.level(p) >= li) != (li == 2);
            let (sw, se, nw, ne) = (q, q + 1, q + self.nx, q + self.nx + 1);
            let dir;
            if self.has(q, SADDLE[l]) {
                // the second time through a saddle
                dir = if self.has(q, SADDLE_LEFT[l]) {
                    Dir::Left
                } else {
                    Dir::Right
                };
                self.cache[q] |= VISITED[l];
            } else if self.any_corner(q) {
                let here = self.exists(q);
                let opposite = match at.edge {
                    Edge::E if here == SE_CORNER => sw,
                    Edge::E => nw,
                    Edge::N if here == NW_CORNER => sw,
                    Edge::N => se,
                    Edge::W if here == SW_CORNER => se,
                    Edge::W => ne,
                    Edge::S if here == SW_CORNER => nw,
                    Edge::S => ne,
                    Edge::NE => sw,
                    Edge::NW => se,
                    Edge::SW => ne,
                    Edge::SE => nw,
                };
                dir = if above(opposite) {
                    Dir::Right
                } else {
                    Dir::Left
                };
                self.cache[q] |= VISITED[l];
            } else {
                let (left, right) = match at.edge {
                    Edge::E => (sw, nw),
                    Edge::N => (se, sw),
                    Edge::W => (ne, se),
                    _ => (nw, ne),
                };
                match (above(left), above(right)) {
                    (false, true) => {
                        let mid = 0.25 * (self.z[sw] + self.z[se] + self.z[nw] + self.z[ne]);
                        let mut bits = SADDLE[l];
                        if (mid > level) != (li == 2) {
                            dir = Dir::Right;
                        } else {
                            dir = Dir::Left;
                            bits |= SADDLE_LEFT[l];
                        }
                        if matches!(at.edge, Edge::N | Edge::E) {
                            bits |= SADDLE_START_SW[l];
                        }
                        self.cache[q] |= bits;
                    }
                    (left, right) => {
                        dir = match (left, right) {
                            (false, _) => Dir::Left,
                            (true, true) => Dir::Right,
                            _ => Dir::Straight,
                        };
                        self.cache[q] |= VISITED[l];
                    }
                }
            }
            at.edge = self.exit_edge(*at, dir);
            if let Some(r) = ring {
                match at.edge {
                    Edge::E => self.set_parent(q + 1, r),
                    Edge::W => self.set_parent(q, r),
                    _ => {}
                }
            }
            points.push(self.interp(*at, level));
            if self.is_boundary(*at) {
                break;
            }
            self.next_quad(at);
            if stop == Some((*at, li)) {
                break;
            }
        }
    }

    /// Follows the boundary up to the next level, which it gives.
    fn follow_boundary(
        &mut self,
        points: &mut Vec<Point>,
        at: &mut At,
        levels: [f64; 2],
        mut li: u32,
        start: At,
        ring: usize,
    ) -> u32 {
        let mut before = self.level(self.end_of(*at, true));
        let mut first = true;
        loop {
            rsympy_num::limit::tick();
            let end = self.end_of(*at, false);
            let after = self.level(end);
            let mut stop = false;
            if before <= li && after == 2 {
                li = 2;
                stop = true;
            } else if before >= 1 && after == 0 {
                li = 1;
                stop = true;
            }
            before = after;
            if !first && !stop && *at == start {
                break;
            }
            let q = at.quad;
            match at.edge {
                Edge::E => self.cache[q + 1] |= VISITED_W,
                Edge::N => self.cache[q + self.nx] |= VISITED_S,
                Edge::W => self.cache[q] |= VISITED_W,
                Edge::S => self.cache[q] |= VISITED_S,
                _ => self.cache[q] |= VISITED_CORNER,
            }
            if stop {
                points.push(self.interp(*at, levels[li as usize - 1]));
                break;
            }
            self.next_boundary(at);
            let q = at.quad;
            match at.edge {
                Edge::W | Edge::SW | Edge::S | Edge::SE => {
                    if self.exists(q) != SE_CORNER {
                        self.set_parent(q, ring);
                    }
                }
                _ => {
                    if self.exists(q) != SW_CORNER {
                        self.set_parent(q + 1, ring);
                    }
                }
            }
            points.push([self.x[end], self.y[end]]);
            first = false;
        }
        li
    }

    /// The lines at a level.
    pub fn lines(&mut self, level: f64) -> Path {
        self.init_levels(level, level);
        let (nx, ny) = (self.nx, self.ny);
        let mut out = Path::default();
        let mut add = |points: &[Point]| {
            let n = points.len();
            for (i, p) in points.iter().enumerate() {
                let code = match i {
                    0 => Code::Move,
                    i if i == n - 1 && points[0] == *p => Code::Close,
                    _ => Code::Line,
                };
                out.push(code, *p);
            }
        };
        // those that begin at a boundary
        for q in (0..(ny - 1) * nx).filter(|q| q % nx < nx - 1) {
            rsympy_num::limit::tick();
            if self.exists(q) == 0 || self.has(q, VISITED[1]) {
                continue;
            }
            let here = self.exists(q);
            use Edge::{E, N, NE, NW, S, SE, SW, W};
            let [sw, se, nw, ne] = self.corners(q).map(|z| z >= 1);
            let starts = [
                (true, S, sw, se),
                (true, W, nw, sw),
                (true, N, ne, nw),
                (true, E, se, ne),
                (here == SW_CORNER, NE, se, nw),
                (here == SE_CORNER, NW, ne, sw),
                (here == NW_CORNER, SE, sw, ne),
                (here == NE_CORNER, SW, nw, se),
            ];
            for (there, edge, high, low) in starts {
                let mut at = At { quad: q, edge };
                if there && high && !low && self.is_boundary(at) {
                    let mut points = vec![self.interp(at, level)];
                    self.follow_interior(&mut points, &mut at, 1, level, None, None);
                    add(&points);
                    if self.has(q, VISITED[1]) {
                        break;
                    }
                }
            }
        }
        // those that go around
        for q in (0..(ny - 1) * nx).filter(|q| q % nx < nx - 1) {
            rsympy_num::limit::tick();
            while self.exists(q) != 0 && !self.has(q, VISITED[1]) {
                rsympy_num::limit::tick();
                let Some(edge) = self.start_edge(q, 1) else {
                    break;
                };
                let mut at = At { quad: q, edge };
                let mut points = vec![];
                if edge != Edge::N {
                    points.push(self.interp(at, level));
                }
                let start = Some((at, 1));
                self.follow_interior(&mut points, &mut at, 1, level, start, None);
                if edge == Edge::N && !points.is_empty() {
                    points.push(points[0]);
                }
                add(&points);
                if !self.has(q, SADDLE[1]) {
                    break;
                }
            }
        }
        out
    }

    fn start_filled(
        &mut self,
        quad: usize,
        edge: Edge,
        start_level: u32,
        hole: bool,
        mut boundary: bool,
        levels: [f64; 2],
    ) {
        let n = self.rings.len();
        let mut ring = Ring::default();
        if hole {
            let mut p = quad + 1;
            while self.parents[p].is_none() {
                rsympy_num::limit::tick();
                p -= self.nx;
            }
            let parent = self.parents[p].expect("found");
            ring.hole_in = Some(parent);
            self.rings[parent].children.push(n);
        }
        self.rings.push(ring);
        let start = At { quad, edge };
        let mut at = start;
        let mut li = start_level;
        let mut points = vec![];
        loop {
            rsympy_num::limit::tick();
            if boundary {
                li = self.follow_boundary(&mut points, &mut at, levels, li, start, n);
            } else {
                let level = levels[li as usize - 1];
                let stop = Some((start, start_level));
                self.follow_interior(&mut points, &mut at, li, level, stop, Some(n));
            }
            if at == start && (boundary || li == start_level) {
                break;
            }
            boundary = !boundary;
        }
        self.rings[n].points = points;
    }

    fn quad_filled(&mut self, q: usize, levels: [f64; 2]) {
        use Edge::{E, N, NE, NW, S, SE, SW, W};
        let [sw, se, nw, ne] = self.corners(q);
        let here = self.exists(q);
        // (visited before, where, level, hole, boundary)
        type Start = (u32, Edge, u32, bool, bool);
        let side = |bit: u32, e: Edge, a: u32, b: u32| -> Option<Start> {
            // (from the first point of the edge to its last)
            match (a, b) {
                (1 | 2, 0) => Some((bit, e, 1, false, false)),
                (0 | 1, 2) => Some((bit, e, 2, false, false)),
                (0 | 1, 1) => Some((bit, e, 1, false, true)),
                (2, 1) => Some((bit, e, 2, false, true)),
                _ => None,
            }
        };
        let go = |g: &mut Grid, s: Option<Start>| {
            if let Some((bit, edge, li, hole, boundary)) = s
                && !g.has(q, bit)
            {
                g.start_filled(q, edge, li, hole, boundary, levels);
            }
        };
        if self.has(q, BOUNDARY_S) && self.s_edge(q) {
            go(self, side(VISITED_S, S, sw, se));
        }
        if self.has(q, BOUNDARY_W) && self.w_edge(q) {
            go(self, side(VISITED_W, W, nw, sw));
        }
        let (v1, v2) = (VISITED[1], VISITED[2]);
        // (the corner that is the last to be reached, against the two others)
        let last = |a: u32, b: u32, c: u32, inside: Edge, outside: Edge| -> [Option<Start>; 4] {
            [
                (a == 0 && b == 0 && c >= 1).then_some((v1, inside, 1, false, false)),
                (a < 2 && b < 2 && c == 2).then_some((v2, outside, 2, true, false)),
                (a == 2 && b == 2 && c < 2).then_some((v2, inside, 2, false, false)),
                (a >= 1 && b >= 1 && c == 0).then_some((v1, outside, 1, true, false)),
            ]
        };
        match here {
            SW_CORNER if nw == 1 && se == 1 => {
                go(self, Some((VISITED_CORNER, NE, 1, true, true)));
            }
            NW_CORNER => {
                for s in last(nw, sw, ne, N, SE) {
                    go(self, s);
                }
            }
            SE_CORNER => {
                for s in last(sw, se, ne, NW, E) {
                    go(self, s);
                }
            }
            NE_CORNER => go(self, side(VISITED_CORNER, SW, nw, se)),
            _ => {}
        }
        if matches!(here, QUAD | NE_CORNER) {
            for (i, s) in last(nw, se, ne, N, E).into_iter().enumerate() {
                let l = [1, 2, 2, 1][i];
                // (a hole keeps to the right of a saddle)
                let left = i % 2 == 0;
                if !self.has(q, SADDLE[l]) || self.has(q, SADDLE_LEFT[l]) == left {
                    go(self, s);
                }
            }
        }
        let north = q + self.nx;
        if self.has(north, BOUNDARY_S)
            && self.n_edge(q)
            && !self.has(north, VISITED_S)
            && nw == 1
            && ne == 1
        {
            self.start_filled(q, N, 1, true, true, levels);
        }
    }

    /// The area between two levels.
    pub fn filled(&mut self, lower: f64, upper: f64) -> Path {
        self.init_levels(lower, upper);
        self.parents = vec![None; self.z.len()];
        self.rings.clear();
        for q in 0..self.z.len() {
            rsympy_num::limit::tick();
            if self.exists(q) != 0 {
                self.quad_filled(q, [lower, upper]);
            }
        }
        let mut out = Path::default();
        for ring in self.rings.iter().filter(|r| r.hole_in.is_none()) {
            let holes = ring.children.iter().map(|c| &self.rings[*c]);
            for r in std::iter::once(ring).chain(holes) {
                for (i, p) in r.points.iter().enumerate() {
                    out.push(if i == 0 { Code::Move } else { Code::Line }, *p);
                }
                out.push(Code::Close, r.points[0]);
            }
        }
        out
    }
}
