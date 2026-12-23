//! `sympy.categories.diagram_drawing`: fits a diagram into a grid and
//! writes it for Xy-pic.

use std::rc::Rc;

use crate::compare::{SortKey, default_sort_key};
use crate::containers::dict_items;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::py::PyDict;
use crate::sets;
use crate::strategies::{PyLt, min_by_key};

use super::baseclasses::{self as base, Given, codomain, components, domain};

/// A cell: row and column.
pub type Cell = (i64, i64);

fn index_error() -> ! {
    raise(ErrorKind::IndexError, "list index out of range")
}

/// `_GrowableGrid(width, height)`: a grid of objects to which rows and
/// columns can be added on each side.
#[derive(Clone, Debug, PartialEq)]
pub struct GrowableGrid<T> {
    pub width: usize,
    pub height: usize,
    pub array: Vec<Vec<Option<T>>>,
}

impl<T: Clone> GrowableGrid<T> {
    pub fn new(width: usize, height: usize) -> GrowableGrid<T> {
        GrowableGrid {
            width,
            height,
            array: vec![vec![None; width]; height],
        }
    }

    /// The place of `[i, j]`, which may count from the end.
    fn place(&self, (i, j): Cell) -> (usize, usize) {
        let place = |n: usize, i: i64| {
            let i = if i < 0 { i + n as i64 } else { i };
            match usize::try_from(i) {
                Ok(i) if i < n => i,
                _ => index_error(),
            }
        };
        let i = place(self.array.len(), i);
        (i, place(self.array[i].len(), j))
    }

    /// `self[i, j]`.
    pub fn get(&self, at: Cell) -> Option<&T> {
        let (i, j) = self.place(at);
        self.array[i][j].as_ref()
    }

    /// `self[i, j] = value`.
    pub fn set(&mut self, at: Cell, value: Option<T>) {
        let (i, j) = self.place(at);
        self.array[i][j] = value;
    }

    pub fn append_row(&mut self) {
        self.height += 1;
        self.array.push(vec![None; self.width]);
    }

    pub fn append_column(&mut self) {
        self.width += 1;
        for row in &mut self.array {
            row.push(None);
        }
    }

    pub fn prepend_row(&mut self) {
        self.height += 1;
        self.array.insert(0, vec![None; self.width]);
    }

    pub fn prepend_column(&mut self) {
        self.width += 1;
        for row in &mut self.array {
            row.insert(0, None);
        }
    }

    /// All cells, row by row.
    fn cells(&self) -> impl Iterator<Item = Cell> + use<T> {
        let (height, width) = (self.height as i64, self.width as i64);
        (0..height).flat_map(move |i| (0..width).map(move |j| (i, j)))
    }

    /// Copies `other` to where its corner is at `(i, j)`.
    fn paste(&mut self, other: &GrowableGrid<T>, (i, j): Cell) {
        for (k, l) in other.cells() {
            self.set((i + k, j + l), other.get((k, l)).cloned());
        }
    }
}

type Grid = GrowableGrid<Expr>;

/// Morphisms and their properties.
type Morphisms = PyDict<Expr, Expr>;

/// The edges on the fringe of what is laid out.
type Fringe = Vec<(Cell, Cell)>;

fn key(e: &Expr) -> SortKey {
    default_sort_key(e, None)
}

/// `sorted(items, key=key)`.
fn sorted_by<T, K: PyLt>(items: impl IntoIterator<Item = T>, key: impl Fn(&T) -> K) -> Vec<T> {
    let mut keyed: Vec<(K, T)> = items.into_iter().map(|x| (key(&x), x)).collect();
    crate::compare::py_sort_by(&mut keyed, |a, b| a.0.py_lt(&b.0));
    keyed.into_iter().map(|(_, x)| x).collect()
}

fn sorted(items: impl IntoIterator<Item = Expr>) -> Vec<Expr> {
    sorted_by(items, key)
}

/// Lists of objects, compared as `default_sort_key` compares a list.
struct ListKey(Vec<SortKey>);

impl PyLt for ListKey {
    fn py_lt(&self, other: &Self) -> bool {
        // ((10, 0, 'list'), (len, keys), ...): the length comes first
        if self.0.len() != other.0.len() {
            return self.0.len() < other.0.len();
        }
        for (a, b) in self.0.iter().zip(&other.0) {
            if a.py_lt(b) {
                return true;
            }
            if b.py_lt(a) {
                return false;
            }
        }
        false
    }
}

fn list_key(v: &[Expr]) -> ListKey {
    ListKey(v.iter().map(key).collect())
}

/// `bool(obj)` of what is in a cell: only an empty set is false.
fn truth(o: Option<&Expr>) -> Option<&Expr> {
    o.filter(|o| !o.is_cls(C::EmptySet))
}

// Sets of objects.

/// A `frozenset` of objects.
#[derive(Clone, Debug)]
struct Objects(Vec<Expr>);

impl Objects {
    fn new(items: impl IntoIterator<Item = Expr>) -> Objects {
        let mut v = Vec::new();
        for x in items {
            if !v.contains(&x) {
                v.push(x);
            }
        }
        Objects(v)
    }

    fn contains(&self, x: &Expr) -> bool {
        self.0.contains(x)
    }

    fn within(&self, other: &Objects) -> bool {
        self.0.iter().all(|x| other.contains(x))
    }
}

impl PartialEq for Objects {
    fn eq(&self, other: &Objects) -> bool {
        self.0.len() == other.0.len() && self.within(other)
    }
}

/// Two objects, or one twice.
type Edge = Objects;

/// `[(edge, its morphisms), ...]`.
type Skeleton = Vec<(Edge, Vec<Expr>)>;

fn morphisms_of<'a>(skeleton: &'a Skeleton, edge: &Edge) -> Option<&'a Vec<Expr>> {
    skeleton.iter().find(|(e, _)| e == edge).map(|(_, m)| m)
}

/// `_juxtapose_edges`: the third edge of the triangle of two edges that
/// have one object in common.
fn juxtapose_edges(edge1: &Edge, edge2: &Edge) -> Option<Edge> {
    let common = edge1.0.iter().filter(|x| edge2.contains(x)).count();
    if common != 1 {
        return None;
    }
    let one = |a: &Edge, b: &Edge| -> Vec<Expr> {
        let rest = a.0.iter().filter(|x| !b.contains(x));
        rest.cloned().collect()
    };
    let mut both = one(edge1, edge2);
    both.extend(one(edge2, edge1));
    // (`if wv`: an edge with itself leaves nothing)
    (!both.is_empty()).then_some(Objects(both))
}

/// `_build_skeleton`: the edges between the objects, and those that would
/// close a triangle.
fn build_skeleton(morphisms: &[Expr]) -> Skeleton {
    let mut edges: Skeleton = Vec::new();
    for m in morphisms {
        let edge = Objects::new([domain(m), codomain(m)]);
        match edges.iter_mut().find(|(e, _)| *e == edge) {
            Some((_, v)) => v.push(m.clone()),
            None => edges.push((edge, vec![m.clone()])),
        }
    }
    let n = edges.len();
    for i in 0..n {
        for j in 0..n {
            if let Some(wv) = juxtapose_edges(&edges[i].0, &edges[j].0)
                && morphisms_of(&edges, &wv).is_none()
            {
                edges.push((wv, vec![]));
            }
        }
    }
    edges
}

/// Three edges.
#[derive(Clone, Debug)]
struct Triangle {
    edges: Vec<Edge>,
    objects: Objects,
    /// Those of its edges with morphisms.
    full: Vec<Edge>,
    size: usize,
}

/// `_list_triangles`, `_drop_redundant_triangles` and
/// `_compute_triangle_min_sizes`: the triangles with morphisms on two
/// edges.
fn list_triangles(skeleton: &Skeleton) -> Vec<Triangle> {
    let mut triangles: Vec<Triangle> = Vec::new();
    for (w, _) in skeleton {
        for (v, _) in skeleton {
            let Some(wv) = juxtapose_edges(w, v) else {
                continue;
            };
            if morphisms_of(skeleton, &wv).is_none() {
                continue;
            }
            let mut edges: Vec<Edge> = Vec::new();
            for e in [w.clone(), v.clone(), wv] {
                if !edges.contains(&e) {
                    edges.push(e);
                }
            }
            let same = |t: &Triangle| {
                t.edges.len() == edges.len() && edges.iter().all(|e| t.edges.contains(e))
            };
            if triangles.iter().any(same) {
                continue;
            }
            let morphisms = |e: &Edge| morphisms_of(skeleton, e).expect("an edge");
            let longest = |e: &Edge| morphisms(e).iter().map(morphism_length).max();
            triangles.push(Triangle {
                size: edges.iter().filter_map(longest).sum(),
                objects: Objects::new(edges.iter().flat_map(|e| e.0.clone())),
                full: edges
                    .iter()
                    .filter(|e| !morphisms(e).is_empty())
                    .cloned()
                    .collect(),
                edges,
            });
        }
    }
    triangles.retain(|t| t.full.len() >= 2);
    triangles
}

/// `_morphism_length`.
fn morphism_length(m: &Expr) -> usize {
    match m.cls() {
        C::CompositeMorphism => components(m).len(),
        _ => 1,
    }
}

/// `_empty_point(pt, grid)`.
fn empty_point((i, j): Cell, grid: &Grid) -> bool {
    i < 0
        || j < 0
        || i >= grid.height as i64
        || j >= grid.width as i64
        || grid.get((i, j)).is_none()
}

/// `_put_object`: puts the object in the cell, which can be one outside of
/// the grid, and gives how far everything moved.
fn put_object((mut i, mut j): Cell, obj: &Expr, grid: &mut Grid, fringe: &mut Fringe) -> Cell {
    let mut offset = (0, 0);
    if i == -1 {
        grid.prepend_row();
        i = 0;
        offset = (1, 0);
        for (a, b) in fringe.iter_mut() {
            a.0 += 1;
            b.0 += 1;
        }
    } else if i == grid.height as i64 {
        grid.append_row();
    }
    if j == -1 {
        j = 0;
        offset.1 = 1;
        grid.prepend_column();
        for (a, b) in fringe.iter_mut() {
            a.1 += 1;
            b.1 += 1;
        }
    } else if j == grid.width as i64 {
        grid.append_column();
    }
    grid.set((i, j), Some(obj.clone()));
    offset
}

/// `_choose_target_cell`: the one of two cells in which to put `obj`, the
/// first if the edge's first object has a morphism with it.
fn choose_target_cell(
    pt1: Cell,
    pt2: Cell,
    edge: (Cell, Cell),
    obj: &Expr,
    skeleton: &Skeleton,
    grid: &Grid,
) -> Option<Cell> {
    match (empty_point(pt1, grid), empty_point(pt2, grid)) {
        (true, true) => {
            let a = grid.get(edge.0).expect("an object");
            let edge = Objects::new([a.clone(), obj.clone()]);
            let there = morphisms_of(skeleton, &edge).is_some_and(|m| !m.is_empty());
            Some(if there { pt1 } else { pt2 })
        }
        (true, false) => Some(pt1),
        (false, true) => Some(pt2),
        (false, false) => None,
    }
}

/// `_find_triangle_to_weld`.
fn find_triangle_to_weld<'a>(
    triangles: &'a [Triangle],
    fringe: &Fringe,
    grid: &Grid,
) -> Option<(&'a Triangle, (Cell, Cell))> {
    let object = |at| grid.get(at).expect("an object").clone();
    for t in triangles {
        for &(a, b) in fringe {
            if t.edges.contains(&Objects::new([object(a), object(b)])) {
                return Some((t, (a, b)));
            }
        }
    }
    None
}

/// `_weld_triangle`: puts the third object of the triangle next to the
/// edge. True if there is no room, which takes the edge off the fringe.
fn weld_triangle(
    tri: &Triangle,
    (a, b): (Cell, Cell),
    fringe: &mut Fringe,
    grid: &mut Grid,
    skeleton: &Skeleton,
) -> bool {
    let object = |at| grid.get(at).expect("an object").clone();
    let edge = [object(a), object(b)];
    let Some(obj) = tri.objects.0.iter().find(|x| !edge.contains(x)).cloned() else {
        index_error()
    };
    let choose = |pt1, pt2| choose_target_cell(pt1, pt2, (a, b), &obj, skeleton, grid);
    let target = if (a.0 - b.0).abs() == 1 && (a.1 - b.1).abs() == 1 {
        // The welding edge is diagonal.
        [(a.0, b.1), (b.0, a.1)]
            .into_iter()
            .find(|at| truth(grid.get(*at)).is_none())
    } else if a.0 == b.0 {
        // Horizontal: first attempt below, then above.
        choose((a.0 + 1, a.1), (a.0 + 1, b.1)).or_else(|| choose((a.0 - 1, a.1), (a.0 - 1, b.1)))
    } else if a.1 == b.1 {
        // Vertical: first attempt to the right, then to the left.
        choose((a.0, a.1 + 1), (b.0, a.1 + 1)).or_else(|| choose((a.0, a.1 - 1), (b.0, a.1 - 1)))
    } else {
        raise(
            ErrorKind::TypeError,
            "cannot unpack non-iterable NoneType object",
        )
    };
    let Some(target) = target else {
        let i = fringe.iter().position(|e| *e == (a, b));
        fringe.remove(i.expect("an edge of the fringe"));
        return true;
    };
    let (i, j) = put_object(target, &obj, grid, fringe);
    let moved = |c: Cell| (c.0 + i, c.1 + j);
    fringe.push((moved(a), moved(target)));
    fringe.push((moved(b), moved(target)));
    false
}

/// `_pick_root_edge`: the first edge with morphisms, its objects in order.
fn pick_root_edge(tri: &Triangle) -> Vec<Expr> {
    let candidates = tri.full.iter().map(|e| sorted(e.0.iter().cloned()));
    let mut candidates = sorted_by(candidates, |e| list_key(e));
    sorted(candidates.swap_remove(0))
}

/// `_grow_pseudopod`: starts another triangle from an object that is
/// placed: puts one of its neighbours next to it, and gives the neighbour.
fn grow_pseudopod(
    triangles: &[Triangle],
    fringe: &mut Fringe,
    grid: &mut Grid,
    placed: &Objects,
) -> Option<Expr> {
    for (i, j) in grid.cells() {
        let Some(obj) = truth(grid.get((i, j))).cloned() else {
            continue;
        };
        // a triangle that has just this object in common with what is placed
        let good = |t: &&Triangle| {
            t.objects.contains(&obj) && t.objects.0.iter().all(|x| *x == obj || !placed.contains(x))
        };
        let Some(tri) = triangles.iter().find(good) else {
            continue;
        };
        let set_key = |e: &Edge| key(&sets::finite_set(e.0.clone()));
        let candidates = sorted_by(tri.full.iter().cloned(), set_key);
        let Some(edge) = candidates.iter().find(|e| e.contains(&obj)) else {
            index_error()
        };
        let Some(other) = edge.0.iter().find(|x| **x != obj) else {
            index_error()
        };
        let neighbours = [
            (i - 1, j),
            (i, j + 1),
            (i + 1, j),
            (i, j - 1),
            (i - 1, j - 1),
            (i - 1, j + 1),
            (i + 1, j - 1),
            (i + 1, j + 1),
        ];
        if let Some(pt) = neighbours.into_iter().find(|pt| empty_point(*pt, grid)) {
            let (k, l) = put_object(pt, other, grid, fringe);
            fringe.push(((i + k, j + l), (pt.0 + k, pt.1 + l)));
            return Some(other.clone());
        }
    }
    None
}

/// `layout=...` of a [`DiagramGrid`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Layout {
    Generic,
    /// `"sequential"`.
    Sequential,
}

/// `**hints` of a [`DiagramGrid`].
#[derive(Clone, Copy, Debug)]
pub struct Hints {
    pub layout: Layout,
    pub transpose: bool,
}

impl Default for Hints {
    fn default() -> Hints {
        Hints {
            layout: Layout::Generic,
            transpose: false,
        }
    }
}

/// A group of objects to keep together, with the hints for it.
#[derive(Clone, Debug)]
pub struct Group {
    /// An object, or a FiniteSet of objects.
    pub group: Expr,
    /// `None`: as the whole diagram.
    pub hints: Option<Hints>,
}

/// `DiagramGrid(diagram, groups, **hints)`: the objects of a diagram in a
/// grid.
#[derive(Clone, Debug)]
pub struct DiagramGrid {
    pub grid: GrowableGrid<Expr>,
    /// The morphisms to draw, with their properties.
    pub morphisms: PyDict<Expr, Expr>,
}

impl DiagramGrid {
    pub fn new(diagram: &Expr, groups: Option<&[Group]>, hints: Hints) -> DiagramGrid {
        let premises = simplify_morphisms(base::premises(diagram));
        let mut all = premises;
        for (m, props) in simplify_morphisms(base::conclusions(diagram)).iter() {
            all.insert(m.clone(), props.clone());
        }
        let merged: Vec<Expr> = all
            .keys()
            .filter(|m| domain(m) != codomain(m))
            .cloned()
            .collect();
        let components = connected_components(base::objects(diagram).args(), &all);
        let mut grid = if let Some(groups) = groups {
            handle_groups(diagram, groups, &merged, hints)
        } else if components.len() > 1 {
            // Disconnected components are laid out one beside the other.
            let grids: Vec<Grid> = sorted(components)
                .iter()
                .map(|c| DiagramGrid::new(c, None, hints).grid)
                .collect();
            let height = grids.iter().map(|g| g.height).max().expect("not empty");
            let mut grid = Grid::new(grids.iter().map(|g| g.width).sum(), height);
            let mut start = 0;
            for g in &grids {
                grid.paste(g, (0, start));
                start += g.width as i64;
            }
            grid
        } else if hints.layout == Layout::Sequential {
            sequential_layout(diagram, &merged)
        } else {
            generic_layout(diagram, &merged)
        };
        if hints.transpose {
            let mut turned = Grid::new(grid.height, grid.width);
            for (i, j) in grid.cells() {
                turned.set((j, i), grid.get((i, j)).cloned());
            }
            grid = turned;
        }
        DiagramGrid {
            grid,
            morphisms: all,
        }
    }

    pub fn width(&self) -> usize {
        self.grid.width
    }

    pub fn height(&self) -> usize {
        self.grid.height
    }

    /// `self[i, j]`.
    pub fn get(&self, at: Cell) -> Option<&Expr> {
        self.grid.get(at)
    }
}

/// `_simplify_morphisms`: leaves out identities, and composites without
/// properties.
fn simplify_morphisms(morphisms: &Expr) -> Morphisms {
    let kept = dict_items(morphisms)
        .into_iter()
        .filter(|(m, props)| match m.cls() {
            C::CompositeMorphism => truth(Some(props)).is_some(),
            c => c != C::IdentityMorphism,
        });
    kept.collect()
}

/// `_handle_groups`: lays out each group, and the groups as objects.
fn handle_groups(diagram: &Expr, groups: &[Group], merged: &[Expr], hints: Hints) -> Grid {
    let mut obj_groups: PyDict<Expr, Expr> = PyDict::new();
    let mut groups_grids: PyDict<Expr, Grid> = PyDict::new();
    for g in groups {
        if g.group.is_cls(C::FiniteSet) {
            for obj in g.group.args() {
                obj_groups.insert(obj.clone(), g.group.clone());
            }
            let below = base::subdiagram_from_objects(diagram, &g.group);
            let grid = DiagramGrid::new(&below, None, g.hints.unwrap_or(hints));
            groups_grids.insert(g.group.clone(), grid.grid);
        } else {
            obj_groups.insert(g.group.clone(), g.group.clone());
        }
    }
    let group_of = |o: &Expr| {
        let group = obj_groups.get(o);
        group.unwrap_or_else(|| raise(ErrorKind::KeyError, o.to_string()))
    };
    let mut between = Vec::new();
    for m in merged {
        let dom = group_of(&domain(m));
        let cod = group_of(&codomain(m));
        if dom != cod {
            between.push(base::named_morphism(dom, cod, "dummy"));
        }
    }
    let top = DiagramGrid::new(
        &base::diagram(&Given::List(between), None),
        None,
        Hints::default(),
    )
    .grid;
    let size = |at: Cell| {
        let grid = top.get(at).and_then(|g| groups_grids.get(g));
        grid.map_or((1, 1), |g| (g.height, g.width))
    };
    let (rows, columns) = (0..top.height as i64, 0..top.width as i64);
    let heights: Vec<usize> = rows
        .clone()
        .map(|i| columns.clone().map(|j| size((i, j)).0).max().unwrap_or(0))
        .collect();
    let widths: Vec<usize> = columns
        .clone()
        .map(|j| rows.clone().map(|i| size((i, j)).1).max().unwrap_or(0))
        .collect();
    let mut grid = Grid::new(widths.iter().sum(), heights.iter().sum());
    let mut row = 0;
    for i in rows {
        let mut column = 0;
        for j in columns.clone() {
            let obj = top.get((i, j));
            match obj.and_then(|g| groups_grids.get(g)) {
                Some(local) => grid.paste(local, (row, column)),
                None => grid.set((row, column), obj.cloned()),
            }
            column += widths[j as usize] as i64;
        }
        row += heights[i as usize] as i64;
    }
    grid
}

/// `_generic_layout`.
fn generic_layout(diagram: &Expr, merged: &[Expr]) -> Grid {
    let all = Objects::new(base::objects(diagram).args().iter().cloned());
    if let [only] = all.0.as_slice() {
        let mut grid = Grid::new(1, 1);
        grid.set((0, 0), Some(only.clone()));
        return grid;
    }
    let skeleton = build_skeleton(merged);
    let mut grid = Grid::new(2, 1);
    if skeleton.len() == 1 {
        // Only one morphism.
        for (j, obj) in (0..2).zip(sorted(all.0)) {
            grid.set((0, j), Some(obj));
        }
        return grid;
    }
    let mut triangles = sorted_by(list_triangles(&skeleton), |t| {
        (t.size, list_key(&sorted(t.objects.0.iter().cloned())))
    });
    let Some(first) = triangles.first() else {
        index_error()
    };
    let root = pick_root_edge(first);
    for (j, obj) in (0..).zip(&root) {
        grid.set((0, j), Some(obj.clone()));
    }
    let mut fringe: Fringe = vec![((0, 0), (0, 1))];
    let mut placed = Objects(root);
    while placed != all {
        if let Some((tri, edge)) = find_triangle_to_weld(&triangles, &fringe, &grid) {
            if weld_triangle(tri, edge, &mut fringe, &mut grid, &skeleton) {
                continue;
            }
            placed = Objects::new(placed.0.into_iter().chain(tri.objects.0.iter().cloned()));
        } else if let Some(obj) = grow_pseudopod(&triangles, &mut fringe, &mut grid, &placed) {
            placed = Objects::new(placed.0.into_iter().chain([obj]));
        } else {
            // No more triangles: the rest is laid out on its own.
            let rest = all.0.iter().filter(|x| !placed.contains(x)).cloned();
            let rest = base::subdiagram_from_objects(diagram, &sets::finite_set(rest.collect()));
            let rest = DiagramGrid::new(&rest, None, Hints::default()).grid;
            let mut last = Grid::new(grid.width + rest.width, grid.height.max(rest.height));
            // (SymPy has the width and the height the wrong way round here)
            for i in 0..grid.width as i64 {
                for j in 0..grid.height as i64 {
                    let obj = grid.get((i, j)).cloned();
                    last.set((i, j), obj);
                }
            }
            last.paste(&rest, (0, grid.width as i64));
            return last;
        }
        triangles.retain(|t| !t.objects.within(&placed));
    }
    grid
}

/// `_get_undirected_graph`: the neighbours of each object, in order.
fn undirected_graph<'a>(
    objects: &[Expr],
    morphisms: impl IntoIterator<Item = &'a Expr>,
) -> PyDict<Expr, Vec<Expr>> {
    let mut lists: PyDict<Expr, Vec<Expr>> =
        objects.iter().map(|o| (o.clone(), Vec::new())).collect();
    for m in morphisms {
        let (dom, cod) = (domain(m), codomain(m));
        for (from, to) in [(&dom, &cod), (&cod, &dom)] {
            match lists.get_mut(from) {
                Some(l) => l.push(to.clone()),
                None => raise(ErrorKind::KeyError, from.to_string()),
            }
        }
    }
    for (_, l) in lists.iter_mut() {
        *l = sorted(std::mem::take(l));
    }
    lists
}

/// `_sequential_layout`: each object's neighbours to its right.
fn sequential_layout(diagram: &Expr, merged: &[Expr]) -> Grid {
    fn place(pt: Cell, lists: &PyDict<Expr, Vec<Expr>>, grid: &mut Grid, placed: &mut Vec<Expr>) {
        let mut at = (pt.0, pt.1 + 1);
        let obj = grid.get(pt).expect("an object").clone();
        for next in lists.get(&obj).expect("an object") {
            if placed.contains(next) {
                continue;
            }
            put_object(at, next, grid, &mut Vec::new());
            placed.push(next.clone());
            place(at, lists, grid, placed);
            at.0 += 1;
        }
    }
    let objects = base::objects(diagram).args();
    let lists = undirected_graph(objects, merged);
    // An object with as few neighbours as possible.
    let root = min_by_key(sorted(objects.iter().cloned()), |x| {
        lists.get(x).expect("an object").len()
    });
    let mut grid = Grid::new(1, 1);
    grid.set((0, 0), Some(root.clone()));
    place((0, 0), &lists, &mut grid, &mut vec![root]);
    grid
}

/// `_get_connected_components`: a diagram for each.
fn connected_components(objects: &[Expr], morphisms: &Morphisms) -> Vec<Expr> {
    fn visit(o: &Expr, lists: &PyDict<Expr, Vec<Expr>>, seen: &mut Vec<Expr>) {
        seen.push(o.clone());
        for next in lists.get(o).expect("an object") {
            if !seen.contains(next) {
                visit(next, lists, seen);
            }
        }
    }
    let lists = undirected_graph(objects, morphisms.keys());
    let mut seen: Vec<Expr> = Vec::new();
    let mut found = Vec::new();
    for o in lists.keys() {
        if seen.contains(o) {
            continue;
        }
        let start = seen.len();
        visit(o, &lists, &mut seen);
        let component = &seen[start..];
        let within = |m: &Expr| component.contains(&domain(m)) && component.contains(&codomain(m));
        let mut inside: Vec<(Expr, Expr)> = morphisms
            .iter()
            .filter(|(m, _)| within(m))
            .map(|(m, props)| (m.clone(), props.clone()))
            .collect();
        if let [only] = component {
            // An identity, so that the diagram has the object.
            inside.push((base::identity_morphism(only), s::empty_set()));
        }
        found.push(base::diagram(&Given::Dict(inside), None));
    }
    found
}

/// `ArrowStringDescription(...)`: an arrow for Xy-pic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArrowStringDescription {
    pub unit: String,
    /// `"^"`, `"_"` or nothing.
    pub curving: String,
    /// (Not used if there is no `curving`.)
    pub curving_amount: Option<i64>,
    pub looping_start: String,
    pub looping_end: String,
    pub horizontal_direction: String,
    pub vertical_direction: String,
    pub label_position: String,
    pub label: String,
    pub label_displacement: String,
    pub arrow_style: String,
    /// The label stays where the arrows around it had it put.
    pub forced_label_position: bool,
}

/// `str(self)`.
impl std::fmt::Display for ArrowStringDescription {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("\\ar")?;
        if !self.curving.is_empty() {
            let Some(amount) = self.curving_amount else {
                raise(
                    ErrorKind::TypeError,
                    "%d format: a real number is required, not str",
                )
            };
            write!(f, "@/{}{amount}{}/", self.curving, self.unit)?;
        }
        if !self.looping_start.is_empty() && !self.looping_end.is_empty() {
            write!(f, "@({},{})", self.looping_start, self.looping_end)?;
        }
        if !self.arrow_style.is_empty() {
            write!(f, "@{}", self.arrow_style)?;
        }
        write!(
            f,
            "[{}{}]{}{}{{{}}}",
            self.horizontal_direction,
            self.vertical_direction,
            self.label_position,
            self.label_displacement,
            self.label
        )
    }
}

/// A function that changes the look of an arrow.
pub type ArrowFormatter = Rc<dyn Fn(&mut ArrowStringDescription)>;

/// `XypicDiagramDrawer()`: writes a diagram that is laid out for Xy-pic.
#[derive(Clone)]
pub struct XypicDiagramDrawer {
    pub unit: String,
    pub default_curving_amount: i64,
    pub default_curving_step: i64,
    /// For the morphisms with a property of this name.
    pub arrow_formatters: Vec<(String, ArrowFormatter)>,
    pub default_arrow_formatter: Option<ArrowFormatter>,
}

impl Default for XypicDiagramDrawer {
    fn default() -> XypicDiagramDrawer {
        XypicDiagramDrawer {
            unit: "mm".to_string(),
            default_curving_amount: 3,
            default_curving_step: 4,
            arrow_formatters: Vec::new(),
            default_arrow_formatter: None,
        }
    }
}

/// What is known while the arrows of a diagram are made.
struct Drawing<'a> {
    grid: &'a DiagramGrid,
    coords: PyDict<Expr, Cell>,
    arrows: PyDict<Expr, ArrowStringDescription>,
}

const UP: &str = "^";
const DOWN: &str = "_";

fn latex(e: &Expr) -> String {
    let _ = e;
    not_ported("sympy.printing.latex")
}

/// `latex(Symbol(name))`.
fn latex_name(name: &str) -> String {
    latex(&crate::symbol::symbol(name))
}

impl Drawing<'_> {
    fn at(&self, obj: &Expr) -> Cell {
        match self.coords.get(obj) {
            Some(at) => *at,
            None => raise(ErrorKind::KeyError, obj.to_string()),
        }
    }

    fn there(&self, at: Cell) -> bool {
        truth(self.grid.get(at)).is_some()
    }

    /// `_process_loop_morphism`: where a loop at `(i, j)` has the most room.
    fn loop_ends(&self, (i, j): Cell) -> (&'static str, &'static str) {
        const ENDS: [(&str, &str); 4] = [("r", "u"), ("u", "l"), ("l", "d"), ("d", "r")];
        let mut quadrant = [0; 4];
        let obj = self.grid.get((i, j)).expect("an object");
        for (m, arrow) in self.arrows.iter() {
            let (out, into) = (domain(m) == *obj, codomain(m) == *obj);
            let (end_i, end_j) = match (out, into) {
                (true, true) => {
                    let ends = (arrow.looping_start.as_str(), arrow.looping_end.as_str());
                    if let Some(k) = ENDS.iter().position(|e| *e == ends) {
                        quadrant[k] += 1;
                    }
                    continue;
                }
                (true, false) => self.at(&codomain(m)),
                (false, true) => self.at(&domain(m)),
                _ => continue,
            };
            let (d_i, d_j) = (end_i - i, end_j - j);
            // The quadrants on both sides of the arrow: where it goes if it
            // is curved up, and if it is curved down.
            let (first, second) = match (d_i.signum(), d_j.signum()) {
                (1, 1) => (0, 0),
                (1, -1) => (1, 1),
                (-1, -1) => (2, 2),
                (-1, 1) => (3, 3),
                (0, 1) if out => (0, 3),
                (0, 1) => (3, 0),
                (0, _) if out => (2, 1),
                (0, _) => (1, 2),
                (-1, _) if out => (1, 0),
                (-1, _) => (0, 1),
                (_, _) if out => (3, 2),
                (_, _) => (2, 3),
            };
            if first == second {
                quadrant[first] += 1;
            } else {
                match arrow.curving.as_str() {
                    UP => quadrant[first] += 1,
                    DOWN => quadrant[second] += 1,
                    "" => {
                        quadrant[first] += 1;
                        quadrant[second] += 1;
                    }
                    _ => {}
                }
            }
        }
        // (the first of the freest)
        ENDS[min_by_key(0..4usize, |k| quadrant[*k])]
    }

    /// `_process_horizontal_morphism` and `_process_vertical_morphism`: how
    /// to curve an arrow that passes the cells `between`, and where its
    /// label goes. `across` is the coordinate in which the others leave the
    /// line, `along` the one on it.
    fn curve(
        &mut self,
        between: Vec<Cell>,
        backwards: bool,
        across: fn(Cell) -> i64,
        along: fn(Cell) -> i64,
        vertical: bool,
    ) -> &'static str {
        // up and down, or left and right
        let (mut before, mut after) = (0, 0);
        let mut straight = Vec::new();
        for at in between {
            let Some(obj) = truth(self.grid.get(at)) else {
                continue;
            };
            for (m, arrow) in self.arrows.iter() {
                let end = if domain(m) == *obj {
                    self.at(&codomain(m))
                } else if codomain(m) == *obj {
                    self.at(&domain(m))
                } else {
                    continue;
                };
                match (across(end) - across(at)).signum() {
                    1 => after += 1,
                    -1 => before += 1,
                    _ if arrow.curving.is_empty() => straight.push(m.clone()),
                    _ => {}
                }
            }
        }
        // On the way of a horizontal arrow "^" is above it; on that of a
        // vertical one that goes down, "^" is to its right.
        let other = |p| if p == UP { DOWN } else { UP };
        let side = if (before < after) != vertical {
            UP
        } else {
            DOWN
        };
        // The labels of the straight arrows below go to the other side.
        for m in straight {
            let forward = along(self.at(&domain(&m))) < along(self.at(&codomain(&m)));
            let arrow = self.arrows.get_mut(&m).expect("an arrow");
            arrow.label_position = (if forward { other(side) } else { side }).to_string();
            arrow.forced_label_position = true;
        }
        if backwards { other(side) } else { side }
    }

    /// `_push_labels_out`: puts labels where nothing is, if there is
    /// something on the other side.
    fn push_labels_out(&mut self) {
        let mut moved = Vec::new();
        for (m, arrow) in self.arrows.iter() {
            let (dom, cod) = (domain(m), codomain(m));
            if !arrow.curving.is_empty() || arrow.forced_label_position || dom == cod {
                continue;
            }
            let (dom, cod) = (self.at(&dom), self.at(&cod));
            let ((free1, free2, backwards), pos1, pos2) = if dom.0 == cod.0 {
                (self.free_horizontal(dom, cod), UP, DOWN)
            } else if dom.1 == cod.1 {
                (self.free_vertical(dom, cod), DOWN, UP)
            } else {
                (self.free_diagonal(dom, cod), UP, DOWN)
            };
            let (pos1, pos2) = if backwards {
                (pos2, pos1)
            } else {
                (pos1, pos2)
            };
            if free1 != free2 {
                moved.push((m.clone(), if free1 { pos1 } else { pos2 }));
            }
        }
        for (m, position) in moved {
            let arrow = self.arrows.get_mut(&m).expect("an arrow");
            arrow.label_position = position.to_string();
        }
    }

    /// `_check_free_space_horizontal`: free above, free below, backwards.
    fn free_horizontal(&self, dom: Cell, cod: Cell) -> (bool, bool, bool) {
        let mut cells = dom.1.min(cod.1)..=dom.1.max(cod.1);
        let i = dom.0;
        // (SymPy has it free above if everything there is taken)
        let up = i == 0 || cells.clone().all(|j| self.there((i - 1, j)));
        let down = i == self.grid.height() as i64 - 1 || !cells.any(|j| self.there((i + 1, j)));
        (up, down, dom.1 >= cod.1)
    }

    /// `_check_free_space_vertical`: free on the left, on the right,
    /// backwards.
    fn free_vertical(&self, dom: Cell, cod: Cell) -> (bool, bool, bool) {
        let mut cells = dom.0.min(cod.0)..=dom.0.max(cod.0);
        let j = dom.1;
        let left = j == 0 || !cells.clone().any(|i| self.there((i, j - 1)));
        let right = j == self.grid.width() as i64 - 1 || !cells.any(|i| self.there((i, j + 1)));
        (left, right, dom.0 >= cod.0)
    }

    /// `_check_free_space_diagonal`: free above, free below, backwards.
    fn free_diagonal(&self, dom: Cell, cod: Cell) -> (bool, bool, bool) {
        // From the upper to the lower end.
        let (start, end) = if dom.0 < cod.0 {
            (dom, cod)
        } else {
            (cod, dom)
        };
        let slope = |(i, j): Cell| (i - start.0) as f64 / (j - start.1) as f64;
        let alpha = slope(end).abs();
        let (mut up, mut down) = (true, true);
        let range = |a: i64, b: i64| a.min(b)..=a.max(b);
        for i in range(start.0, end.0) {
            for j in range(start.1, end.1) {
                if !up && !down {
                    break;
                }
                if (i, j) == start || !self.there((i, j)) {
                    continue;
                }
                if j == start.1 || slope((i, j)).abs() > alpha {
                    down = false;
                } else if slope((i, j)).abs() < alpha {
                    up = false;
                }
            }
        }
        (up, down, dom.1 > cod.1)
    }
}

/// `_morphism_sort_key`: straight arrows first, the shortest first, then
/// the diagonal ones, then loops.
fn morphism_sort_key(m: &Expr, dom: Cell, cod: Cell) -> (i64, (i64, SortKey)) {
    let (kind, length) = if domain(m) == codomain(m) {
        (3, 0)
    } else if cod.0 == dom.0 {
        (1, (cod.1 - dom.1).abs())
    } else if cod.1 == dom.1 {
        (1, (cod.0 - dom.0).abs())
    } else {
        (2, 0)
    };
    (kind, (length, key(m)))
}

impl XypicDiagramDrawer {
    pub fn new() -> XypicDiagramDrawer {
        XypicDiagramDrawer::default()
    }

    /// `_process_morphism`: the arrow of the next morphism.
    fn process_morphism(&self, drawing: &mut Drawing, m: &Expr) -> ArrowStringDescription {
        let (dom, cod) = (domain(m), codomain(m));
        let (from, to) = (drawing.at(&dom), drawing.at(&cod));
        let (delta_i, delta_j) = (to.0 - from.0, to.1 - from.1);
        let repeat = |times: i64, positive: &str, negative: &str| {
            let step = if times > 0 { positive } else { negative };
            step.repeat(times.unsigned_abs() as usize)
        };
        let mut curving = "";
        let mut label_position = UP;
        let mut looping = ("", "");
        if (delta_i, delta_j) == (0, 0) {
            looping = drawing.loop_ends(from);
        } else if delta_i == 0 && delta_j.abs() > 1 {
            let cells = (from.1.min(to.1) + 1..from.1.max(to.1)).map(|k| (from.0, k));
            curving = drawing.curve(cells.collect(), delta_j < 0, |c| c.0, |c| c.1, false);
            label_position = curving;
        } else if delta_j == 0 && delta_i.abs() > 1 {
            let cells = (from.0.min(to.0) + 1..from.0.max(to.0)).map(|k| (k, from.1));
            curving = drawing.curve(cells.collect(), delta_i < 0, |c| c.1, |c| c.0, true);
            label_position = curving;
        }
        // The arrows that are there between the two objects.
        let ends = |a: &Expr| (domain(a), codomain(a));
        let both = Objects::new([dom.clone(), cod.clone()]);
        let count = drawing
            .arrows
            .keys()
            .filter(|a| Objects::new([domain(a), codomain(a)]) == both)
            .count() as i64;
        let amount = |n: i64| Some(self.default_curving_amount + n * self.default_curving_step);
        let mut curving_amount = None;
        if !curving.is_empty() {
            curving_amount = amount(count);
        } else if count > 0 {
            curving = UP;
            let this_way = (dom.clone(), cod.clone());
            let same = drawing
                .arrows
                .iter()
                .filter(|(a, arrow)| ends(a) == this_way && arrow.curving == curving);
            curving_amount = amount(same.count() as i64);
        }
        let label = match m.cls() {
            C::IdentityMorphism => format!("id_{{%s}}{}", latex(&dom)),
            C::CompositeMorphism => {
                let names = components(m).iter().map(|c| latex_name(component_name(c)));
                let mut names: Vec<String> = names.collect();
                names.reverse();
                names.join("\\circ ")
            }
            _ => latex_name(base::name(m)),
        };
        ArrowStringDescription {
            unit: self.unit.clone(),
            curving: curving.to_string(),
            curving_amount,
            looping_start: looping.0.to_string(),
            looping_end: looping.1.to_string(),
            horizontal_direction: repeat(delta_j, "r", "l"),
            vertical_direction: repeat(delta_i, "d", "u"),
            label_position: label_position.to_string(),
            label,
            label_displacement: String::new(),
            arrow_style: String::new(),
            forced_label_position: false,
        }
    }

    /// `draw(diagram, grid, masked, diagram_format)`: the diagram in Xy-pic,
    /// without the morphisms in `masked`.
    pub fn draw(
        &self,
        diagram: &Expr,
        grid: &DiagramGrid,
        masked: &[Expr],
        diagram_format: &str,
    ) -> String {
        let mut coords = PyDict::new();
        for at in grid.grid.cells() {
            if let Some(obj) = truth(grid.get(at)) {
                coords.insert(obj.clone(), at);
            }
        }
        let mut drawing = Drawing {
            grid,
            coords,
            arrows: PyDict::new(),
        };
        let shown = grid.morphisms.keys().filter(|m| !masked.contains(m));
        let morphisms = sorted_by(shown.cloned(), |m| {
            morphism_sort_key(m, drawing.at(&domain(m)), drawing.at(&codomain(m)))
        });
        for m in &morphisms {
            let mut arrow = self.process_morphism(&mut drawing, m);
            if let Some(formatter) = &self.default_arrow_formatter {
                formatter(&mut arrow);
            }
            for prop in grid.morphisms.get(m).expect("a morphism").args() {
                let Some(name) = prop.name() else {
                    raise(
                        ErrorKind::AttributeError,
                        format!("'{}' object has no attribute 'name'", prop.class_name()),
                    )
                };
                if let Some((_, f)) = self.arrow_formatters.iter().find(|(n, _)| n == name) {
                    f(&mut arrow);
                }
            }
            drawing.arrows.insert(m.clone(), arrow);
        }
        drawing.push_labels_out();
        build_xypic_string(diagram, &drawing, &morphisms, diagram_format)
    }
}

/// `component.name`.
fn component_name(m: &Expr) -> &str {
    if m.is_cls(C::NamedMorphism) {
        base::name(m)
    } else {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'name'", m.class_name()),
        )
    }
}

/// `_build_xypic_string`.
fn build_xypic_string(
    diagram: &Expr,
    drawing: &Drawing,
    morphisms: &[Expr],
    diagram_format: &str,
) -> String {
    let objects = base::objects(diagram).args();
    if let Some(m) = morphisms.iter().find(|m| !objects.contains(&domain(m))) {
        raise(ErrorKind::KeyError, domain(m).to_string());
    }
    let (height, width) = (drawing.grid.height(), drawing.grid.width());
    let mut result = format!("\\xymatrix{diagram_format}{{\n");
    for i in 0..height {
        for j in 0..width {
            if let Some(obj) = truth(drawing.grid.get((i as i64, j as i64))) {
                result += &latex(obj);
                result.push(' ');
                if !objects.contains(obj) {
                    raise(ErrorKind::KeyError, obj.to_string());
                }
                for m in morphisms.iter().filter(|m| domain(m) == *obj) {
                    result += &drawing.arrows.get(m).expect("an arrow").to_string();
                    result.push(' ');
                }
            }
            if j + 1 < width {
                result += "& ";
            }
        }
        if i + 1 < height {
            result += "\\\\";
        }
        result.push('\n');
    }
    result += "}\n";
    result
}

/// `xypic_draw_diagram(diagram, masked, diagram_format, groups, **hints)`.
pub fn xypic_draw_diagram(
    diagram: &Expr,
    masked: &[Expr],
    diagram_format: &str,
    groups: Option<&[Group]>,
    hints: Hints,
) -> String {
    let grid = DiagramGrid::new(diagram, groups, hints);
    XypicDiagramDrawer::new().draw(diagram, &grid, masked, diagram_format)
}
