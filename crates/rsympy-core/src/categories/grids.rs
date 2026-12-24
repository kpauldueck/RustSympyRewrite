//! The objects of `sympy.categories.diagram_drawing` as Python has them:
//! grids, arrows and the drawer, with their attributes.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, type_error, type_name};
use crate::parsing::instance::Instance;
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, given};
use crate::py::PyDict;
use crate::sets;

use super::baseclasses as base;
use super::diagram_drawing::{
    ArrowFormatter, ArrowStringDescription, Cell, DiagramGrid, Group, GrowableGrid, Hints, Layout,
    XypicDiagramDrawer, xypic_draw_diagram,
};

const GROWABLE: &str = "sympy.categories.diagram_drawing._GrowableGrid";
const GRID: &str = "sympy.categories.diagram_drawing.DiagramGrid";
const ARROW: &str = "sympy.categories.diagram_drawing.ArrowStringDescription";
const DRAWER: &str = "sympy.categories.diagram_drawing.XypicDiagramDrawer";
pub(crate) const CLASSES: [&str; 4] = [GROWABLE, GRID, ARROW, DRAWER];

/// The attributes of an arrow that `ArrowStringDescription(...)` is given.
const ARROW_PARAMS: [&str; 9] = [
    "unit",
    "curving",
    "curving_amount",
    "looping_start",
    "looping_end",
    "horizontal_direction",
    "vertical_direction",
    "label_position",
    "label",
];

fn int(i: i64) -> Obj {
    Obj::Int(i.into())
}

fn text(o: &Obj) -> String {
    match o {
        Obj::Str(s) => s.to_string(),
        o => not_ported(format!("a {} for a string of an arrow", type_name(o))),
    }
}

fn small(o: &Obj) -> i64 {
    match o {
        Obj::Int(i) => i
            .as_i64()
            .unwrap_or_else(|| not_ported("a size this large")),
        o => not_ported(format!("a {} for an int", type_name(o))),
    }
}

/// `(i, j)`.
fn cell(o: &Obj) -> Cell {
    match o {
        Obj::Tuple(t) if t.len() == 2 => (small(&t[0]), small(&t[1])),
        _ => not_ported("an index of a grid that is no pair"),
    }
}

fn write_array<T>(grid: &GrowableGrid<T>, value: impl Fn(&T) -> Obj) -> Obj {
    let row = |r: &Vec<Option<T>>| {
        Obj::list(
            r.iter()
                .map(|o| o.as_ref().map_or(Obj::None, &value))
                .collect(),
        )
    };
    Obj::list(grid.array.iter().map(row).collect())
}

/// A `_GrowableGrid`.
fn write_grid<T>(grid: &GrowableGrid<T>, value: impl Fn(&T) -> Obj) -> Rc<Instance> {
    let attributes = vec![
        ("_width", int(grid.width as i64)),
        ("_height", int(grid.height as i64)),
        ("_array", write_array(grid, value)),
    ];
    Instance::new(GROWABLE, Obj::None, attributes)
}

fn read_grid(i: &Instance) -> GrowableGrid<Obj> {
    let row = |r: &Obj| {
        let items = dispatch::iterate(r).into_iter();
        items
            .map(|o| (!matches!(o, Obj::None)).then_some(o))
            .collect()
    };
    let size = |name| small(&i.get(name)).try_into().expect("a size");
    GrowableGrid {
        width: size("_width"),
        height: size("_height"),
        array: dispatch::iterate(&i.get("_array"))
            .iter()
            .map(row)
            .collect(),
    }
}

fn expr(o: Obj) -> Expr {
    match o {
        Obj::Expr(e) => e,
        o => not_ported(format!("a {} in a DiagramGrid", type_name(&o))),
    }
}

fn read_diagram_grid(i: &Instance) -> DiagramGrid {
    let Obj::Inst(grid) = i.get("_grid") else {
        not_ported("a DiagramGrid with another grid");
    };
    let grid = read_grid(&grid);
    let row = |r: Vec<Option<Obj>>| r.into_iter().map(|o| o.map(expr)).collect();
    let mut morphisms = PyDict::new();
    let Obj::Dict(d) = i.get("_morphisms") else {
        not_ported("a DiagramGrid without a dict of morphisms");
    };
    for (m, props) in d.borrow().iter() {
        morphisms.insert(expr(m.clone()), expr(props.clone()));
    }
    DiagramGrid {
        grid: GrowableGrid {
            width: grid.width,
            height: grid.height,
            array: grid.array.into_iter().map(row).collect(),
        },
        morphisms,
    }
}

fn write_diagram_grid(g: &DiagramGrid) -> Obj {
    let morphisms = g.morphisms.iter();
    let morphisms = morphisms.map(|(m, p)| (Obj::Expr(m.clone()), Obj::Expr(p.clone())));
    let grid = write_grid(&g.grid, |e| Obj::Expr(e.clone()));
    let attributes = vec![
        (
            "_morphisms",
            Obj::Dict(Rc::new(RefCell::new(morphisms.collect()))),
        ),
        ("_grid", Obj::Inst(grid)),
    ];
    Obj::Inst(Instance::new(GRID, Obj::None, attributes))
}

fn read_arrow(i: &Instance) -> ArrowStringDescription {
    let get = |name| text(&i.get(name));
    // (written only if it is true)
    let optional = |name| match i.get(name) {
        Obj::None => String::new(),
        o => text(&o),
    };
    ArrowStringDescription {
        unit: optional("unit"),
        curving: optional("curving"),
        curving_amount: match i.get("curving_amount") {
            Obj::Str(_) | Obj::None => None,
            o => Some(small(&o)),
        },
        looping_start: optional("looping_start"),
        looping_end: optional("looping_end"),
        horizontal_direction: get("horizontal_direction"),
        vertical_direction: get("vertical_direction"),
        label_position: get("label_position"),
        label: get("label"),
        label_displacement: get("label_displacement"),
        arrow_style: get("arrow_style"),
        forced_label_position: i.get("forced_label_position").truthy(),
    }
}

fn write_arrow(a: &ArrowStringDescription) -> Rc<Instance> {
    let attributes = vec![
        ("unit", Obj::str(&a.unit)),
        ("curving", Obj::str(&a.curving)),
        ("curving_amount", a.curving_amount.map_or(Obj::str(""), int)),
        ("looping_start", Obj::str(&a.looping_start)),
        ("looping_end", Obj::str(&a.looping_end)),
        ("horizontal_direction", Obj::str(&a.horizontal_direction)),
        ("vertical_direction", Obj::str(&a.vertical_direction)),
        ("label_position", Obj::str(&a.label_position)),
        ("label", Obj::str(&a.label)),
        ("label_displacement", Obj::str(&a.label_displacement)),
        ("arrow_style", Obj::str(&a.arrow_style)),
        ("forced_label_position", Obj::Bool(a.forced_label_position)),
    ];
    Instance::new(ARROW, Obj::None, attributes)
}

/// A Python function that changes an arrow.
fn formatter(f: Obj) -> ArrowFormatter {
    Rc::new(move |arrow| {
        let i = write_arrow(arrow);
        dispatch::call(&f, vec![Obj::Inst(i.clone())], vec![]);
        *arrow = read_arrow(&i);
    })
}

/// `**hints`. (Others than these change nothing.)
fn hints(pairs: impl IntoIterator<Item = (String, Obj)>) -> Hints {
    let mut hints = Hints::default();
    for (name, v) in pairs {
        match name.as_str() {
            "layout" => match &v {
                Obj::Str(s) if &**s == "sequential" => hints.layout = Layout::Sequential,
                _ => not_ported("a DiagramGrid with another layout"),
            },
            "transpose" => hints.transpose = v.truthy(),
            _ => {}
        }
    }
    hints
}

/// The hints of one group: a dict, or nothing for the diagram's.
fn local_hints(o: &Obj) -> Option<Hints> {
    match o {
        o if !o.truthy() => None,
        Obj::Dict(d) => Some(hints(d.borrow().iter().map(|(k, v)| (text(k), v.clone())))),
        o => not_ported(format!("a {} as the hints of a group", type_name(o))),
    }
}

/// `groups`, or `None` if they change nothing.
fn groups(o: Option<Obj>, diagram: &Expr) -> Option<Vec<Group>> {
    let o = given(o)?;
    let group = |g: &Obj| match g {
        Obj::Expr(e) if matches!(e.cls(), C::FiniteSet | C::CategoryObject | C::Symbol) => {
            e.clone()
        }
        // FiniteSet(*group) if iterable(group)
        Obj::List(_) | Obj::Tuple(_) | Obj::Set(_) => {
            let items = dispatch::iterate(g);
            sets::finite_set(items.iter().map(eval::sympify_expr).collect())
        }
        g => not_ported(format!("a {} as a group", type_name(g))),
    };
    let plain = |items: &[Obj]| -> Vec<Group> {
        let items = items.iter().map(|g| Group {
            group: group(g),
            hints: None,
        });
        items.collect()
    };
    let groups = match &o {
        Obj::Expr(e) if e == base::objects(diagram) => return None,
        Obj::Expr(e) if matches!(e.cls(), C::FiniteSet | C::EmptySet) => {
            let items: Vec<Obj> = e.args().iter().cloned().map(Obj::Expr).collect();
            plain(&items)
        }
        Obj::List(_) | Obj::Tuple(_) => plain(&dispatch::iterate(&o)),
        Obj::Dict(d) => {
            let d = d.borrow();
            let items = d.iter().map(|(g, h)| match g {
                // (a key is not made a FiniteSet before it is laid out)
                Obj::Expr(_) => Group {
                    group: group(g),
                    hints: local_hints(h),
                },
                _ => not_ported("a tuple as a group with hints"),
            });
            items.collect()
        }
        o => not_ported(format!("a {} of groups", type_name(o))),
    };
    (!groups.is_empty()).then_some(groups)
}

fn diagram(o: Option<Obj>) -> Expr {
    let d = basic(o, "DiagramGrid");
    if !d.is_cls(C::Diagram) {
        not_ported(format!("a DiagramGrid of a {}", d.class_name()));
    }
    d
}

/// `masked`: the morphisms not to draw.
fn masked(o: Option<Obj>) -> Vec<Expr> {
    match given(o) {
        None => vec![],
        Some(o @ (Obj::List(_) | Obj::Tuple(_))) => {
            dispatch::iterate(&o).into_iter().map(expr).collect()
        }
        Some(Obj::Expr(e)) if matches!(e.cls(), C::FiniteSet | C::EmptySet) => e.args().to_vec(),
        Some(o) => not_ported(format!("a {} of masked morphisms", type_name(&o))),
    }
}

/// Calls the class or function `name` of the module.
pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "_GrowableGrid" => {
            let [width, height] = args.bind(["width", "height"], 2);
            let size = |o: Option<Obj>| small(&o.expect("required")).max(0) as usize;
            let grid = GrowableGrid::<Obj>::new(size(width), size(height));
            Obj::Inst(write_grid(&grid, Obj::clone))
        }
        "ArrowStringDescription" => {
            let values = args.bind(ARROW_PARAMS, 9);
            let values = values.map(|v| v.expect("required"));
            let mut attributes: Vec<(&str, Obj)> = ARROW_PARAMS.into_iter().zip(values).collect();
            attributes.extend([
                ("label_displacement", Obj::str("")),
                ("arrow_style", Obj::str("")),
                ("forced_label_position", Obj::Bool(false)),
            ]);
            Obj::Inst(Instance::new(ARROW, Obj::None, attributes))
        }
        "XypicDiagramDrawer" => {
            args.bind::<0>([], 0);
            let drawer = XypicDiagramDrawer::new();
            let attributes = vec![
                ("unit", Obj::str(&drawer.unit)),
                ("default_curving_amount", int(drawer.default_curving_amount)),
                ("default_curving_step", int(drawer.default_curving_step)),
                (
                    "arrow_formatters",
                    Obj::Dict(Rc::new(RefCell::new(vec![].into()))),
                ),
                ("default_arrow_formatter", Obj::None),
            ];
            Obj::Inst(Instance::new(DRAWER, Obj::None, attributes))
        }
        "DiagramGrid" => {
            let hints = hints(own_hints(&mut args, &["diagram", "groups"]));
            let [d, g] = args.bind(["diagram", "groups"], 1);
            let d = diagram(d);
            write_diagram_grid(&DiagramGrid::new(&d, groups(g, &d).as_deref(), hints))
        }
        "xypic_draw_diagram" => {
            const PARAMS: [&str; 4] = ["diagram", "masked", "diagram_format", "groups"];
            let hints = hints(own_hints(&mut args, &PARAMS));
            let [d, m, format, g] = args.bind(PARAMS, 1);
            let d = diagram(d);
            let format = format.map_or_else(String::new, |f| text(&f));
            let groups = groups(g, &d);
            Obj::str(&xypic_draw_diagram(
                &d,
                &masked(m),
                &format,
                groups.as_deref(),
                hints,
            ))
        }
        _ => return Err(args),
    })
}

/// The keyword arguments that are no parameters.
fn own_hints(args: &mut Args, params: &[&str]) -> Vec<(String, Obj)> {
    let kw = std::mem::take(&mut args.kw);
    let (kw, hints) = kw
        .into_iter()
        .partition(|(k, _)| params.contains(&k.as_str()));
    args.kw = kw;
    hints
}

pub(super) fn method(i: &Instance, name: &str, mut args: Args) -> Result<Obj, Args> {
    match (i.path(), name) {
        (GROWABLE, "append_row" | "append_column" | "prepend_row" | "prepend_column") => {
            args.bind::<0>([], 0);
            let mut grid = read_grid(i);
            match name {
                "append_row" => grid.append_row(),
                "append_column" => grid.append_column(),
                "prepend_row" => grid.prepend_row(),
                _ => grid.prepend_column(),
            }
            i.set("_width", int(grid.width as i64));
            i.set("_height", int(grid.height as i64));
            i.set("_array", write_array(&grid, Obj::clone));
            Ok(Obj::None)
        }
        (DRAWER, "draw") => {
            let [d, grid, m, format] =
                args.bind(["diagram", "grid", "masked", "diagram_format"], 2);
            let grid = match &grid {
                Some(Obj::Inst(g)) if g.is(GRID) => read_diagram_grid(g),
                _ => type_error("draw takes a DiagramGrid"),
            };
            let arrow_formatters = match i.get("arrow_formatters") {
                Obj::Dict(d) => {
                    let d = d.borrow();
                    let pairs = d.iter().map(|(k, f)| (text(k), formatter(f.clone())));
                    pairs.collect()
                }
                o => not_ported(format!("a {} of arrow formatters", type_name(&o))),
            };
            let default = i.get("default_arrow_formatter");
            let drawer = XypicDiagramDrawer {
                unit: text(&i.get("unit")),
                default_curving_amount: small(&i.get("default_curving_amount")),
                default_curving_step: small(&i.get("default_curving_step")),
                arrow_formatters,
                default_arrow_formatter: default.truthy().then(|| formatter(default)),
            };
            let format = format.map_or_else(String::new, |f| text(&f));
            Ok(Obj::str(&drawer.draw(
                &diagram(d),
                &grid,
                &masked(m),
                &format,
            )))
        }
        _ => Err(args),
    }
}

pub(super) fn attribute(i: &Instance, name: &str) -> Option<Obj> {
    Some(match (i.path(), name) {
        (GROWABLE, "width") => i.get("_width"),
        (GROWABLE, "height") => i.get("_height"),
        (GRID, "morphisms") => i.get("_morphisms"),
        (GRID, "width" | "height") => match i.get("_grid") {
            Obj::Inst(g) => return attribute(&g, name),
            _ => not_ported("a DiagramGrid with another grid"),
        },
        _ => return None,
    })
}

/// `grid[i, j]`.
pub(super) fn subscript(i: &Instance, at: &Obj) -> Option<Obj> {
    match i.path() {
        GROWABLE => Some(read_grid(i).get(cell(at)).cloned().unwrap_or(Obj::None)),
        GRID => match i.get("_grid") {
            Obj::Inst(g) => subscript(&g, at),
            _ => not_ported("a DiagramGrid with another grid"),
        },
        _ => None,
    }
}

/// `grid[i, j] = value`.
pub(super) fn set_subscript(i: &Instance, at: &Obj, value: &Obj) -> bool {
    if !i.is(GROWABLE) {
        return false;
    }
    let mut grid = read_grid(i);
    let value = (!matches!(value, Obj::None)).then(|| value.clone());
    grid.set(cell(at), value);
    i.set("_array", write_array(&grid, Obj::clone));
    true
}

/// `str(o)` of the classes that have a `__str__`.
pub(super) fn str(i: &Instance) -> Option<String> {
    match i.path() {
        ARROW => Some(read_arrow(i).to_string()),
        GRID => {
            let Obj::Inst(grid) = i.get("_grid") else {
                raise(ErrorKind::AttributeError, "'_grid'");
            };
            Some(crate::printing::obj_from_py(&grid.get("_array")).to_string())
        }
        _ => None,
    }
}

/// The rows of a DiagramGrid, for the printers.
pub(crate) fn cells(i: &Instance) -> Option<Vec<Vec<Option<Expr>>>> {
    i.is(GRID).then(|| read_diagram_grid(i).grid.array)
}
