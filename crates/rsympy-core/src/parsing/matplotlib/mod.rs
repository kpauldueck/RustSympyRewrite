//! Matplotlib for the Python code that rsympy runs: the names that SymPy
//! draws with, on the figures of `rsympy_matplotlib`.
//!
//! The package is absent, as in the recordings of SymPy's tests, until
//! [`install`] is called.

mod axes;
mod things;
mod three;

use std::cell::Cell;
use std::rc::Rc;

use super::areas::Area;
use super::eval::Args;
use super::pyobj::Obj;
use super::{dispatch, numpy, objects, pyrun};
use crate::error::not_ported;

/// The version that is copied.
const VERSION: &str = "3.11.2";

const PYPLOT: &str = include_str!("pyplot.py");

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
}

/// Whether the package can be imported.
#[inline(always)]
pub(crate) fn on() -> bool {
    ON.get()
}

/// Makes `import matplotlib` and `import numpy`, which it needs, work in this
/// thread (`true`), or `import matplotlib` fail as it does where it is not
/// installed.
pub fn install(there: bool) {
    if there {
        numpy::install(true);
    }
    if ON.replace(there) != there || there {
        // (the open figures as well)
        pyrun::glue::forget();
    }
}

/// Whether the module at this path is one of matplotlib's that can be
/// imported.
pub(super) fn is_module(path: &str) -> bool {
    on() && matches!(
        path,
        "matplotlib"
            | "matplotlib.artist"
            | "matplotlib.axes"
            | "matplotlib.cm"
            | "matplotlib.collections"
            | "matplotlib.colors"
            | "matplotlib.figure"
            | "matplotlib.gridspec"
            | "matplotlib.legend"
            | "matplotlib.lines"
            | "matplotlib.patches"
            | "matplotlib.pyplot"
            | "matplotlib.testing"
            | "matplotlib.testing.compare"
            | "matplotlib.text"
            | "mpl_toolkits"
            | "mpl_toolkits.mplot3d"
            | "mpl_toolkits.mplot3d.art3d"
            | "mpl_toolkits.mplot3d.axes3d"
    )
}

/// Whether this is the path of something of matplotlib's.
pub(super) fn owns(path: &str) -> bool {
    path.starts_with("matplotlib.") || path.starts_with("mpl_toolkits.")
}

/// The classes, with those that they derive from.
const CLASSES: &[(&str, &str)] = &[
    ("matplotlib.artist.Artist", ""),
    ("matplotlib.axes._axes.Axes", "matplotlib.artist.Artist"),
    ("matplotlib.axis.XAxis", "matplotlib.artist.Artist"),
    ("matplotlib.axis.YAxis", "matplotlib.artist.Artist"),
    (
        "matplotlib.collections.Collection",
        "matplotlib.artist.Artist",
    ),
    (
        "matplotlib.collections.LineCollection",
        "matplotlib.collections.Collection",
    ),
    (
        "matplotlib.collections.PolyCollection",
        "matplotlib.collections.Collection",
    ),
    (
        "matplotlib.collections.FillBetweenPolyCollection",
        "matplotlib.collections.PolyCollection",
    ),
    (
        "matplotlib.contour.QuadContourSet",
        "matplotlib.collections.Collection",
    ),
    ("matplotlib.figure.Figure", "matplotlib.artist.Artist"),
    ("matplotlib.legend.Legend", "matplotlib.artist.Artist"),
    ("matplotlib.lines.Line2D", "matplotlib.artist.Artist"),
    ("matplotlib.patches.Patch", "matplotlib.artist.Artist"),
    ("matplotlib.patches.Polygon", "matplotlib.patches.Patch"),
    ("matplotlib.patches.Rectangle", "matplotlib.patches.Patch"),
    ("matplotlib.patches.Circle", "matplotlib.patches.Patch"),
    ("matplotlib.spines.Spine", "matplotlib.patches.Patch"),
    ("matplotlib.text.Text", "matplotlib.artist.Artist"),
    ("matplotlib.text.Annotation", "matplotlib.text.Text"),
    (
        "mpl_toolkits.mplot3d.axes3d.Axes3D",
        "matplotlib.axes._axes.Axes",
    ),
    (
        "mpl_toolkits.mplot3d.axis3d.ZAxis",
        "matplotlib.artist.Artist",
    ),
    (
        "mpl_toolkits.mplot3d.art3d.Line3D",
        "matplotlib.lines.Line2D",
    ),
    (
        "mpl_toolkits.mplot3d.art3d.Line3DCollection",
        "matplotlib.collections.LineCollection",
    ),
    (
        "mpl_toolkits.mplot3d.art3d.Poly3DCollection",
        "matplotlib.collections.PolyCollection",
    ),
];

/// `issubclass(class, of)`.
pub(super) fn derives(class: &str, of: &str) -> bool {
    let mut at = class;
    while !at.is_empty() {
        if at == of {
            return true;
        }
        at = CLASSES
            .iter()
            .find(|(c, _)| *c == at)
            .map_or("", |(_, base)| *base);
    }
    of == "builtins.object"
}

/// `module.name`.
pub(super) fn member(module: &str, name: &str) -> Option<Obj> {
    let path = format!("{module}.{name}");
    if is_module(&path) {
        return Some(objects::module(&path));
    }
    // (names of a module that it has from another one)
    let real = match &*path {
        "matplotlib.__version__" => return Some(Obj::str(VERSION)),
        "matplotlib.axes.Axes" => "matplotlib.axes._axes.Axes",
        "mpl_toolkits.mplot3d.Axes3D" => "mpl_toolkits.mplot3d.axes3d.Axes3D",
        "matplotlib.pyplot.Figure" => "matplotlib.figure.Figure",
        p => p,
    };
    if CLASSES.iter().any(|(c, _)| *c == real) {
        return Some(dispatch::object(real, true));
    }
    if name.starts_with("__") {
        return None;
    }
    if module == "matplotlib.cm" || matches!(&*path, "matplotlib.pyplot.viridis") {
        return things::colormap(name).map(things::cmap_obj);
    }
    let written = ["def ", "class "].iter().any(|kind| {
        let line = format!("\n{kind}{name}");
        (PYPLOT.match_indices(&line)).any(|(i, _)| PYPLOT[i + line.len()..].starts_with(['(', ':']))
    });
    let here = matches!(
        module,
        "matplotlib.pyplot"
            | "matplotlib.gridspec"
            | "matplotlib.testing.compare"
            | "mpl_toolkits.mplot3d.art3d"
    );
    if here && written {
        return Some(pyrun::glue::defined_in("matplotlib.pyplot", PYPLOT, name));
    }
    match &*path {
        "matplotlib.colors.ListedColormap" | "matplotlib.pyplot._tool" => {
            Some(dispatch::object(&path, false))
        }
        _ => not_ported(path),
    }
}

fn call(target: &str, args: Args) -> Obj {
    match target {
        "matplotlib.colors.ListedColormap" => things::listed(args),
        "matplotlib.pyplot._tool" => things::tool(args),
        _ => things::construct(target, args),
    }
}

pub(crate) static AREA: Area = Area {
    call: |target, args| {
        if on() && owns(target) {
            Ok(call(target, args))
        } else {
            Err(args)
        }
    },
    attribute: |o, name| match o {
        Obj::Entry(e) if on() && owns(e.target) => match name {
            "__name__" | "__qualname__" => Some(Obj::str(e.target.rsplit_once('.')?.1)),
            "__module__" => Some(Obj::str(e.target.rsplit_once('.')?.0)),
            // (a method of the class, called with the object)
            _ => Some(Obj::Method(Rc::new((o.clone(), name.to_string())))),
        },
        _ => None,
    },
    ..Area::NONE
};
