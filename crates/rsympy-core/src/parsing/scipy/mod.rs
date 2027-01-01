//! SciPy for the Python code that rsympy runs: `special` on the functions of
//! `rsympy_scipy`; `sparse` and `stats` as far as SymPy uses them, which are
//! Python source on top of rsympy's numpy; and the solvers of `integrate` and
//! `optimize`, whose own Python code (in `copied`) runs on the engines of
//! `rsympy_scipy` that `native` hands it.
//!
//! The package is absent, as in the recordings of SymPy's tests, until
//! [`install`] is called.

mod copied;
pub(super) mod native;
mod special;

use std::cell::Cell;

use rsympy_scipy::integrate::{Interval, quad};

use super::areas::Area;
use super::eval::Args;
use super::pyobj::Obj;
use super::{dispatch, numpy, objects, pyrun};
use crate::error::not_ported;

/// The version that is copied.
const VERSION: &str = "1.18.1";

static SPARSE: &str = include_str!("sparse.py");
static STATS: &str = include_str!("stats.py");
static NUMERIC: &str = include_str!("numeric.py");

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
}

/// Whether the package can be imported.
#[inline(always)]
pub(crate) fn on() -> bool {
    ON.get()
}

/// Makes `import scipy` and `import numpy`, which it needs, work in this
/// thread (`true`), or `import scipy` fail as it does where it is not
/// installed.
pub fn install(there: bool) {
    if there {
        numpy::install(true);
    }
    if ON.replace(there) != there {
        pyrun::glue::forget();
    }
}

/// Whether the module at this path is one of scipy's that can be imported.
pub(super) fn is_module(path: &str) -> bool {
    on() && matches!(
        path,
        "scipy"
            | "scipy.constants"
            | "scipy.integrate"
            | "scipy.optimize"
            | "scipy.sparse"
            | "scipy.sparse.linalg"
            | "scipy.special"
            | "scipy.stats"
            | "scipy.version"
            | "scipy._native"
    ) || copied_source(path).is_some()
}

/// The source of a copied file, by the module `scipy._copied.name`.
fn copied_source(module: &str) -> Option<&'static str> {
    let file = module.strip_prefix("scipy._copied.")?;
    if file == "shared" {
        return Some(copied::SHARED);
    }
    let known = copied::SOURCES.iter().find(|(name, ..)| *name == file);
    known.map(|(_, _, source, _)| *source)
}

/// `module.name`.
pub(super) fn member(module: &str, name: &str) -> Option<Obj> {
    let path = format!("{module}.{name}");
    if is_module(&path) {
        return Some(objects::module(&path));
    }
    if let Some(source) = copied_source(module) {
        return Some(pyrun::glue::defined_in(module, source, name));
    }
    if module == "scipy._native" {
        return Some(dispatch::object(&path, false));
    }
    // (what the Python source here calls)
    if matches!(name, "_quad" | "_not_ported") {
        return Some(dispatch::object(&path, false));
    }
    if matches!(&*path, "scipy.__version__" | "scipy.version.version") {
        return Some(Obj::str(VERSION));
    }
    let known = numpy::names().get(module)?;
    if name.starts_with("__") || !known.iter().any(|v| v.contains(&name)) {
        return None;
    }
    let copy = |(_, home, _, names): &&copied::Source| *home == module && names.contains(&name);
    if let Some((file, _, source, _)) = copied::SOURCES.iter().find(copy) {
        let module = format!("scipy._copied.{file}");
        return Some(pyrun::glue::defined_in(&module, source, name));
    }
    let source = match module {
        "scipy.constants" => {
            let value = include_str!("copied/generated_constants.txt")
                .lines()
                .find_map(|line| line.strip_prefix(name)?.strip_prefix(' '));
            return Some(match value {
                Some(v) if v.contains(['.', 'e']) => Obj::Float(v.parse().expect("a float")),
                Some(v) => Obj::Int(v.parse().expect("an int")),
                None => not_ported(path),
            });
        }
        "scipy.sparse" | "scipy.sparse.linalg" => SPARSE,
        "scipy.stats" => STATS,
        "scipy.integrate" | "scipy.optimize" => NUMERIC,
        _ => return Some(dispatch::object(&path, false)),
    };
    let written = ["def ", "class ", ""].iter().any(|kind| {
        let line = format!("\n{kind}{name}");
        source
            .match_indices(&line)
            .any(|(i, _)| source[i + line.len()..].starts_with(['(', ':', ' ']))
    });
    Some(if written {
        // (one file has the names of both modules of `sparse`)
        pyrun::glue::defined_in(module, source, name)
    } else {
        dispatch::object(&path, false)
    })
}

/// The classes in `sympy.physics.quantum.matrixutils`.
pub(super) fn quantum_class(name: &str) -> Option<Obj> {
    let there = on() && name == "scipy_sparse_matrix";
    there.then(|| member("scipy.sparse", "spmatrix")).flatten()
}

/// Whether the object is a matrix of `scipy.sparse`.
pub(crate) fn is_sparse(o: &Obj) -> bool {
    on() && matches!(o, Obj::Py(_) | Obj::Inst(_))
        && quantum_class("scipy_sparse_matrix").is_some_and(|c| {
            let f = dispatch::object("builtins.isinstance", false);
            dispatch::call(&f, vec![o.clone(), c], vec![]).truthy()
        })
}

/// `jn_zeros(n, k, method="scipy")`.
pub(super) fn jn_zeros(n: Obj, k: Obj) -> Option<Obj> {
    let f = on().then(|| {
        pyrun::glue::defined_in("sympy.functions.special.bessel", JN_ZEROS, "_jn_zeros")
    })?;
    Some(dispatch::call(&f, vec![n, k], vec![]))
}

/// (the part of SymPy's function that is for this method)
static JN_ZEROS: &str = "
from math import pi

def _jn_zeros(n, k):
    from scipy.optimize import newton
    from scipy.special import spherical_jn
    f = lambda x: spherical_jn(n, x)

    def solver(f, x):
        return newton(f, x)

    # we need to approximate the position of the first root:
    root = n + pi
    # determine the first root exactly:
    root = solver(f, root)
    roots = [root]
    for i in range(k - 1):
        # estimate the position of the next root using the last root + pi:
        root = solver(f, root + pi)
        roots.append(root)
    return roots
";

/// `name` after `import scipy; import numpy; from scipy.special import *`,
/// and with `SCIPY_TRANSLATIONS`.
pub(super) fn lambdify_name(name: &str) -> Option<Obj> {
    match name {
        "numpy" | "scipy" => return Some(objects::module(name)),
        "I" => return Some(Obj::Complex(0.0, 1.0)),
        "jn" => return member("scipy.special", "spherical_jn"),
        "yn" => return member("scipy.special", "spherical_yn"),
        "Abs" => return Some(dispatch::object("builtins.abs", false)),
        _ => {}
    }
    let there = numpy::names()["scipy.special"][0].contains(&name);
    there.then(|| member("scipy.special", name)).flatten()
}

/// `f(x)` as a float.
fn value(f: &Obj, x: f64, more: &[Obj]) -> f64 {
    let args = [&[Obj::Float(x)], more].concat();
    let y = dispatch::call(f, args, vec![]);
    let y = match y {
        Obj::Float(y) => return y,
        y => dispatch::call(&dispatch::object("builtins.float", true), vec![y], vec![]),
    };
    match y {
        Obj::Float(y) => y,
        _ => not_ported("a function whose value is no float"),
    }
}

fn call(target: &str, args: Args) -> Obj {
    if let Some(name) = target.strip_prefix("scipy._native.") {
        return native::call(name, args);
    }
    if target.ends_with("._not_ported") {
        not_ported(format!("scipy: {:?}", args.pos));
    }
    let float = |i: usize| match &args.pos[i] {
        Obj::Float(x) => *x,
        o => not_ported(format!("{target} with {o:?}")),
    };
    let count = |i: usize| {
        let n = numpy::functions::integer(&args.pos[i]);
        n.and_then(|n| n.as_i64())
            .and_then(|n| usize::try_from(n).ok())
    };
    match target {
        // (func, a, b, args, epsabs, epsrel, limit)
        "scipy.integrate._quad" => {
            let more = dispatch::iterate(&args.pos[3]);
            let whole = Interval::new(float(1), float(2));
            let mut f = |x| value(&args.pos[0], x, &more);
            let limit = count(6).unwrap_or(0);
            let r = quad(&mut f, whole, float(4), float(5), limit);
            Obj::tuple(vec![
                Obj::Float(r.value),
                Obj::Float(r.error),
                Obj::Int((r.evaluations as i64).into()),
                Obj::Int(i64::from(r.ier).into()),
            ])
        }
        _ => match target.strip_prefix("scipy.special.") {
            Some(name) => special::call(name, args),
            None => not_ported(target),
        },
    }
}

pub(crate) static AREA: Area = Area {
    call: |target, args| {
        if on() && target.starts_with("scipy.") {
            Ok(call(target, args))
        } else {
            Err(args)
        }
    },
    ..Area::NONE
};
