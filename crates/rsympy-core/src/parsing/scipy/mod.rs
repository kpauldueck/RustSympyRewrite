//! SciPy for the Python code that rsympy runs: `special` on the functions of
//! `rsympy_scipy`, and `sparse`, `stats`, `integrate` and `optimize` as far as
//! SymPy uses them, which are Python source on top of rsympy's numpy.
//!
//! The package is absent, as in the recordings of SymPy's tests, until
//! [`install`] is called.

mod special;

use std::cell::Cell;

use rsympy_scipy::integrate::{Interval, quad};
use rsympy_scipy::optimize::{NoRoot, brentq};

use super::areas::Area;
use super::eval::Args;
use super::pyobj::Obj;
use super::{dispatch, numpy, objects, pyrun};
use crate::error::{ErrorKind, not_ported, raise};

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
    )
}

/// `module.name`.
pub(super) fn member(module: &str, name: &str) -> Option<Obj> {
    let path = format!("{module}.{name}");
    if is_module(&path) {
        return Some(objects::module(&path));
    }
    // (what the Python source here calls)
    if matches!(name, "_quad" | "_brentq" | "_not_ported") {
        return Some(dispatch::object(&path, false));
    }
    if matches!(&*path, "scipy.__version__" | "scipy.version.version") {
        return Some(Obj::str(VERSION));
    }
    let known = numpy::names().get(module)?;
    if name.starts_with("__") || !known.iter().any(|v| v.contains(&name)) {
        return None;
    }
    let source = match module {
        "scipy.constants" => {
            return Some(Obj::Float(match name {
                "pi" => std::f64::consts::PI,
                "golden" | "golden_ratio" => (1.0 + 5f64.sqrt()) / 2.0,
                _ => not_ported(path),
            }));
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
        // (func, a, b, args, xtol, rtol, maxiter)
        "scipy.optimize._brentq" => {
            let more = dispatch::iterate(&args.pos[3]);
            let mut f = |x| {
                let y = value(&args.pos[0], x, &more);
                if y.is_nan() {
                    raise(
                        ErrorKind::ValueError,
                        format!(
                            "The function value at x={} is NaN; solver cannot continue.",
                            pyrun::text(&Obj::Float(x), "str")
                        ),
                    );
                }
                y
            };
            let iterations = count(6).unwrap_or(0);
            match brentq(&mut f, float(1), float(2), float(4), float(5), iterations) {
                Ok(x) => Obj::Float(x),
                Err(NoRoot::SameSign) => raise(
                    ErrorKind::ValueError,
                    "f(a) and f(b) must have different signs",
                ),
                Err(NoRoot::NoConvergence) => raise(
                    ErrorKind::RuntimeError,
                    format!("Failed to converge after {iterations} iterations."),
                ),
            }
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
