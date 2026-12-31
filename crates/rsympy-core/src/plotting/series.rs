//! `sympy.plotting.series`: the data series, which hold what is plotted and
//! compute the points.
//!
//! Every attribute is set in SymPy's order, since the recordings compare an
//! object's whole `__dict__`. Not here: adaptive sampling, which places its
//! points at random (`np.random`), and the interval arithmetic of implicit
//! plots, which does the same.

use rsympy_num::InOrder;
use std::rc::Rc;

use super::array::{self, Data, NdArray};
use super::numeric::{self, Function, Value};
use crate::epathtools::PathValue;
use crate::error::{ErrorKind, SympyError, catch, not_ported, raise};
use crate::generated::ClassId as C;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::parsing::pyrun;
use crate::physics::pyval::{Py, V, args, call, class, dict, f, sympify, tup, v};

const PATH: &str = "sympy.plotting.series.";
const LINE: &str = "sympy.plotting.series.LineOver1DRangeSeries";
const PARAMETRIC_2D: &str = "sympy.plotting.series.Parametric2DLineSeries";
const PARAMETRIC_3D: &str = "sympy.plotting.series.Parametric3DLineSeries";
const SURFACE: &str = "sympy.plotting.series.SurfaceOver2DRangeSeries";
const PARAMETRIC_SURFACE: &str = "sympy.plotting.series.ParametricSurfaceSeries";
const CONTOUR: &str = "sympy.plotting.series.ContourSeries";
const IMPLICIT: &str = "sympy.plotting.series.ImplicitSeries";
const EXPR: &str = "sympy.core.expr.Expr";

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: PATH,
    method: |owner, name, obj, args| method(owner.strip_prefix(PATH)?, name, &this(obj), args),
    property: |owner, name, obj| property(owner.strip_prefix(PATH)?, name, &this(obj)),
    set_property: |owner, name, obj, value| {
        set_property(owner.strip_prefix(PATH)?, name, &this(obj), &v(value))
    },
    class_method: |owner, name, _, args| class_method(owner.strip_prefix(PATH)?, name, args),
    function: |path, args| function(path.strip_prefix(PATH)?, args),
    ..ObjectArea::NONE
};

fn this(obj: &Rc<Inst>) -> V {
    V(Obj::Inst(obj.clone()))
}

/// `type(s)`, as a dotted path.
fn path(s: &V) -> &'static str {
    match &s.0 {
        Obj::Inst(i) => i.path(),
        _ => unreachable!("a series"),
    }
}

fn class_name(s: &V) -> &'static str {
    path(s).rsplit('.').next().expect("a name")
}

/// `s.name` is true.
fn is(s: &V, name: &str) -> bool {
    s.attr(name).truthy()
}

// ---------------------------------------------------------------------------
// Python's functions

/// The text of a `str`.
fn string(x: &V) -> Option<&str> {
    match &x.0 {
        Obj::Str(s) => Some(s),
        _ => None,
    }
}

/// `callable(x)`.
pub(super) fn callable(x: &V) -> bool {
    x.0.callable()
}

/// `hasattr(x, "__iter__")`.
fn iterable(x: &V) -> bool {
    match &x.0 {
        Obj::Tuple(_) | Obj::List(_) | Obj::Dict(_) | Obj::Set(_) | Obj::FrozenSet(_) => true,
        Obj::Str(_) | Obj::Bytes(_) | Obj::PyRange(..) => true,
        Obj::Expr(e) => e.has_attribute("__iter__"),
        Obj::Py(_) => crate::parsing::numpy::is_array(&x.0),
        Obj::Inst(i) => i.is(array::PATH) || i.class.lookup("__iter__").is_some(),
        _ => false,
    }
}

/// `exprs if hasattr(exprs, "__iter__") else [exprs]`.
fn several(x: &V) -> Vec<V> {
    if iterable(x) {
        items(x)
    } else {
        vec![x.clone()]
    }
}

/// `list(x)`.
fn items(x: &V) -> Vec<V> {
    match NdArray::read(&x.0) {
        Some(a) if a.shape.len() == 1 => a.items().into_iter().map(V).collect(),
        Some(_) => not_ported("the rows of an array"),
        None => x.items(),
    }
}

/// `int`, `float` or `complex` of `x`.
fn number(class: &str, x: &V) -> V {
    let class = crate::parsing::dispatch::object(class, true);
    V(crate::parsing::dispatch::call(
        &class,
        vec![x.0.clone()],
        vec![],
    ))
}

/// `int(x)`.
fn to_int(x: &V) -> V {
    match &x.0 {
        Obj::Int(_) => x.clone(),
        _ => number("builtins.int", x),
    }
}

/// `float(x)`.
pub(crate) fn to_float(x: &V) -> f64 {
    if let Value::I(x) = Value::from(x.0.clone()).numpy() {
        return x as f64;
    }
    match &number("builtins.float", x).0 {
        Obj::Float(x) => *x,
        _ => unreachable!("float() gives a float"),
    }
}

/// `complex(x)`.
fn to_complex(x: &V) -> (f64, f64) {
    numeric::complex(&Value::from(x.0.clone()))
}

/// `latex(x)`.
pub(crate) fn latex(x: &V) -> V {
    if matches!(&x.0, Obj::Inst(_)) {
        not_ported("the LaTeX of this object");
    }
    if callable(x) {
        // (LatexPrinter.emptyPrinter)
        let text = crate::printing::latex::latex_escape(&text_of(x));
        return v(format!(r"\mathtt{{\text{{{text}}}}}"));
    }
    if matches!(&x.0, Obj::Tuple(_)) && x.items().iter().any(callable) {
        let items: Vec<String> = x
            .items()
            .iter()
            .map(|x| latex(x).str().to_string())
            .collect();
        return v(format!(r"\left( {}\right)", items.join(r", \  ")));
    }
    call("sympy.printing.latex.latex", args![x], vec![])
}

/// `str(x)`, where `x` may be a Python function or a tuple of some. (Where a
/// function is in memory is not the same twice.)
fn text_of(x: &V) -> String {
    match &x.0 {
        Obj::Lambda(f) => format!("<function {} at 0x7f0000000000>", f.name),
        Obj::Tuple(_) if x.items().iter().any(callable) => {
            let items: Vec<String> = x.items().iter().map(text_of).collect();
            format!("({})", items.join(", "))
        }
        _ if callable(x) => not_ported("the text of this function"),
        _ => x.str().to_string(),
    }
}

fn none() -> V {
    V(Obj::None)
}

// ---------------------------------------------------------------------------
// the members

fn method(owner: &str, name: &str, s: &V, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        init(owner, s, args)?;
        return Some(Obj::None);
    }
    Some(match (owner, name) {
        (_, "__str__") => Obj::str(&text(owner, s)?),
        ("BaseSeries", "eval_color_func") => {
            args.no_more_keywords();
            eval_color_func(s, &args.pos)
        }
        (_, "get_label") => {
            let [use_latex, wrapper] = args.bind(["use_latex", "wrapper"], 0);
            let use_latex = use_latex.map_or(v(false), V);
            let wrapper = wrapper.map_or(v("$%s$"), V);
            get_label(owner, s, &use_latex, &wrapper)?.0
        }
        ("BaseSeries", "get_data") => raise(ErrorKind::NotImplementedError, ""),
        ("GenericDataSeries", "get_data") => s.attr("args").0,
        ("ImplicitSeries", "get_data") => {
            args.bind([], 0);
            implicit_data(s)
        }
        (_, "get_data") => {
            args.bind([], 0);
            let data = get_data(owner, s)?;
            if owner == "Line2DBaseSeries" && is(s, "exclude") {
                // (_insert_exclusions gives a list)
                Obj::list(data)
            } else {
                tuple(data)
            }
        }
        ("LineOver1DRangeSeries", "get_points") => tuple(line_points(s)),
        ("ParametricLineBaseSeries", "get_points") => {
            let mut points = parametric_points(s);
            points.pop();
            Obj::list(points)
        }
        ("ParametricLineBaseSeries", "get_parameter_points") => {
            s.m("get_data", vec![]).items().pop()?.0
        }
        ("SurfaceOver2DRangeSeries", "get_meshes") => s.m("get_data", vec![]).0,
        ("ParametricSurfaceSeries", "get_meshes") => {
            tup(s.m("get_data", vec![]).items()[..3]
                .iter()
                .map(v)
                .map(|x| x.0)
                .collect())
            .0
        }
        ("ParametricSurfaceSeries", "get_parameter_meshes") => {
            tup(s.m("get_data", vec![]).items()[3..]
                .iter()
                .map(v)
                .map(|x| x.0)
                .collect())
            .0
        }
        _ => return None,
    })
}

fn tuple(items: Vec<Obj>) -> Obj {
    Obj::tuple(items)
}

fn property(owner: &str, name: &str, s: &V) -> Option<Obj> {
    let range = |i: usize, k: i64| s.attr("ranges").items()[i].at(k);
    let end = |i: usize, k: i64| float_or_itself(&range(i, k)).0;
    let n = |i: i64| s.attr("n").at(i).0;
    let flags = |names: [&str; 3]| Obj::Bool(names.iter().any(|x| is(s, x)));
    Some(match (owner, name) {
        ("BaseSeries", "expr") => s.attr("_expr").0,
        ("BaseSeries", "is_3D") => flags(["is_3Dline", "is_3Dsurface", "is_3Dvector"]),
        ("BaseSeries", "is_line") => flags(["is_2Dline", "is_3Dline", "is_3Dline"]),
        ("BaseSeries", "line_color") => s.attr("_line_color").0,
        ("BaseSeries", "surface_color") => s.attr("_surface_color").0,
        ("BaseSeries", "n") => s.attr("_n").0,
        ("BaseSeries", "params") => s.attr("_params").0,
        ("BaseSeries", "scales") => s.attr("_scales").0,
        ("BaseSeries", "rendering_kw") => s.attr("_rendering_kw").0,
        ("BaseSeries", "ranges") => s.attr("_ranges").0,
        ("BaseSeries", "label") => s.m("get_label", vec![]).0,
        ("Line2DBaseSeries", "xscale") => s.attr("_scales").at(0).0,
        ("Line2DBaseSeries", "var") => match s.attr("ranges").truthy() {
            true => range(0, 0).0,
            false => Obj::None,
        },
        ("Line2DBaseSeries", "start" | "end") => {
            if !s.attr("ranges").truthy() {
                return Some(Obj::None);
            }
            let x = range(0, if name == "start" { 1 } else { 2 });
            let complex =
                matches!(&s.attr("_cast").0, Obj::Entry(e) if e.target == "builtins.complex");
            if complex {
                or_itself(&x, || {
                    let (x, y) = to_complex(&x);
                    V(Obj::Complex(x, y))
                })
                .0
            } else {
                float_or_itself(&x).0
            }
        }
        ("LineOver1DRangeSeries" | "ParametricLineBaseSeries", "nb_of_points") => n(0),
        ("SurfaceOver2DRangeSeries", "var_x") | ("ParametricSurfaceSeries", "var_u") => {
            range(0, 0).0
        }
        ("SurfaceOver2DRangeSeries", "var_y") | ("ParametricSurfaceSeries", "var_v") => {
            range(1, 0).0
        }
        ("SurfaceOver2DRangeSeries", "start_x") | ("ParametricSurfaceSeries", "start_u") => {
            end(0, 1)
        }
        ("SurfaceOver2DRangeSeries", "end_x") | ("ParametricSurfaceSeries", "end_u") => end(0, 2),
        ("SurfaceOver2DRangeSeries", "start_y") | ("ParametricSurfaceSeries", "start_v") => {
            end(1, 1)
        }
        ("SurfaceOver2DRangeSeries", "end_y") | ("ParametricSurfaceSeries", "end_v") => end(1, 2),
        ("SurfaceOver2DRangeSeries", "nb_of_points_x")
        | ("ParametricSurfaceSeries", "nb_of_points_u") => n(0),
        ("SurfaceOver2DRangeSeries", "nb_of_points_y")
        | ("ParametricSurfaceSeries", "nb_of_points_v") => n(1),
        ("ImplicitSeries", "expr") => match is(s, "adaptive") {
            true => s.attr("_adaptive_expr").0,
            false => s.attr("_non_adaptive_expr").0,
        },
        ("ImplicitSeries", "line_color" | "color") => s.attr("_color").0,
        _ => return None,
    })
}

/// `try: return cast(x) except TypeError: return x`.
fn or_itself(x: &V, cast: impl FnOnce() -> V) -> V {
    crate::error::catch_kind(ErrorKind::TypeError, cast).unwrap_or_else(|| x.clone())
}

fn float_or_itself(x: &V) -> V {
    or_itself(x, || v(to_float(x)))
}

fn set_property(owner: &str, name: &str, s: &V, value: &V) -> Option<()> {
    match (owner, name) {
        ("BaseSeries", "expr") => set_expr(s, value),
        ("BaseSeries", "line_color") => line_surface_color(s, "_line_color", value),
        ("BaseSeries", "surface_color") => line_surface_color(s, "_surface_color", value),
        ("BaseSeries", "n") => {
            put_first(&s.attr("_n"), value, iterable(value));
            if is(s, "_discretized_domain") {
                create_discretized_domain(s);
            }
        }
        ("BaseSeries", "params") => s.set("_params", value),
        ("BaseSeries", "scales") => {
            let several = !matches!(value.0, Obj::Str(_));
            put_first(&s.attr("_scales"), value, several);
        }
        ("BaseSeries", "rendering_kw") => {
            let is_dict = matches!(value.0, Obj::Dict(_));
            let empty = V(Obj::dict(vec![]));
            if !is_dict && !value.is_none() {
                let class = crate::parsing::eval::type_name(&value.0);
                warn(format!(
                    "`rendering_kw` must be a dictionary, instead an object of type <class '{class}'> was \
                     received. Automatically setting `rendering_kw` to an empty dictionary"
                ));
            }
            s.set("_rendering_kw", if is_dict { value } else { &empty });
        }
        ("BaseSeries", "label") => {
            s.set("_label", value);
            s.set("_latex_label", value);
        }
        ("BaseSeries", "ranges") => {
            let ranges = value.items().into_iter().filter(|r| !r.is_none());
            let ranges = ranges.map(|r| tup(r.items().iter().map(|t| sympify(&t.0).0).collect()));
            s.set("_ranges", ranges.collect::<Vec<V>>());
        }
        ("Line2DBaseSeries", "xscale") => s.set("scales", value),
        ("LineOver1DRangeSeries" | "ParametricLineBaseSeries", "nb_of_points") => {
            s.set("n", value);
        }
        ("SurfaceOver2DRangeSeries", "nb_of_points_x")
        | ("ParametricSurfaceSeries", "nb_of_points_u") => {
            // [v, n[1:]]: a list within the list, as in SymPy
            let n = s.attr("n").items();
            s.set("n", v(args![value, n[1..].to_vec()]));
        }
        ("SurfaceOver2DRangeSeries", "nb_of_points_y")
        | ("ParametricSurfaceSeries", "nb_of_points_v") => {
            let n = s.attr("n").items();
            s.set("n", v(args![n[0], value, n[2]]));
        }
        ("ImplicitSeries", "expr") => set_implicit_expr(s, value),
        ("ImplicitSeries", "line_color" | "color") => s.set("_color", value),
        _ => return None,
    }
    Some(())
}

/// `list[:len(value)] = value`, or `list[0] = value`.
fn put_first(list: &V, value: &V, several: bool) {
    let mut list = list.0.as_list().borrow_mut();
    if several {
        let items = value.items();
        let end = items.len().min(list.len());
        list.splice(..end, items.into_iter().map(|x| x.0));
    } else {
        list[0] = value.0.clone();
    }
}

fn class_method(owner: &str, name: &str, args: &mut Args) -> Option<Obj> {
    Some(match (owner, name) {
        ("BaseSeries", "_discretize") => {
            let [start, end, n, scale, only_integers] =
                args.bind(["start", "end", "N", "scale", "only_integers"], 3);
            let scale = scale.map_or(v("linear"), V);
            let only_integers = matches!(only_integers, Some(Obj::Bool(true)));
            let (start, end) = (V(start?), V(end?));
            discretize(&start, &end, &V(n?), &scale, only_integers).obj()
        }
        ("BaseSeries", "_correct_shape") => {
            let [a, b] = args.bind(["a", "b"], 2);
            correct_shape(&a?, &b?)
        }
        _ => return None,
    })
}

fn function(name: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "_set_discretization_points" => {
            let [kwargs, pt] = args.bind(["kwargs", "pt"], 2);
            let kwargs = kwargs?;
            let class = match pt? {
                Obj::Entry(e) => e.target,
                _ => "",
            };
            set_discretization_points(&V(kwargs.clone()), class);
            kwargs
        }
        "centers_of_segments" => {
            let [a] = args.bind(["array"], 1);
            centers_of_segments(&a?)
        }
        "centers_of_faces" => {
            let [a] = args.bind(["array"], 1);
            centers_of_faces(&a?)
        }
        "_get_wrapper_for_expr" => {
            let [ret] = args.bind(["ret"], 1);
            let (before, after) = wrapper(&V(ret?));
            Obj::str(&format!("{before}%s{after}"))
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// constructors

/// `**kwargs`.
struct Kwargs(V);

impl Kwargs {
    /// What is left after the named parameters.
    fn of(args: &mut Args) -> Kwargs {
        let kw = std::mem::take(&mut args.kw);
        let pairs = kw.into_iter().map(|(k, x)| (Obj::str(&k), x));
        Kwargs(V(Obj::dict(pairs.collect())))
    }

    /// `kwargs.get(key)`, telling an absent key from `None`.
    fn find(&self, key: &str) -> Option<V> {
        let mut pairs = self.0.pairs().into_iter();
        pairs.find(|(k, _)| string(k) == Some(key)).map(|p| p.1)
    }

    /// `kwargs.get(key, default)`.
    fn get(&self, key: &str, default: impl Py) -> V {
        self.find(key).unwrap_or_else(|| v(default))
    }

    /// `kwargs.get(key, kwargs.get(other, default))`.
    fn either(&self, key: &str, other: &str, default: impl Py) -> V {
        self.find(key).unwrap_or_else(|| self.get(other, default))
    }
}

/// Takes the parameters `names` out of the arguments; `label` is `""` by
/// default and the others are required.
fn parameters<const K: usize>(args: &mut Args, names: [&str; K]) -> [V; K] {
    if args.pos.len() > K {
        type_error(format!("{}() takes fewer arguments", args.name));
    }
    let mut pos = std::mem::take(&mut args.pos).into_iter();
    names.map(|n| match (pos.next(), args.take(n)) {
        (Some(_), Some(_)) => type_error(format!("multiple values for argument '{n}'")),
        (Some(x), None) | (None, Some(x)) => V(x),
        (None, None) if n == "label" => v(""),
        (None, None) => type_error(format!("missing a required argument: '{n}'")),
    })
}

/// `X.__init__(self, *args, **kwargs)`.
fn init(owner: &str, s: &V, args: &mut Args) -> Option<()> {
    match owner {
        "BaseSeries" => {
            let kw = Kwargs::of(args);
            init_base(s, &kw);
        }
        "Line2DBaseSeries" => {
            args.bind_none();
            let kw = Kwargs::of(args);
            init_line(s, &kw);
        }
        "Line3DBaseSeries" => {
            args.bind([], 0);
            init_line(s, &Kwargs::of(args));
        }
        "List2DSeries" => {
            let [x, y, label] = parameters(args, ["list_x", "list_y", "label"]);
            init_list(s, &x, &y, &label, &Kwargs::of(args));
        }
        "LineOver1DRangeSeries" => {
            let [expr, range, label] = parameters(args, ["expr", "var_start_end", "label"]);
            init_line_over_range(s, &expr, &range, &label, &Kwargs::of(args));
        }
        "Parametric2DLineSeries" => {
            let [x, y, range, label] =
                parameters(args, ["expr_x", "expr_y", "var_start_end", "label"]);
            init_parametric_line(s, &[x, y], &range, &label, &Kwargs::of(args));
        }
        "Parametric3DLineSeries" => {
            let [x, y, z, range, label] = parameters(
                args,
                ["expr_x", "expr_y", "expr_z", "var_start_end", "label"],
            );
            init_parametric_line(s, &[x, y, z], &range, &label, &Kwargs::of(args));
        }
        "SurfaceBaseSeries" => {
            let kw = Kwargs::of(args);
            init_surface_base(s, &kw);
        }
        "SurfaceOver2DRangeSeries" | "ContourSeries" => {
            let names = ["expr", "var_start_end_x", "var_start_end_y", "label"];
            let [expr, x, y, label] = parameters(args, names);
            let kw = Kwargs::of(args);
            init_surface(s, &expr, &x, &y, &label, &kw);
            if owner == "ContourSeries" {
                s.set("is_filled", kw.either("is_filled", "fill", true));
                s.set("show_clabels", kw.get("clabels", true));
                let default = V(Obj::dict(vec![]));
                let rendering_kw = kw.either("contour_kw", "rendering_kw", default);
                s.set("rendering_kw", rendering_kw);
            }
        }
        "ParametricSurfaceSeries" => {
            let names = [
                "expr_x",
                "expr_y",
                "expr_z",
                "var_start_end_u",
                "var_start_end_v",
                "label",
            ];
            let [x, y, z, u, w, label] = parameters(args, names);
            init_parametric_surface(s, &[x, y, z], &[u, w], &label, &Kwargs::of(args));
        }
        "GenericDataSeries" => {
            let kw = Kwargs::of(args);
            if args.pos.is_empty() {
                type_error("__init__() missing 1 required positional argument: 'tp'");
            }
            s.set("type", args.pos.remove(0));
            s.set("args", tup(std::mem::take(&mut args.pos)));
            s.set("rendering_kw", kw.0);
        }
        "ImplicitSeries" => {
            let names = ["expr", "var_start_end_x", "var_start_end_y", "label"];
            let [expr, x, y, label] = parameters(args, names);
            init_implicit(s, &expr, &x, &y, &label, &Kwargs::of(args));
        }
        _ => return None,
    }
    Some(())
}

impl Args {
    /// A `TypeError` if there are positional arguments.
    fn bind_none(&self) {
        if !self.pos.is_empty() {
            type_error("__init__() takes 1 positional argument");
        }
    }
}

/// `_set_discretization_points(kwargs, pt)`, which changes the dict.
fn set_discretization_points(kwargs: &V, pt: &str) {
    const OLD: [(&str, &str); 6] = [
        ("nb_of_points", "n"),
        ("nb_of_points_x", "n1"),
        ("nb_of_points_y", "n2"),
        ("nb_of_points_u", "n1"),
        ("nb_of_points_v", "n2"),
        ("points", "n"),
    ];
    for (old, new) in OLD {
        if kwargs.has(old) {
            let x = kwargs.pop(old);
            kwargs.put(new, x);
        }
    }
    if !kwargs.has("n") {
        return;
    }
    let n = kwargs.at("n");
    let count = if iterable(&n) { n.len() } else { 0 };
    match pt {
        LINE | PARAMETRIC_2D | PARAMETRIC_3D => {
            kwargs.put("n1", if count > 0 { n.at(0) } else { n });
        }
        SURFACE | CONTOUR | PARAMETRIC_SURFACE | IMPLICIT => {
            let two = count > 1;
            kwargs.put("n1", if two { n.at(0) } else { n.clone() });
            kwargs.put("n2", if two { n.at(1) } else { n });
        }
        _ => {}
    }
}

/// `BaseSeries.__init__`.
fn init_base(s: &V, kw: &Kwargs) {
    let copy: Vec<(V, V)> = kw.0.pairs();
    let copy = Obj::dict(copy.into_iter().map(|(k, x)| (k.0, x.0)).collect());
    let kw = Kwargs(V(copy));
    set_discretization_points(&kw.0, path(s));
    s.set("only_integers", kw.get("only_integers", false));
    s.set("modules", kw.get("modules", none()));
    s.set("show_in_legend", kw.get("show_in_legend", true));
    s.set("colorbar", kw.get("colorbar", true));
    s.set("use_cm", kw.get("use_cm", false));
    s.set("is_polar", kw.either("is_polar", "polar", false));
    s.set("is_point", kw.either("is_point", "point", false));
    s.set("_label", "");
    s.set("_latex_label", "");
    s.set("_ranges", V(Obj::list(vec![])));
    let default = s.attr("_N");
    let n = ["n1", "n2", "n3"].map(|n| to_int(&kw.get(n, &default)));
    s.set("_n", n.to_vec());
    let scales = ["xscale", "yscale", "zscale"].map(|n| kw.get(n, "linear"));
    s.set("_scales", scales.to_vec());
    let empty = || V(Obj::dict(vec![]));
    let params = kw.get("params", empty());
    s.set("_params", &params);
    if !matches!(params.0, Obj::Dict(_)) {
        type_error("`params` must be a dictionary mapping symbols to numeric values.");
    }
    if params.truthy() {
        s.set("is_interactive", true);
    }
    s.set("rendering_kw", kw.get("rendering_kw", empty()));
    for (name, key) in [("_tx", "tx"), ("_ty", "ty"), ("_tz", "tz"), ("_tp", "tp")] {
        s.set(name, kw.get(key, none()));
    }
    let transforms = ["_tx", "_ty", "_tz", "_tp"].map(|t| s.attr(t));
    if !transforms.iter().all(|t| t.is_none() || callable(t)) {
        type_error("`tx`, `ty`, `tz`, `tp` must be functions.");
    }
    s.set("_functions", V(Obj::list(vec![])));
    s.set("_signature", V(Obj::list(vec![])));
    s.set("_force_real_eval", kw.get("force_real_eval", none()));
    s.set("_discretized_domain", none());
    s.set("_interactive_ranges", false);
    s.set("_needs_to_be_int", V(Obj::list(vec![])));
    s.set("color_func", none());
    s.set("_eval_color_func_with_signature", false);
}

/// `Line2DBaseSeries.__init__`.
fn init_line(s: &V, kw: &Kwargs) {
    init_base(s, kw);
    s.set("steps", kw.get("steps", false));
    s.set("is_point", kw.either("is_point", "point", false));
    s.set("is_filled", kw.either("is_filled", "fill", true));
    s.set("adaptive", kw.get("adaptive", false));
    s.set("depth", kw.get("depth", 12));
    s.set("use_cm", kw.get("use_cm", false));
    s.set("color_func", kw.get("color_func", none()));
    s.set("line_color", kw.get("line_color", none()));
    s.set("detect_poles", kw.get("detect_poles", false));
    s.set("eps", kw.get("eps", 0.01));
    s.set("is_polar", kw.either("is_polar", "polar", false));
    s.set("unwrap", kw.get("unwrap", false));
    s.set("poles_locations", V(Obj::list(vec![])));
    let mut exclude = kw.get("exclude", V(Obj::list(vec![])));
    if exclude.is_a("sympy.sets.sets.Set") {
        let extract = "sympy.plotting.utils.extract_solution";
        exclude = call(extract, args![exclude], vec![("n", int(100))]);
    }
    let mut exclude: Vec<f64> = several(&exclude).iter().map(to_float).collect();
    exclude.in_order_by(|a, b| {
        a.partial_cmp(b)
            .unwrap_or_else(|| not_ported("excluding a nan"))
    });
    s.set("exclude", exclude);
}

/// `expr if callable(expr) else sympify(expr)`.
fn expression(x: &V) -> V {
    if callable(x) {
        x.clone()
    } else {
        sympify(&x.0)
    }
}

/// `BaseSeries._block_lambda_functions`.
fn block_lambda_functions(s: &V, exprs: &[&V]) {
    if exprs.iter().any(|e| callable(e)) {
        type_error(format!("{} requires a symbolic expression.", class_name(s)));
    }
}

/// `List2DSeries.__init__`.
fn init_list(s: &V, list_x: &V, list_y: &V, label: &V, kw: &Kwargs) {
    init_line(s, kw);
    if !iterable(list_x) || !iterable(list_y) {
        type_error("object of this type has no len()");
    }
    let (x, y) = (items(list_x), items(list_y));
    if x.len() != y.len() {
        raise(
            ErrorKind::ValueError,
            "The two lists of coordinates must have the same number of elements.",
        );
    }
    block_lambda_functions(s, &[list_x, list_y]);
    let symbolic = |t: &V| t.is_a(EXPR) && !t.attr("is_number").truthy();
    let has_params = is(s, "params");
    if has_params || x.iter().chain(&y).any(symbolic) {
        if !has_params {
            raise(
                ErrorKind::ValueError,
                "Some or all elements of the provided lists are symbolic expressions, but the \
                 ``params`` dictionary was not provided: those elements can't be evaluated.",
            );
        }
        let tuple = |items: Vec<V>| f("Tuple", items.into_iter().map(|x| x.0).collect());
        s.set("list_x", tuple(x));
        s.set("list_y", tuple(y));
    } else {
        s.set("list_x", float_array(&x));
        s.set("list_y", float_array(&y));
    }
    s.set("_expr", tup(args![s.attr("list_x"), s.attr("list_y")]));
    let given = s.attr("list_x").0;
    if !matches!(&given, Obj::Inst(i) if i.is(array::PATH))
        && !crate::parsing::numpy::is_array(&given)
    {
        check_free_symbols(s);
    }
    s.set("is_polar", kw.either("is_polar", "polar", false));
    s.set("label", label);
    s.set("rendering_kw", kw.get("rendering_kw", V(Obj::dict(vec![]))));
    if is(s, "use_cm") && is_truthy_function(&s.attr("color_func")) {
        s.set("is_parametric", true);
        if s.attr("color_func").is_a(EXPR) {
            type_error("List2DSeries don't support symbolic expression for `color_func`.");
        }
    }
}

/// `bool(x)` of what may be a function.
fn is_truthy_function(x: &V) -> bool {
    callable(x) || x.truthy()
}

/// `np.array(items, dtype=np.float64)`.
fn float_array(items: &[V]) -> Obj {
    let number = |x: &V| match Value::from(x.0.clone()) {
        Value::F(x) => x,
        Value::I(n) => n as f64,
        Value::Py(_) => to_float(x),
        _ => not_ported("an array of floats from these numbers"),
    };
    NdArray::floats(items.iter().map(number).collect()).obj()
}

/// `LineOver1DRangeSeries.__init__`.
fn init_line_over_range(s: &V, expr: &V, range: &V, label: &V, kw: &Kwargs) {
    init_line(s, kw);
    s.set("expr", expression(expr));
    let (text, tex) = labels(&s.attr("expr"), label);
    s.set("_label", text);
    s.set("_latex_label", tex);
    s.set("ranges", vec![range]);
    s.set("_cast", class("builtins.complex"));
    s.set("_return", kw.get("return", none()));
    post_init(s);
    if !is(s, "_interactive_ranges") {
        let range = s.attr("ranges").at(0);
        let (start, end) = (to_complex(&range.at(1)), to_complex(&range.at(2)));
        // (im() of a nan is nan, which is equal to itself in SymPy)
        if start.1 != end.1 && !(start.1.is_nan() && end.1.is_nan()) {
            raise(
                ErrorKind::ValueError,
                "LineOver1DRangeSeries requires the imaginary part of the start and end values \
                 of the range to be the same.",
            );
        }
    }
    if is(s, "adaptive") && is(s, "_return") {
        warn(
            "The adaptive algorithm is unable to deal with complex numbers. Automatically \
             switching to uniform meshing.",
        );
        s.set("adaptive", false);
    }
}

fn warn(text: impl Into<String>) {
    crate::warnings::warn(ErrorKind::UserWarning, text);
}

/// The warning before an evaluation starts again with SymPy.
fn warn_of_failure(modules: &V, e: &SympyError) {
    let modules = match modules.is_none() {
        true => "NumPy/SciPy".to_string(),
        false => modules.str().to_string(),
    };
    warn(format!(
        "The evaluation with {modules} failed.\n{}: {}\nTrying to evaluate the expression with \
         Sympy, but it might be a slow operation.",
        e.kind.python_name(),
        e.message
    ));
}

/// `(str(expr), latex(expr))`, or the label if there is one.
fn labels(expr: &V, label: &V) -> (V, V) {
    if !label.is_none() {
        return (label.clone(), label.clone());
    }
    (v(text_of(expr)), latex(expr))
}

/// `label == str(expr)`, where the text of an array is `(array(...`.
fn is_text_of(label: &V, expr: &V) -> bool {
    let Some(text) = string(label) else {
        return false;
    };
    let opaque = |x: &V| matches!(&x.0, Obj::Inst(i) if i.is(array::PATH));
    if opaque(expr) || iterable(expr) && expr.items().iter().any(opaque) {
        if text.starts_with(['(', '<']) {
            not_ported("the text of an array");
        }
        return false;
    }
    text == text_of(expr)
}

fn init_parametric_line(s: &V, exprs: &[V], range: &V, label: &V, kw: &Kwargs) {
    init_line(s, kw);
    set_components(s, exprs);
    s.set("ranges", vec![range]);
    s.set("_cast", class("builtins.float"));
    let three = exprs.len() == 3;
    if three {
        s.set("adaptive", false);
    }
    s.set("use_cm", kw.get("use_cm", true));
    set_parametric_line_label(s, label);
    post_init(s);
    if three {
        for name in ["_xlim", "_ylim", "_zlim"] {
            s.set(name, none());
        }
    }
}

/// `self.expr_x = ...`, `self.expr_y = ...`, ..., `self.expr = (...)`.
fn set_components(s: &V, exprs: &[V]) {
    let exprs: Vec<V> = exprs.iter().map(expression).collect();
    for (name, e) in ["expr_x", "expr_y", "expr_z"].iter().zip(&exprs) {
        s.set(name, e);
    }
    s.set("expr", tup(exprs.into_iter().map(|e| e.0).collect()));
}

/// `ParametricLineBaseSeries._set_parametric_line_label`.
fn set_parametric_line_label(s: &V, label: &V) {
    let (var, expr) = (s.attr("var"), s.attr("expr"));
    let (text, tex) = labels(&var, label);
    s.set("_label", text);
    s.set("_latex_label", tex);
    let functions = expr.items().iter().any(callable);
    if matches!(s.attr("use_cm").0, Obj::Bool(false)) && s.attr("_label") == var.str() {
        s.set("_label", text_of(&expr));
        s.set("_latex_label", latex(&expr));
    }
    if functions && !is(s, "use_cm") && is_text_of(&s.attr("_label"), &expr) {
        s.set("_label", "");
    }
}

/// `SurfaceBaseSeries.__init__`.
fn init_surface_base(s: &V, kw: &Kwargs) {
    init_base(s, kw);
    s.set("use_cm", kw.get("use_cm", false));
    s.set("is_polar", kw.either("is_polar", "polar", false));
    s.set("surface_color", kw.get("surface_color", none()));
    s.set(
        "color_func",
        kw.get("color_func", color_by_height("SurfaceBaseSeries")),
    );
    if callable(&s.attr("surface_color")) {
        s.set("color_func", s.attr("surface_color"));
        s.set("surface_color", none());
    }
}

/// The default `color_func` of a class.
fn color_by_height(class: &str) -> V {
    let name = format!("{class}.__init__.<locals>.<lambda>");
    V(pyrun::inner("sympy.plotting.series", &name, 0, vec![]).expect("in the list"))
}

/// `SurfaceBaseSeries._set_surface_label`.
fn set_surface_label(s: &V, label: &V) {
    let exprs = s.attr("expr");
    let (text, tex) = labels(&exprs, label);
    s.set("_label", &text);
    s.set("_latex_label", tex);
    if several(&exprs).iter().any(callable) && is_text_of(&text, &exprs) {
        s.set("_label", "");
        s.set("_latex_label", "");
    }
}

/// `SurfaceOver2DRangeSeries.__init__`.
fn init_surface(s: &V, expr: &V, x: &V, y: &V, label: &V, kw: &Kwargs) {
    init_surface_base(s, kw);
    s.set("expr", expression(expr));
    s.set("ranges", vec![x, y]);
    set_surface_label(s, label);
    post_init(s);
    s.set("_xlim", tup(args![s.attr("start_x"), s.attr("end_x")]));
    s.set("_ylim", tup(args![s.attr("start_y"), s.attr("end_y")]));
}

/// `ParametricSurfaceSeries.__init__`.
fn init_parametric_surface(s: &V, exprs: &[V], ranges: &[V], label: &V, kw: &Kwargs) {
    init_surface_base(s, kw);
    set_components(s, exprs);
    s.set("ranges", ranges.to_vec());
    s.set(
        "color_func",
        kw.get("color_func", color_by_height("ParametricSurfaceSeries")),
    );
    set_surface_label(s, label);
    post_init(s);
}

/// `ImplicitSeries.__init__`.
fn init_implicit(s: &V, expr: &V, x: &V, y: &V, label: &V, kw: &Kwargs) {
    init_base(s, kw);
    s.set("adaptive", kw.get("adaptive", false));
    s.set("expr", expr);
    let (text, tex) = labels(expr, label);
    s.set("_label", text);
    s.set("_latex_label", tex);
    s.set("ranges", vec![x, y]);
    for (i, axis) in ["x", "y"].iter().enumerate() {
        let range = s.attr("ranges").at(i as i64).items();
        let [var, start, end] = &range[..] else {
            raise(ErrorKind::ValueError, "a range has three items");
        };
        s.set(&format!("var_{axis}"), var);
        s.set(&format!("start_{axis}"), start);
        s.set(&format!("end_{axis}"), end);
    }
    s.set("_color", kw.either("color", "line_color", none()));
    if is(s, "is_interactive") && is(s, "adaptive") {
        raise(
            ErrorKind::NotImplementedError,
            "Interactive plot with `adaptive=True` is not supported.",
        );
    }
    let mut depth = kw.get("depth", 0);
    if depth.cmp(">", 4) {
        depth = v(4);
    } else if depth.cmp("<", 0) {
        depth = v(0);
    }
    s.set("depth", 4 + depth);
    post_init(s);
}

/// The setter of `ImplicitSeries.expr`.
fn set_implicit_expr(s: &V, expr: &V) {
    block_lambda_functions(s, &[expr]);
    let (expr, has_equality) = has_equality(&sympify(&expr.0));
    s.set("_adaptive_expr", &expr);
    s.set("has_equality", has_equality);
    s.set("_label", expr.str());
    s.set("_latex_label", latex(&expr));
    let boolean = expr.is_a(BOOLEAN);
    if (boolean || expr.is_a("sympy.core.relational.Unequality")) && !is(s, "adaptive") {
        let what = match boolean {
            true => "contains Boolean functions. ",
            false => "is an unequality. ",
        };
        warn(format!(
            "The provided expression {what}In order to plot the expression, the algorithm \
             automatically switched to an adaptive sampling."
        ));
        s.set("adaptive", true);
    }
    if boolean {
        s.set("_non_adaptive_expr", none());
        s.set("_is_equality", false);
        return;
    }
    // _preprocess_meshgrid_expression
    let (expr, is_equality) = if expr.is_a(EQUALITY) {
        (expr.attr("lhs") - expr.attr("rhs"), true)
    } else if expr.is_a("sympy.core.relational.Relational") {
        (expr.attr("gts") - expr.attr("lts"), false)
    } else if is(s, "adaptive") {
        (expr, false)
    } else {
        raise(
            ErrorKind::NotImplementedError,
            "The expression is not supported for plotting in uniform meshed plot.",
        )
    };
    s.set("_non_adaptive_expr", expr);
    s.set("_is_equality", is_equality);
}

const BOOLEAN: &str = "sympy.logic.boolalg.BooleanFunction";
const EQUALITY: &str = "sympy.core.relational.Equality";

/// `ImplicitSeries._has_equality`.
fn has_equality(expr: &V) -> (V, bool) {
    let with_equality = |e: &V| {
        e.is_a(EQUALITY)
            || e.is_a("sympy.core.relational.GreaterThan")
            || e.is_a("sympy.core.relational.LessThan")
    };
    // arg_expand
    fn relations(e: &V, out: &mut Vec<V>) {
        for arg in e.attr("args").items() {
            if arg.is_a(BOOLEAN) {
                relations(&arg, out);
            } else if arg.is_a("sympy.core.relational.Relational") {
                out.push(arg);
            }
        }
    }
    if expr.is_a(BOOLEAN) {
        let mut found = vec![];
        relations(expr, &mut found);
        return (expr.clone(), found.iter().any(with_equality));
    }
    if !expr.is_a("sympy.core.relational.Relational") {
        return (f("Equality", args![expr, 0]), true);
    }
    (expr.clone(), with_equality(expr))
}

// ---------------------------------------------------------------------------
// what the constructors share

/// `BaseSeries._line_surface_color`.
fn line_surface_color(s: &V, name: &str, value: &V) {
    s.set(name, value);
    if callable(value) || value.is_a(EXPR) {
        s.set("color_func", value);
        s.set(name, none());
    } else if !value.is_none() {
        s.set("color_func", none());
    }
}

/// The setter of `BaseSeries.expr`.
fn set_expr(s: &V, e: &V) {
    let functions = several(e).iter().any(callable);
    if functions {
        s.set("_expr", e);
        return;
    }
    let expr = if iterable(e) {
        f("Tuple", e.items().into_iter().map(|x| x.0).collect())
    } else {
        sympify(&e.0)
    };
    s.set("_expr", &expr);
    // the upper bounds of sums and products
    let classes = PATHS_OF_SUMS.map(class);
    let mut bounds: Vec<V> = vec![];
    for sum in expr.m("atoms", args![classes[0], classes[1]]).items() {
        for limits in &sum.attr("args").items()[1..] {
            let last = limits.items().pop().expect("a limit");
            if last.0.is_symbol_instance() && !bounds.contains(&last) {
                bounds.push(last);
            }
        }
    }
    if bounds.len() > 1 {
        not_ported("the order of a set: sums and products with several symbols as bounds");
    }
    s.set("_needs_to_be_int", bounds);
    if !s.attr("_force_real_eval").is_true() {
        let real_only = [C::Ceiling, C::Floor, C::Atan2, C::Frac, C::Zeta];
        let has = match &expr.0 {
            Obj::Expr(e) => real_only.iter().any(|c| e.has_cls(*c)),
            _ => not_ported("a series of something that is no expression"),
        };
        let modules = s.attr("modules");
        let of_numpy = match &modules.0 {
            Obj::None => true,
            Obj::Str(m) => m.contains("numpy"),
            _ => false,
        };
        if has && of_numpy {
            let Obj::Expr(e) = &expr.0 else {
                unreachable!("just looked at")
            };
            // [ceiling, floor, atan2, frac, zeta]
            let found = real_only.iter().filter(|c| e.has_cls(**c));
            let found: Vec<_> = found
                .map(|c| crate::generated::CLASSES[*c as usize].name)
                .collect();
            warn(format!(
                "NumPy is unable to evaluate with complex numbers some of the functions included \
                 in this symbolic expression: [{}]. Hence, the evaluation will use real numbers. \
                 If you believe the resulting plot is incorrect, change the evaluation module by \
                 setting the `modules` keyword argument.",
                found.join(", ")
            ));
        }
        s.set("_force_real_eval", has);
    }
    if is(s, "_functions") {
        create_lambda_func(s);
    }
}

const PATHS_OF_SUMS: [&str; 2] = [
    "sympy.concrete.summations.Sum",
    "sympy.concrete.products.Product",
];

/// `_get_free_symbols(exprs)`.
fn free_symbols(exprs: &[V]) -> Vec<V> {
    let get = "sympy.plotting.utils._get_free_symbols";
    call(get, args![exprs.to_vec()], vec![]).members()
}

/// `BaseSeries._post_init`.
fn post_init(s: &V) {
    let expr = s.attr("expr");
    let functions = several(&expr).iter().any(callable);
    if functions && is(s, "params") {
        type_error(
            "`params` was provided, hence an interactive plot is expected. However, interactive \
             plots do not support user-provided numerical functions.",
        );
    }
    if functions && is_text_of(&s.attr("_label"), &expr) {
        s.set("label", "");
    }
    check_free_symbols(s);
    let adaptive = match &s.0 {
        Obj::Inst(i) => i.find("adaptive").is_some_and(|x| x.truthy()),
        _ => unreachable!("a series"),
    };
    if adaptive && is(s, "params") {
        warn(
            "`params` was provided, hence an interactive plot is expected. However, interactive \
             plots do not support adaptive evaluation. Automatically switched to adaptive=False.",
        );
        s.set("adaptive", false);
    }
}

/// `BaseSeries._check_fs`.
fn check_free_symbols(s: &V) {
    let exprs = several(&s.attr("expr"));
    if exprs.iter().any(callable) {
        return;
    }
    // (the label is read here, which for an ImplicitSeries can fail)
    s.attr("label");
    let params: Vec<V> = s.attr("params").items();
    let ranges = s.attr("ranges").items();
    let symbols: Vec<V> = ranges.iter().map(|r| r.at(0)).collect();
    let mut free = free_symbols(&exprs);
    free.retain(|x| !params.contains(x) && !symbols.contains(x));
    if !free.is_empty() {
        raise(
            ErrorKind::ValueError,
            "Incompatible expression and parameters.",
        );
    }
    for r in &ranges {
        let ends = &r.items()[1..];
        let free: Vec<V> = ends
            .iter()
            .flat_map(|e| e.attr("free_symbols").items())
            .collect();
        if symbols.iter().any(|x| free.contains(x)) {
            raise(
                ErrorKind::ValueError,
                "Range symbols can't be included into minimum and maximum of a range.",
            );
        }
        if !free.is_empty() {
            s.set("_interactive_ranges", true);
        }
        if free.iter().any(|x| !params.contains(x)) {
            raise(
                ErrorKind::ValueError,
                "Unknown symbols found in plotting range.",
            );
        }
    }
}

// ---------------------------------------------------------------------------
// labels and texts

/// `_get_wrapper_for_expr(ret)`, around the `%s`.
fn wrapper(ret: &V) -> (&'static str, &'static str) {
    match string(ret) {
        Some("real") => ("re(", ")"),
        Some("imag") => ("im(", ")"),
        Some("abs") => ("abs(", ")"),
        Some("arg") => ("arg(", ")"),
        _ => ("", ""),
    }
}

/// `wrapper % label`.
fn wrapped(label: &V, wrapper: &V) -> V {
    let Some(wrapper) = string(wrapper) else {
        not_ported("a wrapper that is not a string")
    };
    let parts: Vec<&str> = wrapper.split("%s").collect();
    match parts[..] {
        [before, after] if !before.contains('%') && !after.contains('%') => {
            v(format!("{before}{}{after}", label.str()))
        }
        _ => not_ported("this wrapper of a label"),
    }
}

/// `get_label(use_latex, wrapper)`.
fn get_label(owner: &str, s: &V, use_latex: &V, wrapper: &V) -> Option<V> {
    let label = s.attr("_label");
    if owner == "ParametricLineBaseSeries" {
        if is(s, "use_cm") {
            let var = s.attr("var");
            if v(var.str()) == label && use_latex.truthy() {
                return Some(wrapped(&latex(&var), wrapper));
            }
            return Some(label);
        }
        return Some(if !use_latex.truthy() {
            label
        } else if !is_text_of(&label, &s.attr("expr")) {
            s.attr("_latex_label")
        } else {
            wrapped(&s.attr("_latex_label"), wrapper)
        });
    }
    if matches!(use_latex.0, Obj::Bool(false)) {
        return Some(label);
    }
    let expr = match owner {
        "BaseSeries" => s.attr("expr"),
        "ImplicitSeries" => s.attr("_adaptive_expr"),
        _ => return None,
    };
    let latex = s.attr("_latex_label");
    Some(if is_text_of(&label, &expr) {
        wrapped(&latex, wrapper)
    } else {
        latex
    })
}

/// `str((start, end))` of what may be complex numbers.
fn end_texts(start: &V, end: &V) -> String {
    let text = |x: &V| match &x.0 {
        Obj::Complex(re, im) => crate::parsing::pyrepr::complex_repr(*re, *im),
        Obj::Float(x) => crate::parsing::pyrepr::float_repr(*x),
        _ => x.repr(),
    };
    format!("({}, {})", text(start), text(end))
}

/// `str(s)`.
fn text(owner: &str, s: &V) -> Option<String> {
    let str_of = |name: &str| text_of(&s.attr(name));
    let ends = |a: &str, b: &str| tup(args![s.attr(a), s.attr(b)]).str();
    let body = match owner {
        "List2DSeries" => return Some("2D list plot".to_string()),
        "LineOver1DRangeSeries" => {
            let real = |x: V| match x.0 {
                Obj::Complex(re, 0.0) => v(re),
                _ => x,
            };
            let (before, after) = wrapper(&s.attr("_return"));
            format!(
                "cartesian line: {before}{}{after} for {} over {}",
                str_of("expr"),
                str_of("var"),
                end_texts(&real(s.attr("start")), &real(s.attr("end"))),
            )
        }
        "Parametric2DLineSeries" => format!(
            "parametric cartesian line: ({}, {}) for {} over {}",
            str_of("expr_x"),
            str_of("expr_y"),
            str_of("var"),
            ends("start", "end"),
        ),
        "Parametric3DLineSeries" => format!(
            "3D parametric cartesian line: ({}, {}, {}) for {} over {}",
            str_of("expr_x"),
            str_of("expr_y"),
            str_of("expr_z"),
            str_of("var"),
            ends("start", "end"),
        ),
        "SurfaceOver2DRangeSeries" => format!(
            "{}: {} for {} over {} and {} over {}",
            if is(s, "is_3Dsurface") {
                "cartesian surface"
            } else {
                "contour"
            },
            str_of("expr"),
            str_of("var_x"),
            ends("start_x", "end_x"),
            str_of("var_y"),
            ends("start_y", "end_y"),
        ),
        "ParametricSurfaceSeries" => format!(
            "parametric cartesian surface: ({}, {}, {}) for {} over {} and {} over {}",
            str_of("expr_x"),
            str_of("expr_y"),
            str_of("expr_z"),
            str_of("var_u"),
            ends("start_u", "end_u"),
            str_of("var_v"),
            ends("start_v", "end_v"),
        ),
        "ImplicitSeries" => {
            let number = |name: &str| {
                let x = s.attr(name);
                if x.attr("free_symbols").truthy() {
                    x
                } else {
                    v(to_float(&x))
                }
            };
            let ends = |a: &str, b: &str| tup(args![number(a), number(b)]).str();
            format!(
                "Implicit expression: {} for {} over {} and {} over {}",
                str_of("_adaptive_expr"),
                str_of("var_x"),
                ends("start_x", "end_x"),
                str_of("var_y"),
                ends("start_y", "end_y"),
            )
        }
        _ => return None,
    };
    // _str_helper
    Some(if is(s, "is_interactive") {
        let names = s.attr("params").items().into_iter().map(|x| x.0).collect();
        format!("interactive {body} and parameters {}", tup(names).str())
    } else {
        body
    })
}

// ---------------------------------------------------------------------------
// evaluation

/// `lambdify(signature, expr, modules=modules, dummify=dummify)`.
fn lambdify(signature: &V, expr: &V, modules: V, dummify: bool) -> V {
    let signature = signature.items().into_iter().map(|x| x.0).collect();
    V(numeric::lambdify(
        signature,
        expr.0.clone(),
        modules.0,
        dummify,
    ))
}

/// `sorted(symbols, key=lambda t: t.name)`.
fn sorted_by_name(symbols: Vec<V>) -> V {
    let mut named: Vec<(String, V)> = symbols
        .into_iter()
        .map(|x| (x.attr("name").str(), x))
        .collect();
    named.in_order_by(|a, b| a.0.cmp(&b.0));
    if named.windows(2).any(|w| w[0].0 == w[1].0) {
        not_ported("the order of a set: two symbols of the same name");
    }
    v(named.into_iter().map(|x| x.1).collect::<Vec<V>>())
}

/// `BaseSeries._create_lambda_func`.
fn create_lambda_func(s: &V) {
    let exprs = several(&s.attr("expr"));
    if exprs.iter().any(callable) {
        let symbols = s.attr("ranges").items().iter().map(|r| r.at(0)).collect();
        s.set("_signature", sorted_by_name(symbols));
        let pairs = exprs.iter().map(|e| tup(args![e, none()]));
        s.set("_functions", pairs.collect::<Vec<V>>());
    } else {
        s.set("_signature", sorted_by_name(free_symbols(&exprs)));
        s.set("_functions", V(Obj::list(vec![])));
        let (functions, signature) = (s.attr("_functions"), s.attr("_signature"));
        for e in &exprs {
            functions.push(v(vec![
                lambdify(&signature, e, s.attr("modules"), false),
                lambdify(&signature, e, v("sympy"), true),
            ]));
        }
    }
    let color = s.attr("color_func");
    if color.is_a(EXPR) {
        s.set(
            "color_func",
            lambdify(&s.attr("_signature"), &color, none(), false),
        );
        s.set("_eval_color_func_with_signature", true);
    }
}

/// `arity(f)`.
fn arity(f: &V) -> usize {
    match Function::of(&f.0) {
        Some(f) => f.arity(),
        None => match &f.0 {
            Obj::Lambda(f) => f.parameters().len(),
            _ => not_ported("arity() of this function"),
        },
    }
}

/// `BaseSeries._discretize`.
fn discretize(start: &V, end: &V, n: &V, scale: &V, only_integers: bool) -> NdArray {
    let (mut start, mut end, mut n) = (start.clone(), end.clone(), n.clone());
    if only_integers {
        (start, end) = (to_int(&start), to_int(&end));
        n = &end - &start + 1;
    }
    let Obj::Int(n) = &n.0 else {
        type_error("'N' object cannot be interpreted as an integer");
    };
    let n = n.as_i64().unwrap_or_else(|| not_ported("that many points"));
    let linear = string(scale) == Some("linear");
    let is_complex = |x: &V| matches!(x.0, Obj::Complex(..));
    if is_complex(&start) || is_complex(&end) {
        if !linear {
            not_ported("a logarithmic scale between complex numbers");
        }
        let y = array::linspace_complex(to_complex(&start), to_complex(&end), n);
        return NdArray::new(vec![y.len()], Data::C(y));
    }
    let (start, end) = (to_float(&start), to_float(&end));
    NdArray::floats(if linear {
        array::linspace(start, end, n)
    } else {
        array::geomspace(start, end, n)
    })
}

/// `BaseSeries._create_discretized_domain`.
fn create_discretized_domain(s: &V) {
    let mut symbols = vec![];
    let mut axes = vec![];
    let whole = s.attr("_needs_to_be_int");
    for (i, r) in s.attr("ranges").items().iter().enumerate() {
        let value = |t: V| {
            if is(s, "_interactive_ranges") {
                to_complex(&t.m("subs", args![s.attr("params")]))
            } else {
                to_complex(&t)
            }
        };
        let (start, end) = (value(r.at(1)), value(r.at(2)));
        let real = start.1 == 0.0 && end.1 == 0.0;
        let number = |z: (f64, f64)| {
            if real {
                v(z.0)
            } else {
                V(Obj::Complex(z.0, z.1))
            }
        };
        let i = i as i64;
        let only_integers = is(s, "only_integers") || whole.has(r.at(0));
        // (`only_integers is True`)
        let exact = match s.attr("only_integers").0 {
            Obj::Bool(true) => true,
            ref x if x.truthy() => false,
            _ => only_integers,
        };
        let (n, scale) = (s.attr("n").at(i), s.attr("scales").at(i));
        let mut d = discretize(&number(start), &number(end), &n, &scale, exact);
        if only_integers {
            let truncated = d.real();
            if d != truncated {
                not_ported("complex numbers as integers");
            }
            d.data = Data::I(truncated.reals().iter().map(|x| *x as i64).collect());
        } else if !is(s, "_force_real_eval")
            && let Data::F(x) = &d.data
        {
            // d + 1j*c_start.imag
            d.data = Data::C(x.iter().map(|x| (x + 0.0, start.1)).collect());
        }
        symbols.push(r.at(0));
        axes.push(d);
    }
    // _create_discretized_domain_helper
    let meshes = array::meshgrid(&axes);
    let pairs = symbols.into_iter().zip(&meshes);
    s.set(
        "_discretized_domain",
        dict(pairs.map(|(x, m)| (x, V(m.obj())))),
    );
}

/// `BaseSeries._aggregate_args`.
fn aggregate_args(s: &V) -> Vec<Obj> {
    let (params, whole) = (s.attr("_params"), s.attr("_needs_to_be_int"));
    let one = |x: &V| {
        if !params.has(x) {
            return s.attr("_discretized_domain").at(x).0;
        }
        let value = params.at(x);
        if whole.has(x) {
            to_int(&value).0
        } else if is(s, "_force_real_eval") {
            value.0
        } else {
            let (x, y) = to_complex(&value);
            Obj::Complex(x, y)
        }
    };
    s.attr("_signature").items().iter().map(one).collect()
}

/// `_uniform_eval(f1, f2, *args)`: `f` at each point, with a nan where it
/// divides by zero or overflows; if anything else goes wrong, all over again
/// with `f2`, which uses SymPy.
fn uniform_eval(f1: &V, f2: &V, args: &[Value]) -> NdArray {
    let shape = args.iter().find_map(|a| match a {
        Value::Arr(a) => Some(a.shape.clone()),
        _ => None,
    });
    let shape = shape.unwrap_or_default();
    let size: usize = shape.iter().product();
    let evaluate = |f: &V| {
        let point = |i: usize| {
            // np.vectorize turns the numbers of an array into Python's
            let row = args.iter().map(|a| a.python_item(i)).collect();
            numeric::complex(&match Function::of(&f.0) {
                Some(f) => f.call(row),
                None => {
                    let row: Vec<Obj> = row.into_iter().map(Value::into_obj).collect();
                    Value::from(numeric::call(&f.0, &row))
                }
            })
        };
        let caught = [ErrorKind::ZeroDivisionError, ErrorKind::OverflowError];
        let point =
            |i| crate::error::catch_any(&caught, || point(i)).unwrap_or((f64::NAN, f64::NAN));
        Data::C((0..size).map(point).collect())
    };
    let data = match catch(|| evaluate(f1)) {
        Ok(data) => data,
        Err(e) if e.kind == ErrorKind::NotPortedYet => crate::error::reraise(e),
        Err(_) if f2.is_none() => raise(
            ErrorKind::RuntimeError,
            "Impossible to evaluate the provided numerical function",
        ),
        Err(e) => {
            warn_of_failure(&none(), &e);
            evaluate(f2)
        }
    };
    NdArray::new(shape, data)
}

/// `BaseSeries._correct_shape(a, b)`.
fn correct_shape(a: &Obj, b: &Obj) -> Obj {
    let b = NdArray::read(b).unwrap_or_else(|| not_ported("the shape of something else"));
    if let Some(a_) = NdArray::read(a) {
        if a_.shape == b.shape {
            return a.clone();
        }
        if a_.len() == b.len() {
            return NdArray::new(b.shape, a_.data).obj();
        }
        if !a_.shape.is_empty() {
            raise(ErrorKind::ValueError, "cannot reshape array");
        }
    }
    reshaped(Value::from(a.clone()), &b).into_obj()
}

/// A number times `np.ones_like(b)`.
fn reshaped(a: Value, b: &NdArray) -> Value {
    let n = b.len();
    let ones = match b.data {
        Data::B(_) => Data::B(vec![true; n]),
        Data::I(_) => Data::I(vec![1; n]),
        Data::F(_) => Data::F(vec![1.0; n]),
        Data::C(_) => Data::C(vec![(1.0, 0.0); n]),
    };
    let a = a.numpy();
    numeric::binop(
        Kind::Mult,
        &a,
        &Value::Arr(NdArray::new(b.shape.clone(), ones)),
    )
}

/// `BaseSeries._evaluate()`: the real parts of the coordinates, and the
/// complex values of each expression.
fn evaluate(s: &V) -> (Vec<NdArray>, Vec<NdArray>) {
    if !is(s, "_functions") {
        create_lambda_func(s);
    }
    if !is(s, "_discretized_domain") || is(s, "_interactive_ranges") {
        create_discretized_domain(s);
    }
    let domain = s.attr("_discretized_domain");
    let ranges = s.attr("ranges").items();
    let read = |x: &V| NdArray::read(&x.0).expect("an array");
    let axes: Vec<NdArray> = ranges.iter().map(|r| read(&domain.at(r.at(0)))).collect();
    let args: Vec<Value> = aggregate_args(s).into_iter().map(Value::from).collect();
    let functions = s.attr("_functions").items();
    let results = functions.iter().map(|f| {
        let r = uniform_eval(&f.at(0), &f.at(1), &args);
        if r.shape == axes[0].shape {
            return r;
        }
        match reshaped(Value::Arr(r), &axes[0]) {
            Value::Arr(a) => NdArray::new(a.shape.clone(), Data::C(a.complex())),
            _ => unreachable!("an array"),
        }
    });
    let results = results.collect();
    let real = |a: &NdArray| NdArray::new(a.shape.clone(), Data::F(a.real().reals()));
    (axes.iter().map(real).collect(), results)
}

// ---------------------------------------------------------------------------
// data

/// `BaseSeries.eval_color_func(*args)`.
fn eval_color_func(s: &V, args: &[Obj]) -> Obj {
    let color = s.attr("color_func");
    if is(s, "_eval_color_func_with_signature") {
        let result = numeric::call(&color.0, &aggregate_args(s));
        return match NdArray::read(&result) {
            Some(a) => match a.data {
                Data::C(_) => a.real_or_nan().obj(),
                _ => result,
            },
            None => type_error("'numpy.float64' object does not support item assignment"),
        };
    }
    let nargs = arity(&color);
    let (parametric, surface) = (is(s, "is_parametric"), is(s, "is_3Dsurface"));
    let call = |on: &[Obj], like: usize| correct_shape(&numeric::call(&color.0, on), &args[like]);
    let only = |i: usize| call(&args[i..=i], i);
    match nargs {
        1 if parametric && is(s, "is_2Dline") => only(if args.len() == 2 { 0 } else { 2 }),
        1 if parametric && (is(s, "is_3Dline") || surface) => only(3),
        1 => only(0),
        2 if surface && parametric => call(&args[3..], 3),
        n => call(&args[..n.min(args.len())], 0),
    }
}

/// `get_data()`, of all but the simplest series.
fn get_data(owner: &str, s: &V) -> Option<Vec<Obj>> {
    Some(match owner {
        "Line2DBaseSeries" => line_data(s),
        "Parametric3DLineSeries" => {
            let data = line_data(s);
            let [x, y, z, _] = &data[..] else {
                unreachable!("three coordinates and the parameter")
            };
            set_limits(s, &[("_xlim", x), ("_ylim", y), ("_zlim", z)]);
            data
        }
        "SurfaceOver2DRangeSeries" => {
            let (axes, results) = evaluate(s);
            let z = results[0].real_or_nan();
            let [mut x, mut y] = [axes[0].obj(), axes[1].obj()];
            if is(s, "is_polar") && surface_is_3d(s) {
                let (r, t) = (Value::Arr(axes[0].clone()), Value::Arr(axes[1].clone()));
                let along = |f: &str| {
                    let f = numeric::function(f, std::slice::from_ref(&t));
                    numeric::binop(Kind::Mult, &r, &f).into_obj()
                };
                (x, y) = (along("cos"), along("sin"));
            }
            let z = z.obj();
            set_limits(s, &[("_zlim", &z)]);
            apply_transform(s, vec![x, y, z])
        }
        "ParametricSurfaceSeries" => {
            let (axes, results) = evaluate(s);
            let mut data: Vec<Obj> = results.iter().map(|r| r.real_or_nan().obj()).collect();
            set_limits(
                s,
                &[
                    ("_xlim", &data[0]),
                    ("_ylim", &data[1]),
                    ("_zlim", &data[2]),
                ],
            );
            data.extend(axes.iter().map(NdArray::obj));
            apply_transform(s, data)
        }
        _ => return None,
    })
}

fn surface_is_3d(s: &V) -> bool {
    is(s, "is_3Dsurface")
}

/// `self._xlim = (np.amin(x), np.amax(x))`, ...
fn set_limits(s: &V, of: &[(&str, &Obj)]) {
    for (name, a) in of {
        let a = NdArray::read(a).unwrap_or_else(|| not_ported("the limits of a number"));
        s.set(
            name,
            tup(match &a.data {
                Data::I(x) if !x.is_empty() => {
                    let limit = |x: Option<&i64>| Value::I(*x.expect("one")).into_obj();
                    vec![limit(x.iter().min()), limit(x.iter().max())]
                }
                _ => {
                    let (low, high) = array::limits(&a.reals());
                    vec![numeric::float64(low), numeric::float64(high)]
                }
            }),
        );
    }
}

/// `BaseSeries._apply_transform(*args)`.
fn apply_transform(s: &V, args: Vec<Obj>) -> Vec<Obj> {
    let names: &[&str] = match args.len() {
        2 => &["_tx", "_ty"],
        3 if s.is_a(PARAMETRIC_2D) => &["_tx", "_ty", "_tp"],
        3 => &["_tx", "_ty", "_tz"],
        4 if s.is_a(PARAMETRIC_3D) => &["_tx", "_ty", "_tz", "_tp"],
        4 => &["_tx", "_ty", "_tx", "_ty"],
        5 if s.is_a(PARAMETRIC_SURFACE) => &["_tx", "_ty", "_tz", "", ""],
        6 => not_ported("the data of a series outside this module"),
        _ => return args,
    };
    let one = |(x, name): (Obj, &&str)| {
        let t = if name.is_empty() {
            none()
        } else {
            s.attr(name)
        };
        if t.is_none() {
            x
        } else {
            numeric::call(&t.0, &[x])
        }
    };
    args.into_iter().zip(names).map(one).collect()
}

/// `_adaptive_sampling()`, as far as it does not depend on chance: the ends
/// of the line are evaluated first, which can fail.
fn adaptive_sampling(s: &V, exprs: &[V], ends: [f64; 2], modules: V) -> Vec<Obj> {
    let signature = v(vec![s.attr("var")]);
    let evaluate = |functions: &[V]| {
        if crate::parsing::numpy::on() && functions.len() < 3 {
            let class = match functions.len() {
                1 => "LineOver1DRangeSeries",
                _ => "Parametric2DLineSeries",
            };
            let path = format!("sympy.plotting.series.{class}___adaptive_sampling_helper");
            let f = crate::parsing::pyrun::library::python_object(&path).expect("it is copied");
            let pos = std::iter::once(s).chain(functions).map(|v| v.0.clone());
            return crate::parsing::dispatch::iterate(&crate::parsing::dispatch::call(
                &f,
                pos.collect(),
                vec![],
            ));
        }
        for x in ends {
            for f in functions {
                // _adaptive_eval(f, x)
                let y = V(numeric::call(&f.0, &[Obj::Float(x)]));
                let y = if y.is_a(EXPR) && !y.attr("is_Number").truthy() {
                    y.m("evalf", vec![])
                } else {
                    y
                };
                to_complex(&y);
            }
        }
        not_ported("adaptive sampling, whose points are random")
    };
    let with = |modules: &V| {
        let one = |e: &V| {
            if !crate::parsing::numpy::on() {
                return lambdify(&signature, e, modules.clone(), false);
            }
            // (Python's own: `_adaptive_sampling_helper` calls it)
            let f = crate::parsing::dispatch::object("sympy.utilities.lambdify.lambdify", false);
            let kw = vec![("modules".to_string(), modules.0.clone())];
            let args = vec![signature.0.clone(), e.0.clone()];
            V(crate::parsing::dispatch::call(&f, args, kw))
        };
        exprs.iter().map(one).collect::<Vec<V>>()
    };
    let failed = catch(|| {
        if exprs.iter().all(callable) {
            evaluate(exprs)
        } else {
            evaluate(&with(&modules))
        }
    });
    match failed {
        Err(e) if e.kind == ErrorKind::NotPortedYet => crate::error::reraise(e),
        Err(e) => {
            warn_of_failure(&modules, &e);
            evaluate(&with(&v("sympy")))
        }
        Ok(points) => points,
    }
}

/// `LineOver1DRangeSeries._get_data_helper()`.
fn line_points(s: &V) -> Vec<Obj> {
    if is(s, "adaptive") && !is(s, "only_integers") {
        let ends = ["start", "end"].map(|e| to_complex(&s.attr(e)).0);
        return arrays(adaptive_sampling(
            s,
            &[s.attr("expr")],
            ends,
            s.attr("modules"),
        ));
    }
    let (axes, results) = evaluate(s);
    let result = results[0].complex();
    let ret = s.attr("_return");
    let map = |f: fn(f64, f64) -> f64| -> NdArray {
        let y = result.iter().map(|z| f(z.0, z.1)).collect();
        NdArray::new(results[0].shape.clone(), Data::F(y))
    };
    let y = match string(&ret) {
        None if ret.is_none() => results[0].real_or_nan(),
        Some("real") => map(|x, _| x),
        Some("imag") => map(|_, y| y),
        Some("abs") => map(|x, y| (x * x + y * y).sqrt()),
        Some("arg") => map(|x, y| y.atan2(x)),
        _ => raise(ErrorKind::ValueError, "`_return` not recognized."),
    };
    vec![axes[0].obj(), y.obj()]
}

/// `[np.array(t) for t in points]`; without numpy they stay lists.
fn arrays(points: Vec<Obj>) -> Vec<Obj> {
    if !crate::parsing::numpy::on() {
        return points;
    }
    points
        .into_iter()
        .map(|t| crate::parsing::numpy::array(&t))
        .collect()
}

/// `ParametricLineBaseSeries._get_data_helper()`.
fn parametric_points(s: &V) -> Vec<Obj> {
    if is(s, "adaptive") {
        let ends = ["start", "end"].map(|e| to_float(&s.attr(e)));
        return arrays(adaptive_sampling(s, &s.attr("expr").items(), ends, none()));
    }
    let (axes, results) = evaluate(s);
    let mut coords: Vec<Obj> = results.iter().map(|r| r.real_or_nan().obj()).collect();
    coords.push(axes[0].obj());
    if is(s, "is_2Dline") && is(s, "is_polar") {
        let (x, y) = (
            results[0].real_or_nan().reals(),
            results[1].real_or_nan().reals(),
        );
        let both = |f: fn(f64, f64) -> f64| {
            NdArray::floats(x.iter().zip(&y).map(|(x, y)| f(*x, *y)).collect()).obj()
        };
        coords[0] = both(|x, y| y.atan2(x));
        coords[1] = both(|x, y| (x * x + y * y).sqrt());
    }
    if callable(&s.attr("color_func")) {
        let color = eval_color_func(s, &coords);
        *coords.last_mut().expect("the parameter") = color;
    }
    coords
}

/// `List2DSeries._get_data_helper()`.
fn list_points(s: &V) -> Vec<Obj> {
    let coordinates = |name: &str| {
        let list = s.attr(name);
        if !is(s, "is_interactive") {
            return list.0;
        }
        let subs = || vec![("subs", s.attr("params").0)];
        let numbers = list
            .items()
            .into_iter()
            .map(|t| t.mk("evalf", vec![], subs()));
        float_array(&numbers.collect::<Vec<V>>())
    };
    let mut data = vec![coordinates("list_x"), coordinates("list_y")];
    if is(s, "use_cm") && callable(&s.attr("color_func")) {
        let color = eval_color_func(s, &data);
        data.push(color);
    }
    data
}

fn read(o: &Obj) -> NdArray {
    NdArray::read(o).unwrap_or_else(|| not_ported("a number where an array is usual"))
}

/// `Line2DBaseSeries.get_data()`.
fn line_data(s: &V) -> Vec<Obj> {
    let points = match path(s) {
        LINE => line_points(s),
        PARAMETRIC_2D | PARAMETRIC_3D => parametric_points(s),
        _ if s.is_a("sympy.plotting.series.List2DSeries") => list_points(s),
        _ => s.no_attribute("_get_data_helper"),
    };
    if path(s) == LINE && string(&s.attr("detect_poles")) == Some("symbolic") {
        let poles = NdArray::floats(symbolic_poles(s)).obj();
        let t = s.attr("_tx");
        let poles = if t.is_none() {
            poles
        } else {
            numeric::call(&t.0, &[poles])
        };
        s.set("poles_locations", V(poles));
    }
    let mut points = apply_transform(s, points);
    let flat = is(s, "is_2Dline");
    if flat && is(s, "detect_poles") {
        points[1] = without_poles(
            &read(&points[0]),
            &read(&points[1]),
            to_float(&s.attr("eps")),
        );
    }
    let unwrap = s.attr("unwrap");
    if unwrap.truthy() && flat {
        let (mut discont, mut period) = (None, std::f64::consts::TAU);
        if !unwrap.is_true() {
            for (k, x) in unwrap.pairs() {
                match string(&k) {
                    Some("discont") if x.is_none() => {}
                    Some("discont") => discont = Some(to_float(&x)),
                    Some("period") => period = to_float(&x),
                    _ => not_ported("this keyword of numpy.unwrap"),
                }
            }
        }
        let y = array::unwrap(&read(&points[1]).reals(), discont, period);
        points[1] = NdArray::floats(y).obj();
    }
    if s.attr("steps").is_true() {
        // the points twice or three times, without the ends
        let repeated = |o: &Obj, times: usize, from: usize| {
            let a = read(o);
            let n = (a.len() * times).saturating_sub(times - 1);
            a.at((from..from + n).map(|i| i / times)).obj()
        };
        if flat {
            points[0] = repeated(&points[0], 2, 1);
            points[1] = repeated(&points[1], 2, 0);
            points.truncate(if is(s, "is_parametric") { 3 } else { 2 });
        } else if is(s, "is_3Dline") {
            for (i, from) in [2, 0, 1].into_iter().enumerate() {
                points[i] = repeated(&points[i], 3, from);
            }
        }
    }
    if is(s, "exclude") {
        points = insert_exclusions(s, points);
    }
    points
}

impl V {
    fn no_attribute(&self, name: &str) -> ! {
        match &self.0 {
            Obj::Inst(i) => i.no_attribute(name),
            _ => unreachable!("a series"),
        }
    }
}

/// `_detect_poles_numerical_helper(x, y, eps)`: a nan after each steep step.
fn without_poles(x: &NdArray, y: &NdArray, eps: f64) -> Obj {
    let (x, y) = (x.reals(), y.reals());
    let threshold = std::f64::consts::FRAC_PI_2 - eps;
    let mut out = y.clone();
    for i in 1..x.len() {
        let angle = ((y[i] - y[i - 1]).abs() / (x[i] - x[i - 1])).atan();
        if angle.abs() >= threshold {
            out[i] = f64::NAN;
        }
    }
    NdArray::floats(out).obj()
}

/// `_detect_poles_symbolic_helper(expr, symb, start, end)`.
fn symbolic_poles(s: &V) -> Vec<f64> {
    let expr = s.attr("expr").m("subs", args![s.attr("params")]);
    let range = s.attr("ranges").at(0).items();
    let ends = [&range[1], &range[2]].map(|x| f("nsimplify", args![x]));
    let interval = f("Interval", args![ends[0], ends[1]]);
    let res = call(
        "sympy.calculus.util.continuous_domain",
        args![expr, range[0], interval],
        vec![],
    );
    let res = res.m("simplify", vec![]);
    if res == interval {
        return vec![];
    }
    let is_interval = |x: &V| x.is_a("sympy.sets.sets.Interval");
    let parts = res.attr("args").items();
    if !res.is_a("sympy.sets.sets.Union") || !parts.iter().all(is_interval) {
        raise(
            ErrorKind::ValueError,
            "Could not parse the following object",
        );
    }
    let mut poles: Vec<V> = vec![];
    for part in &parts {
        for (open, end) in [("left_open", "left"), ("right_open", "right")] {
            let end = part.attr(end);
            if part.attr(open).truthy() && !poles.contains(&end) {
                poles.push(end);
            }
        }
    }
    // list(set(poles))
    let poles = Obj::set(poles.into_iter().map(|p| p.0).collect());
    V(poles).items().iter().map(to_float).collect()
}

/// `Line2DBaseSeries._insert_exclusions(points)`: a nan at each excluded
/// place, between two points close to it.
fn insert_exclusions(s: &V, points: Vec<Obj>) -> Vec<Obj> {
    let mut points: Vec<Vec<f64>> = points.iter().map(|p| read(p).reals()).collect();
    let n = points.len();
    let k = if n == 2 { 0 } else { n - 1 };
    let functions: Vec<V> = s
        .attr("_functions")
        .items()
        .iter()
        .map(|f| f.at(0))
        .collect();
    for e in s.attr("exclude").items() {
        let e = to_float(&e);
        let at = &points[k];
        // the first point that is not before e
        let after = at.iter().position(|x| x - e >= 0.0);
        let Some(after) = after.filter(|_| at.iter().any(|x| x - e < 0.0 || (x - e).is_nan()))
        else {
            continue;
        };
        if after < 2 || after > at.len() - 1 {
            continue;
        }
        let i = after - 1;
        let (before, behind) = ((e - at[i]).abs(), (e - at[i + 1]).abs());
        // min(before, behind)
        let delta = if behind < before { behind } else { before } / 100.0;
        let (prev, post) = (e - delta, e + delta);
        let near = NdArray::floats(vec![prev, post]).obj();
        for (j, values) in points.iter_mut().enumerate() {
            let new = if j == k {
                [prev, e, post]
            } else {
                let c = if j > k { j - 1 } else { j };
                let f = functions
                    .get(c)
                    .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"));
                let r = NdArray::read(&numeric::call(&f.0, std::slice::from_ref(&near)))
                    .unwrap_or_else(|| type_error("'int' object is not subscriptable"));
                let r = r.reals();
                [r[0], f64::NAN, r[1]]
            };
            values.splice(i..=i, new);
        }
    }
    points
        .into_iter()
        .map(|p| NdArray::floats(p).obj())
        .collect()
}

/// `ImplicitSeries.get_data()`.
fn implicit_data(s: &V) -> Obj {
    if is(s, "adaptive") {
        if !crate::parsing::numpy::on() {
            not_ported("adaptive sampling, whose points are random");
        }
        let data = s.m("_adaptive_eval", vec![]);
        if !data.is_none() {
            return data.0;
        }
    }
    let (axes, results) = evaluate(s);
    let kind = if is(s, "_is_equality") {
        "contour"
    } else {
        "contourf"
    };
    tuple(vec![
        axes[0].obj(),
        axes[1].obj(),
        results[0].real_or_nan().obj(),
        Obj::str(kind),
    ])
}

/// `np.mean(..., 0)` of each point and the next.
fn centers_of_segments(a: &Obj) -> Obj {
    let a = read(a).reals();
    NdArray::floats(a.windows(2).map(|w| (w[0] + w[1]) / 2.0).collect()).obj()
}

/// The mean over the corners of each face. (SymPy counts the first corner
/// twice and leaves out the last.)
fn centers_of_faces(a: &Obj) -> Obj {
    let a = read(a);
    let [m, n] = a.shape[..] else {
        raise(ErrorKind::IndexError, "too many indices for array");
    };
    let x = a.reals();
    let at = |i: usize, j: usize| x[i * n + j];
    let mut out = vec![];
    for i in 0..m.saturating_sub(1) {
        for j in 0..n.saturating_sub(1) {
            out.push((at(i, j) + at(i + 1, j) + at(i, j + 1) + at(i, j)) / 4.0);
        }
    }
    let shape = vec![m.saturating_sub(1), n.saturating_sub(1)];
    NdArray::new(shape, Data::F(out)).obj()
}
