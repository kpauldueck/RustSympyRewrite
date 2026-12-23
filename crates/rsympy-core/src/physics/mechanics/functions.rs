//! `sympy.physics.mechanics.functions`: momentum and energy of bodies,
//! dynamicsymbols and fast substitution.

use std::collections::HashMap;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::call;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::dispatch;
use crate::parsing::eval::{
    Args, convert, new_set, py_eq, sympify_expr, type_error, type_name,
};
use crate::parsing::matobj::{self, wrap};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::isinstance;
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::inertia::DYADIC;
use crate::physics::mechanics::loads::{FRAME, POINT, VECTOR};
use crate::physics::mechanics::particle::PARTICLE;
use crate::physics::mechanics::rigidbody::RIGID_BODY;
use crate::physics::py::{self, V};
use crate::physics::pyval::{self, args};
use crate::physics::vector::functions::time;

const MODULE: &str = "sympy.physics.mechanics.functions.";
const INERTIA_MODULE: &str = "sympy.physics.mechanics.inertia.";

/// The functions of the module.
pub(crate) fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path.strip_prefix(MODULE)? {
        "linear_momentum" => linear_momentum(args),
        "angular_momentum" => angular_momentum(args),
        "kinetic_energy" => {
            let (frame, bodies) = frame_and_bodies(args);
            kinetic_energy(&frame, &bodies)
        }
        "potential_energy" => {
            args.no_more_keywords();
            potential_energy(&args.pos)
        }
        "Lagrangian" => {
            let (frame, bodies) = frame_and_bodies(args);
            check_bodies(&bodies);
            let kinetic = V(kinetic_energy(&frame, &bodies));
            (kinetic - V(potential_energy(&bodies))).0
        }
        "center_of_mass" => center_of_mass(args),
        "find_dynamicsymbols" => {
            let [expression, exclude, frame] =
                args.bind(["expression", "exclude", "reference_frame"], 1);
            find_dynamicsymbols(
                &expression.expect("required"),
                exclude.as_ref(),
                frame.as_ref(),
            )
        }
        "msubs" => {
            let smart = args.take("smart").is_some_and(|v| v.truthy());
            // (msubs takes any other keyword and ignores it)
            args.kw.clear();
            if args.pos.is_empty() {
                type_error("msubs() missing 1 required positional argument: 'expr'");
            }
            let expr = args.pos.remove(0);
            msubs(&expr, &args.pos, smart)
        }
        "_validate_coordinates" => {
            let [coordinates, speeds, duplicates, dynamic, auxiliary] = args.bind(
                [
                    "coordinates",
                    "speeds",
                    "check_duplicates",
                    "is_dynamicsymbols",
                    "u_auxiliary",
                ],
                0,
            );
            let yes = |v: Option<Obj>| v.is_none_or(|v| v.truthy());
            validate_coordinates(
                &items(coordinates),
                &items(speeds),
                yes(duplicates),
                yes(dynamic),
                &items(auxiliary),
            );
            Obj::None
        }
        "inertia" | "inertia_of_point_mass" => {
            // (moved; the old name warns)
            let name = path.strip_prefix(MODULE).expect("matched above");
            return super::inertia::function(&format!("{INERTIA_MODULE}{name}"), args);
        }
        "gravity" => {
            return super::loads::function("sympy.physics.mechanics.loads.gravity", args);
        }
        "mechanics_printing" => dispatch::call(
            &dispatch::object("sympy.physics.vector.printing.init_vprinting", false),
            std::mem::take(&mut args.pos),
            std::mem::take(&mut args.kw),
        ),
        "_parse_linear_solver" => {
            let [solver] = args.bind(["linear_solver"], 1);
            parse_linear_solver(&solver.expect("required"))
        }
        "_f_list_parser" => {
            let [fl, frame] = args
                .bind(["fl", "ref_frame"], 2)
                .map(|o| pyval::V(o.expect("required")));
            let (velocities, forces) = f_list_parser(&fl, &frame);
            let tuple = |l: Vec<pyval::V>| Obj::tuple(l.into_iter().map(|x| x.0).collect());
            Obj::tuple(vec![tuple(velocities), tuple(forces)])
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// for KanesMethod and LagrangesMethod

/// The function that `_parse_linear_solver` makes for a method's name, as an
/// object that holds the name.
const SOLVER: &str = "sympy.physics.mechanics.functions._parse_linear_solver.<locals>.<lambda>";

/// `_parse_linear_solver(linear_solver)`.
pub(super) fn parse_linear_solver(linear_solver: &Obj) -> Obj {
    if linear_solver.callable() || isinstance(linear_solver, SOLVER) {
        linear_solver.clone()
    } else {
        Obj::Inst(Inst::with_base(
            SOLVER,
            Obj::tuple(vec![linear_solver.clone()]),
        ))
    }
}

/// `_parse_linear_solver(linear_solver)(a, b)`.
pub(super) fn linear_solve(linear_solver: &pyval::V, a: &pyval::V, b: &pyval::V) -> pyval::V {
    let args = args![a, b];
    match parse_linear_solver(&linear_solver.0) {
        Obj::Inst(i) if i.is_instance(SOLVER) => {
            a.mk("solve", args![b], vec![("method", i.args().remove(0))])
        }
        f => pyval::V(dispatch::call(&f, args, vec![])),
    }
}

/// `_f_list_parser(fl, ref_frame)`: the velocities in the frame of the points
/// and frames that the loads act on, and the loads.
pub(super) fn f_list_parser(
    fl: &pyval::V,
    ref_frame: &pyval::V,
) -> (Vec<pyval::V>, Vec<pyval::V>) {
    if !fl.truthy() {
        return (vec![], vec![]);
    }
    let one = |pair: &pyval::V| {
        let Ok([obj, force]) = <[pyval::V; 2]>::try_from(pair.items()) else {
            raise(ErrorKind::ValueError, "expected two values to unpack")
        };
        let velocity = if obj.is_a(FRAME) {
            "ang_vel_in"
        } else if obj.is_a(POINT) {
            "vel"
        } else {
            type_error("First entry in each forcelist pair must be a point or frame.")
        };
        (obj.m(velocity, args![ref_frame]), force)
    };
    fl.items().iter().map(one).unzip()
}

// ---------------------------------------------------------------------------
// bodies

fn check_frame(frame: &Obj) {
    if !isinstance(frame, FRAME) {
        type_error("Please enter a valid ReferenceFrame");
    }
}

fn is_body(o: &Obj) -> bool {
    isinstance(o, PARTICLE) || isinstance(o, RIGID_BODY)
}

fn check_body(o: &Obj) {
    if !is_body(o) {
        type_error("*body must have only Particle or RigidBody");
    }
}

fn check_bodies(bodies: &[Obj]) {
    bodies.iter().for_each(check_body);
}

/// The arguments of `f(frame, *body)`.
fn frame_and_bodies(args: &mut Args) -> (Obj, Vec<Obj>) {
    let mut pos = std::mem::take(&mut args.pos);
    let frame = args
        .take("frame")
        .filter(|_| pos.is_empty())
        .unwrap_or_else(|| {
            if pos.is_empty() {
                type_error("missing 1 required positional argument: 'frame'");
            }
            pos.remove(0)
        });
    args.no_more_keywords();
    check_frame(&frame);
    (frame, pos)
}

fn zero_vector() -> V {
    V(py::new(VECTOR, [&int(0)]))
}

/// `linear_momentum(frame, *body)`.
fn linear_momentum(args: &mut Args) -> Obj {
    let (frame, bodies) = frame_and_bodies(args);
    let sum = bodies.iter().fold(zero_vector(), |sum, e| {
        check_body(e);
        sum + V(py::method(e, "linear_momentum", [&frame]))
    });
    sum.0
}

/// `angular_momentum(point, frame, *body)`.
fn angular_momentum(args: &mut Args) -> Obj {
    args.no_more_keywords();
    let [point, frame, bodies @ ..] = &args.pos[..] else {
        type_error("angular_momentum() missing required positional arguments")
    };
    check_frame(frame);
    if !isinstance(point, POINT) {
        type_error("Please specify a valid Point");
    }
    let sum = bodies.iter().fold(zero_vector(), |sum, e| {
        check_body(e);
        sum + V(py::method(e, "angular_momentum", [point, frame]))
    });
    sum.0
}

fn kinetic_energy(frame: &Obj, bodies: &[Obj]) -> Obj {
    let zero = V(Obj::Expr(s::zero()));
    let sum = bodies.iter().fold(zero, |sum, e| {
        check_body(e);
        sum + V(py::method(e, "kinetic_energy", [frame]))
    });
    sum.0
}

fn potential_energy(bodies: &[Obj]) -> Obj {
    let zero = V(Obj::Expr(s::zero()));
    let sum = bodies.iter().fold(zero, |sum, e| {
        check_body(e);
        sum + V(dispatch::attribute(e, "potential_energy"))
    });
    sum.0
}

/// `center_of_mass(point, *bodies)`.
fn center_of_mass(args: &mut Args) -> Obj {
    args.no_more_keywords();
    let [point, bodies @ ..] = &args.pos[..] else {
        type_error("center_of_mass() missing 1 required positional argument: 'point'")
    };
    if bodies.is_empty() {
        type_error("No bodies(instances of Particle or Rigidbody) were passed.");
    }
    let mut total_mass = V::int(0);
    let mut vec = zero_vector();
    for i in bodies {
        if !is_body(i) {
            not_ported("center_of_mass of another object");
        }
        let get = |n: &str| dispatch::attribute(i, n);
        total_mass = total_mass + V(get("mass"));
        let position = py::method(&get("masscenter"), "pos_from", [point]);
        vec = vec + V(get("mass")) * V(position);
    }
    (vec / total_mass).0
}

// ---------------------------------------------------------------------------
// dynamicsymbols

/// `isinstance(o, (AppliedUndef, Derivative)) and o.free_symbols == {t}`.
fn is_dynamicsymbol(o: &Obj) -> bool {
    let Obj::Expr(e) = o else { return false };
    let t = sympify_expr(&time());
    (e.is_a(Tag::AppliedUndef) || e.is_cls(C::Derivative)) && e.free_symbols() == [t]
}

/// `find_dynamicsymbols(expression, exclude=None, reference_frame=None)`.
pub(crate) fn find_dynamicsymbols(
    expression: &Obj,
    exclude: Option<&Obj>,
    reference_frame: Option<&Obj>,
) -> Obj {
    let exclude = match exclude {
        None => vec![],
        Some(o) if !o.truthy() => vec![],
        Some(o) if is_iterable(o) => items(Some(o.clone())),
        Some(_) => type_error("exclude kwarg must be iterable"),
    };
    let expression = if isinstance(expression, VECTOR) {
        match reference_frame {
            None | Some(Obj::None) => raise(
                ErrorKind::ValueError,
                "You must provide reference_frame when passing a vector expression, got None.",
            ),
            Some(frame) => py::method(expression, "to_matrix", [frame]),
        }
    } else {
        expression.clone()
    };
    let class = |n: &str| dispatch::object(&format!("sympy.core.function.{n}"), true);
    let atoms = py::method(
        &expression,
        "atoms",
        [&class("AppliedUndef"), &class("Derivative")],
    );
    let Obj::Set(atoms) = atoms else {
        not_ported("atoms() that gives no set")
    };
    new_set(
        atoms
            .iter()
            .filter(|i| is_dynamicsymbol(i) && !exclude.iter().any(|x| py_eq(x, i)))
            .cloned()
            .collect(),
    )
}

/// `iterable(o)`, for the objects that come here.
pub(super) fn is_iterable(o: &Obj) -> bool {
    match o {
        Obj::Expr(e) => e.is_cls(C::Tuple) || !e.is_a(Tag::Expr),
        Obj::None
        | Obj::Bool(_)
        | Obj::Int(_)
        | Obj::Float(_)
        | Obj::Str(_)
        | Obj::Inst(_)
        | Obj::Entry(_) => false,
        _ => true,
    }
}

/// The items of an argument that may be one object, several or `None`. (The
/// order does not matter to those who ask for the items of a set.)
fn items(o: Option<Obj>) -> Vec<Obj> {
    match o {
        None | Some(Obj::None) => vec![],
        Some(Obj::Set(v)) => v.to_vec(),
        Some(o) if is_iterable(&o) => dispatch::iterate(&o),
        Some(o) => vec![o],
    }
}

/// `_validate_coordinates`: a `ValueError` if a coordinate or speed comes
/// twice or is no dynamicsymbol.
pub(crate) fn validate_coordinates(
    coordinates: &[Obj],
    speeds: &[Obj],
    check_duplicates: bool,
    is_dynamicsymbols: bool,
    u_auxiliary: &[Obj],
) {
    let has = |v: &[Obj], o: &Obj| v.iter().any(|x| py_eq(x, o));
    let twice = |v: &[Obj]| v.iter().enumerate().any(|(i, x)| has(&v[..i], x));
    let error = |what: &str| -> ! { raise(ErrorKind::ValueError, what) };
    if check_duplicates {
        let overlap = |v: &[Obj], w: &[Obj]| v.iter().any(|x| has(w, x));
        if twice(coordinates) || twice(speeds) || twice(u_auxiliary) {
            error("The generalized coordinates and speeds should be unique.");
        }
        if overlap(coordinates, speeds) {
            error("Symbols are defined as both generalized coordinates and generalized speeds.");
        }
        if overlap(coordinates, u_auxiliary) || overlap(speeds, u_auxiliary) {
            error("Auxiliary speeds are also defined as generalized coordinates or speeds.");
        }
    }
    if is_dynamicsymbols {
        for o in coordinates.iter().chain(speeds).chain(u_auxiliary) {
            if !is_dynamicsymbol(o) {
                error("A generalized coordinate or speed is not a dynamicsymbol.");
            }
        }
    }
}

// ---------------------------------------------------------------------------
// msubs

/// What to put for each expression.
type SubDict = HashMap<Expr, Obj>;

/// `msubs(expr, *sub_dicts, smart=False)`.
pub(crate) fn msubs(expr: &Obj, sub_dicts: &[Obj], smart: bool) -> Obj {
    let mut merged: Vec<(Obj, Obj)> = Vec::new();
    for d in sub_dicts {
        let Obj::Dict(d) = d else {
            type_error(format!("'{}' object is not iterable", type_name(d)))
        };
        for (k, v) in d.borrow().iter() {
            match merged.iter_mut().find(|(x, _)| py_eq(x, k)) {
                Some(slot) => slot.1 = v.clone(),
                None => merged.push((k.clone(), v.clone())),
            }
        }
    }
    let sub_dict: SubDict = merged
        .into_iter()
        // (what cannot be sympified equals no expression)
        .filter_map(|(k, v)| Some((convert(&k)?, v)))
        .collect();
    let one = |e: &Expr| {
        if smart {
            smart_subs(e, &sub_dict)
        } else {
            crawl(e, &|e| sub_func(e, &sub_dict))
        }
    };
    match expr {
        Obj::Expr(e) => one(e),
        _ => measures(expr, &mut |e| sympify_expr(&one(e))),
    }
}

/// `expr.applyfunc(f)` for a mutable matrix, a vector or a dyadic.
fn measures(expr: &Obj, f: &mut dyn FnMut(&Expr) -> Expr) -> Obj {
    match expr {
        Obj::Matrix(m) => wrap(m.borrow().applyfunc(f)),
        Obj::Inst(i) if i.is_instance(VECTOR) => {
            // Vector.applyfunc: `Vector({frame: measures})`
            let terms = Obj::dict(vec![]);
            for part in dispatch::iterate(&i.attr("args")) {
                let at = |n: i64| dispatch::subscript(&part, &int(n));
                let m = matobj::matrix(&at(0)).expect("the measures are a matrix");
                pyval::V(terms.clone()).put(at(1), wrap(m.applyfunc(f)));
            }
            py::new(VECTOR, [&terms])
        }
        Obj::Inst(i) if i.is_instance(DYADIC) => {
            // Dyadic.applyfunc: `out += f(a) * (b.outer(c))`
            let zero = V(py::new(DYADIC, [&int(0)]));
            let terms = dispatch::iterate(&i.attr("args"));
            let sum = terms.iter().fold(zero, |out, part| {
                let at = |n: i64| dispatch::subscript(part, &int(n));
                let measure = f(&sympify_expr(&at(0)));
                out + V(Obj::Expr(measure)) * V(py::method(&at(1), "outer", [&at(2)]))
            });
            sum.0
        }
        o => not_ported(format!("msubs of a {}", type_name(o))),
    }
}

/// `_crawl(expr, func)`: rebuilds the tree where `func` does not answer.
fn crawl(expr: &Expr, func: &dyn Fn(&Expr) -> Option<Obj>) -> Obj {
    if let Some(v) = func(expr) {
        return v;
    }
    let new_args = expr
        .args()
        .iter()
        .map(|a| sympify_expr(&crawl(a, func)))
        .collect();
    Obj::Expr(expr.func(new_args))
}

/// `not expr.args or expr.is_Derivative`.
fn is_leaf(expr: &Expr) -> bool {
    expr.args().is_empty() || expr.is_cls(C::Derivative)
}

/// `_sub_func(expr, sub_dict)`.
fn sub_func(expr: &Expr, sub_dict: &SubDict) -> Option<Obj> {
    match sub_dict.get(expr) {
        Some(v) => Some(v.clone()).filter(|v| !matches!(v, Obj::None)),
        None => is_leaf(expr).then(|| Obj::Expr(expr.clone())),
    }
}

/// `_tan_repl_func(expr)`.
fn tan_repl_func(expr: &Expr) -> Option<Obj> {
    if expr.is_cls(C::Tan) {
        let of = |c: C| call(c, expr.args().to_vec());
        return Some(Obj::Expr(ops::div(&of(C::Sin), &of(C::Cos))));
    }
    is_leaf(expr).then(|| Obj::Expr(expr.clone()))
}

/// `_smart_subs(expr, sub_dict)`: like `msubs`, but simplifies a fraction
/// whose denominator would be zero.
fn smart_subs(expr: &Expr, sub_dict: &SubDict) -> Obj {
    let expr = sympify_expr(&crawl(expr, &tan_repl_func));
    recurser(&expr, sub_dict)
}

fn recurser(expr: &Expr, sub_dict: &SubDict) -> Obj {
    let mut expr = expr.clone();
    if let Some((num, den)) = fraction_decomp(&expr) {
        let denom_subbed = sympify_expr(&recurser(&den, sub_dict));
        if py_eq(&Obj::Expr(crate::evalf::evalf(&denom_subbed, 15)), &int(0)) {
            // If denom is 0 after this, attempt to simplify the bad expr
            expr = sympify_expr(&py::call_global("simplify", vec![Obj::Expr(expr)]));
        } else {
            // Expression won't result in nan, find numerator
            let num_subbed = recurser(&num, sub_dict);
            return dispatch::binary("/", &num_subbed, &Obj::Expr(denom_subbed));
        }
    }
    // We have to crawl the tree manually, because `expr` may have been
    // modified in the simplify step. First, perform subs as normal:
    if let Some(v) = sub_func(&expr, sub_dict) {
        return v;
    }
    let new_args = expr
        .args()
        .iter()
        .map(|a| sympify_expr(&recurser(a, sub_dict)))
        .collect();
    Obj::Expr(expr.func(new_args))
}

/// `_fraction_decomp(expr)`: numerator and denominator, `None` where the
/// denominator is 1.
fn fraction_decomp(expr: &Expr) -> Option<(Expr, Expr)> {
    if !expr.is_cls(C::Mul) {
        return None;
    }
    let (mut num, mut den) = (Vec::new(), Vec::new());
    for a in expr.args() {
        let below = a.is_cls(C::Pow)
            && dispatch::binary("<", &Obj::Expr(a.arg(1).clone()), &int(0)).truthy();
        if below {
            den.push(ops::div(&s::one(), a));
        } else {
            num.push(a.clone());
        }
    }
    if den.is_empty() {
        return None;
    }
    let den = crate::mul::mul(den);
    // (den == 1 counts as no denominator, and the numerator is dropped too)
    (!den.is_cls(C::One)).then(|| (crate::mul::mul(num), den))
}
