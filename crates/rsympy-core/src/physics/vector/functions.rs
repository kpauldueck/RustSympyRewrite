//! `sympy.physics.vector.functions`.

use std::cell::RefCell;
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify, type_error};
use crate::parsing::instance::int;
use crate::parsing::pyobj::Obj;
use crate::parsing::utilities::iterable;
use crate::physics::py;
use crate::physics::pyval::{V, args, dict, f, or, tup, v};
use crate::symbol::symbol;

use super::dyadic::{self, is_dyadic};
use super::frame::COORDINATE;
pub(crate) use super::frame::check_frame;
use super::vector::{self, is_vector};

pub(crate) const DYNAMICSYMBOLS: &str = "sympy.physics.vector.functions.dynamicsymbols";

thread_local! {
    /// `dynamicsymbols._t` and `dynamicsymbols._str`, once they were set.
    static TIME: RefCell<Option<Expr>> = const { RefCell::new(None) };
    static MARK: RefCell<Option<Rc<str>>> = const { RefCell::new(None) };
}

/// `dynamicsymbols._t`.
pub(crate) fn time_symbol() -> Expr {
    TIME.with_borrow(Clone::clone)
        .unwrap_or_else(|| symbol("t"))
}

/// `dynamicsymbols._t`.
pub(crate) fn time() -> Obj {
    Obj::Expr(time_symbol())
}

/// `dynamicsymbols._str`: what `vprint` writes for each time derivative.
pub(crate) fn mark() -> String {
    MARK.with_borrow(|m| m.as_deref().unwrap_or("'").to_string())
}

/// `dynamicsymbols.name = v`.
pub(crate) fn set_attribute(name: &str, v: &Obj) {
    match (name, v) {
        ("_t", Obj::Expr(t)) if t.is_Symbol() => TIME.set(Some(t.clone())),
        ("_str", Obj::Str(s)) => MARK.set(Some(Rc::from(&**s))),
        _ => not_ported(format!("setting {name} of dynamicsymbols to this")),
    }
}

/// Both as they were in the beginning.
pub(crate) fn reset() {
    TIME.set(None);
    MARK.set(None);
}

/// `dynamicsymbols(names)`.
pub(crate) fn dynamicsymbols(names: &str) -> Obj {
    call_dynamicsymbols(&mut Args {
        name: "dynamicsymbols".to_string(),
        pos: vec![Obj::str(names)],
        kw: vec![],
    })
}

/// `dynamicsymbols(names, level=0, **assumptions)`.
pub(crate) fn call_dynamicsymbols(args: &mut Args) -> Obj {
    let (names, level) = {
        let (names, level) = (args.take("names"), args.take("level"));
        let kw = std::mem::take(&mut args.kw);
        args.kw.extend(names.map(|v| ("names".to_string(), v)));
        args.kw.extend(level.map(|v| ("level".to_string(), v)));
        let [names, level] = args.bind(["names", "level"], 1);
        args.kw = kw;
        (names.expect("required"), level)
    };
    let level = match level {
        None => 0,
        Some(l) => match crate::parsing::eval::index(&l).and_then(|i| i.as_i64()) {
            Some(n) => n,
            None => type_error("can't multiply sequence by this level"),
        },
    };
    let function = |name: &str, is_class| dispatch::object(name, is_class);
    let mut kw = std::mem::take(&mut args.kw);
    kw.push((
        "cls".to_string(),
        function("sympy.core.function.Function", true),
    ));
    let esses = dispatch::call(
        &function("sympy.core.symbol.symbols", false),
        vec![names],
        kw,
    );
    let t = time();
    let one = |e: &Obj| {
        let diff = function("sympy.core.function.diff", false);
        (0..level).fold(dispatch::call(e, vec![t.clone()], vec![]), |e, _| {
            dispatch::call(&diff, vec![e, t.clone()], vec![])
        })
    };
    match &esses {
        Obj::Tuple(_) | Obj::List(_) => {
            Obj::list(dispatch::iterate(&esses).iter().map(one).collect())
        }
        e => one(e),
    }
}

/// `express(expr, frame, frame2, variables)`.
pub(crate) fn express(expr: &Obj, frame: &Obj, frame2: Option<&Obj>, variables: bool) -> V {
    check_frame(frame);
    let (expr, frame) = (v(expr), v(frame));
    if expr == 0 {
        return expr;
    }
    // what the coordinates of the frames are in `frame`
    let coordinates = |frames: Vec<V>| {
        let map = dict::<Obj, Obj>([]);
        for f in frames {
            for (k, x) in f.m("variable_map", args![frame]).pairs() {
                map.put(k, x);
            }
        }
        map
    };
    if is_vector(&expr.0) {
        let expr = match variables {
            true => {
                let frames = vector::parts(&expr.0).into_iter().map(|p| p.1).collect();
                expr.m("subs", args![coordinates(frames)])
            }
            false => expr,
        };
        let mut outvec = vector::zero();
        for (numbers, of) in vector::parts(&expr.0) {
            let part = match of == frame {
                true => (numbers, of),
                false => (frame.m("dcm", args![of]) * numbers, frame.clone()),
            };
            outvec = outvec + vector::vector(vec![part]);
        }
        return outvec;
    }
    if is_dyadic(&expr.0) {
        let frame2 = frame2
            .filter(|x| !matches!(x, Obj::None))
            .unwrap_or(&frame.0);
        check_frame(frame2);
        let mut ol = dyadic::zero();
        for (a, b, c) in dyadic::parts(&expr.0) {
            let left = express(&b.0, &frame.0, None, variables);
            let right = express(&c.0, frame2, None, variables);
            ol = ol + express(&a.0, &frame.0, None, variables) * left.op("|", right);
        }
        return ol;
    }
    if !variables {
        return expr;
    }
    // Given expr is a scalar field
    let expr = V(sympify(&expr.0));
    let mut frames: Vec<V> = vec![];
    for x in expr.attr("free_symbols").members() {
        if x.is_a(COORDINATE) {
            let of = x.attr("frame");
            if of != frame && !frames.contains(&of) {
                frames.push(of);
            }
        }
    }
    expr.m("subs", args![coordinates(frames)])
}

/// `time_derivative(expr, frame, order)`.
pub(crate) fn time_derivative(expr: &Obj, frame: &Obj, order: &Obj) -> V {
    check_frame(frame);
    let (expr, order) = (v(expr), v(order));
    if order == 0 {
        return expr;
    }
    if order.op("%", 1) != 0 || order.cmp("<", 0) {
        raise(ErrorKind::ValueError, "Unsupported value of order entered");
    }
    let t = time();
    let this = v(frame);
    let next = |x: V| time_derivative(&x.0, frame, &(&order - 1).0);
    let once = |x: &V, frame: &Obj| time_derivative(&x.0, frame, &int(1));
    if is_vector(&expr.0) {
        let mut outlist = vec![];
        for (numbers, of) in vector::parts(&expr.0) {
            if of == this {
                let numbers = express(&numbers.0, frame, None, true).m("diff", args![t]);
                outlist.push((numbers, this.clone()));
            } else {
                let one = vector::vector(vec![(numbers, of.clone())]);
                let turning = of.m("ang_vel_in", args![this]).op("^", &one);
                outlist.extend(vector::parts(&(once(&one, &of.0) + turning).0));
            }
        }
        return next(vector::vector(outlist));
    }
    if is_dyadic(&expr.0) {
        let mut ol = dyadic::zero();
        for (a, b, c) in dyadic::parts(&expr.0) {
            ol = ol + a.m("diff", args![t]) * b.op("|", &c);
            ol = ol + &a * once(&b, frame).op("|", &c);
            ol = ol + &a * b.op("|", once(&c, frame));
        }
        return next(ol);
    }
    f("diff", args![express(&expr.0, frame, None, true), t, order])
}

/// `kinematic_equations(speeds, coords, rot_type, rot_order='')`.
fn kinematic_equations(speeds: &Obj, coords: &Obj, rot_type: &Obj, rot_order: &Obj) -> V {
    let rot_order: String = py::str(rot_order)
        .chars()
        .map(|c| match c {
            'X' | 'x' => '1',
            'Y' | 'y' => '2',
            'Z' | 'z' => '3',
            c => c,
        })
        .collect();
    let rot_type = match rot_type {
        Obj::Str(s) => s.to_lowercase(),
        _ => raise(ErrorKind::AttributeError, "no attribute 'lower'"),
    };
    let sequence = |o: &Obj, what: &str| match o {
        Obj::List(_) | Obj::Tuple(_) => v(o).items(),
        _ => type_error(what),
    };
    let speeds_in = speeds;
    let speeds = sequence(speeds, "Need to supply speeds in a list");
    let [w1, w2, w3] = &speeds[..] else {
        type_error("Need to supply 3 body-fixed speeds");
    };
    let coords = sequence(coords, "Need to supply coordinates in a list");
    let value_error = |what: &str| -> ! { raise(ErrorKind::ValueError, what) };
    let dot = |i: &V| f("diff", args![i, time()]);
    match rot_type.as_str() {
        "body" | "space" => {
            if !APPROVED_ORDERS.contains(&rot_order.as_str()) {
                value_error("Not an acceptable rotation order");
            }
            let [q1, q2, q3] = &coords[..] else {
                value_error("Need 3 coordinates for body or space");
            };
            if w1 == w2 && w2 == w3 && *w3 == 0 {
                return v(vec![s::zero(); 3]);
            }
            let qd = [q1, q2, q3].map(dot);
            let sines = [q1, q2, q3].map(|q| f("sin", args![q]));
            let cosines = [q1, q2, q3].map(|q| f("cos", args![q]));
            let equations = match rot_type == "body" {
                true => body_equations([w1, w2, w3], &qd, &sines, &cosines, &rot_order),
                false => space_equations([w1, w2, w3], &qd, &sines, &cosines, &rot_order),
            };
            // (an order of one axis falls off the end of the function)
            equations.map_or(V(Obj::None), |e| v(e.to_vec()))
        }
        "quaternion" => {
            if !rot_order.is_empty() {
                value_error("Cannot have rotation order for quaternion");
            }
            let [e0, e1, e2, e3] = &coords[..] else {
                value_error("Need 4 coordinates for quaternion");
            };
            let w = f("Matrix", vec![(v(speeds_in) + v(vec![0i64])).0]);
            #[rustfmt::skip]
            let rows = vec![
                vec![e0.clone(), -e3, e2.clone(), e1.clone()],
                vec![e3.clone(), e0.clone(), -e1, e2.clone()],
                vec![-e2, e1.clone(), e0.clone(), e3.clone()],
                vec![-e1, -e2, -e3, e0.clone()],
            ];
            let e = f("Matrix", args![rows]);
            let edots = f("Matrix", args![[e1, e2, e3, e0].map(dot).to_vec()]);
            let out = edots.attr("T") - v(0.5) * w.attr("T") * e.attr("T");
            v(out.items())
        }
        _ => value_error("Not an approved rotation type for this function"),
    }
}

const APPROVED_ORDERS: [&str; 16] = [
    "123", "231", "312", "132", "213", "321", "121", "131", "212", "232", "313", "323", "1", "2",
    "3", "",
];

/// `kinematic_equations` for a body-fixed rotation.
fn body_equations(
    [w1, w2, w3]: [&V; 3],
    [q1d, q2d, q3d]: &[V; 3],
    [_, s2, s3]: &[V; 3],
    [_, c2, c3]: &[V; 3],
    order: &str,
) -> Option<[V; 3]> {
    Some(match order {
        "123" => [
            q1d - (w1 * c3 - w2 * s3) / c2,
            q2d - w1 * s3 - w2 * c3,
            q3d - (-w1 * c3 + w2 * s3) * s2 / c2 - w3,
        ],
        "231" => [
            q1d - (w2 * c3 - w3 * s3) / c2,
            q2d - w2 * s3 - w3 * c3,
            q3d - w1 - (-w2 * c3 + w3 * s3) * s2 / c2,
        ],
        "312" => [
            q1d - (-w1 * s3 + w3 * c3) / c2,
            q2d - w1 * c3 - w3 * s3,
            q3d - (w1 * s3 - w3 * c3) * s2 / c2 - w2,
        ],
        "132" => [
            q1d - (w1 * c3 + w3 * s3) / c2,
            q2d + w1 * s3 - w3 * c3,
            q3d - (w1 * c3 + w3 * s3) * s2 / c2 - w2,
        ],
        "213" => [
            q1d - (w1 * s3 + w2 * c3) / c2,
            q2d - w1 * c3 + w2 * s3,
            q3d - (w1 * s3 + w2 * c3) * s2 / c2 - w3,
        ],
        "321" => [
            q1d - (w2 * s3 + w3 * c3) / c2,
            q2d - w2 * c3 + w3 * s3,
            q3d - w1 - (w2 * s3 + w3 * c3) * s2 / c2,
        ],
        "121" => [
            q1d - (w2 * s3 + w3 * c3) / s2,
            q2d - w2 * c3 + w3 * s3,
            q3d - w1 + (w2 * s3 + w3 * c3) * c2 / s2,
        ],
        "131" => [
            q1d - (-w2 * c3 + w3 * s3) / s2,
            q2d - w2 * s3 - w3 * c3,
            q3d - w1 - (w2 * c3 - w3 * s3) * c2 / s2,
        ],
        "212" => [
            q1d - (w1 * s3 - w3 * c3) / s2,
            q2d - w1 * c3 - w3 * s3,
            q3d - (-w1 * s3 + w3 * c3) * c2 / s2 - w2,
        ],
        "232" => [
            q1d - (w1 * c3 + w3 * s3) / s2,
            q2d + w1 * s3 - w3 * c3,
            q3d + (w1 * c3 + w3 * s3) * c2 / s2 - w2,
        ],
        "313" => [
            q1d - (w1 * s3 + w2 * c3) / s2,
            q2d - w1 * c3 + w2 * s3,
            q3d + (w1 * s3 + w2 * c3) * c2 / s2 - w3,
        ],
        "323" => [
            q1d - (-w1 * c3 + w2 * s3) / s2,
            q2d - w1 * s3 - w2 * c3,
            q3d - (w1 * c3 - w2 * s3) * c2 / s2 - w3,
        ],
        _ => return None,
    })
}

/// `kinematic_equations` for a space-fixed rotation.
fn space_equations(
    [w1, w2, w3]: [&V; 3],
    [q1d, q2d, q3d]: &[V; 3],
    [s1, s2, _]: &[V; 3],
    [c1, c2, _]: &[V; 3],
    order: &str,
) -> Option<[V; 3]> {
    Some(match order {
        "123" => [
            q1d - w1 - (w2 * s1 + w3 * c1) * s2 / c2,
            q2d - w2 * c1 + w3 * s1,
            q3d - (w2 * s1 + w3 * c1) / c2,
        ],
        "231" => [
            q1d - (w1 * c1 + w3 * s1) * s2 / c2 - w2,
            q2d + w1 * s1 - w3 * c1,
            q3d - (w1 * c1 + w3 * s1) / c2,
        ],
        "312" => [
            q1d - (w1 * s1 + w2 * c1) * s2 / c2 - w3,
            q2d - w1 * c1 + w2 * s1,
            q3d - (w1 * s1 + w2 * c1) / c2,
        ],
        "132" => [
            q1d - w1 - (-w2 * c1 + w3 * s1) * s2 / c2,
            q2d - w2 * s1 - w3 * c1,
            q3d - (w2 * c1 - w3 * s1) / c2,
        ],
        "213" => [
            q1d - (w1 * s1 - w3 * c1) * s2 / c2 - w2,
            q2d - w1 * c1 - w3 * s1,
            q3d - (-w1 * s1 + w3 * c1) / c2,
        ],
        "321" => [
            q1d - (-w1 * c1 + w2 * s1) * s2 / c2 - w3,
            q2d - w1 * s1 - w2 * c1,
            q3d - (w1 * c1 - w2 * s1) / c2,
        ],
        "121" => [
            q1d - w1 + (w2 * s1 + w3 * c1) * c2 / s2,
            q2d - w2 * c1 + w3 * s1,
            q3d - (w2 * s1 + w3 * c1) / s2,
        ],
        "131" => [
            q1d - w1 - (w2 * c1 - w3 * s1) * c2 / s2,
            q2d - w2 * s1 - w3 * c1,
            q3d - (-w2 * c1 + w3 * s1) / s2,
        ],
        "212" => [
            q1d - (-w1 * s1 + w3 * c1) * c2 / s2 - w2,
            q2d - w1 * c1 - w3 * s1,
            q3d - (w1 * s1 - w3 * c1) / s2,
        ],
        "232" => [
            q1d + (w1 * c1 + w3 * s1) * c2 / s2 - w2,
            q2d + w1 * s1 - w3 * c1,
            q3d - (w1 * c1 + w3 * s1) / s2,
        ],
        "313" => [
            q1d + (w1 * s1 + w2 * c1) * c2 / s2 - w3,
            q2d - w1 * c1 + w2 * s1,
            q3d - (w1 * s1 + w2 * c1) / s2,
        ],
        "323" => [
            q1d - (w1 * c1 - w2 * s1) * c2 / s2 - w3,
            q2d - w1 * s1 - w2 * c1,
            q3d - (-w1 * c1 + w2 * s1) / s2,
        ],
        _ => return None,
    })
}

/// `get_motion_params(frame, **kwargs)`.
fn get_motion_params(frame: &Obj, args: &mut Args) -> V {
    check_frame(frame);
    let vectors = ["acceleration", "velocity", "position"].map(|n| args.take(n));
    let times = ["timevalue", "timevalue1", "timevalue2"].map(|n| args.take(n));
    // (it ignores any other keyword)
    args.kw.clear();
    let mode = vectors.iter().position(Option::is_some);
    let [acceleration, velocity, position] = vectors.map(|x| match x {
        None => vector::zero(),
        Some(x) => {
            vector::check_vector(&x);
            V(x)
        }
    });
    let [_, time1, time2] = times.map(|x| x.map_or(v(s::zero()), |x| V(sympify(&x))));
    match mode {
        Some(0) => {
            let [_, _, vel] = vector_differential(acceleration.clone(), velocity, &time2, frame);
            let [_, _, pos] = vector_differential(vel.clone(), position, &time1, frame);
            tup(args![acceleration, vel, pos])
        }
        Some(1) => tup(vector_differential(velocity, position, &time1, frame)
            .map(|x| x.0)
            .to_vec()),
        _ => {
            let vel = time_derivative(&position.0, frame, &int(1));
            let acc = time_derivative(&vel.0, frame, &int(1));
            tup(args![acc, vel, position])
        }
    }
}

/// `_process_vector_differential`: derivative, function and integral of
/// `vectdiff` by the time, the integral being `condition` at `ordinate`.
fn vector_differential(vectdiff: V, condition: V, ordinate: &V, frame: &Obj) -> [V; 3] {
    let variable = time();
    // Make sure boundary condition is independent of 'variable'
    let condition = match condition != 0 {
        true => express(&condition.0, frame, None, true),
        false => condition,
    };
    if vectdiff == vector::zero() {
        return [v(0), v(0), condition];
    }
    let vectdiff1 = express(&vectdiff.0, frame, None, false);
    let vectdiff2 = time_derivative(&vectdiff.0, frame, &int(1));
    let mut vectdiff0 = vector::zero();
    let lims = tup(args![variable, ordinate, variable]);
    for dim in v(frame).items() {
        let function1 = vector::dot(&vectdiff1.0, &dim.0);
        let at = dict([(variable.clone(), ordinate.clone())]);
        let abscissa = vector::dot(&dim.0, &condition.0).m("subs", args![at]);
        vectdiff0 = vectdiff0 + (f("integrate", args![function1, lims]) + abscissa) * dim;
    }
    [vectdiff2, vectdiff, vectdiff0]
}

/// `partial_velocity(vel_vecs, gen_speeds, frame)`.
fn partial_velocity(vel_vecs: &Obj, gen_speeds: &Obj) -> V {
    if !iterable(vel_vecs) {
        type_error("Velocity vectors must be contained in an iterable.");
    }
    if !iterable(gen_speeds) {
        type_error("Generalized speeds must be contained in an iterable");
    }
    let gen_speeds = v(gen_speeds).items();
    let mut vec_partials = vec![];
    for vel in v(vel_vecs).items() {
        let mut partials: Vec<V> = gen_speeds.iter().map(|_| vector::zero()).collect();
        for part in vel.attr("args").items() {
            let (components, axes) = (part.at(0), part.at(1).items());
            let mat = f("linear_eq_to_matrix", args![components, gen_speeds]).at(0);
            for (i, partial) in partials.iter_mut().enumerate() {
                for (dim, direction) in axes.iter().enumerate() {
                    let number = mat.at(tup(args![dim as i64, i as i64]));
                    if number != 0 {
                        *partial = &*partial + direction * number;
                    }
                }
            }
        }
        vec_partials.push(partials);
    }
    v(vec_partials)
}

/// The functions of the module.
pub(crate) fn function(name: &str, args: &mut Args) -> Option<Obj> {
    let vectors = |args: &mut Args, what: &str, dyadics: bool| {
        let [a, b] = args.bind(["vec1", "vec2"], 2);
        let (a, b) = (a.expect("required"), b.expect("required"));
        if !(is_vector(&a) || dyadics && is_dyadic(&a)) {
            type_error(format!("{what} product is between two vectors"));
        }
        (V(a), b)
    };
    let out = match name {
        "dynamicsymbols" => return Some(call_dynamicsymbols(args)),
        "cross" => {
            let (a, b) = vectors(args, "Cross", true);
            a.op("^", b)
        }
        "dot" => {
            let (a, b) = vectors(args, "Dot", true);
            a.op("&", b)
        }
        "outer" => {
            let (a, b) = vectors(args, "Outer", false);
            a.m("outer", vec![b])
        }
        "express" => {
            let [expr, frame, frame2, variables] =
                args.bind(["expr", "frame", "frame2", "variables"], 2);
            express(
                &expr.expect("required"),
                &frame.expect("required"),
                frame2.as_ref(),
                variables.is_some_and(|x| x.truthy()),
            )
        }
        "time_derivative" => {
            let [expr, frame, order] = args.bind(["expr", "frame", "order"], 2);
            time_derivative(
                &expr.expect("required"),
                &frame.expect("required"),
                &or(order, 1),
            )
        }
        "kinematic_equations" => {
            let [speeds, coords, rot_type, rot_order] =
                args.bind(["speeds", "coords", "rot_type", "rot_order"], 3);
            kinematic_equations(
                &speeds.expect("required"),
                &coords.expect("required"),
                &rot_type.expect("required"),
                &or(rot_order, ""),
            )
        }
        "get_motion_params" => {
            let frame = match args.pos.pop().or_else(|| args.take("frame")) {
                Some(frame) if args.pos.is_empty() => frame,
                _ => type_error("get_motion_params() takes 1 positional argument"),
            };
            get_motion_params(&frame, args)
        }
        "partial_velocity" => {
            let [vel_vecs, gen_speeds, _] = args.bind(["vel_vecs", "gen_speeds", "frame"], 3);
            partial_velocity(&vel_vecs.expect("required"), &gen_speeds.expect("required"))
        }
        _ => return None,
    };
    Some(out.0)
}
