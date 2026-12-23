//! `sympy.physics.vector.fieldfunctions`: curl, divergence, gradient and
//! potentials of fields in a frame.

use crate::error::{ErrorKind, raise};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, dict, f, v};

use super::frame::{check_frame, check_vector, zero_vector};

/// `express(expr, frame, variables=True)`.
fn express(expr: &V, frame: &V) -> V {
    call(
        "sympy.physics.vector.functions.express",
        args![expr, frame],
        vec![("variables", Obj::Bool(true))],
    )
}

fn diff(e: &V, x: V) -> V {
    f("diff", args![e, x])
}

/// The measure numbers of `vect` in `frame`, with the variables of `frame`.
fn components(vect: &V, frame: &V) -> [V; 3] {
    let vect = express(vect, frame);
    ["x", "y", "z"].map(|axis| vect.m("dot", args![frame.attr(axis)]))
}

/// `curl(vect, frame)`.
fn curl(vect: &V, frame: &V) -> V {
    check_vector(vect);
    if *vect == 0 {
        return zero_vector();
    }
    let [x, y, z] = &components(vect, frame);
    zero_vector()
        + (diff(z, frame.at(1)) - diff(y, frame.at(2))) * frame.attr("x")
        + (diff(x, frame.at(2)) - diff(z, frame.at(0))) * frame.attr("y")
        + (diff(y, frame.at(0)) - diff(x, frame.at(1))) * frame.attr("z")
}

/// `divergence(vect, frame)`.
fn divergence(vect: &V, frame: &V) -> V {
    check_vector(vect);
    if *vect == 0 {
        return v(s::zero());
    }
    let [x, y, z] = &components(vect, frame);
    v(s::zero()) + diff(x, frame.at(0)) + diff(y, frame.at(1)) + diff(z, frame.at(2))
}

/// `gradient(scalar, frame)`.
fn gradient(scalar: &V, frame: &V) -> V {
    check_frame(&frame.0);
    let scalar = express(scalar, frame);
    let axes = (0..).zip(frame.items());
    axes.fold(zero_vector(), |out, (i, x)| {
        out + diff(&scalar, frame.at(i)) * x
    })
}

/// The first frame of `field.separate()`.
fn first_frame(field: &V) -> V {
    field.m("separate", vec![]).items().swap_remove(0)
}

/// `is_conservative(field)`.
fn is_conservative(field: &V) -> bool {
    *field == zero_vector()
        || curl(field, &first_frame(field)).m("simplify", vec![]) == zero_vector()
}

/// `is_solenoidal(field)`.
fn is_solenoidal(field: &V) -> bool {
    *field == zero_vector()
        || f("simplify", args![divergence(field, &first_frame(field))])
            .expr()
            .is_cls(C::Zero)
}

/// `scalar_potential(field, frame)`.
fn scalar_potential(field: &V, frame: &V) -> V {
    if !is_conservative(field) {
        raise(ErrorKind::ValueError, "Field is not conservative");
    }
    if *field == zero_vector() {
        return v(s::zero());
    }
    check_frame(&frame.0);
    let field = express(field, frame);
    let integrate = |e: V, i: i64| f("integrate", args![e, frame.at(i)]);
    let dimensions = frame.items();
    let dot = |dim: &V| field.m("dot", args![dim]);
    let mut temp_function = integrate(dot(&dimensions[0]), 0);
    for (i, dim) in (1..).zip(&dimensions[1..]) {
        let partial_diff = dot(dim) - diff(&temp_function, frame.at(i));
        temp_function = temp_function + integrate(partial_diff, i);
    }
    temp_function
}

/// `scalar_potential_difference(field, frame, point1, point2, origin)`.
fn scalar_potential_difference(field: &V, frame: &V, points: [&V; 2], origin: &V) -> V {
    check_frame(&frame.0);
    let scalar_fn = match field.is_a("sympy.physics.vector.vector.Vector") {
        true => scalar_potential(field, frame),
        false => field.clone(),
    };
    let positions = points.map(|p| express(&p.m("pos_from", args![origin]), frame));
    let [at1, at2] = positions.map(|position| {
        let axes = (0..).zip(frame.items());
        dict(axes.map(|(i, x)| (frame.at(i), x.m("dot", args![position]))))
    });
    let at = |d: V| scalar_fn.m("subs", args![d]);
    at(at2) - at(at1)
}

/// The function `name` of the module.
pub(crate) fn function(name: &str, args: &mut Args) -> Option<Obj> {
    let mut two = |a: &str, b: &str| args.bind([a, b], 2).map(|x| v(x.expect("required")));
    let out = match name {
        "curl" | "divergence" => {
            let [vect, frame] = two("vect", "frame");
            let of = if name == "curl" { curl } else { divergence };
            of(&vect, &frame)
        }
        "gradient" => {
            let [scalar, frame] = two("scalar", "frame");
            gradient(&scalar, &frame)
        }
        "scalar_potential" => {
            let [field, frame] = two("field", "frame");
            scalar_potential(&field, &frame)
        }
        "is_conservative" | "is_solenoidal" => {
            let [field] = args.bind(["field"], 1).map(|x| v(x.expect("required")));
            v(match name {
                "is_conservative" => is_conservative(&field),
                _ => is_solenoidal(&field),
            })
        }
        "scalar_potential_difference" => {
            let names = ["field", "frame", "point1", "point2", "origin"];
            let [field, frame, point1, point2, origin] =
                args.bind(names, 5).map(|x| v(x.expect("required")));
            scalar_potential_difference(&field, &frame, [&point1, &point2], &origin)
        }
        _ => return None,
    };
    Some(out.0)
}
