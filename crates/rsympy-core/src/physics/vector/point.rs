//! `sympy.physics.vector.point`: [`POINT`], with its positions, velocities
//! and accelerations in dicts that `_pdlist` shares.

use std::collections::VecDeque;
use std::rc::Rc;

use crate::error::{ErrorKind, catch_kind, raise};
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::isinstance;
use crate::parsing::pyobj::Obj;
use crate::parsing::utilities::textwrap;
use crate::physics::pyval::{V, args, v};

use super::frame::{check_frame, get, partial_velocity, path, sum_along, vector_value};
use super::vector;

pub(crate) const POINT: &str = "sympy.physics.vector.point.Point";

/// `self._check_point(other)`.
fn check_point(other: &Obj) {
    if !isinstance(other, POINT) {
        type_error("A Point must be supplied");
    }
}

/// `Point.__init__(name)`.
fn init(this: &Rc<Inst>, name: Obj) {
    this.set("name", name);
    let dicts = [(); 3].map(|()| Obj::dict(vec![]));
    for (name, d) in ["_pos_dict", "_vel_dict", "_acc_dict"].iter().zip(&dicts) {
        this.set(name, d.clone());
    }
    this.set("_pdlist", Obj::list(dicts.to_vec()));
}

/// `self._pdict_list(other, num)`.
fn pdict_list(this: &Rc<Inst>, other: &Obj, num: i64) -> Vec<Rc<Inst>> {
    path(this, other, "_pdlist", num).unwrap_or_else(|| {
        let (a, b) = (v(other).attr("name"), v(this.attr("name")));
        let between = v("No Connecting Path found between ") + a + " and " + b;
        raise(ErrorKind::ValueError, between.str())
    })
}

/// `self.set_pos(otherpoint, value)`.
fn set_pos(this: &V, otherpoint: &V, value: Obj) {
    let value = vector_value(value);
    check_point(&otherpoint.0);
    this.attr("_pos_dict").put(otherpoint, &value);
    otherpoint.attr("_pos_dict").put(this, -value);
}

/// `self.set_vel(frame, value)` or `set_acc`, by the name of the dict.
fn set_in_frame(this: &V, frame: &V, value: Obj, name: &str) {
    let value = vector_value(value);
    check_frame(&frame.0);
    this.attr(name).put(frame, value);
}

/// `self.vel(frame)`.
fn vel(obj: &Rc<Inst>, frame: &V) -> V {
    check_frame(&frame.0);
    let this = V(Obj::Inst(obj.clone()));
    if let Some(vel) = get(&this.attr("_vel_dict"), &frame.0) {
        return vel;
    }
    let mut found = None;
    let mut candidates: Vec<V> = vec![];
    let mut cyclic = false;
    let mut visited: Vec<V> = vec![];
    let mut queue = VecDeque::from([this.clone()]);
    while let Some(node) = queue.pop_front() {
        if visited.contains(&node) {
            continue;
        }
        visited.push(node.clone());
        for (neighbor, position) in node.attr("_pos_dict").pairs() {
            if visited.contains(&neighbor) {
                continue;
            }
            // whether the position can be expressed in the frame
            let known = catch_kind(ErrorKind::ValueError, || {
                position.m("express", args![frame]);
            });
            if known.is_none() {
                continue;
            }
            cyclic |= queue.contains(&neighbor);
            let Some(velocity) = get(&neighbor.attr("_vel_dict"), &frame.0) else {
                queue.push_back(neighbor);
                continue;
            };
            candidates.push(neighbor.clone());
            if found.is_none() {
                let path = pdict_list(obj, &neighbor.0, 0);
                let moving = sum_along(&path, "_pos_dict").m("dt", args![frame]);
                set_in_frame(&this, frame, (moving + velocity).0, "_vel_dict");
                found = get(&this.attr("_vel_dict"), &frame.0);
            }
        }
    }
    let warn = |text: &str| {
        let text = format!("\n{}", textwrap::fill(text, 70));
        crate::warnings::warn(ErrorKind::UserWarning, text);
    };
    if cyclic {
        warn(
            "Kinematic loops are defined among the positions of points. This\nis likely not \
             desired and may cause errors in your calculations.",
        );
    }
    if let [first, others @ ..] = candidates.as_slice()
        && !others.is_empty()
    {
        let name = |p: &V| p.attr("name").str().to_string();
        let others: Vec<_> = others.iter().map(name).collect();
        warn(&format!(
            "Velocity of {} automatically calculated based on point\n{} but it is also possible \
             from\npoints(s): [{}]. Velocities from these\npoints are not necessarily the same. \
             This may cause errors in\nyour calculations.",
            name(&this),
            name(first),
            others.join(", ")
        ));
    }
    found.unwrap_or_else(|| {
        let (point, frame) = (this.attr("name").str(), frame.attr("name").str());
        raise(
            ErrorKind::ValueError,
            format!("Velocity of point {point} has not been defined in ReferenceFrame {frame}."),
        )
    })
}

/// `self.acc(frame)`.
fn acc(obj: &Rc<Inst>, frame: &V) -> V {
    check_frame(&frame.0);
    if let Some(acc) = get(&v(obj.attr("_acc_dict")), &frame.0) {
        return acc;
    }
    match vel(obj, frame) != 0 {
        true => v(obj.attr("_vel_dict")).at(frame).m("dt", args![frame]),
        false => vector::zero(),
    }
}

/// `self.v1pt_theory(otherpoint, outframe, interframe)` and the three like it:
/// `interframe` is the frame fixed to the other point in the `2pt` ones.
fn theory(obj: &Rc<Inst>, name: &str, otherpoint: &V, outframe: &V, frame: &V) -> V {
    let this = &V(Obj::Inst(obj.clone()));
    check_frame(&outframe.0);
    check_frame(&frame.0);
    check_point(&otherpoint.0);
    let cross = |a: &V, b: &V| a.m("cross", args![b]);
    let dist = sum_along(&pdict_list(obj, &otherpoint.0, 0), "_pos_dict");
    let omega = || frame.m("ang_vel_in", args![outframe]);
    let alpha = || frame.m("ang_acc_in", args![outframe]);
    let turning = |omega: &V| cross(omega, &cross(omega, &dist));
    let velocity = name.starts_with('v');
    let value = match name {
        "v1pt_theory" => {
            let v1 = vel(obj, frame);
            let v2 = otherpoint.m("vel", args![outframe]);
            v1 + v2 + cross(&omega(), &dist)
        }
        "v2pt_theory" => {
            let v = otherpoint.m("vel", args![outframe]);
            v + cross(&omega(), &dist)
        }
        "a1pt_theory" => {
            let v = vel(obj, frame);
            let a1 = otherpoint.m("acc", args![outframe]);
            let a2 = acc(obj, frame);
            let (omega, alpha) = (omega(), alpha());
            a2 + 2 * cross(&omega, &v) + a1 + cross(&alpha, &dist) + turning(&omega)
        }
        _ => {
            let a = otherpoint.m("acc", args![outframe]);
            let (omega, alpha) = (omega(), alpha());
            a + cross(&alpha, &dist) + turning(&omega)
        }
    };
    let dict = if velocity { "_vel_dict" } else { "_acc_dict" };
    set_in_frame(this, outframe, value.0, dict);
    this.attr(dict).at(outframe)
}

pub(crate) fn method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let this = &V(Obj::Inst(obj.clone()));
    let mut one = |name: &str| {
        let [x] = args.bind([name], 1);
        V(x.expect("required"))
    };
    let out = match name {
        "__init__" => {
            init(obj, one("name").0);
            v(Obj::None)
        }
        "__str__" | "__repr__" => v(obj.attr("name")),
        "_check_point" => {
            check_point(&one("other").0);
            v(Obj::None)
        }
        "_pdict_list" => {
            let [other, num] = args.bind(["other", "num"], 2);
            let num = crate::parsing::eval::index(&num?)?.as_i64()?;
            let path = pdict_list(obj, &other?, num);
            v(path.into_iter().map(Obj::Inst).collect::<Vec<_>>())
        }
        "vel" => vel(obj, &one("frame")),
        "acc" => acc(obj, &one("frame")),
        "pos_from" => sum_along(&pdict_list(obj, &one("otherpoint").0, 0), "_pos_dict"),
        "set_pos" => {
            let [otherpoint, value] = args.bind(["otherpoint", "value"], 2);
            set_pos(this, &V(otherpoint?), value?);
            v(Obj::None)
        }
        "set_vel" | "set_acc" => {
            let [frame, value] = args.bind(["frame", "value"], 2);
            let dict = match name {
                "set_vel" => "_vel_dict",
                _ => "_acc_dict",
            };
            set_in_frame(this, &V(frame?), value?, dict);
            v(Obj::None)
        }
        "locatenew" => {
            let [name, value] = args.bind(["name", "value"], 2);
            let (name, value) = (name?, value?);
            if !matches!(name, Obj::Str(_)) {
                type_error("Must supply a valid name");
            }
            let value = vector_value(value);
            let p = Inst::bare(POINT);
            init(&p, name);
            let p = V(Obj::Inst(p));
            set_pos(&p, this, value.0.clone());
            set_pos(this, &p, (-value).0);
            p
        }
        "v1pt_theory" | "a1pt_theory" | "v2pt_theory" | "a2pt_theory" => {
            let third = match name.contains('1') {
                true => "interframe",
                false => "fixedframe",
            };
            let [otherpoint, outframe, frame] = args.bind(["otherpoint", "outframe", third], 3);
            theory(obj, name, &V(otherpoint?), &V(outframe?), &V(frame?))
        }
        "partial_velocity" => partial_velocity(this, "vel", args),
        _ => return None,
    };
    Some(out.0)
}
