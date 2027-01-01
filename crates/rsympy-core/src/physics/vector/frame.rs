//! `sympy.physics.vector.frame`: [`FRAME`] and `CoordinateSym`.
//!
//! The dicts of a frame are the ones its `_dlist` holds, and other frames are
//! their keys: all of it is the objects' own state, changed in place in the
//! order SymPy changes it. `Vector.simp` is always `False` here: nothing in
//! SymPy sets it.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::expr::{Expr, SymbolExtra};
use crate::facts::Fact;
use crate::generated::ClassId as C;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, new_set, py_eq, type_error};
use crate::parsing::instance::{Inst, int, next_frame_count, obj_by_id};
use crate::parsing::protocol::{isinstance, referred};
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, dict, f, fk, sympify, v};
use crate::symbol::symbol_subclass;

use super::functions::time;
use super::vector::{self, check_vector, is_vector};

pub(crate) const FRAME: &str = "sympy.physics.vector.frame.ReferenceFrame";
pub(crate) const COORDINATE: &str = "sympy.physics.vector.frame.CoordinateSym";

/// `_check_frame(other)`.
pub(crate) fn check_frame(other: &Obj) {
    if !isinstance(other, FRAME) {
        raise(
            ErrorKind::VectorTypeError,
            "Expected an instance of ReferenceFrame",
        );
    }
}

/// What the setters do with a value: `if value == 0: value = Vector(0)`, then
/// `_check_vector(value)`.
pub(super) fn vector_value(value: Obj) -> V {
    let value = match v(&value) == 0 {
        true => vector::zero(),
        false => V(value),
    };
    check_vector(&value.0);
    value
}

/// `Vector([(Matrix(numbers), frame)])`.
fn new_vector(numbers: Vec<V>, frame: &V) -> V {
    vector::vector(vec![(immutable(numbers), frame.clone())])
}

/// `ImmutableMatrix(items)`.
fn immutable<T: crate::physics::pyval::Py>(items: Vec<T>) -> V {
    f("ImmutableMatrix", args![items])
}

/// `a._pdict_list(other, num)` and `a._dict_list(other, num)`: the shortest
/// path from `a` to `other` over the keys of the dicts `lists[num]`, if there
/// is one.
pub(super) fn path(a: &Rc<Inst>, other: &Obj, lists: &str, num: i64) -> Option<Vec<Rc<Inst>>> {
    let same = |a: &[Rc<Inst>], b: &[Rc<Inst>]| {
        a.len() == b.len() && a.iter().zip(b).all(|(a, b)| Rc::ptr_eq(a, b))
    };
    let mut paths = vec![vec![a.clone()]];
    let mut before = 0;
    while paths.len() != before {
        before = paths.len();
        // (the paths appended on the way are walked too)
        let mut i = 0;
        while i < paths.len() {
            let last = paths[i].last().expect("a path is not empty");
            for next in v(last.attr(lists)).at(num).items() {
                let Obj::Inst(next) = next.0 else {
                    crate::error::not_ported("a key that is no object");
                };
                if !paths[i].iter().any(|x| Rc::ptr_eq(x, &next)) {
                    let mut longer = paths[i].clone();
                    longer.push(next);
                    if !paths.iter().any(|p| same(p, &longer)) {
                        paths.push(longer);
                    }
                }
            }
            i += 1;
        }
    }
    paths.retain(|p| matches!((p.last(), other), (Some(x), Obj::Inst(y)) if Rc::ptr_eq(x, y)));
    paths.into_iter().min_by_key(Vec::len)
}

/// Adds up `dict[next]` along a path, `dict` being the attribute of each
/// object on it.
pub(super) fn sum_along(path: &[Rc<Inst>], attribute: &str) -> V {
    path.windows(2).fold(vector::zero(), |sum, w| {
        sum + v(w[0].attr(attribute)).at(Obj::Inst(w[1].clone()))
    })
}

fn dict_list(this: &Rc<Inst>, other: &Obj, num: &Obj) -> Vec<Rc<Inst>> {
    let kinds = ["orientation", "angular velocity", "angular acceleration"];
    let Some(n) = (0..3).find(|n| py_eq(num, &int(*n))) else {
        raise(
            ErrorKind::ValueError,
            "Valid values for num are 0, 1, or 2.",
        );
    };
    path(this, other, "_dlist", n).unwrap_or_else(|| {
        let (a, b) = (v(this.attr("name")).str(), v(other).attr("name").str());
        let kind = kinds[n as usize];
        raise(
            ErrorKind::ValueError,
            format!("No connecting {kind} path found between {a} and {b}."),
        )
    })
}

/// Three strings, if they are given.
fn three_strings(o: Option<Obj>) -> Option<(Obj, [String; 3])> {
    let o = o.filter(|o| !matches!(o, Obj::None))?;
    if !matches!(o, Obj::Tuple(_) | Obj::List(_)) {
        type_error("Supply the indices as a list");
    }
    let items = dispatch::iterate(&o);
    let Ok(items) = <[Obj; 3]>::try_from(items) else {
        raise(ErrorKind::ValueError, "Supply 3 indices");
    };
    let strings = items.map(|i| match i {
        Obj::Str(s) => s.to_string(),
        _ => type_error("Indices must be strings"),
    });
    Some((o, strings))
}

/// `ReferenceFrame.__init__(name, indices, latexs, variables)`.
fn init(this: &Rc<Inst>, args: &mut Args) {
    let [name, indices, latexs, variables] =
        args.bind(["name", "indices", "latexs", "variables"], 1);
    let Some(Obj::Str(name)) = name else {
        type_error("Need to supply a valid name");
    };
    let lower = name.to_lowercase();
    let strings = |f: &dyn Fn(&str) -> String, names: &[String; 3]| {
        Obj::list(names.iter().map(|i| Obj::str(&f(i))).collect())
    };
    let hat = format!(r"\mathbf{{\hat{{{lower}}}");
    if let Some((given, i)) = three_strings(indices) {
        this.set("str_vecs", strings(&|i| format!("{name}['{i}']"), &i));
        this.set("pretty_vecs", strings(&|i| format!("{lower}_{i}"), &i));
        this.set("latex_vecs", strings(&|i| format!("{hat}_{{{i}}}}}"), &i));
        this.set("indices", given);
    } else {
        let i = ["x", "y", "z"].map(String::from);
        this.set("str_vecs", strings(&|i| format!("{name}.{i}"), &i));
        this.set("pretty_vecs", strings(&|i| format!("{lower}_{i}"), &i));
        this.set("latex_vecs", strings(&|i| format!("{hat}_{i}}}"), &i));
        this.set("indices", strings(&|i| i.to_string(), &i));
    }
    if let Some((latexs, _)) = three_strings(latexs) {
        this.set("latex_vecs", latexs);
    }
    this.set("name", Obj::Str(name.clone()));
    let [positions, velocities, accelerations] = [(); 3].map(|()| Obj::dict(vec![]));
    this.set("_var_dict", Obj::dict(vec![]));
    this.set("_dcm_dict", positions.clone());
    this.set("_dcm_cache", Obj::dict(vec![]));
    this.set("_ang_vel_dict", velocities.clone());
    this.set("_ang_acc_dict", accelerations.clone());
    let dlist = Obj::list(vec![positions, velocities, accelerations]);
    this.set("_dlist", dlist);
    this.set("_cur", int(0));
    let me = V(Obj::Inst(this.clone()));
    for (i, axis) in ["_x", "_y", "_z"].into_iter().enumerate() {
        let column: Vec<i64> = (0..3).map(|j| i64::from(i == j)).collect();
        this.set(
            axis,
            vector::vector(vec![(immutable(column), me.clone())]).0,
        );
    }
    let names = match three_strings(variables) {
        Some((_, names)) => names,
        None => ["x", "y", "z"].map(|i| format!("{name}_{i}")),
    };
    let coordinates = (0..).zip(&names).map(|(i, n)| coordinate(n, this, i));
    this.set("varlist", Obj::tuple(coordinates.map(Obj::Expr).collect()));
    this.set("index", int(next_frame_count()));
}

fn coordinate(name: &str, frame: &Rc<Inst>, index: i64) -> Expr {
    let extra = SymbolExtra::Coordinate {
        frame: referred(frame),
        index,
    };
    symbol_subclass(C::CoordinateSym, name, &[], extra)
}

/// `CoordinateSym(name, frame, index)`.
pub(super) fn new_coordinate(mut args: Args) -> Obj {
    let [name, frame, index] = args.bind(["name", "frame", "index"], 3);
    let (frame, index) = (frame.expect("required"), index.expect("required"));
    let Some(Obj::Str(name)) = name else {
        type_error("name should be a string");
    };
    check_frame(&frame);
    let Obj::Inst(frame) = &frame else {
        unreachable!("a frame");
    };
    match (0..3).find(|i| py_eq(&int(*i), &index)) {
        Some(i) => Obj::Expr(coordinate(&name, frame, i)),
        None => raise(ErrorKind::ValueError, "Invalid index specified"),
    }
}

/// `CoordinateSym._id`.
pub(super) fn coordinate_id(e: &Expr) -> Option<(u64, i64)> {
    e.symbol_data()?.coordinate()
}

/// `CoordinateSym.frame`, and what it has from `Symbol`.
pub(super) fn coordinate_attribute(e: &Expr, name: &str) -> Option<Obj> {
    let (frame, _) = coordinate_id(e)?;
    Some(match name {
        "frame" => obj_by_id(frame),
        "name" => Obj::str(e.name()?),
        "args" => Obj::tuple(vec![]),
        "free_symbols" | "binary_symbols" => new_set(vec![Obj::Expr(e.clone())]),
        _ => {
            let fact = Fact::from_name(name.strip_prefix("is_")?)?;
            e.is(fact).map_or(Obj::None, Obj::Bool)
        }
    })
}

/// `self[ind]`.
fn getitem(this: &Rc<Inst>, ind: &Obj) -> V {
    if !matches!(ind, Obj::Str(_)) {
        if v(ind).cmp("<", 3) {
            return v(this.attr("varlist")).at(ind);
        }
        raise(ErrorKind::ValueError, "Invalid index provided");
    }
    let indices = v(this.attr("indices")).items();
    for (i, axis) in indices.iter().zip(["_x", "_y", "_z"]) {
        if *i == *ind {
            return v(this.attr(axis));
        }
    }
    raise(ErrorKind::ValueError, "Not a defined index")
}

/// `self._w_diff_dcm(otherframe)`: the angular velocity from the time
/// derivative of the direction cosine matrix.
fn w_diff_dcm(this: &V, otherframe: &V) -> V {
    let dcm2diff = otherframe.m("dcm", args![this]);
    let diffed = dcm2diff.m("diff", args![time()]);
    let angvelmat = diffed * dcm2diff.attr("T");
    let numbers = [7, 2, 3].map(|i| {
        let w = f("expand", args![angvelmat.at(i)]);
        fk("trigsimp", args![w], vec![("recursive", Obj::Bool(true))])
    });
    new_vector(numbers.to_vec(), otherframe)
}

/// `self.variable_map(otherframe)`.
fn variable_map(this: &V, otherframe: &V) -> V {
    check_frame(&otherframe.0);
    let known = this.attr("_var_dict");
    let key = Obj::tuple(args![otherframe, false]);
    if let Some(map) = get(&known, &key) {
        return map;
    }
    let variables = f("ImmutableMatrix", args![otherframe.attr("varlist")]);
    let vars_matrix = this.m("dcm", args![otherframe]) * variables;
    let mapping = dict::<Obj, Obj>([]);
    for (i, x) in (0..).zip(this.attr("varlist").items()) {
        mapping.put(x, vars_matrix.at(i));
    }
    known.put(key, &mapping);
    mapping
}

/// `d.get(key)`.
pub(super) fn get(d: &V, key: &Obj) -> Option<V> {
    crate::parsing::protocol::dict_get(d.0.as_dict(), key).map(V)
}

/// `frame.dcm(otherframe)`, without the way through the evaluator for a
/// `ReferenceFrame`.
pub(super) fn dcm_of(frame: &V, otherframe: &V) -> V {
    match &frame.0 {
        Obj::Inst(i) if i.class.path() == FRAME && !i.is_python() => dcm(i, otherframe),
        _ => frame.m("dcm", args![otherframe]),
    }
}

/// `self.dcm(otherframe)`.
fn dcm(this: &Rc<Inst>, otherframe: &V) -> V {
    check_frame(&otherframe.0);
    let cache = v(this.attr("_dcm_cache"));
    if let Some(m) = get(&cache, &otherframe.0) {
        return m;
    }
    let flist = dict_list(this, &otherframe.0, &int(0));
    let outdcm = flist.windows(2).fold(f("eye", args![3]), |m, w| {
        m * v(w[0].attr("_dcm_dict")).at(Obj::Inst(w[1].clone()))
    });
    cache.put(otherframe, &outdcm);
    let back = otherframe.attr("_dcm_cache");
    back.put(Obj::Inst(this.clone()), outdcm.attr("T"));
    outdcm
}

/// `self._dcm(parent, parent_orient)`: takes the new orientation, dropping
/// what followed from an old one to `parent`.
fn set_dcm(this: &V, parent: &V, parent_orient: &V) {
    let frames = this.attr("_dcm_cache").items();
    if frames.contains(parent) {
        let known = this.attr("_dcm_dict");
        for frame in frames.iter().filter(|frame| known.has(frame)) {
            frame.attr("_dcm_dict").pop(this);
        }
        for frame in &frames {
            frame.attr("_dcm_cache").pop(this);
        }
        let new = dict::<Obj, Obj>([]);
        this.attr("_dlist").put(0, &new);
        this.set("_dcm_dict", new);
        this.set("_dcm_cache", dict::<Obj, Obj>([]));
    } else {
        warn_of_loop(&frames, parent);
    }
    for name in ["_dcm_dict", "_dcm_cache"] {
        this.attr(name).put(parent, parent_orient.attr("T"));
        parent.attr(name).put(this, parent_orient);
    }
}

/// Warns if a new orientation to `parent` closes a loop of these frames.
fn warn_of_loop(frames: &[V], parent: &V) {
    if !crate::warnings::is_heard() {
        return;
    }
    let mut visited: Vec<V> = vec![];
    let mut queue = std::collections::VecDeque::from(frames.to_vec());
    while let Some(node) = queue.pop_front() {
        if visited.contains(&node) {
            continue;
        }
        for neighbor in node.attr("_dcm_dict").items() {
            if neighbor == *parent {
                return crate::warnings::warn(
                    ErrorKind::UserWarning,
                    "Loops are defined among the orientation of frames. This is likely not \
                     desired and may cause errors in your calculations.",
                );
            }
            queue.push_back(neighbor);
        }
        visited.push(node);
    }
}

/// The end of the `orient_*` methods: the angular velocity in `parent`.
fn set_wvec(this: &V, parent: &V, wvec: V) {
    let back = -&wvec;
    this.attr("_ang_vel_dict").put(parent, wvec);
    parent.attr("_ang_vel_dict").put(this, back);
    this.set("_var_dict", dict::<Obj, Obj>([]));
}

fn t_diff(x: &V) -> V {
    x.m("diff", args![time()])
}

/// `self.orient_axis(parent, axis, angle)`.
fn orient_axis(this: &V, parent: &V, axis: V, angle: V) {
    check_frame(&parent.0);
    let (axis, angle) = match !is_vector(&axis.0) && is_vector(&angle.0) {
        true => (angle, axis),
        false => (axis, angle),
    };
    check_vector(&axis.0);
    let theta = sympify(&angle.0);
    if axis.m("dt", args![parent]) != 0 {
        raise(ErrorKind::ValueError, "Axis cannot be time-varying.");
    }
    let unit = || axis.m("express", args![parent]).m("normalize", vec![]);
    let unit_col = unit().attr("args").at(0).at(0);
    let [u0, u1, u2] = &[0, 1, 2].map(|i| unit_col.at(i));
    let outer = || &unit_col * unit_col.attr("T");
    let cross = immutable(vec![
        vec![v(0), -u2, u1.clone()],
        vec![u2.clone(), v(0), -u0],
        vec![-u1, u0.clone(), v(0)],
    ]);
    let parent_orient_axis = (f("eye", args![3]) - outer()) * f("cos", args![theta])
        + cross * f("sin", args![theta])
        + outer();
    set_dcm(this, parent, &parent_orient_axis);
    let thetad = t_diff(&theta);
    set_wvec(this, parent, thetad * unit());
}

fn check_matrix(dcm: &V) {
    if crate::parsing::matobj::matrix(&dcm.0).is_none() {
        type_error("Amounts must be a SymPy Matrix type object.");
    }
}

/// `self.orient_explicit(parent, dcm)`.
fn orient_explicit(this: &V, parent: &V, dcm: &V) {
    check_frame(&parent.0);
    check_matrix(dcm);
    orient_dcm(this, parent, &dcm.attr("T"));
}

/// `self.orient_dcm(parent, dcm)`.
fn orient_dcm(this: &V, parent: &V, dcm: &V) {
    check_frame(&parent.0);
    check_matrix(dcm);
    set_dcm(this, parent, &dcm.attr("T"));
    set_wvec(this, parent, w_diff_dcm(this, parent));
}

/// `self._rot(axis, angle)`: the matrix of a simple rotation.
fn rot(axis: i64, angle: &V) -> V {
    let trig = |name: &str| f(name, args![angle]);
    let (cos, sin) = (|| trig("cos"), || trig("sin"));
    let (zero, one) = (|| v(0), || v(1));
    immutable(match axis {
        1 => vec![
            vec![one(), zero(), zero()],
            vec![zero(), cos(), -sin()],
            vec![zero(), sin(), cos()],
        ],
        2 => vec![
            vec![cos(), zero(), sin()],
            vec![zero(), one(), zero()],
            vec![-sin(), zero(), cos()],
        ],
        3 => vec![
            vec![cos(), -sin(), zero()],
            vec![sin(), cos(), zero()],
            vec![zero(), zero(), one()],
        ],
        _ => return V(Obj::None),
    })
}

/// The rotation order with digits for the axes; a `TypeError` if it is none
/// of the approved ones.
fn rotation_order(order: &V) -> String {
    let digit = |c| match c {
        'X' | 'x' => '1',
        'Y' | 'y' => '2',
        'Z' | 'z' => '3',
        c => c,
    };
    let order: String = order.str().chars().map(digit).collect();
    let approved = [
        "123", "231", "312", "132", "213", "321", "121", "131", "212", "232", "313", "323", "",
    ];
    if !approved.contains(&order.as_str()) {
        type_error("The supplied order is not an approved type");
    }
    order
}

/// `sympify` for all that is no `Vector`.
fn sympified(items: &V) -> Vec<V> {
    let one = |x: &V| match is_vector(&x.0) {
        true => x.clone(),
        false => sympify(&x.0),
    };
    items.items().iter().map(one).collect()
}

/// `self._parse_consecutive_rotations(angles, rotation_order)`.
fn consecutive_rotations(angles: &V, order: &V) -> (Vec<V>, Vec<i64>, Vec<V>) {
    let amounts = sympified(angles);
    let order = rotation_order(order);
    let order: Vec<i64> = order.bytes().map(|c| i64::from(c - b'0')).collect();
    if amounts.len() != 3 || order.len() != 3 {
        type_error("Body orientation takes 3 values & 3 orders");
    }
    let matrices = order.iter().zip(&amounts).map(|(o, a)| rot(*o, a));
    let matrices = matrices.collect();
    (amounts, order, matrices)
}

/// `self.orient_body_fixed(parent, angles, rotation_order)` and
/// `self.orient_space_fixed(...)`, which goes through the rotations backwards.
fn orient_consecutive(this: &V, parent: &V, angles: &V, order: &V, space: bool) {
    check_frame(&parent.0);
    let (amounts, order, matrices) = consecutive_rotations(angles, order);
    let [i, j, k] = if space { [2, 1, 0] } else { [0, 1, 2] };
    set_dcm(this, parent, &(&matrices[i] * &matrices[j] * &matrices[k]));
    let mut vecs = vec![];
    for (amount, order) in amounts.iter().zip(&order) {
        let column = f("zeros", args![3, 1]);
        dispatch::set_subscript(&column.0, &int(order - 1), &t_diff(amount).0);
        vecs.push(column);
    }
    let inner = &vecs[j] + matrices[j].attr("T") * &vecs[i];
    let u = (&vecs[k] + matrices[k].attr("T") * inner).items();
    let [x, y, z] = ["x", "y", "z"].map(|axis| this.attr(axis));
    set_wvec(this, parent, &u[0] * x + &u[1] * y + &u[2] * z);
}

/// `self.orient_quaternion(parent, numbers)`.
fn orient_quaternion(this: &V, parent: &V, numbers: &V) {
    check_frame(&parent.0);
    let numbers = sympified(numbers);
    let [q0, q1, q2, q3] = &numbers[..] else {
        type_error("Amounts are a list or tuple of length 4");
    };
    let sq = |q: &V| q.pow(2);
    let parent_orient_quaternion = immutable(vec![
        vec![
            sq(q0) + sq(q1) - sq(q2) - sq(q3),
            2 * (q1 * q2 - q0 * q3),
            2 * (q0 * q2 + q1 * q3),
        ],
        vec![
            2 * (q1 * q2 + q0 * q3),
            sq(q0) - sq(q1) + sq(q2) - sq(q3),
            2 * (q2 * q3 - q0 * q1),
        ],
        vec![
            2 * (q1 * q3 - q0 * q2),
            2 * (q0 * q1 + q2 * q3),
            sq(q0) - sq(q1) - sq(q2) + sq(q3),
        ],
    ]);
    set_dcm(this, parent, &parent_orient_quaternion);
    let [q0d, q1d, q2d, q3d] = &[q0, q1, q2, q3].map(|q| f("diff", args![q, time()]));
    let w1 = 2 * (q1d * q0 + q2d * q3 - q3d * q2 - q0d * q1);
    let w2 = 2 * (q2d * q0 + q3d * q1 - q1d * q3 - q0d * q2);
    let w3 = 2 * (q3d * q0 + q1d * q2 - q2d * q1 - q0d * q3);
    set_wvec(this, parent, new_vector(vec![w1, w2, w3], this));
}

/// What `orient` and `orientnew` share: they call the method for `rot_type`.
fn orient(this: &V, parent: &V, rot_type: &Obj, amounts: &V, rot_order: Option<Obj>) {
    let rot_order = v(rotation_order(
        &v(rot_order.unwrap_or_else(|| Obj::str(""))),
    ));
    let rot_type = match rot_type {
        Obj::Str(s) => s.to_uppercase(),
        o => raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'upper'", v(o).type_name()),
        ),
    };
    match rot_type.as_str() {
        "AXIS" => orient_axis(this, parent, amounts.at(1), amounts.at(0)),
        "DCM" => orient_explicit(this, parent, amounts),
        "BODY" => orient_consecutive(this, parent, amounts, &rot_order, false),
        "SPACE" => orient_consecutive(this, parent, amounts, &rot_order, true),
        "QUATERNION" => orient_quaternion(this, parent, amounts),
        _ => raise(
            ErrorKind::NotImplementedError,
            "That is not an implemented rotation",
        ),
    }
}

/// `self.orientnew(newname, rot_type, amounts, rot_order, variables, indices,
/// latexs)`.
fn orientnew(this: &V, args: &mut Args) -> V {
    let names = [
        "newname",
        "rot_type",
        "amounts",
        "rot_order",
        "variables",
        "indices",
        "latexs",
    ];
    let [
        name,
        rot_type,
        amounts,
        rot_order,
        variables,
        indices,
        latexs,
    ] = args.bind(names, 3);
    let kwargs = [
        ("variables", variables),
        ("indices", indices),
        ("latexs", latexs),
    ];
    let kwargs = kwargs.map(|(k, x)| (k.to_string(), x.unwrap_or(Obj::None)));
    let class = this.attr("__class__");
    let name = name.expect("required");
    let newframe = V(dispatch::call(&class.0, vec![name], kwargs.to_vec()));
    let (rot_type, amounts) = (rot_type.expect("required"), amounts.expect("required"));
    orient(&newframe, this, &rot_type, &V(amounts), rot_order);
    newframe
}

/// `self.set_ang_vel(otherframe, value)` or `set_ang_acc`, by the name of the
/// dict.
fn set_angular(this: &V, otherframe: &V, value: Obj, name: &str) {
    let value = vector_value(value);
    check_frame(&otherframe.0);
    this.attr(name).put(otherframe, &value);
    otherframe.attr(name).put(this, -value);
}

/// `self.partial_velocity(frame, *gen_speeds)` of a frame or a point, `method`
/// giving its velocity.
pub(super) fn partial_velocity(this: &V, method: &str, args: &mut Args) -> V {
    let frame = args.take("frame");
    args.no_more_keywords();
    let mut pos = std::mem::take(&mut args.pos);
    let frame = match frame {
        Some(frame) if pos.is_empty() => frame,
        None if !pos.is_empty() => pos.remove(0),
        _ => type_error("partial_velocity() takes one frame"),
    };
    let vel = this.m(method, args![frame]);
    let partials = call(
        "sympy.physics.vector.functions.partial_velocity",
        args![vec![vel], Obj::tuple(pos), frame],
        vec![],
    );
    let partials = partials.at(0).items();
    match &partials[..] {
        [one] => one.clone(),
        _ => v(Obj::tuple(partials.into_iter().map(|x| x.0).collect())),
    }
}

pub(crate) fn method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let this = &V(Obj::Inst(obj.clone()));
    let mut one = |name: &str| {
        let [x] = args.bind([name], 1);
        V(x.expect("required"))
    };
    let out = match name {
        "__init__" => {
            init(obj, args);
            v(Obj::None)
        }
        "__getitem__" => getitem(obj, &one("ind").0),
        "__iter__" => v(["x", "y", "z"].map(|i| this.attr(i)).to_vec()),
        "__str__" | "__repr__" => v(obj.attr("name")),
        "_dict_list" => {
            let [other, num] = args.bind(["other", "num"], 2).map(Option::unwrap);
            let path = dict_list(obj, &other, &num);
            v(path.into_iter().map(Obj::Inst).collect::<Vec<_>>())
        }
        "_w_diff_dcm" => w_diff_dcm(this, &one("otherframe")),
        "variable_map" => variable_map(this, &one("otherframe")),
        "ang_acc_in" => {
            let otherframe = one("otherframe");
            check_frame(&otherframe.0);
            get(&this.attr("_ang_acc_dict"), &otherframe.0).unwrap_or_else(|| {
                let velocity = this.m("ang_vel_in", args![otherframe]);
                velocity.m("dt", args![otherframe])
            })
        }
        "ang_vel_in" => {
            let otherframe = one("otherframe").0;
            check_frame(&otherframe);
            sum_along(&dict_list(obj, &otherframe, &int(1)), "_ang_vel_dict")
        }
        "dcm" => dcm(obj, &one("otherframe")),
        "orientnew" => orientnew(this, args),
        "partial_velocity" => partial_velocity(this, "ang_vel_in", args),
        "_rot" => {
            let [axis, angle] = args.bind(["axis", "angle"], 2).map(|x| v(x.unwrap()));
            let axis = (1..=3).find(|i| axis == *i);
            rot(axis.unwrap_or_default(), &angle)
        }
        "_dcm" => {
            let [parent, orient] = args.bind(["parent", "parent_orient"], 2);
            set_dcm(this, &V(parent?), &V(orient?));
            v(Obj::None)
        }
        "orient" => {
            let names = ["parent", "rot_type", "amounts", "rot_order"];
            let [parent, rot_type, amounts, rot_order] = args.bind(names, 3);
            let parent = V(parent?);
            check_frame(&parent.0);
            orient(this, &parent, &rot_type?, &V(amounts?), rot_order);
            v(Obj::None)
        }
        "orient_axis" => {
            let [parent, axis, angle] = args.bind(["parent", "axis", "angle"], 3);
            orient_axis(this, &V(parent?), V(axis?), V(angle?));
            v(Obj::None)
        }
        "orient_explicit" | "orient_dcm" => {
            let [parent, dcm] = args.bind(["parent", "dcm"], 2);
            let orient = match name {
                "orient_dcm" => orient_dcm,
                _ => orient_explicit,
            };
            orient(this, &V(parent?), &V(dcm?));
            v(Obj::None)
        }
        "orient_body_fixed" | "orient_space_fixed" => {
            let [parent, angles, order] = args.bind(["parent", "angles", "rotation_order"], 3);
            let space = name == "orient_space_fixed";
            orient_consecutive(this, &V(parent?), &V(angles?), &V(order?), space);
            v(Obj::None)
        }
        "orient_quaternion" => {
            let [parent, numbers] = args.bind(["parent", "numbers"], 2);
            orient_quaternion(this, &V(parent?), &V(numbers?));
            v(Obj::None)
        }
        "set_ang_acc" | "set_ang_vel" => {
            let [otherframe, value] = args.bind(["otherframe", "value"], 2);
            let dict = match name {
                "set_ang_acc" => "_ang_acc_dict",
                _ => "_ang_vel_dict",
            };
            set_angular(this, &V(otherframe?), value?, dict);
            v(Obj::None)
        }
        _ => return None,
    };
    Some(out.0)
}

pub(crate) fn property(name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let axis = |c: char| v(obj.attr(&format!("_{c}")));
    let outer = |a, b| axis(a).m("outer", args![axis(b)]);
    let mut letters = name.chars();
    let out = match (letters.next()?, letters.next(), letters.next()) {
        ('u', None, _) => outer('x', 'x') + outer('y', 'y') + outer('z', 'z'),
        (a @ 'x'..='z', None, _) => axis(a),
        (a @ 'x'..='z', Some(b @ 'x'..='z'), None) => outer(a, b),
        _ => return None,
    };
    Some(out.0)
}
