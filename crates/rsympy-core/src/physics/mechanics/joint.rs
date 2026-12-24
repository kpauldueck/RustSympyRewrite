//! `sympy.physics.mechanics.joint`: the joints, which orient the frame of
//! one body in that of another and set the velocities.

use std::rc::Rc;

use crate::ctx::warn_deprecated;
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::{getattr, isinstance};
use crate::parsing::pyobj::Obj;
use crate::parsing::utilities::iterable;
use crate::physics::mechanics::functions::validate_coordinates;
use crate::physics::mechanics::loads::{BODY, FRAME, POINT, VECTOR};
use crate::physics::py;
use crate::physics::pyval::{V, args, call, dict, f, tup, v};
use crate::physics::vector::functions::{dynamicsymbols, time};

const MODULE: &str = "sympy.physics.mechanics.joint.";
pub(crate) const JOINT: &str = "sympy.physics.mechanics.joint.Joint";

/// An argument that was given and is not `None`.
pub(crate) fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn or_none(o: Option<Obj>) -> Obj {
    o.unwrap_or(Obj::None)
}

/// `isinstance(o, BodyBase)`.
pub(crate) fn is_body(o: &Obj) -> bool {
    isinstance(o, BODY)
}

/// `Vector(0)`.
fn zero_vector() -> V {
    call(VECTOR, args![0], vec![])
}

fn new_frame(name: &str) -> V {
    call(FRAME, args![name], vec![])
}

/// `cross(a, b)`.
fn cross(a: &V, b: &V) -> V {
    call("sympy.physics.vector.functions.cross", args![a, b], vec![])
}

/// `Matrix(1, 0, []).T`.
pub(crate) fn empty_column(class: &str) -> V {
    f(class, args![1, 0, Obj::list(vec![])]).attr("T")
}

/// `isinstance(o, (AppliedUndef, Derivative))`.
fn is_symbol_of_time(o: &Obj) -> bool {
    let test = |e: &Expr| e.is_a(Tag::AppliedUndef) || e.is_cls(C::Derivative);
    matches!(o, Obj::Expr(e) if test(e))
}

/// What `Joint.__init__` gets, by name; the rest is `None`.
#[derive(Default)]
struct Init {
    coordinates: Option<Obj>,
    speeds: Option<Obj>,
    parent_point: Option<Obj>,
    child_point: Option<Obj>,
    parent_interframe: Option<Obj>,
    child_interframe: Option<Obj>,
    parent_axis: Option<Obj>,
    child_axis: Option<Obj>,
    parent_joint_pos: Option<Obj>,
    child_joint_pos: Option<Obj>,
}

/// A joint, with the methods of all the classes.
struct Joint<'a>(&'a Rc<Inst>);

impl Joint<'_> {
    /// `self.name`, through the properties.
    fn get(&self, name: &str) -> V {
        V(getattr(self.0, name))
    }

    fn name(&self) -> String {
        self.get("name").str()
    }

    /// `self.name(*args)`, as the class of this joint has it.
    fn call(&self, name: &str, args: Vec<Obj>) -> V {
        V(Obj::Inst(self.0.clone())).m(name, args)
    }

    /// `Joint.__init__`.
    fn init(&self, name: Obj, parent: Obj, child: Obj, given_: Init) {
        let obj = self.0;
        if !matches!(name, Obj::Str(_)) {
            type_error("Supply a valid name.");
        }
        obj.set("_name", name);
        if !is_body(&parent) {
            type_error("Parent must be a body.");
        }
        obj.set("_parent", parent.clone());
        if !is_body(&child) {
            type_error("Child must be a body.");
        }
        obj.set("_child", child.clone());

        // (the axes stand for the interframes where those are missing)
        let (parent_axis, child_axis) = (given(given_.parent_axis), given(given_.child_axis));
        if parent_axis.is_some() || child_axis.is_some() {
            warn_deprecated();
        }
        let parent_interframe = given(given_.parent_interframe).or(parent_axis.clone());
        let child_interframe = given(given_.child_interframe).or(child_axis.clone());

        // Set parent and child frame attributes
        let sides = [
            ("_parent_frame", &parent, &parent_interframe),
            ("_child_frame", &child, &child_interframe),
        ];
        for (slot, body, interframe) in sides {
            let has_frame = body
                .as_inst()
                .is_some_and(|b| b.class.lookup("frame").is_some() || b.find("frame").is_some());
            let body = v(body);
            let frame = match interframe {
                _ if has_frame => body.attr("frame"),
                Some(i) if isinstance(i, FRAME) => v(i),
                _ => new_frame(&format!(
                    "{}_{}_frame",
                    self.name(),
                    body.attr("name").str()
                )),
            };
            obj.set(slot, frame.0);
        }
        let (parent_frame, child_frame) = (self.get("_parent_frame"), self.get("_child_frame"));
        let frame = self.locate_joint_frame(&v(&parent), parent_interframe, &parent_frame);
        obj.set("_parent_interframe", frame.0);
        let frame = self.locate_joint_frame(&v(&child), child_interframe, &child_frame);
        obj.set("_child_interframe", frame.0);
        obj.set(
            "_parent_axis",
            axis(parent_axis, std::slice::from_ref(&parent_frame)).0,
        );
        obj.set(
            "_child_axis",
            axis(child_axis, std::slice::from_ref(&child_frame)).0,
        );

        let (parent_pos, child_pos) = (
            given(given_.parent_joint_pos),
            given(given_.child_joint_pos),
        );
        if parent_pos.is_some() || child_pos.is_some() {
            warn_deprecated();
        }
        let parent_point = given(given_.parent_point).or(parent_pos);
        let child_point = given(given_.child_point).or(child_pos);
        let point = self.locate_joint_pos(&v(&parent), parent_point, &parent_frame);
        obj.set("_parent_point", point.0);
        let point = self.locate_joint_pos(&v(&child), child_point, &child_frame);
        obj.set("_child_point", point.0);

        let coordinates = self.call("_generate_coordinates", vec![or_none(given_.coordinates)]);
        obj.set("_coordinates", coordinates.0);
        let speeds = self.call("_generate_speeds", vec![or_none(given_.speeds)]);
        obj.set("_speeds", speeds.0);
        let items = |name: &str| -> Vec<Obj> {
            let items = self.get(name).items();
            items.into_iter().map(|x| x.0).collect()
        };
        validate_coordinates(&items("coordinates"), &items("speeds"), true, true, &[]);
        obj.set("_kdes", self.generate_kdes().0);

        self.call("_orient_frames", vec![]);
        self.call("_set_angular_velocity", vec![]);
        self.call("_set_linear_velocity", vec![]);
    }

    /// `Joint._generate_kdes`.
    fn generate_kdes(&self) -> V {
        let (q, u) = (self.get("coordinates").items(), self.get("speeds").items());
        let kdes = q
            .iter()
            .enumerate()
            .map(|(i, q)| {
                let u = u.get(i).cloned().unwrap_or_else(|| {
                    raise(ErrorKind::IndexError, "Index out of range");
                });
                -q.m("diff", args![time()]) + u
            })
            .collect::<Vec<V>>();
        f("Matrix", args![kdes])
    }

    /// `Joint._locate_joint_pos(body, joint_pos, body_frame)`.
    fn locate_joint_pos(&self, body: &V, joint_pos: Option<Obj>, body_frame: &V) -> V {
        let Some(joint_pos) = joint_pos.map(V) else {
            return body.attr("masscenter");
        };
        if !joint_pos.is_a(POINT) && !joint_pos.is_a(VECTOR) {
            type_error("Attachment point must be a Point or Vector.");
        }
        let joint_pos = if joint_pos.is_a(VECTOR) {
            let point_name = format!("{}_{}_joint", self.name(), body.attr("name").str());
            body.attr("masscenter")
                .m("locatenew", args![point_name, joint_pos])
        } else {
            joint_pos
        };
        let position = joint_pos.m("pos_from", args![body.attr("masscenter")]);
        if position.m("dt", args![body_frame]) != 0 {
            raise(
                ErrorKind::ValueError,
                "Attachment point must be fixed to the associated body.",
            );
        }
        joint_pos
    }

    /// `Joint._locate_joint_frame(body, interframe, body_frame)`.
    fn locate_joint_frame(&self, body: &V, interframe: Option<Obj>, body_frame: &V) -> V {
        let Some(interframe) = interframe.map(V) else {
            return body_frame.clone();
        };
        let interframe = if interframe.is_a(VECTOR) {
            let name = format!("{}_{}_int_frame", self.name(), body.attr("name").str());
            create_aligned_interframe(body_frame.clone(), &interframe, None, Some(name))
        } else if interframe.is_a(FRAME) {
            interframe
        } else {
            type_error("Interframe must be a ReferenceFrame.")
        };
        if interframe.m("ang_vel_in", args![body_frame]) != 0 {
            raise(
                ErrorKind::ValueError,
                format!(
                    "Interframe {} is not fixed to body {}.",
                    interframe.str(),
                    body.str()
                ),
            );
        }
        // Fixate interframe to body
        body.attr("masscenter").m("set_vel", args![interframe, 0]);
        interframe
    }

    /// `Joint._fill_coordinate_list(coordinates, n_coords, label, offset,
    /// number_single)`.
    fn fill_coordinate_list(
        &self,
        coordinates: Option<Obj>,
        n_coords: usize,
        label: &str,
        offset: usize,
        number_single: bool,
    ) -> V {
        let create_symbol = |number: usize| {
            let name = self.name();
            if n_coords == 1 && !number_single {
                return dynamicsymbols(&format!("{label}_{name}"));
            }
            dynamicsymbols(&format!("{label}{number}_{name}"))
        };
        let name = if label == "q" {
            "generalized coordinate"
        } else {
            "generalized speed"
        };
        let coordinates = match given(coordinates) {
            None => vec![],
            Some(c) if iterable(&c) => v(c).items(),
            Some(c) => vec![V(c)],
        };
        let len = coordinates.len();
        if len != 0 && len != n_coords {
            raise(
                ErrorKind::ValueError,
                format!("Expected {n_coords} {name}s, instead got {len} {name}s."),
            );
        }
        let mut generated: Vec<Obj> = vec![];
        for (i, coord) in coordinates.iter().enumerate() {
            if coord.is_none() {
                generated.push(create_symbol(i + offset));
            } else if is_symbol_of_time(&coord.0) {
                generated.push(coord.0.clone());
            } else {
                type_error(format!("The {name} should have been a dynamicsymbol."));
            }
        }
        generated.extend((len + offset..n_coords + offset).map(create_symbol));
        f("Matrix", args![generated])
    }

    // The parts the classes have in common.

    /// `self._joint_axis = self._axis(self.joint_axis, self.parent_interframe)`.
    fn find_joint_axis(&self) {
        let ax = given(Some(self.get("joint_axis").0));
        let ax = axis(ax, &[self.get("parent_interframe")]);
        self.0.set("_joint_axis", ax.0);
    }

    /// `self.child_interframe.orient_axis(self.parent_interframe, axis, angle)`.
    fn orient_axis(&self, axis: V, angle: V) {
        self.get("child_interframe").m(
            "orient_axis",
            args![self.get("parent_interframe"), axis, angle],
        );
    }

    /// `self.child_interframe.set_ang_vel(self.parent_interframe, value)`.
    fn set_ang_vel(&self, value: V) {
        self.get("child_interframe")
            .m("set_ang_vel", args![self.get("parent_interframe"), value]);
    }

    /// `self.child_point.set_pos(self.parent_point, value)`.
    fn set_pos(&self, value: V) {
        self.get("child_point")
            .m("set_pos", args![self.get("parent_point"), value]);
    }

    /// `self.point.set_vel(self.frame, value)`.
    fn set_vel(&self, point: &str, frame: &str, value: V) {
        self.get(point).m("set_vel", args![self.get(frame), value]);
    }

    /// `self.child.masscenter`.
    fn masscenter(&self) -> V {
        self.get("child").attr("masscenter")
    }

    /// `self.child.masscenter.v2pt_theory(self.point, self._parent_frame,
    /// self.fixed_frame)`.
    fn v2pt_theory(&self, point: &str, fixed_frame: &str) {
        self.masscenter().m(
            "v2pt_theory",
            args![
                self.get(point),
                self.get("_parent_frame"),
                self.get(fixed_frame)
            ],
        );
    }

    /// `self.joint_axis.normalize()`.
    fn normal(&self) -> V {
        self.get("joint_axis").m("normalize", vec![])
    }

    /// `_orient_frames` of each class.
    fn orient_frames(&self, class: &str) {
        match class {
            "PinJoint" => {
                self.find_joint_axis();
                self.orient_axis(self.get("joint_axis"), self.get("coordinates").at(0));
            }
            "PrismaticJoint" => {
                self.find_joint_axis();
                self.orient_axis(self.get("joint_axis"), v(0));
            }
            "CylindricalJoint" => {
                self.find_joint_axis();
                self.orient_axis(self.get("joint_axis"), self.get("rotation_coordinate"));
            }
            "PlanarJoint" => {
                self.orient_axis(self.get("rotation_axis"), self.get("rotation_coordinate"));
            }
            "SphericalJoint" => {
                let rot_type = self.get("_rot_type");
                let Obj::Str(text) = &rot_type.0 else {
                    raise(ErrorKind::AttributeError, "no attribute 'upper'")
                };
                if !["BODY", "SPACE"].contains(&text.to_uppercase().as_str()) {
                    raise(
                        ErrorKind::NotImplementedError,
                        format!("Rotation type \"{text}\" is not implemented."),
                    );
                }
                let amounts = match self.get("_amounts") {
                    a if a.is_none() => self.get("coordinates"),
                    a => a,
                };
                let parent = self.get("parent_interframe");
                let order = self.get("_rot_order");
                self.get("child_interframe")
                    .m("orient", args![parent, rot_type, amounts, order]);
            }
            _ => self.orient_axis(self.get("parent_interframe").attr("x"), v(0)),
        }
    }

    /// `_set_angular_velocity` of each class.
    fn set_angular_velocity(&self, class: &str) {
        self.set_ang_vel(match class {
            "PinJoint" => self.get("speeds").at(0) * self.normal(),
            "CylindricalJoint" => self.get("rotation_speed") * self.normal(),
            "PlanarJoint" => self.get("rotation_speed") * self.get("rotation_axis"),
            "SphericalJoint" => {
                let vel = self
                    .get("child_interframe")
                    .m("ang_vel_in", args![self.get("parent_interframe")]);
                let (q, u) = (self.get("coordinates").items(), self.get("speeds").items());
                let rates = q.iter().map(|q| q.m("diff", args![time()]));
                vel.m("xreplace", args![dict(rates.zip(u))])
            }
            // PrismaticJoint, WeldJoint
            _ => v(0),
        });
    }

    /// `_set_linear_velocity` of each class.
    fn set_linear_velocity(&self, class: &str) {
        match class {
            "PinJoint" | "SphericalJoint" => {
                self.set_pos(v(0));
                self.set_vel("parent_point", "_parent_frame", v(0));
                self.set_vel("child_point", "_child_frame", v(0));
                self.v2pt_theory("parent_point", "_child_frame");
            }
            "PrismaticJoint" => {
                let axis = self.normal();
                self.set_pos(self.get("coordinates").at(0) * &axis);
                self.set_vel("parent_point", "_parent_frame", v(0));
                self.set_vel("child_point", "_child_frame", v(0));
                let speed = || self.get("speeds").at(0) * &axis;
                self.set_vel("child_point", "_parent_frame", speed());
                let frame = self.get("_parent_frame");
                self.masscenter().m("set_vel", args![frame, speed()]);
            }
            "CylindricalJoint" => {
                self.set_pos(self.get("translation_coordinate") * self.normal());
                self.set_vel("parent_point", "_parent_frame", v(0));
                self.set_vel("child_point", "_child_frame", v(0));
                let speed = self.get("translation_speed") * self.normal();
                self.set_vel("child_point", "_parent_frame", speed);
                self.v2pt_theory("child_point", "child_interframe");
            }
            "PlanarJoint" => {
                let in_plane = |amounts: &str| {
                    let (a, e) = (self.get(amounts), self.get("planar_vectors"));
                    a.at(0) * e.at(0) + a.at(1) * e.at(1)
                };
                self.set_pos(in_plane("planar_coordinates"));
                self.set_vel("parent_point", "parent_interframe", v(0));
                self.set_vel("child_point", "child_interframe", v(0));
                self.set_vel("child_point", "_parent_frame", in_plane("planar_speeds"));
                self.v2pt_theory("child_point", "_child_frame");
            }
            _ => {
                self.set_pos(v(0));
                self.set_vel("parent_point", "_parent_frame", v(0));
                self.set_vel("child_point", "_child_frame", v(0));
                let frame = self.get("_parent_frame");
                self.masscenter().m("set_vel", args![frame, 0]);
            }
        }
    }

    /// `_generate_coordinates` (label `q`) and `_generate_speeds` (`u`).
    fn generate(&self, class: &str, label: &str, items: Obj) -> V {
        let fill = |n| self.fill_coordinate_list(Some(items.clone()), n, label, 0, false);
        match class {
            "PinJoint" | "PrismaticJoint" => fill(1),
            "CylindricalJoint" => fill(2),
            "SphericalJoint" if label == "q" => fill(3),
            "SphericalJoint" => fill(self.get("coordinates").len()),
            "PlanarJoint" => {
                let items = v(&items);
                let rotation = self.fill_coordinate_list(Some(items.at(0).0), 1, label, 0, true);
                let planar = self.fill_coordinate_list(Some(items.at(1).0), 2, label, 1, false);
                rotation.m("col_join", args![planar])
            }
            // WeldJoint
            _ => f("Matrix", vec![]),
        }
    }
}

/// `Joint._axis(ax, *frames)`.
fn axis(ax: Option<Obj>, frames: &[V]) -> V {
    let Some(ax) = ax.map(V) else {
        return frames[0].attr("x");
    };
    if !ax.is_a(VECTOR) {
        type_error("Axis must be a Vector.");
    }
    // Find a body in which the axis can be expressed
    let expressible = |frame: &&V| {
        catch_kind(ErrorKind::ValueError, || {
            ax.m("to_matrix", args![frame]);
        })
        .is_some()
    };
    let Some(ref_frame) = frames.iter().find(expressible) else {
        raise(
            ErrorKind::ValueError,
            "Axis cannot be expressed in one of the body's frames.",
        )
    };
    if ax.m("dt", args![ref_frame]) != 0 {
        raise(
            ErrorKind::ValueError,
            "Axis cannot be time-varying when viewed from the associated body.",
        );
    }
    ax
}

/// `Joint._choose_rotation_axis(frame, axis)`.
fn choose_rotation_axis(frame: &V, axis: &V) -> V {
    let components = axis.m("to_matrix", args![frame]);
    let [x, y, z] = [0, 1, 2].map(|i| components.at(i) != 0);
    match (x, y, z) {
        (true, true, true) => cross(axis, &frame.attr("x")),
        (true, false, true) => frame.attr("y"),
        (true, _, false) => frame.attr("z"),
        (false, true, _) => frame.attr("x"),
        (false, false, _) => frame.attr("y"),
    }
}

/// `Joint._create_aligned_interframe(frame, align_axis, frame_axis,
/// frame_name)`.
fn create_aligned_interframe(
    frame: V,
    align_axis: &V,
    frame_axis: Option<V>,
    frame_name: Option<String>,
) -> V {
    let frame = if is_body(&frame.0) {
        frame.attr("frame")
    } else {
        frame
    };
    let frame_axis = frame_axis.unwrap_or_else(|| frame.attr("x"));
    let frame_name = frame_name.unwrap_or_else(|| {
        let name = frame.attr("name").str();
        format!("{}_int_frame", name.strip_suffix("_frame").unwrap_or(&name))
    });
    let angle = frame_axis.m("angle_between", args![align_axis]);
    let mut rotation_axis = cross(&frame_axis, align_axis);
    if rotation_axis == zero_vector() && angle == 0 {
        return frame;
    }
    if angle == crate::numbers::s::pi() {
        rotation_axis = choose_rotation_axis(&frame, align_axis);
    }
    let int_frame = new_frame(&frame_name);
    int_frame.m("orient_axis", args![frame, rotation_axis, angle]);
    int_frame.m("set_ang_vel", args![frame, v(0) * &rotation_axis]);
    int_frame
}

/// `__init__` of the class `class`.
fn init(class: &str, obj: &Rc<Inst>, args: &mut Args) {
    let joint = Joint(obj);
    let need = |o: Option<Obj>| o.expect("required");
    match class {
        "Joint" => {
            let [
                name,
                parent,
                child,
                coordinates,
                speeds,
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                parent_axis,
                child_axis,
                parent_joint_pos,
                child_joint_pos,
            ] = args.bind(
                [
                    "name",
                    "parent",
                    "child",
                    "coordinates",
                    "speeds",
                    "parent_point",
                    "child_point",
                    "parent_interframe",
                    "child_interframe",
                    "parent_axis",
                    "child_axis",
                    "parent_joint_pos",
                    "child_joint_pos",
                ],
                3,
            );
            let rest = Init {
                coordinates,
                speeds,
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                parent_axis,
                child_axis,
                parent_joint_pos,
                child_joint_pos,
            };
            joint.init(need(name), need(parent), need(child), rest);
        }
        "PinJoint" | "PrismaticJoint" => {
            let [
                name,
                parent,
                child,
                coordinates,
                speeds,
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                parent_axis,
                child_axis,
                joint_axis,
                parent_joint_pos,
                child_joint_pos,
            ] = args.bind(
                [
                    "name",
                    "parent",
                    "child",
                    "coordinates",
                    "speeds",
                    "parent_point",
                    "child_point",
                    "parent_interframe",
                    "child_interframe",
                    "parent_axis",
                    "child_axis",
                    "joint_axis",
                    "parent_joint_pos",
                    "child_joint_pos",
                ],
                3,
            );
            obj.set("_joint_axis", or_none(joint_axis));
            let rest = Init {
                coordinates,
                speeds,
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                parent_axis,
                child_axis,
                parent_joint_pos,
                child_joint_pos,
            };
            joint.init(need(name), need(parent), need(child), rest);
        }
        "CylindricalJoint" => {
            let [
                name,
                parent,
                child,
                q0,
                q1,
                u0,
                u1,
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                joint_axis,
            ] = args.bind(
                [
                    "name",
                    "parent",
                    "child",
                    "rotation_coordinate",
                    "translation_coordinate",
                    "rotation_speed",
                    "translation_speed",
                    "parent_point",
                    "child_point",
                    "parent_interframe",
                    "child_interframe",
                    "joint_axis",
                ],
                3,
            );
            obj.set("_joint_axis", or_none(joint_axis));
            let rest = Init {
                coordinates: Some(tup(vec![or_none(q0), or_none(q1)]).0),
                speeds: Some(tup(vec![or_none(u0), or_none(u1)]).0),
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                ..Init::default()
            };
            joint.init(need(name), need(parent), need(child), rest);
        }
        "PlanarJoint" => {
            let [
                name,
                parent,
                child,
                q0,
                q12,
                u0,
                u12,
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
            ] = args.bind(
                [
                    "name",
                    "parent",
                    "child",
                    "rotation_coordinate",
                    "planar_coordinates",
                    "rotation_speed",
                    "planar_speeds",
                    "parent_point",
                    "child_point",
                    "parent_interframe",
                    "child_interframe",
                ],
                3,
            );
            let rest = Init {
                coordinates: Some(tup(vec![or_none(q0), or_none(q12)]).0),
                speeds: Some(tup(vec![or_none(u0), or_none(u12)]).0),
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                ..Init::default()
            };
            joint.init(need(name), need(parent), need(child), rest);
        }
        "SphericalJoint" => {
            let [
                name,
                parent,
                child,
                coordinates,
                speeds,
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                rot_type,
                amounts,
                rot_order,
            ] = args.bind(
                [
                    "name",
                    "parent",
                    "child",
                    "coordinates",
                    "speeds",
                    "parent_point",
                    "child_point",
                    "parent_interframe",
                    "child_interframe",
                    "rot_type",
                    "amounts",
                    "rot_order",
                ],
                3,
            );
            obj.set("_rot_type", rot_type.unwrap_or_else(|| Obj::str("BODY")));
            obj.set("_amounts", or_none(amounts));
            obj.set("_rot_order", rot_order.unwrap_or_else(|| v(123).0));
            let rest = Init {
                coordinates,
                speeds,
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                ..Init::default()
            };
            joint.init(need(name), need(parent), need(child), rest);
        }
        _ => {
            let [
                name,
                parent,
                child,
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
            ] = args.bind(
                [
                    "name",
                    "parent",
                    "child",
                    "parent_point",
                    "child_point",
                    "parent_interframe",
                    "child_interframe",
                ],
                3,
            );
            let rest = Init {
                coordinates: Some(Obj::list(vec![])),
                speeds: Some(Obj::list(vec![])),
                parent_point,
                child_point,
                parent_interframe,
                child_interframe,
                ..Init::default()
            };
            joint.init(need(name), need(parent), need(child), rest);
            // Removes stackability problems #10770
            obj.set("_kdes", empty_column("Matrix").0);
        }
    }
}

pub(crate) fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let class = owner.strip_prefix(MODULE)?;
    let joint = Joint(obj);
    let body_frame = |frame: Option<Obj>, body: &V| match given(frame) {
        Some(f) => V(f),
        None => body.attr("frame"),
    };
    Some(match (class, name) {
        (_, "__init__") => {
            init(class, obj, args);
            Obj::None
        }
        ("Joint", "__str__") => joint.get("name").0,
        ("Joint", "__repr__") => joint.call("__str__", vec![]).0,
        (_, "__str__") => Obj::str(&format!(
            "{class}: {}  parent: {}  child: {}",
            joint.name(),
            py::str(&joint.get("parent").0),
            py::str(&joint.get("child").0)
        )),
        ("Joint", "_generate_kdes") => joint.generate_kdes().0,
        ("Joint", "_locate_joint_pos") => {
            let [body, pos, frame] = args.bind(["body", "joint_pos", "body_frame"], 2);
            let body = V(body.expect("required"));
            let frame = body_frame(frame, &body);
            joint.locate_joint_pos(&body, given(pos), &frame).0
        }
        ("Joint", "_locate_joint_frame") => {
            let [body, interframe, frame] = args.bind(["body", "interframe", "body_frame"], 2);
            let body = V(body.expect("required"));
            let frame = body_frame(frame, &body);
            joint.locate_joint_frame(&body, given(interframe), &frame).0
        }
        ("Joint", "_fill_coordinate_list") => {
            let [coordinates, n, label, offset, single] = args.bind(
                [
                    "coordinates",
                    "n_coords",
                    "label",
                    "offset",
                    "number_single",
                ],
                2,
            );
            let size = |o: Obj| {
                let i = crate::parsing::eval::index(&o).and_then(|i| i.as_i64());
                usize::try_from(i?).ok()
            };
            let label = label.unwrap_or_else(|| Obj::str("q"));
            joint
                .fill_coordinate_list(
                    coordinates,
                    size(n?)?,
                    &py::str(&label),
                    offset.map_or(Some(0), size)?,
                    single.is_some_and(|s| s.truthy()),
                )
                .0
        }
        // (abstract)
        ("Joint", _) => return None,
        (_, "_generate_coordinates") => {
            let given = args.pos.pop()?;
            joint.generate(class, "q", given).0
        }
        (_, "_generate_speeds") => {
            let given = args.pos.pop()?;
            joint.generate(class, "u", given).0
        }
        (_, "_orient_frames") => {
            joint.orient_frames(class);
            Obj::None
        }
        (_, "_set_angular_velocity") => {
            joint.set_angular_velocity(class);
            Obj::None
        }
        (_, "_set_linear_velocity") => {
            joint.set_linear_velocity(class);
            Obj::None
        }
        _ => return None,
    })
}

/// The static methods of `Joint`.
pub(crate) fn class_method(_owner: &str, name: &str, _cls: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "_to_vector" => {
            let [matrix, frame] = args.bind(["matrix", "frame"], 2);
            let pair = tup(vec![matrix?, frame?]);
            call(VECTOR, args![Obj::list(vec![pair.0])], vec![]).0
        }
        "_axis" => {
            let mut pos = std::mem::take(&mut args.pos).into_iter();
            args.no_more_keywords();
            let ax = given(pos.next());
            axis(ax, &pos.map(V).collect::<Vec<_>>()).0
        }
        "_choose_rotation_axis" => {
            let [frame, axis] = args.bind(["frame", "axis"], 2);
            choose_rotation_axis(&V(frame?), &V(axis?)).0
        }
        "_create_aligned_interframe" => {
            let [frame, align_axis, frame_axis, frame_name] =
                args.bind(["frame", "align_axis", "frame_axis", "frame_name"], 2);
            create_aligned_interframe(
                V(frame?),
                &V(align_axis?),
                given(frame_axis).map(V),
                given(frame_name).map(|n| py::str(&n)),
            )
            .0
        }
        _ => return None,
    })
}

pub(crate) fn property(_owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let joint = Joint(obj);
    let at = |of: &str, i: i64| joint.get(of).at(i).0;
    // `m[1:, 0]`
    let planar = |of: &str| {
        let rows = Obj::Slice(Rc::new((v(1).0, Obj::None, Obj::None)));
        joint.get(of).at(tup(args![rows, 0])).0
    };
    Some(match name {
        "name" | "parent" | "child" | "coordinates" | "speeds" | "kdes" | "parent_axis"
        | "child_axis" | "parent_point" | "child_point" | "parent_interframe"
        | "child_interframe" | "joint_axis" => obj.attr(&format!("_{name}")),
        "rotation_coordinate" => at("coordinates", 0),
        "translation_coordinate" => at("coordinates", 1),
        "rotation_speed" => at("speeds", 0),
        "translation_speed" => at("speeds", 1),
        "planar_coordinates" => planar("coordinates"),
        "planar_speeds" => planar("speeds"),
        "rotation_axis" => joint.get("parent_interframe").attr("x").0,
        "planar_vectors" => {
            let frame = joint.get("parent_interframe");
            Obj::list(vec![frame.attr("y").0, frame.attr("z").0])
        }
        _ => return None,
    })
}
