//! `sympy.physics.mechanics.jointsmethod`: `JointsMethod`, the older way to
//! get equations of motion from joints.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::getattr;
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::body::BODY_CLASS;
use crate::physics::mechanics::joint::{empty_column, is_body};
use crate::physics::mechanics::particle::PARTICLE;
use crate::physics::mechanics::rigidbody::RIGID_BODY;
use crate::physics::mechanics::system::{KANE, LAGRANGE, issubclass};
use crate::physics::pyval::{V, args, call, f, tup, v};

fn joints(obj: &Rc<Inst>) -> Vec<V> {
    V(obj.attr("_joints")).items()
}

/// `JointsMethod._generate_bodylist`.
fn generate_bodylist(obj: &Rc<Inst>) -> V {
    let bodies = V(Obj::list(vec![]));
    for joint in joints(obj) {
        for side in ["child", "parent"] {
            let body = joint.attr(side);
            if !bodies.has(&body) {
                bodies.push(body);
            }
        }
    }
    bodies
}

/// `JointsMethod._generate_loadlist`.
fn generate_loadlist(obj: &Rc<Inst>) -> V {
    let loads = V(Obj::list(vec![]));
    for body in V(getattr(obj, "bodies")).items() {
        if body.is_a(BODY_CLASS) {
            body.attr("loads").items().iter().for_each(|l| loads.push(l));
        }
    }
    loads
}

/// `JointsMethod._generate_q` and `_generate_u`.
fn generate_symbols(obj: &Rc<Inst>, attribute: &str) -> V {
    let found = V(Obj::list(vec![]));
    for joint in joints(obj) {
        for x in joint.attr(attribute).items() {
            if found.has(&x) {
                raise(
                    ErrorKind::ValueError,
                    format!("The {attribute} of joints should be unique."),
                );
            }
            found.push(x);
        }
    }
    f("Matrix", args![found])
}

/// `JointsMethod._generate_kdes`.
fn generate_kdes(obj: &Rc<Inst>) -> V {
    joints(obj)
        .iter()
        .fold(empty_column("Matrix"), |kd_ind, joint| {
            kd_ind.m("col_join", args![joint.attr("kdes")])
        })
}

/// `JointsMethod._convert_bodies`: `Body` to `Particle` and `RigidBody`.
fn convert_bodies(obj: &Rc<Inst>) -> V {
    let convert = |body: V| {
        if !body.is_a(BODY_CLASS) {
            return body.0;
        }
        let get = |name: &str| body.attr(name);
        let new = if get("is_rigidbody").truthy() {
            let inertia = tup(args![get("central_inertia"), get("masscenter")]);
            call(
                RIGID_BODY,
                args![
                    get("name"),
                    get("masscenter"),
                    get("frame"),
                    get("mass"),
                    inertia
                ],
                vec![],
            )
        } else {
            let args = args![get("name"), get("masscenter"), get("mass")];
            call(PARTICLE, args, vec![])
        };
        new.set("potential_energy", get("potential_energy"));
        new.0
    };
    let bodies = V(getattr(obj, "bodies")).items();
    V(Obj::list(bodies.into_iter().map(convert).collect()))
}

/// `JointsMethod.form_eoms(method=KanesMethod)`.
fn form_eoms(obj: &Rc<Inst>, method: Obj) -> Obj {
    let get = |name: &str| getattr(obj, name);
    let bodylist = convert_bodies(obj);
    let made = if issubclass(&method, LAGRANGE) {
        let mut args = vec![get("frame")];
        args.extend(bodylist.items().into_iter().map(|b| b.0));
        let lagrangian = call("sympy.physics.mechanics.functions.Lagrangian", args, vec![]);
        let args = args![lagrangian, get("q"), get("loads"), bodylist, get("frame")];
        dispatch::call(&method, args, vec![])
    } else {
        let kwargs = [
            ("q_ind", get("q")),
            ("u_ind", get("u")),
            ("kd_eqs", get("kdes")),
            ("forcelist", get("loads")),
            ("bodies", bodylist.0),
        ];
        let kwargs = kwargs.map(|(k, x)| (k.to_string(), x)).to_vec();
        dispatch::call(&method, vec![get("frame")], kwargs)
    };
    obj.set("_method", made);
    v(get("method")).m("_form_eoms", vec![]).0
}

pub(crate) fn method(_owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "__init__" => {
            args.no_more_keywords();
            if args.pos.is_empty() {
                type_error("__init__() missing 1 required positional argument: 'newtonion'");
            }
            crate::ctx::warn_deprecated();
            let newtonion = args.pos.remove(0);
            let frame = if is_body(&newtonion) {
                v(&newtonion).attr("frame").0
            } else {
                newtonion
            };
            obj.set("frame", frame);
            obj.set("_joints", Obj::tuple(std::mem::take(&mut args.pos)));
            obj.set("_bodies", generate_bodylist(obj).0);
            obj.set("_loads", generate_loadlist(obj).0);
            obj.set("_q", generate_symbols(obj, "coordinates").0);
            obj.set("_u", generate_symbols(obj, "speeds").0);
            obj.set("_kdes", generate_kdes(obj).0);
            obj.set("_method", Obj::None);
            Obj::None
        }
        "_generate_bodylist" => generate_bodylist(obj).0,
        "_generate_loadlist" => generate_loadlist(obj).0,
        "_generate_q" => generate_symbols(obj, "coordinates").0,
        "_generate_u" => generate_symbols(obj, "speeds").0,
        "_generate_kdes" => generate_kdes(obj).0,
        "_convert_bodies" => convert_bodies(obj).0,
        "form_eoms" => {
            let [method] = args.bind(["method"], 0);
            form_eoms(
                obj,
                method.unwrap_or_else(|| dispatch::object(KANE, true)),
            )
        }
        "rhs" => {
            let [inv] = args.bind(["inv_method"], 0);
            let kwargs = vec![("inv_method", inv.unwrap_or(Obj::None))];
            v(getattr(obj, "method")).mk("rhs", vec![], kwargs).0
        }
        _ => return None,
    })
}

pub(crate) fn property(_owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    Some(match name {
        "bodies" | "loads" | "q" | "u" | "kdes" | "method" => obj.attr(&format!("_{name}")),
        "forcing" | "forcing_full" | "mass_matrix" | "mass_matrix_full" => {
            v(getattr(obj, "method")).attr(name).0
        }
        _ => return None,
    })
}

/// `_Methods._form_eoms`, which its subclasses have to define.
pub(crate) fn base_method(name: &str) -> Option<Obj> {
    (name == "_form_eoms").then(|| {
        raise(
            ErrorKind::NotImplementedError,
            "Subclasses must implement this.",
        )
    })
}
