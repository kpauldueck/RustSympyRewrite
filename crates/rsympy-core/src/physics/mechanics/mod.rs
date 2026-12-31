//! `sympy.physics.mechanics`: classical mechanics.

pub(crate) mod actuator;
pub(crate) mod body;
pub(crate) mod body_base;
pub(crate) mod functions;
pub(crate) mod inertia;
pub(crate) mod joint;
pub(crate) mod jointsmethod;
pub(crate) mod kane;
pub(crate) mod lagrange;
pub(crate) mod linearize;
pub(crate) mod loads;
pub(crate) mod method;
pub(crate) mod models;
pub(crate) mod particle;
pub(crate) mod pathway;
pub(crate) mod rigidbody;
pub(crate) mod system;
pub(crate) mod wrapping_geometry;

use crate::parsing::areas::Area;
use crate::parsing::protocol::ObjectArea;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area { ..Area::NONE };

/// The classes that are not `Basic`, each ported in the module of its name.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.mechanics.",
    method: |owner, name, obj, args| match module(owner) {
        "actuator" => actuator::method(owner, name, obj, args),
        "loads" => loads::method(owner, name, obj, args),
        "pathway" => pathway::method(owner, name, obj, args),
        "wrapping_geometry" => wrapping_geometry::method(owner, name, obj, args),
        "body_base" => body_base::method(owner, name, obj, args),
        "inertia" => inertia::method(owner, name, obj, args),
        "particle" => particle::method(owner, name, obj, args),
        "rigidbody" => rigidbody::method(owner, name, obj, args),
        "body" => body::method(owner, name, obj, args),
        "joint" => joint::method(owner, name, obj, args),
        "jointsmethod" => jointsmethod::method(owner, name, obj, args),
        "system" => system::method(owner, name, obj, args),
        "kane" => kane::method(owner, name, obj, args),
        "lagrange" => lagrange::method(owner, name, obj, args),
        "linearize" => linearize::method(owner, name, obj, args),
        "method" => method::method(owner, name, obj, args),
        _ => None,
    },
    property: |owner, name, obj| match module(owner) {
        "actuator" => actuator::property(owner, name, obj),
        "loads" => loads::property(owner, name, obj),
        "pathway" => pathway::property(owner, name, obj),
        "wrapping_geometry" => wrapping_geometry::property(owner, name, obj),
        "body_base" => body_base::property(owner, name, obj),
        "particle" => particle::property(owner, name, obj),
        "rigidbody" => rigidbody::property(owner, name, obj),
        "body" => body::property(owner, name, obj),
        "joint" => joint::property(owner, name, obj),
        "jointsmethod" => jointsmethod::property(owner, name, obj),
        "system" => system::property(owner, name, obj),
        "kane" => kane::property(owner, name, obj),
        "lagrange" => lagrange::property(owner, name, obj),
        _ => None,
    },
    set_property: |owner, name, obj, value| match module(owner) {
        "actuator" => actuator::set_property(owner, name, obj, value),
        "pathway" => pathway::set_property(owner, name, obj, value),
        "wrapping_geometry" => wrapping_geometry::set_property(owner, name, obj, value),
        "body_base" => body_base::set_property(owner, name, obj, value),
        "particle" => particle::set_property(owner, name, obj, value),
        "rigidbody" => rigidbody::set_property(owner, name, obj, value),
        "joint" | "jointsmethod" => body_base::no_setter(name, obj),
        "body" => body::set_property(owner, name, obj, value),
        "system" => system::set_property(owner, name, obj, value),
        _ => None,
    },
    class_method: |owner, name, cls, args| match module(owner) {
        "actuator" => actuator::class_method(owner, name, cls, args),
        "loads" => loads::class_method(owner, name, cls, args),
        "inertia" => inertia::class_method(owner, name, cls, args),
        "joint" => joint::class_method(owner, name, cls, args),
        "system" => system::class_method(owner, name, cls, args),
        _ => None,
    },
    function: |path, args| match module(path) {
        "functions" => functions::function(path, args),
        "loads" => loads::function(path, args),
        "inertia" => inertia::function(path, args),
        "models" => models::function(path, args),
        "linearize" => linearize::function(path, args),
        _ => None,
    },
    ..ObjectArea::NONE
};

/// `actuator` for `sympy.physics.mechanics.actuator.LinearSpring`.
fn module(path: &str) -> &str {
    path.split('.').nth(3).unwrap_or_default()
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use crate::error::{ErrorKind, catch};
    use crate::parsing::dispatch;
    use crate::parsing::pyobj::Obj;
    use crate::physics::pyval::{V, args, call, f, v};

    fn new(name: &str, args: Vec<Obj>) -> V {
        call(&format!("sympy.physics.mechanics.{name}"), args, vec![])
    }

    fn fails(kind: ErrorKind, run: impl FnOnce() -> V) {
        match catch(run) {
            Ok(_) => panic!("no {kind:?}"),
            Err(e) => assert_eq!(e.kind, kind, "{}", e.message),
        }
    }

    /// Errors that SymPy's tests do not reach; the classes are SymPy's.
    pub(crate) fn errors() {
        use ErrorKind as E;
        let (a, b) = (new("body.Body", args!["A"]), new("body.Body", args!["B"]));
        fails(E::VectorTypeError, || a.m("kinetic_energy", args![b]));
        fails(E::UnboundLocalError, || a.m("masscenter_vel", args![3]));
        fails(E::TypeError, || a.m("remove_load", args![a.attr("frame")]));

        let body = |name: &str| new("rigidbody.RigidBody", args![name]);
        let joint = new("joint.PinJoint", args!["J", body("p"), body("c")]);
        let set = |o: &V, name: &str, x: Obj| {
            o.set(name, x);
            v(0)
        };
        fails(E::AttributeError, || set(&joint, "name", v(3).0));
        fails(E::AttributeError, || {
            let kwargs = vec![("rot_type", v(3).0)];
            let path = "sympy.physics.mechanics.joint.SphericalJoint";
            call(path, args!["J", body("p"), body("c")], kwargs)
        });

        let s = new("system.System", vec![]);
        fails(E::AttributeError, || set(&s, "x", v(3).0));
        fails(E::TypeError, || s.m("form_eoms", args![3]));
        fails(E::NotImplementedError, || {
            s.m(
                "form_eoms",
                args![dispatch::object("sympy.core.symbol.Symbol", true)],
            )
        });
        fails(E::TypeError, || s.m("validate_system", args![3]));
        fails(E::AttributeError, || s.m("rhs", vec![]));
        fails(E::AttributeError, || s.attr("mass_matrix"));
        fails(E::TypeError, || set(&s, "bodies", Obj::dict(vec![])));
        let force = args![
            call("sympy.physics.vector.point.Point", args!["p"], vec![]),
            a.attr("x")
        ];
        fails(E::TypeError, || {
            set(&s, "loads", new("loads.Force", force).0)
        });
        fails(E::TypeError, || s.m("add_bodies", args![Obj::list(vec![])]));

        fails(E::ValueError, || {
            new("models.multi_mass_spring_damper", args![-1])
        });
        fails(E::TypeError, || {
            new("models.n_link_pendulum_on_cart", args![1.5])
        });
        new("models.multi_mass_spring_damper", args![1]);
    }

    pub(crate) fn symbolic_system_builds_the_combined_matrix() {
        let one = |x: V| f("Matrix", args![vec![x]]).0;
        let kwargs = vec![
            ("speeds", one(f("Symbol", args!["x"]))),
            ("coordinate_derivatives", one(v(3))),
            ("mass_matrix", one(v(2))),
        ];
        let path = "sympy.physics.mechanics.system.SymbolicSystem";
        let s = call(path, args![one(v(1)), one(v(2))], kwargs);
        assert_eq!(
            s.attr("comb_implicit_mat").str(),
            "Matrix([[1, 0], [0, 2]])"
        );
    }
}
