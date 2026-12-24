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
