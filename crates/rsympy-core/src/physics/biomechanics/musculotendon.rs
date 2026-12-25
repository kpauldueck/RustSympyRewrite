//! `sympy.physics.biomechanics.musculotendon`: a muscle with its tendon, as
//! an actuator along a pathway.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::generated::ClassId as C;
use crate::numbers::{float_from_str, s};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, py_eq, type_error, type_name};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{getattr, isinstance, setattr};
use crate::parsing::pyobj::Obj;
use crate::physics::py::{self, V};
use crate::physics::vector::functions::{dynamicsymbols, time};

use super::activation::{self, matrix, symbolic_constants, zeros};
use super::curve;

/// The start of the module's paths.
pub(crate) const MODULE: &str = "sympy.physics.biomechanics.musculotendon.";
const FORMULATION: &str = "sympy.physics.biomechanics.musculotendon.MusculotendonFormulation";
pub(crate) const BASE: &str = "sympy.physics.biomechanics.musculotendon.MusculotendonBase";
const DE_GROOTE: &str = "sympy.physics.biomechanics.musculotendon.MusculotendonDeGroote2016";

// ---------------------------------------------------------------------------
// MusculotendonFormulation

/// The members of the `IntEnum`, by value.
const MEMBERS: [&str; 5] = [
    "RIGID_TENDON",
    "FIBER_LENGTH_EXPLICIT",
    "TENDON_FORCE_EXPLICIT",
    "FIBER_LENGTH_IMPLICIT",
    "TENDON_FORCE_IMPLICIT",
];

fn member(value: usize) -> Obj {
    dispatch::object(&format!("{FORMULATION}.{}", MEMBERS[value]), false)
}

/// The value of a member.
pub(crate) fn member_value(o: &Obj) -> Option<usize> {
    let Obj::Entry(e) = o else { return None };
    let name = e.target.strip_prefix(FORMULATION)?.strip_prefix('.')?;
    MEMBERS.iter().position(|m| *m == name)
}

/// `a == b` where one is a member and the other a Python number.
pub(crate) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    let number = |o: &Obj| matches!(o, Obj::Int(_) | Obj::Bool(_) | Obj::Float(_));
    let (v, other) = match (member_value(a), member_value(b)) {
        (Some(x), Some(y)) => return Some(x == y),
        (Some(v), None) => (v, b),
        (None, Some(v)) => (v, a),
        (None, None) => return None,
    };
    number(other).then(|| py_eq(&int(v as i64), other))
}

/// `MusculotendonFormulation(value)`.
fn new_formulation(args: &mut Args) -> Obj {
    let [value] = args.bind(["value"], 1);
    let value = value.expect("required");
    if member_value(&value).is_some() {
        return value;
    }
    (0..MEMBERS.len())
        .find(|i| py_eq(&int(*i as i64), &value))
        .map_or_else(
            || {
                raise(
                    ErrorKind::ValueError,
                    format!("{value:?} is not a valid MusculotendonFormulation"),
                )
            },
            member,
        )
}

// ---------------------------------------------------------------------------
// class methods and values

/// The arguments of `with_defaults` and `__init__` after the first three:
/// the name, the attribute, and the default in `with_defaults`.
const PARAMETERS: [(&str, &str, Option<&str>); 6] = [
    ("tendon_slack_length", "_l_T_slack", None),
    ("peak_isometric_force", "_F_M_max", None),
    ("optimal_fiber_length", "_l_M_opt", None),
    ("maximal_fiber_velocity", "_v_M_max", Some("10.0")),
    ("optimal_pennation_angle", "_alpha_opt", Some("0.0")),
    ("fiber_damping_coefficient", "_beta", Some("0.1")),
];

const REQUIRED: [&str; 3] = ["name", "pathway", "activation_dynamics"];

pub(crate) fn class_method(owner: &str, name: &str, cls: &str, args: &mut Args) -> Option<Obj> {
    match (owner, name) {
        (FORMULATION, "__new__") => Some(new_formulation(args)),
        (BASE, "with_defaults") => {
            let mut kw = vec![(
                "musculotendon_dynamics".to_string(),
                args.take("musculotendon_dynamics")
                    .unwrap_or_else(|| member(0)),
            )];
            for (name, _, default) in PARAMETERS {
                let value = args.take(name).unwrap_or_else(|| {
                    default.map_or(Obj::None, |d| Obj::Expr(float_from_str(d, None, None)))
                });
                kw.push((name.to_string(), value));
            }
            kw.push(("with_defaults".to_string(), Obj::Bool(true)));
            let given = args.bind(REQUIRED, 3).map(|v| v.expect("required"));
            Some(dispatch::call(
                &dispatch::object(cls, true),
                given.to_vec(),
                kw,
            ))
        }
        _ => None,
    }
}

pub(crate) fn class_value(owner: &str, name: &str) -> Option<Obj> {
    match (owner, name) {
        (FORMULATION, _) => MEMBERS.iter().position(|m| *m == name).map(member),
        (DE_GROOTE, "curves") => {
            let curves = [
                C::TendonForceLengthDeGroote2016,
                C::TendonForceLengthInverseDeGroote2016,
                C::FiberForceLengthPassiveDeGroote2016,
                C::FiberForceLengthPassiveInverseDeGroote2016,
                C::FiberForceLengthActiveDeGroote2016,
                C::FiberForceVelocityDeGroote2016,
                C::FiberForceVelocityInverseDeGroote2016,
            ]
            .map(super::class_object);
            let collection = dispatch::object(super::COLLECTION, true);
            Some(dispatch::call(&collection, curves.to_vec(), vec![]))
        }
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// MusculotendonBase

/// `MusculotendonBase.__init__`.
fn init(obj: &Rc<Inst>, args: &mut Args) {
    let dynamics = args
        .take("musculotendon_dynamics")
        .unwrap_or_else(|| member(0));
    let parameters = PARAMETERS.map(|(n, _, _)| args.take(n));
    let with_defaults = args.take("with_defaults").unwrap_or(Obj::Bool(false));
    let [name, pathway, activation_dynamics] = args.bind(REQUIRED, 3).map(|v| v.expect("required"));

    setattr(obj, "name", name);
    // Supply a placeholder force to the super initializer, this will be
    // replaced later
    setattr(obj, "force", Obj::Expr(crate::symbol::symbol("F")));
    setattr(obj, "pathway", pathway);

    if !isinstance(&activation_dynamics, activation::BASE) {
        type_error(format!(
            "Can't set attribute `activation_dynamics` as it must be of type `ActivationBase`, \
             not {}.",
            type_name(&activation_dynamics)
        ));
    }
    obj.set("_activation_dynamics", activation_dynamics.clone());
    obj.set("_child_objects", Obj::tuple(vec![activation_dynamics]));

    let name = py::str(&getattr(obj, "name"));
    for ((_, slot, _), v) in PARAMETERS.iter().zip(parameters) {
        let v = v.filter(|v| !matches!(v, Obj::None)).unwrap_or_else(|| {
            let symbol = format!("{}_{name}", &slot[1..]);
            Obj::Expr(crate::symbol::symbol(&symbol))
        });
        obj.set(slot, v);
    }
    obj.set("_with_defaults", with_defaults);

    let formulation = (0..MEMBERS.len()).find(|i| py_eq(&dynamics, &member(*i)));
    let build = Build { obj, name: &name };
    match formulation {
        Some(0) => build.rigid_tendon(),
        Some(1) => build.fiber_length_explicit(),
        Some(2) => build.tendon_force_explicit(),
        Some(_) => raise(ErrorKind::NotImplementedError, ""),
        None => type_error(format!(
            "Musculotendon dynamics passed to `musculotendon_dynamics` was of type {}, must be \
             MusculotendonFormulation.",
            type_name(&dynamics)
        )),
    }
    obj.set("_musculotendon_dynamics", dynamics);

    // Must override the placeholder value in self._force now that the
    // actual force has been calculated by
    // self._<MUSCULOTENDON FORMULATION>_musculotendon_dynamics
    obj.set("_force", build.get("_F_T").neg().0);
}

/// What the three `_..._musculotendon_dynamics` methods work with.
struct Build<'a> {
    obj: &'a Rc<Inst>,
    name: &'a str,
}

fn call1(name: &str, x: &V) -> V {
    V(py::call_global(name, vec![x.0.clone()]))
}

impl Build<'_> {
    fn get(&self, name: &str) -> V {
        V(self.obj.attr(name))
    }

    fn set(&self, name: &str, v: V) -> V {
        self.obj.set(name, v.0.clone());
        v
    }

    fn with_defaults(&self) -> bool {
        self.obj.attr("_with_defaults").truthy()
    }

    /// `symbols(f'c_0:{n}_{curve}_{self.name}')`, for the curve's constants;
    /// none with the defaults.
    fn constants(&self, n: usize, curve: &str) -> Vec<Obj> {
        if self.with_defaults() {
            return vec![];
        }
        let names = format!("c_0:{n}_{curve}_{}", self.name);
        dispatch::iterate(&py::call_global("symbols", vec![Obj::str(&names)]))
    }

    /// `self.curves.<field>.with_defaults(x)`, or the curve of `x` and these
    /// constants.
    fn curve(&self, field: &str, x: &V, constants: &[Obj]) -> V {
        debug_assert!(curve::FIELDS.contains(&field));
        let curve = dispatch::attribute(&getattr(self.obj, "curves"), field);
        V(if self.with_defaults() {
            py::method(&curve, "with_defaults", [&x.0])
        } else {
            let args = [x.0.clone()].iter().chain(constants).cloned().collect();
            dispatch::call(&curve, args, vec![])
        })
    }

    /// `self._l_MT` and `self._v_MT`.
    fn pathway(&self) -> (V, V) {
        let pathway = getattr(self.obj, "pathway");
        let get = |n: &str| V(dispatch::attribute(&pathway, n));
        let l_mt = self.set("_l_MT", get("length"));
        (l_mt, self.set("_v_MT", get("extension_velocity")))
    }

    /// `(self._l_M_opt*sin(self._alpha_opt))**2`.
    fn width_squared(&self) -> V {
        (self.get("_l_M_opt") * call1("sin", &self.get("_alpha_opt"))).squared()
    }

    fn activation(&self) -> V {
        V(getattr(self.obj, "a"))
    }

    /// Sets the state variables and equations and the curves' constants.
    fn finish(&self, state: Vec<Obj>, equations: Vec<Obj>, constants: [Vec<Obj>; 4]) {
        let column = |items: Vec<Obj>| {
            if items.is_empty() {
                zeros(0, 1)
            } else {
                matrix(items)
            }
        };
        self.obj.set("_state_vars", column(state));
        self.obj.set("_input_vars", zeros(0, 1));
        self.obj.set("_state_eqns", column(equations));
        let constants = if self.with_defaults() {
            zeros(0, 1)
        } else {
            matrix(constants.concat())
        };
        self.obj.set("_curve_constants", constants);
    }

    /// `_rigid_tendon_musculotendon_dynamics`.
    fn rigid_tendon(&self) {
        let (l_mt, v_mt) = self.pathway();
        let l_t = self.set("_l_T", self.get("_l_T_slack"));
        let l_t_tilde = self.set("_l_T_tilde", V(Obj::Expr(s::one())));
        let below = (&l_mt - &l_t).squared() + self.width_squared();
        let l_m = self.set("_l_M", call1("sqrt", &below));
        let l_m_tilde = self.set("_l_M_tilde", &l_m / self.get("_l_M_opt"));
        let v_m = v_mt * (&l_mt - self.get("_l_T_slack")) / &l_m;
        let v_m = self.set("_v_M", v_m);
        let v_m_tilde = self.set("_v_M_tilde", v_m / self.get("_v_M_max"));

        let fl_t = self.constants(4, "fl_T");
        self.set(
            "_fl_T",
            self.curve("tendon_force_length", &l_t_tilde, &fl_t),
        );
        let pas = self.constants(2, "fl_M_pas");
        let fl_m_pas = self.set(
            "_fl_M_pas",
            self.curve("fiber_force_length_passive", &l_m_tilde, &pas),
        );
        let act = self.constants(12, "fl_M_act");
        let fl_m_act = self.set(
            "_fl_M_act",
            self.curve("fiber_force_length_active", &l_m_tilde, &act),
        );
        let fv = self.constants(4, "fv_M");
        let fv_m = self.set("_fv_M", self.curve("fiber_force_velocity", &v_m_tilde, &fv));

        let f_m_tilde =
            self.activation() * fl_m_act * fv_m + fl_m_pas + self.get("_beta") * &v_m_tilde;
        let f_m_tilde = self.set("_F_M_tilde", f_m_tilde);
        self.set("_F_T_tilde", f_m_tilde.clone());
        let f_m = self.set("_F_M", f_m_tilde * self.get("_F_M_max"));
        let cos_alpha = self.set("_cos_alpha", call1("cos", &self.get("_alpha_opt")));
        self.set("_F_T", f_m * cos_alpha);

        // Containers
        self.finish(vec![], vec![], [fl_t, pas, act, fv]);
    }

    /// `_fiber_length_explicit_musculotendon_dynamics`.
    fn fiber_length_explicit(&self) {
        let l_m_tilde = V(dynamicsymbols(&format!("l_M_tilde_{}", self.name)));
        let l_m_tilde = self.set("_l_M_tilde", l_m_tilde);
        let (l_mt, _) = self.pathway();
        let l_m = self.set("_l_M", &l_m_tilde * self.get("_l_M_opt"));
        let below = l_m.squared() - self.width_squared();
        let l_t = self.set("_l_T", &l_mt - call1("sqrt", &below));
        let l_t_tilde = self.set("_l_T_tilde", &l_t / self.get("_l_T_slack"));
        let cos_alpha = self.set("_cos_alpha", (&l_mt - &l_t) / &l_m);

        let fl_t = self.constants(4, "fl_T");
        let fl_t_value = self.set(
            "_fl_T",
            self.curve("tendon_force_length", &l_t_tilde, &fl_t),
        );
        let (pas, act) = (
            self.constants(2, "fl_M_pas"),
            self.constants(12, "fl_M_act"),
        );
        self.fiber_curves(&l_m_tilde, &pas, &act);

        let f_t_tilde = self.set("_F_T_tilde", fl_t_value);
        let f_t = self.set("_F_T", f_t_tilde * self.get("_F_M_max"));
        self.fiber_force(&f_t, &cos_alpha);
        let fv_m = self.get("_fv_M");
        let fv = self.constants(4, "fv_M");
        let v_m_tilde = self.set(
            "_v_M_tilde",
            self.curve("fiber_force_velocity_inverse", &fv_m, &fv),
        );
        let rate = self.get("_v_M_max") / self.get("_l_M_opt") * v_m_tilde;
        let rate = self.set("_dl_M_tilde_dt", rate);

        self.finish(vec![l_m_tilde.0], vec![rate.0], [fl_t, pas, act, fv]);
    }

    /// Sets `self._fl_M_pas` and `self._fl_M_act`.
    fn fiber_curves(&self, l_m_tilde: &V, pas: &[Obj], act: &[Obj]) {
        self.set(
            "_fl_M_pas",
            self.curve("fiber_force_length_passive", l_m_tilde, pas),
        );
        self.set(
            "_fl_M_act",
            self.curve("fiber_force_length_active", l_m_tilde, act),
        );
    }

    /// Sets `self._F_M`, `self._F_M_tilde` and `self._fv_M`.
    fn fiber_force(&self, f_t: &V, cos_alpha: &V) {
        let f_m = self.set("_F_M", f_t / cos_alpha);
        let f_m_tilde = self.set("_F_M_tilde", f_m / self.get("_F_M_max"));
        let fv_m =
            (f_m_tilde - self.get("_fl_M_pas")) / (self.activation() * self.get("_fl_M_act"));
        self.set("_fv_M", fv_m);
    }

    /// `_tendon_force_explicit_musculotendon_dynamics`.
    fn tendon_force_explicit(&self) {
        let f_t_tilde = V(dynamicsymbols(&format!("F_T_tilde_{}", self.name)));
        let f_t_tilde = self.set("_F_T_tilde", f_t_tilde);
        let (l_mt, v_mt) = self.pathway();
        self.set("_fl_T", f_t_tilde.clone());
        let fl_t = self.constants(4, "fl_T");
        let inverse = self.curve("tendon_force_length_inverse", &f_t_tilde, &fl_t);
        let inverse = self.set("_fl_T_inv", inverse);
        let l_t_tilde = self.set("_l_T_tilde", inverse);
        let l_t = self.set("_l_T", &l_t_tilde * self.get("_l_T_slack"));
        let below = (&l_mt - &l_t).squared() + self.width_squared();
        let l_m = self.set("_l_M", call1("sqrt", &below));
        let l_m_tilde = self.set("_l_M_tilde", &l_m / self.get("_l_M_opt"));
        let (pas, act) = (
            self.constants(2, "fl_M_pas"),
            self.constants(12, "fl_M_act"),
        );
        self.fiber_curves(&l_m_tilde, &pas, &act);
        let cos_alpha = self.set("_cos_alpha", (&l_mt - &l_t) / &l_m);
        let f_t = self.set("_F_T", &f_t_tilde * self.get("_F_M_max"));
        self.fiber_force(&f_t, &cos_alpha);
        let fv_m = self.get("_fv_M");
        let fv = self.constants(4, "fv_M");
        let inverse = self.curve("fiber_force_velocity_inverse", &fv_m, &fv);
        let inverse = self.set("_fv_M_inv", inverse);
        let v_m_tilde = self.set("_v_M_tilde", inverse);
        let v_m = self.set("_v_M", v_m_tilde * self.get("_v_M_max"));
        let v_t = self.set("_v_T", v_mt - v_m / &cos_alpha);
        let v_t_tilde = self.set("_v_T_tilde", v_t / self.get("_l_T_slack"));
        let fl_t_value = self.set(
            "_fl_T",
            self.curve("tendon_force_length", &l_t_tilde, &fl_t),
        );
        let diff = |v: &V| py::method(&v.0, "diff", [&time()]);
        let pairs = Obj::dict(vec![(diff(&l_t_tilde), v_t_tilde.0)]);
        let rate = V(py::method(&diff(&fl_t_value), "subs", [&pairs]));
        let rate = self.set("_dF_T_tilde_dt", rate);

        self.finish(vec![f_t_tilde.0], vec![rate.0], [fl_t, pas, act, fv]);
    }
}

/// `Matrix.vstack(*parts)`.
fn vstack(parts: Vec<Obj>) -> Obj {
    let class = dispatch::object("sympy.matrices.dense.MutableDenseMatrix", true);
    dispatch::method(&class, "vstack", parts, vec![])
}

/// `[own, *(child.<name> for child in self._child_objects)]`.
fn with_children(own: Obj, obj: &Rc<Inst>, name: &str) -> Vec<Obj> {
    let children = dispatch::iterate(&obj.attr("_child_objects"));
    let rest = children.iter().map(|c| dispatch::attribute(c, name));
    [own].into_iter().chain(rest).collect()
}

/// `self.rhs()`.
fn rhs(obj: &Rc<Inst>) -> Obj {
    let children = dispatch::iterate(&obj.attr("_child_objects"));
    let children = children.iter().map(|c| py::method(c, "rhs", []));
    // (`is` and `in` a tuple of members: a plain int is equal to one but
    // is not one)
    let dynamics = getattr(obj, "musculotendon_dynamics");
    let explicit = [1, 2].iter().any(|i| py_eq(&dynamics, &member(*i)));
    if member_value(&dynamics) == Some(0) {
        vstack(children.collect())
    } else if explicit {
        vstack(
            [obj.attr("_state_eqns")]
                .into_iter()
                .chain(children)
                .collect(),
        )
    } else {
        py::method(&getattr(obj, "M"), "solve", [&getattr(obj, "F")])
    }
}

/// The methods of `MusculotendonBase`.
pub(crate) fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if owner != BASE {
        return None;
    }
    Some(match name {
        "__init__" => {
            init(obj, args);
            Obj::None
        }
        "rhs" => {
            args.bind::<0>([], 0);
            rhs(obj)
        }
        "__str__" => Obj::str(&py::str(&getattr(obj, "force"))),
        "__repr__" => {
            let show = |n: &str| py::repr(&getattr(obj, n));
            let dynamics = getattr(obj, "musculotendon_dynamics");
            // MusculotendonFormulation.__str__ is the value's
            let dynamics = match member_value(&dynamics) {
                Some(v) => v.to_string(),
                None => py::str(&dynamics),
            };
            let parameters: Vec<String> = PARAMETERS
                .iter()
                .map(|(n, slot, _)| format!("{n}={}", show(slot)))
                .collect();
            Obj::str(&format!(
                "{}({}, pathway={}, activation_dynamics={}, musculotendon_dynamics={dynamics}, {})",
                obj.class.name(),
                show("name"),
                show("pathway"),
                show("activation_dynamics"),
                parameters.join(", ")
            ))
        }
        _ => return None,
    })
}

/// The properties of `MusculotendonBase`.
pub(crate) fn property(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    if owner != BASE {
        return None;
    }
    for (n, slot, _) in PARAMETERS {
        if name == n || name == &slot[1..] {
            return Some(obj.attr(slot));
        }
    }
    let activation = |n: &str| dispatch::attribute(&obj.attr("_activation_dynamics"), n);
    Some(match name {
        "activation_dynamics" => obj.attr("_activation_dynamics"),
        "excitation" | "e" => activation("_e"),
        "activation" | "a" => activation("_a"),
        "musculotendon_dynamics" => obj.attr("_musculotendon_dynamics"),
        "state_vars" | "x" => vstack(with_children(obj.attr("_state_vars"), obj, "state_vars")),
        "input_vars" | "r" => vstack(with_children(obj.attr("_input_vars"), obj, "input_vars")),
        "constants" | "p" => {
            let own = PARAMETERS.map(|(_, slot, _)| obj.attr(slot)).to_vec();
            let mut parts = with_children(symbolic_constants(own), obj, "constants");
            parts.push(obj.attr("_curve_constants"));
            vstack(parts)
        }
        "M" => {
            let n = dispatch::call(
                &dispatch::object("builtins.len", false),
                vec![obj.attr("_state_vars")],
                vec![],
            );
            let eye = dispatch::object("sympy.matrices.dense.eye", false);
            let eye = dispatch::call(&eye, vec![n], vec![]);
            let diag = dispatch::object("sympy.matrices.dense.diag", false);
            dispatch::call(&diag, with_children(eye, obj, "M"), vec![])
        }
        "F" => vstack(with_children(obj.attr("_state_eqns"), obj, "F")),
        _ => return None,
    })
}
