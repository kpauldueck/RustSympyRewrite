//! `sympy.physics.mechanics.system`: `System`, which collects the bodies,
//! joints and loads of a model, and `SymbolicSystem`, which holds equations
//! of motion.

use std::rc::Rc;

use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, check_hashable, new_set, py_eq, type_error, type_name};
use crate::parsing::instance::{Inst, ObjClass, class_row};
use crate::parsing::protocol::{getattr, isinstance};
use crate::parsing::pyobj::Obj;
use crate::parsing::utilities::iterable;
use crate::physics::mechanics::functions::{find_dynamicsymbols, validate_coordinates};
use crate::physics::mechanics::joint::{JOINT, empty_column, given};
use crate::physics::mechanics::loads::{BODY, FRAME, POINT, parse_load};
use crate::physics::mechanics::particle::PARTICLE;
use crate::physics::pyval::{V, args, call, f, tup, v};
use crate::physics::vector::functions::time;

const SYSTEM: &str = "sympy.physics.mechanics.system.System";
const SYMBOLIC: &str = "sympy.physics.mechanics.system.SymbolicSystem";
const ACTUATOR: &str = "sympy.physics.mechanics.actuator.ActuatorBase";
pub(crate) const KANE: &str = "sympy.physics.mechanics.kane.KanesMethod";
pub(crate) const LAGRANGE: &str = "sympy.physics.mechanics.lagrange.LagrangesMethod";

/// `issubclass(cls, path)`.
pub(crate) fn issubclass(cls: &Obj, path: &str) -> bool {
    match cls {
        Obj::Entry(e) if class_row(e.target).is_some() => {
            ObjClass::of_path(e.target).mro().any(|p| p == path)
        }
        Obj::MadeClass(c) => ObjClass::Made(c.clone()).mro().any(|p| p == path),
        o if o.is_type() => false,
        _ => type_error("issubclass() arg 1 must be a class"),
    }
}

/// `self[:]`.
fn all(o: &V) -> V {
    o.at(Obj::Slice(Rc::new((Obj::None, Obj::None, Obj::None))))
}

/// `self[:]` of a matrix or list, as the items.
fn entries(o: &V) -> Vec<Obj> {
    objects(all(o).items())
}

fn objects(items: Vec<V>) -> Vec<Obj> {
    items.into_iter().map(|x| x.0).collect()
}

fn has(items: &[Obj], x: &Obj) -> bool {
    items.iter().any(|i| py_eq(i, x))
}

/// The items without repetitions, as in an `OrderedSet` or a `set`.
fn distinct(items: impl IntoIterator<Item = Obj>) -> Vec<Obj> {
    let mut out: Vec<Obj> = vec![];
    for x in items {
        check_hashable(&x);
        if !has(&out, &x) {
            out.push(x);
        }
    }
    out
}

/// `items.difference(others)`.
fn difference(items: Vec<Obj>, others: &[Obj]) -> Vec<Obj> {
    items.into_iter().filter(|x| !has(others, x)).collect()
}

/// `ImmutableMatrix(1, len(items), items).T`.
fn column(items: Vec<Obj>) -> V {
    f("ImmutableMatrix", args![1, items.len() as i64, items]).attr("T")
}

/// `System._objects_to_list(lst)`.
fn objects_to_list(lst: &Obj) -> Vec<Obj> {
    if !iterable(lst) {
        return vec![lst.clone()]; // Only one object
    }
    // converts Matrix and tuple to flattened list
    entries(&v(lst))
}

/// `System._check_objects(objects, obj_lst, expected_type, obj_name,
/// type_name)`.
fn check_objects(
    objects: &[Obj],
    obj_lst: &[Obj],
    expected: impl Fn(&Obj) -> bool,
    obj_name: &str,
    type_name: &str,
) {
    objects.iter().chain(obj_lst).for_each(check_hashable);
    if !objects.iter().all(expected) {
        type_error(format!("{obj_name} are not {type_name}."));
    }
    let twice = |(i, o): (usize, &Obj)| has(obj_lst, o) || has(&objects[..i], o);
    if objects.iter().enumerate().any(twice) {
        raise(
            ErrorKind::ValueError,
            format!("{obj_name} have already been added to the system."),
        );
    }
}

/// [`check_objects`] for objects of one class.
fn check_instances(objects: &[Obj], obj_lst: &[Obj], class: &str, obj_name: &str, name: &str) {
    check_objects(objects, obj_lst, |o| isinstance(o, class), obj_name, name);
}

/// `System._parse_expressions(new_expressions, old_expressions, name,
/// check_negatives)`.
fn parse_expressions(new: Vec<Obj>, old: Vec<Obj>, name: &str, check_negatives: bool) -> V {
    let mut check = old.clone();
    if check_negatives {
        check.extend(old.iter().map(|e| (-v(e)).0));
    }
    let basic = |o: &Obj| matches!(o, Obj::Expr(_));
    check_objects(&new, &check, basic, name, "expressions");
    if new.iter().any(|e| v(e) == 0) {
        raise(
            ErrorKind::ValueError,
            format!("Parsed {name} are zero."),
        );
    }
    column([old, new].concat())
}

/// A kind of coordinates: the arguments of `_validate_coordinates`.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Coordinates,
    Speeds,
    Auxiliary,
}

/// The dynamicsymbols that were given count as independent, or not.
enum Independent {
    All(bool),
    Each(Vec<bool>),
}

impl Independent {
    fn of(o: Option<Obj>) -> Independent {
        match o {
            None => Independent::All(true),
            Some(o) if iterable(&o) => {
                Independent::Each(v(o).items().iter().map(V::truthy).collect())
            }
            Some(o) => Independent::All(o.truthy()),
        }
    }
}

/// A `System`.
struct System<'a>(&'a Rc<Inst>);

impl System<'_> {
    /// `self.name`, through the properties.
    fn get(&self, name: &str) -> V {
        V(getattr(self.0, name))
    }

    fn set(&self, name: &str, value: V) {
        self.0.set(name, value.0);
    }

    /// `self.name` as the items of a list, tuple or column.
    fn list(&self, name: &str) -> Vec<Obj> {
        objects(self.get(name).items())
    }

    fn extend(&self, name: &str, new: Vec<Obj>) {
        let old = self.0.attr(name);
        old.as_list().borrow_mut().extend(new);
    }

    /// `System.__init__`.
    fn init(&self, frame: Option<Obj>, fixed_point: Option<Obj>) {
        let frame = given(frame)
            .map_or_else(|| call(FRAME, args!["inertial_frame"], vec![]), V);
        if !frame.is_a(FRAME) {
            type_error("Frame must be an instance of ReferenceFrame.");
        }
        self.set("_frame", frame.clone());
        let fixed_point = given(fixed_point)
            .map_or_else(|| call(POINT, args!["inertial_point"], vec![]), V);
        if !fixed_point.is_a(POINT) {
            type_error("Fixed point must be an instance of Point.");
        }
        self.set("_fixed_point", fixed_point.clone());
        fixed_point.m("set_vel", args![frame, 0]);
        for name in [
            "_q_ind",
            "_q_dep",
            "_u_ind",
            "_u_dep",
            "_u_aux",
            "_kdes",
            "_hol_coneqs",
            "_nonhol_coneqs",
        ] {
            self.set(name, empty_column("ImmutableMatrix"));
        }
        self.set("_vel_constrs", V(Obj::None));
        for name in ["_bodies", "_joints", "_loads", "_actuators"] {
            self.set(name, V(Obj::list(vec![])));
        }
        self.set("_eom_method", V(Obj::None));
    }

    /// `System._parse_coordinates(new_coords, independent, old_coords_ind,
    /// old_coords_dep, coord_type)`.
    fn parse_coordinates(
        &self,
        new_coords: Vec<Obj>,
        independent: &Independent,
        mut ind: Vec<Obj>,
        mut dep: Vec<Obj>,
        kind: Kind,
    ) -> (V, V) {
        for (i, coord) in new_coords.into_iter().enumerate() {
            let indep = match independent {
                Independent::All(b) => *b,
                Independent::Each(each) => match each.get(i) {
                    Some(b) => *b,
                    None => break,
                },
            };
            if indep {
                ind.push(coord);
            } else {
                dep.push(coord);
            }
        }
        // Check types and duplicates
        let current = |k: Kind, names: &[&str]| {
            if k == kind {
                return [&ind[..], &dep[..]].concat();
            }
            names.iter().flat_map(|n| self.list(n)).collect()
        };
        validate_coordinates(
            &current(Kind::Coordinates, &["q_ind", "q_dep"]),
            &current(Kind::Speeds, &["u_ind", "u_dep"]),
            true,
            true,
            &current(Kind::Auxiliary, &["_u_aux"]),
        );
        (column(ind), column(dep))
    }

    /// `self._q_ind, self._q_dep = ...` or the same for the speeds.
    fn set_coordinates(
        &self,
        new: Vec<Obj>,
        independent: &Independent,
        old: [Vec<Obj>; 2],
        kind: Kind,
    ) {
        let [ind, dep] = old;
        let (ind, dep) = self.parse_coordinates(new, independent, ind, dep, kind);
        let (ind_slot, dep_slot) = match kind {
            Kind::Coordinates => ("_q_ind", "_q_dep"),
            Kind::Speeds => ("_u_ind", "_u_dep"),
            Kind::Auxiliary => return self.set("_u_aux", ind),
        };
        self.set(ind_slot, ind);
        self.set(dep_slot, dep);
    }

    fn add_coordinates(&self, new: Vec<Obj>, independent: &Independent) {
        let old = [self.list("q_ind"), self.list("q_dep")];
        self.set_coordinates(new, independent, old, Kind::Coordinates);
    }

    fn add_speeds(&self, new: Vec<Obj>, independent: &Independent) {
        let old = [self.list("u_ind"), self.list("u_dep")];
        self.set_coordinates(new, independent, old, Kind::Speeds);
    }

    /// `add_kdes` and the like.
    fn add_expressions(&self, slot: &str, new: Vec<Obj>, name: &str) {
        self.set(slot, parse_expressions(new, self.list(slot), name, true));
    }

    fn add_kdes(&self, new: Vec<Obj>) {
        self.add_expressions("_kdes", new, "kinematic differential equations");
    }

    fn add_bodies(&self, bodies: Vec<Obj>) {
        check_instances(&bodies, &self.list("bodies"), BODY, "Bodies", "bodies");
        self.extend("_bodies", bodies);
    }

    /// `System.add_joints(*joints)`.
    fn add_joints(&self, joints: Vec<Obj>) {
        check_instances(&joints, &self.list("joints"), JOINT, "Joints", "joints");
        self.extend("_joints", joints.clone());
        let all_of = |name: &str| {
            distinct(
                joints
                    .iter()
                    .flat_map(|j| objects(v(j).attr(name).items())),
            )
        };
        let coordinates = all_of("coordinates");
        let speeds = all_of("speeds");
        let kdes = all_of("kdes");
        let bodies = distinct(
            joints
                .iter()
                .flat_map(|j| [v(j).attr("parent").0, v(j).attr("child").0]),
        );
        let coordinates = difference(coordinates, &self.list("q"));
        let speeds = difference(speeds, &self.list("u"));
        let kdes = difference(kdes, &self.signed_kdes());
        let bodies = difference(bodies, &self.list("bodies"));
        self.add_coordinates(coordinates, &Independent::All(true));
        self.add_speeds(speeds, &Independent::All(true));
        self.add_kdes(kdes.into_iter().filter(|kde| v(kde) != 0).collect());
        self.add_bodies(bodies);
    }

    /// `self.kdes[:] + (-self.kdes)[:]`.
    fn signed_kdes(&self) -> Vec<Obj> {
        let kdes = self.get("kdes");
        [entries(&kdes), entries(&-&kdes)].concat()
    }

    /// `System.form_eoms(eom_method=KanesMethod, **kwargs)`.
    fn form_eoms(&self, args: &mut Args) -> Obj {
        if args.pos.len() > 1 {
            type_error("form_eoms() takes from 1 to 2 positional arguments");
        }
        let method = args.take("eom_method").or(args.pos.pop());
        let method = method.unwrap_or_else(|| dispatch::object(KANE, true));
        let user = std::mem::take(&mut args.kw);
        // KanesMethod does not accept empty iterables
        let mut loads = self.list("loads");
        for act in self.list("actuators") {
            loads.extend(objects(v(act).m("to_loads", vec![]).items()));
        }
        let loads = if loads.is_empty() {
            V(Obj::None)
        } else {
            tup(loads)
        };
        let check = |disallowed: &[&str]| {
            if let Some((k, _)) = user.iter().find(|(k, _)| disallowed.contains(&k.as_str())) {
                raise(
                    ErrorKind::ValueError,
                    format!(
                        "The following keyword arguments are not allowed to be overwritten in \
                         {}: {{'{k}'}}.",
                        type_name(&method)
                    ),
                );
            }
        };
        let mut kwargs: Vec<(&str, V)>;
        if issubclass(&method, KANE) {
            check(&[
                "frame",
                "q_ind",
                "u_ind",
                "kd_eqs",
                "q_dependent",
                "u_dependent",
                "u_auxiliary",
                "configuration_constraints",
                "velocity_constraints",
                "forcelist",
                "bodies",
            ]);
            kwargs = vec![
                ("frame", self.get("frame")),
                ("q_ind", self.get("q_ind")),
                ("u_ind", self.get("u_ind")),
                ("kd_eqs", self.get("kdes")),
                ("q_dependent", self.get("q_dep")),
                ("u_dependent", self.get("u_dep")),
                (
                    "configuration_constraints",
                    self.get("holonomic_constraints"),
                ),
                ("velocity_constraints", self.get("velocity_constraints")),
                ("u_auxiliary", self.get("u_aux")),
                ("forcelist", loads),
                ("bodies", self.get("bodies")),
            ];
            if !user.iter().any(|(k, _)| k == "explicit_kinematics") {
                kwargs.push(("explicit_kinematics", v(false)));
            }
        } else if issubclass(&method, LAGRANGE) {
            check(&[
                "frame",
                "qs",
                "forcelist",
                "bodies",
                "hol_coneqs",
                "nonhol_coneqs",
                "Lagrangian",
            ]);
            // (`Lagrangian` cannot be among the user's)
            let mut lagrangian = vec![self.get("frame").0];
            lagrangian.extend(self.list("bodies"));
            kwargs = vec![
                ("frame", self.get("frame")),
                ("qs", self.get("q")),
                ("forcelist", loads),
                ("bodies", self.get("bodies")),
                ("hol_coneqs", self.get("holonomic_constraints")),
                ("nonhol_coneqs", self.get("nonholonomic_constraints")),
                (
                    "Lagrangian",
                    call(
                        "sympy.physics.mechanics.functions.Lagrangian",
                        lagrangian,
                        vec![],
                    ),
                ),
            ];
        } else {
            raise(
                ErrorKind::NotImplementedError,
                format!("{} has not been implemented.", type_name(&method)),
            );
        }
        let ours = kwargs.into_iter().map(|(k, x)| (k.to_string(), x.0));
        let kwargs = ours.chain(user).collect();
        self.set("_eom_method", V(dispatch::call(&method, vec![], kwargs)));
        self.get("eom_method").m("_form_eoms", vec![]).0
    }

    /// `System.validate_system(eom_method=KanesMethod,
    /// check_duplicates=False)`: a `ValueError` if anything does not fit.
    fn validate(&self, method: &Obj, check_duplicates: bool) {
        let rows = |name: &str| self.get(name).attr("shape").at(0);
        let set = |name: &str| distinct(self.list(name));
        let of_joints = |name: &str| -> Vec<Obj> {
            self.list("joints")
                .iter()
                .flat_map(|j| objects(v(j).attr(name).items()))
                .collect()
        };
        let n_hc = rows("holonomic_constraints");
        let n_vc = rows("velocity_constraints");
        let (n_q_dep, n_u_dep) = (rows("q_dep"), rows("u_dep"));
        let (q_set, u_set) = (set("q"), set("u"));
        let (n_q, n_u) = (q_set.len(), u_set.len());
        let mut msgs: Vec<&str> = vec![];
        // Check number of holonomic constraints
        if n_q_dep != n_hc {
            msgs.push(
                "The number of dependent generalized coordinates should be equal to the number \
                 of holonomic constraints.",
            );
        }
        // Check if all joint coordinates and speeds are present
        if !difference(of_joints("coordinates"), &q_set).is_empty() {
            msgs.push("Generalized coordinates used in joints are not added to the system.");
        }
        // Method dependent checks
        if issubclass(method, KANE) {
            let n_kdes = self.get("kdes").len();
            if !difference(of_joints("speeds"), &u_set).is_empty() {
                msgs.push("Generalized speeds used in joints are not added to the system.");
            }
            if !difference(of_joints("kdes"), &self.signed_kdes()).is_empty() {
                msgs.push(
                    "Kinematic differential equations used in joints are not added to the system.",
                );
            }
            if n_u_dep != n_vc {
                msgs.push(
                    "The number of dependent generalized speeds should be equal to the number \
                     of velocity constraints.",
                );
            }
            if n_q > n_u {
                msgs.push(
                    "The number of generalized coordinates should be less than or equal to the \
                     number of generalized speeds.",
                );
            }
            if n_u != n_kdes {
                msgs.push(
                    "The number of generalized speeds should be equal to the number of \
                     kinematic differential equations.",
                );
            }
        } else if issubclass(method, LAGRANGE) {
            let qdots = objects(self.get("q").m("diff", args![time()]).items());
            let speeds = [self.list("u"), of_joints("speeds")].concat();
            if !difference(speeds, &qdots).is_empty() {
                msgs.push("Generalized speeds are not supported by this method.");
            }
            if self.get("u_aux").len() > 0 {
                msgs.push("This method does not support auxiliary speeds.");
            }
        } else {
            raise(
                ErrorKind::NotImplementedError,
                format!("{} has not been implemented.", type_name(method)),
            );
        }
        if check_duplicates {
            // Should be redundant
            for name in ["q", "u", "u_aux", "bodies", "joints"] {
                let list = self.list(name);
                if distinct(list.clone()).len() != list.len() {
                    msgs.push("There are duplicates in the system.");
                }
            }
        }
        if !msgs.is_empty() {
            raise(ErrorKind::ValueError, msgs.join("\n"));
        }
    }
}

fn no_keywords(args: &mut Args) -> Vec<Obj> {
    args.no_more_keywords();
    std::mem::take(&mut args.pos)
}

fn system_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let system = System(obj);
    if name.starts_with("add_") || name == "apply_uniform_gravity" {
        // `_reset_eom_method`
        obj.set("_eom_method", Obj::None);
    }
    match name {
        "__init__" => {
            let [frame, fixed_point] = args.bind(["frame", "fixed_point"], 0);
            system.init(frame, fixed_point);
        }
        "add_coordinates" | "add_speeds" => {
            let independent = Independent::of(args.take("independent"));
            let new = no_keywords(args);
            if name == "add_speeds" {
                system.add_speeds(new, &independent);
            } else {
                system.add_coordinates(new, &independent);
            }
        }
        "add_auxiliary_speeds" => {
            let old = [system.list("_u_aux"), vec![]];
            let new = no_keywords(args);
            system.set_coordinates(new, &Independent::All(true), old, Kind::Auxiliary);
        }
        "add_kdes" => system.add_kdes(no_keywords(args)),
        "add_holonomic_constraints" => {
            system.add_expressions("_hol_coneqs", no_keywords(args), "holonomic constraints");
        }
        "add_nonholonomic_constraints" => system.add_expressions(
            "_nonhol_coneqs",
            no_keywords(args),
            "nonholonomic constraints",
        ),
        "add_bodies" => system.add_bodies(no_keywords(args)),
        "add_loads" => {
            let loads = no_keywords(args).iter().map(parse_load).collect();
            system.extend("_loads", loads);
        }
        "apply_uniform_gravity" => {
            let [acceleration] = args.bind(["acceleration"], 1);
            let mut all = vec![acceleration?];
            all.extend(system.list("bodies"));
            let loads = call("sympy.physics.mechanics.loads.gravity", all, vec![]);
            let loads = loads.items().iter().map(|l| parse_load(&l.0)).collect();
            system.extend("_loads", loads);
        }
        "add_actuators" => {
            let new = no_keywords(args);
            let old = system.list("actuators");
            check_instances(&new, &old, ACTUATOR, "Actuators", "actuators");
            system.extend("_actuators", new);
        }
        "add_joints" => system.add_joints(no_keywords(args)),
        "get_body" | "get_joint" => {
            let [wanted] = args.bind(["name"], 1);
            let wanted = V(wanted?);
            let slot = if name == "get_body" {
                "_bodies"
            } else {
                "_joints"
            };
            let found = system.list(slot);
            let found = found.into_iter().find(|b| v(b).attr("name") == wanted);
            return Some(found.unwrap_or(Obj::None));
        }
        "form_eoms" | "_form_eoms" => return Some(system.form_eoms(args)),
        "rhs" => {
            let [inv] = args.bind(["inv_method"], 0);
            let kwargs = vec![("inv_method", inv.unwrap_or(Obj::None))];
            return Some(system.get("eom_method").mk("rhs", vec![], kwargs).0);
        }
        "validate_system" => {
            let [method, twice] = args.bind(["eom_method", "check_duplicates"], 0);
            let method = method.unwrap_or_else(|| dispatch::object(KANE, true));
            system.validate(&method, twice.is_some_and(|t| t.truthy()));
        }
        "_parse_coordinates" => {
            let [new, independent, ind, dep, kind] = args.bind(
                [
                    "new_coords",
                    "independent",
                    "old_coords_ind",
                    "old_coords_dep",
                    "coord_type",
                ],
                4,
            );
            let kind = match kind {
                None => Kind::Coordinates,
                Some(Obj::Str(s)) => match &*s {
                    "coordinates" => Kind::Coordinates,
                    "speeds" => Kind::Speeds,
                    "u_auxiliary" => Kind::Auxiliary,
                    _ => type_error("_validate_coordinates() got an unexpected keyword argument"),
                },
                Some(_) => type_error("keywords must be strings"),
            };
            let (ind, dep) = system.parse_coordinates(
                objects(V(new?).items()),
                &Independent::of(independent),
                entries(&V(ind?)),
                entries(&V(dep?)),
                kind,
            );
            return Some(tup(vec![ind.0, dep.0]).0);
        }
        _ => return None,
    }
    Some(Obj::None)
}

pub(crate) fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    match owner {
        SYSTEM => system_method(name, obj, args),
        SYMBOLIC => symbolic_method(name, obj, args),
        _ => None,
    }
}

pub(crate) fn property(owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    if owner == SYMBOLIC {
        return symbolic_property(name, obj);
    }
    let system = System(obj);
    let slot = match name {
        "x" | "y" | "z" => return Some(v(obj.attr("_frame")).attr(name).0),
        "bodies" | "joints" | "loads" | "actuators" => {
            return Some(Obj::tuple(system.list(&format!("_{name}"))));
        }
        "q" | "u" => {
            let dep = system.get(&format!("_{name}_dep"));
            let ind = system.get(&format!("_{name}_ind"));
            return Some(ind.m("col_join", args![dep]).0);
        }
        "velocity_constraints" => {
            let given = obj.attr("_vel_constrs");
            if !matches!(given, Obj::None) {
                return Some(given);
            }
            let rates = system
                .get("holonomic_constraints")
                .m("diff", args![time()]);
            let rest = system.get("nonholonomic_constraints");
            return Some(rates.m("col_join", args![rest]).0);
        }
        "mass_matrix" | "mass_matrix_full" | "forcing" | "forcing_full" => {
            return Some(system.get("eom_method").attr(name).0);
        }
        "fixed_point" => "_fixed_point",
        "frame" => "_frame",
        "q_ind" => "_q_ind",
        "q_dep" => "_q_dep",
        "u_ind" => "_u_ind",
        "u_dep" => "_u_dep",
        "u_aux" => "_u_aux",
        "kdes" => "_kdes",
        "holonomic_constraints" => "_hol_coneqs",
        "nonholonomic_constraints" => "_nonhol_coneqs",
        "eom_method" => "_eom_method",
        _ => return None,
    };
    Some(obj.attr(slot))
}

pub(crate) fn set_property(owner: &str, name: &str, obj: &Rc<Inst>, value: &Obj) -> Option<()> {
    let system = System(obj);
    let settable = [
        "bodies",
        "joints",
        "loads",
        "actuators",
        "q_ind",
        "q_dep",
        "u_ind",
        "u_dep",
        "u_aux",
        "kdes",
        "holonomic_constraints",
        "nonholonomic_constraints",
        "velocity_constraints",
    ];
    if owner != SYSTEM || !settable.contains(&name) {
        raise(
            ErrorKind::AttributeError,
            format!(
                "property '{name}' of '{}' object has no setter",
                obj.class.name()
            ),
        );
    }
    // `_reset_eom_method`
    obj.set("_eom_method", Obj::None);
    if name == "velocity_constraints" && matches!(value, Obj::None) {
        obj.set("_vel_constrs", Obj::None);
        return Some(());
    }
    let new = objects_to_list(value);
    let coordinates = |new, independent, old, kind| {
        system.set_coordinates(new, &Independent::All(independent), old, kind);
    };
    let expressions = |slot: &str, new, what: &str| {
        system.set(slot, parse_expressions(new, vec![], what, false));
    };
    match name {
        "bodies" => {
            check_instances(&new, &[], BODY, "Bodies", "bodies");
            obj.set("_bodies", Obj::list(new));
        }
        "joints" => {
            check_instances(&new, &[], JOINT, "Joints", "joints");
            obj.set("_joints", Obj::list(vec![]));
            system.add_joints(new);
        }
        "loads" => obj.set("_loads", Obj::list(new.iter().map(parse_load).collect())),
        "actuators" => {
            check_instances(&new, &[], ACTUATOR, "Actuators", "actuators");
            obj.set("_actuators", Obj::list(new));
        }
        "q_ind" => {
            let old = [vec![], system.list("q_dep")];
            coordinates(new, true, old, Kind::Coordinates);
        }
        "q_dep" => {
            let old = [system.list("q_ind"), vec![]];
            coordinates(new, false, old, Kind::Coordinates);
        }
        "u_ind" => {
            let old = [vec![], system.list("u_dep")];
            coordinates(new, true, old, Kind::Speeds);
        }
        "u_dep" => {
            let old = [system.list("u_ind"), vec![]];
            coordinates(new, false, old, Kind::Speeds);
        }
        "u_aux" => coordinates(new, true, [vec![], vec![]], Kind::Auxiliary),
        "kdes" => expressions("_kdes", new, "kinematic differential equations"),
        "holonomic_constraints" => expressions("_hol_coneqs", new, "holonomic constraints"),
        "nonholonomic_constraints" => {
            expressions("_nonhol_coneqs", new, "nonholonomic constraints");
        }
        _ => expressions("_vel_constrs", new, "velocity constraints"),
    }
    Some(())
}

/// `System.from_newtonian` and the static methods.
pub(crate) fn class_method(owner: &str, name: &str, cls: &str, args: &mut Args) -> Option<Obj> {
    if owner != SYSTEM {
        return None;
    }
    Some(match name {
        "from_newtonian" => {
            let [newtonian] = args.bind(["newtonian"], 1);
            let newtonian = V(newtonian?);
            if newtonian.is_a(PARTICLE) {
                type_error("A Particle has no frame so cannot act as the Newtonian.");
            }
            let kwargs = vec![
                ("frame", newtonian.attr("frame").0),
                ("fixed_point", newtonian.attr("masscenter").0),
            ];
            let system = call(cls, vec![], kwargs);
            system.m("add_bodies", args![newtonian]);
            system.0
        }
        "_objects_to_list" => {
            let [lst] = args.bind(["lst"], 1);
            Obj::list(objects_to_list(&lst?))
        }
        "_parse_expressions" => {
            let [new, old, name, negatives] = args.bind(
                [
                    "new_expressions",
                    "old_expressions",
                    "name",
                    "check_negatives",
                ],
                3,
            );
            let negatives = negatives.is_some_and(|n| n.truthy());
            let (new, old) = (objects(V(new?).items()), entries(&V(old?)));
            parse_expressions(new, old, &V(name?).str(), negatives).0
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// SymbolicSystem

/// `SymbolicSystem.__init__`.
fn symbolic_init(obj: &Rc<Inst>, args: &mut Args) {
    let [
        coord_states,
        right_hand_side,
        speeds,
        mass_matrix,
        coordinate_derivatives,
        alg_con,
        output_eqns,
        coord_idxs,
        speed_idxs,
        bodies,
        loads,
    ] = args.bind(
        [
            "coord_states",
            "right_hand_side",
            "speeds",
            "mass_matrix",
            "coordinate_derivatives",
            "alg_con",
            "output_eqns",
            "coord_idxs",
            "speed_idxs",
            "bodies",
            "loads",
        ],
        2,
    );
    let coord_states = V(coord_states.expect("required"));
    let right_hand_side = right_hand_side.expect("required");
    let set = |name: &str, x: V| obj.set(name, x.0);
    let matrix = |x: &V| f("Matrix", args![x]);

    // Extract information on speeds, coordinates and states
    match given(speeds).map(V) {
        None => {
            set("_states", matrix(&coord_states));
            for (slot, indices) in [("_coordinates", coord_idxs), ("_speeds", speed_idxs)] {
                let chosen = given(indices).map(|i| {
                    let chosen = V(i).items().iter().map(|i| coord_states.at(i)).collect();
                    matrix(&V(Obj::list(objects(chosen))))
                });
                set(slot, chosen.unwrap_or(V(Obj::None)));
            }
        }
        Some(speeds) => {
            let (q, u) = (matrix(&coord_states), matrix(&speeds));
            set("_coordinates", q.clone());
            set("_speeds", u.clone());
            set("_states", q.m("col_join", args![u]));
        }
    }

    // Extract equations of motion form
    let coordinate_derivatives = given(coordinate_derivatives);
    let mass_matrix = given(mass_matrix);
    let mut form = [const { Obj::None }; 6];
    match (&coordinate_derivatives, mass_matrix) {
        (Some(derivatives), mass) => {
            form[0] = derivatives.clone();
            form[1] = right_hand_side;
            form[2] = mass.unwrap_or(Obj::None);
        }
        (None, Some(mass)) => {
            form[3] = right_hand_side;
            form[4] = mass;
        }
        (None, None) => form[5] = right_hand_side,
    }
    let slots = [
        "_kin_explicit_rhs",
        "_dyn_implicit_rhs",
        "_dyn_implicit_mat",
        "_comb_implicit_rhs",
        "_comb_implicit_mat",
        "_comb_explicit_rhs",
    ];
    for (slot, x) in slots.iter().zip(form) {
        obj.set(slot, x);
    }

    // Set the remainder of the inputs as instance attributes
    let alg_con = match (given(alg_con), &coordinate_derivatives) {
        (Some(a), Some(derivatives)) => {
            let n = v(derivatives).len() as i64;
            Obj::list(V(a).items().iter().map(|i| (i + n).0).collect())
        }
        (a, _) => a.unwrap_or(Obj::None),
    };
    obj.set("_alg_con", alg_con);
    obj.set(
        "output_eqns",
        output_eqns.unwrap_or_else(|| Obj::dict(vec![])),
    );
    for (slot, x) in [("_bodies", bodies), ("_loads", loads)] {
        let x = match given(x) {
            None => Obj::None,
            Some(t @ Obj::Tuple(_)) => t,
            Some(x) => Obj::tuple(objects(V(x).items())),
        };
        obj.set(slot, x);
    }
}

/// The expressions of the equations of motion.
fn eom_expressions(obj: &Rc<Inst>) -> Vec<Obj> {
    let explicit = V(obj.attr("_comb_explicit_rhs"));
    if explicit.is_none() {
        let get = |name: &str| entries(&V(getattr(obj, name)));
        [get("comb_implicit_mat"), get("comb_implicit_rhs")].concat()
    } else {
        entries(&explicit)
    }
}

fn members(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Set(s) => s.to_vec(),
        _ => not_ported("free_symbols that are no set"),
    }
}

fn symbolic_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if name == "__init__" {
        symbolic_init(obj, args);
        return Some(Obj::None);
    }
    let [] = args.bind([], 0);
    let slot = |name: &str| V(obj.attr(name));
    Some(match name {
        "compute_explicit_form" => {
            if !slot("_comb_explicit_rhs").is_none() {
                raise(
                    ErrorKind::AttributeError,
                    "comb_explicit_rhs is already formed.",
                );
            }
            let kinematic =
                catch_kind(ErrorKind::AttributeError, || getattr(obj, "kin_explicit_rhs"));
            let solve = |mat: &str, rhs: &str| slot(mat).m("LUsolve", args![slot(rhs)]);
            let out = match given(kinematic) {
                Some(kinematic) => {
                    let dynamic = solve("_dyn_implicit_mat", "_dyn_implicit_rhs");
                    V(kinematic).m("col_join", args![dynamic])
                }
                None => solve("_comb_implicit_mat", "_comb_implicit_rhs"),
            };
            obj.set("_comb_explicit_rhs", out.0);
            Obj::None
        }
        // (the order of these two is the order of a set)
        "dynamic_symbols" => {
            let mut found = vec![];
            for expr in eom_expressions(obj) {
                found.extend(members(&find_dynamicsymbols(&expr, None, None)));
            }
            found.extend(objects(slot("_states").items()));
            Obj::tuple(members(&new_set(found)))
        }
        "constant_symbols" => {
            let mut found = vec![];
            for expr in eom_expressions(obj) {
                found.extend(members(&v(expr).attr("free_symbols").0));
            }
            let found = members(&new_set(found));
            let t = time();
            if !has(&found, &t) {
                raise(ErrorKind::KeyError, "t");
            }
            Obj::tuple(difference(found, &[t]))
        }
        _ => return None,
    })
}

fn symbolic_property(name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let slot = |name: &str| V(obj.attr(name));
    let value = slot(&format!("_{name}"));
    if matches!(name, "states" | "alg_con") || !value.is_none() {
        return Some(value.0);
    }
    let derived = match name {
        "comb_implicit_mat" if !slot("_dyn_implicit_mat").is_none() => {
            let kin = slot("_kin_explicit_rhs").len() as i64;
            let dynamic = slot("_dyn_implicit_rhs").len() as i64;
            let zeros1 = f("zeros", args![kin, dynamic]);
            let zeros2 = f("zeros", args![dynamic, kin]);
            let inter1 = f("eye", args![kin]).m("row_join", args![zeros1]);
            let inter2 = zeros2.m("row_join", args![slot("_dyn_implicit_mat")]);
            inter1.m("col_join", args![inter2])
        }
        "comb_implicit_rhs" if !slot("_dyn_implicit_rhs").is_none() => {
            slot("_kin_explicit_rhs").m("col_join", args![slot("_dyn_implicit_rhs")])
        }
        _ => raise(
            ErrorKind::AttributeError,
            format!("{name} is not specified for this system."),
        ),
    };
    obj.set(&format!("_{name}"), derived.0.clone());
    Some(derived.0)
}
