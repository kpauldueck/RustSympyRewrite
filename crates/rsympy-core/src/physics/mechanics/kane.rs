//! `sympy.physics.mechanics.kane`: Kane's method.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{getattr, isinstance};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::functions::{
    f_list_parser, find_dynamicsymbols, is_iterable, linear_solve, validate_coordinates,
};
use crate::physics::mechanics::linearize::LINEARIZER;
use crate::physics::mechanics::loads::FRAME;
use crate::physics::mechanics::method::{
    check_iterable, cols, dt, empty, eye, forcing_vector, linearize, matrix, matrix_or_empty, rows,
    stack, sub, time, zero_dict, zeros,
};
use crate::physics::mechanics::particle::PARTICLE;
use crate::physics::mechanics::rigidbody::RIGID_BODY;
use crate::physics::pyval::{V, args, call, dict, sum, tup, v};
use crate::physics::vector::functions::dynamicsymbols;

const KANE: &str = "sympy.physics.mechanics.kane.KanesMethod";

pub(crate) fn method(_owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let km = &Kane(obj);
    let given = |o: Option<Obj>| V(o.unwrap_or(Obj::None));
    let solver = |o: Option<Obj>| V(o.unwrap_or_else(|| Obj::str("LU")));
    Some(match name {
        "__init__" => {
            km.init(args);
            Obj::None
        }
        "_initialize_vectors" => {
            let [q_ind, q_dep, u_ind, u_dep, u_aux] = args
                .bind(["q_ind", "q_dep", "u_ind", "u_dep", "u_aux"], 5)
                .map(given);
            km.initialize_vectors(&q_ind, &q_dep, &u_ind, &u_dep, &u_aux);
            Obj::None
        }
        "_initialize_constraint_matrices" => {
            let [config, vel, acc, linear_solver] =
                args.bind(["config", "vel", "acc", "linear_solver"], 3);
            km.initialize_constraint_matrices(
                &given(config),
                &given(vel),
                &given(acc),
                &solver(linear_solver),
            );
            Obj::None
        }
        "_initialize_kindiffeq_matrices" => {
            let [kdeqs, linear_solver] = args.bind(["kdeqs", "linear_solver"], 1);
            km.initialize_kindiffeq_matrices(&given(kdeqs), &solver(linear_solver));
            Obj::None
        }
        "_form_fr" => {
            let [fl] = args.bind(["fl"], 1);
            km.form_fr(&given(fl)).0
        }
        "_form_frstar" => {
            let [bl] = args.bind(["bl"], 1);
            km.form_frstar(&given(bl)).0
        }
        "to_linearizer" => {
            let [linear_solver] = args.bind(["linear_solver"], 0);
            km.to_linearizer(&solver(linear_solver)).0
        }
        "linearize" => {
            args.take("new_method");
            let linear_solver = args
                .take("linear_solver")
                .unwrap_or_else(|| Obj::str("LU"));
            if !args.pos.is_empty() {
                type_error("linearize() takes 1 positional argument");
            }
            let linearizer = V(Obj::Inst(obj.clone())).mk(
                "to_linearizer",
                vec![],
                vec![("linear_solver", linear_solver)],
            );
            linearize(&linearizer, std::mem::take(&mut args.kw))
        }
        "kanes_equations" => {
            let [bodies, loads] = args.bind(["bodies", "loads"], 0).map(given);
            km.kanes_equations(bodies, loads)
        }
        "_form_eoms" => {
            args.bind::<0>([], 0);
            let fr = V(km.kanes_equations(km.get("bodylist"), km.get("forcelist")));
            (fr.at(0) + fr.at(1)).0
        }
        "rhs" => {
            let [inv_method] = args.bind(["inv_method"], 0).map(given);
            km.rhs(&inv_method).0
        }
        "kindiffdict" => {
            args.bind::<0>([], 0);
            km.kindiffdict().0
        }
        _ => return None,
    })
}

pub(crate) fn property(_owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let km = &Kane(obj);
    let explicit = || obj.attr("explicit_kinematics").truthy();
    Some(match name {
        "q" => obj.attr("_q"),
        "u" => obj.attr("_u"),
        "bodylist" | "bodies" => obj.attr("_bodylist"),
        "forcelist" | "loads" => obj.attr("_forcelist"),
        "auxiliary_eqs" => {
            km.check_formed();
            if !km.a("_uaux").truthy() {
                raise(
                    ErrorKind::ValueError,
                    "No auxiliary speeds have been declared.",
                );
            }
            obj.attr("_aux_eq")
        }
        "mass_matrix_kin" => obj.attr(if explicit() {
            "_k_kqdot"
        } else {
            "_k_kqdot_implicit"
        }),
        "forcing_kin" => {
            let (k_ku, f_k) = if explicit() {
                ("_k_ku", "_f_k")
            } else {
                ("_k_ku_implicit", "_f_k_implicit")
            };
            (-(km.a(k_ku) * matrix(km.get("u")) + km.a(f_k))).0
        }
        "mass_matrix" => {
            km.check_formed();
            stack([&km.a("_k_d"), &km.a("_k_dnh")]).0
        }
        "forcing" => {
            km.check_formed();
            (-stack([&km.a("_f_d"), &km.a("_f_dnh")])).0
        }
        "mass_matrix_full" => {
            km.check_formed();
            let (o, n) = (km.get("u").len(), km.get("q").len());
            let kinematic = km
                .get("mass_matrix_kin")
                .m("row_join", args![zeros(n, o)]);
            let dynamic = zeros(o, n).m("row_join", args![km.get("mass_matrix")]);
            kinematic.m("col_join", args![dynamic]).0
        }
        "forcing_full" => stack([&km.get("forcing_kin"), &km.get("forcing")]).0,
        _ => return None,
    })
}

/// `self`.
struct Kane<'a>(&'a Rc<Inst>);

impl Kane<'_> {
    /// `self.name`, for an attribute set here.
    fn a(&self, name: &str) -> V {
        V(self.0.attr(name))
    }

    /// `self.name`, which may be a property.
    fn get(&self, name: &str) -> V {
        V(getattr(self.0, name))
    }

    fn set(&self, name: &str, value: V) {
        self.0.set(name, value.0);
    }

    /// Whether the kinematics were given.
    fn has_map(&self) -> bool {
        !self.a("_qdot_u_map").is_none()
    }

    fn check_formed(&self) {
        if !self.a("_fr").truthy() || !self.a("_frstar").truthy() {
            raise(ErrorKind::ValueError, "Need to compute Fr, Fr* first.");
        }
    }

    /// `KanesMethod.__init__`.
    fn init(&self, args: &mut Args) {
        let names = [
            "frame",
            "q_ind",
            "u_ind",
            "kd_eqs",
            "q_dependent",
            "configuration_constraints",
            "u_dependent",
            "velocity_constraints",
            "acceleration_constraints",
            "u_auxiliary",
            "bodies",
            "forcelist",
            "explicit_kinematics",
            "kd_eqs_solver",
            "constraint_solver",
        ];
        let bound = args.bind(names, 3);
        let explicit = bound[12].clone().unwrap_or(Obj::Bool(true));
        let solver = |i: usize| V(bound[i].clone().unwrap_or_else(|| Obj::str("LU")));
        let (kd_eqs_solver, constraint_solver) = (solver(13), solver(14));
        let [
            frame,
            mut q_ind,
            u_ind,
            mut kd_eqs,
            q_dep,
            config,
            u_dep,
            vel,
            acc,
            u_aux,
            bodies,
            forcelist,
            ..,
        ] = bound.map(|o| V(o.unwrap_or(Obj::None)));
        if !q_ind.truthy() {
            q_ind = v(vec![V(dynamicsymbols("dummy_q"))]);
            kd_eqs = v(vec![V(dynamicsymbols("dummy_kd"))]);
        }
        if !isinstance(&frame.0, FRAME) {
            type_error("An inertial ReferenceFrame must be supplied");
        }
        self.set("_inertial", frame);
        self.set("_fr", V(Obj::None));
        self.set("_frstar", V(Obj::None));
        self.set("_forcelist", forcelist);
        self.set("_bodylist", bodies);
        self.set("explicit_kinematics", V(explicit));
        self.set("_constraint_solver", constraint_solver.clone());
        self.initialize_vectors(&q_ind, &q_dep, &u_ind, &u_dep, &u_aux);
        let list = |m: V| -> Vec<Obj> { m.items().into_iter().map(|x| x.0).collect() };
        validate_coordinates(&list(self.get("q")), &list(self.get("u")), true, true, &[]);
        self.initialize_kindiffeq_matrices(&kd_eqs, &kd_eqs_solver);
        self.initialize_constraint_matrices(&config, &vel, &acc, &constraint_solver);
    }

    /// `KanesMethod._initialize_vectors`.
    fn initialize_vectors(&self, q_ind: &V, q_dep: &V, u_ind: &V, u_dep: &V, u_aux: &V) {
        // Initialize generalized coordinates
        let q_dep = matrix_or_empty(q_dep);
        check_iterable(q_ind, "Generalized coordinates");
        let q_ind = matrix(q_ind);
        self.set("_qdep", q_dep.clone());
        self.set("_q", stack([&q_ind, &q_dep]));
        self.set("_qdot", dt(&self.get("q")));
        // Initialize generalized speeds
        let u_dep = matrix_or_empty(u_dep);
        check_iterable(u_ind, "Generalized speeds");
        let u_ind = matrix(u_ind);
        self.set("_udep", u_dep.clone());
        self.set("_u", stack([&u_ind, &u_dep]));
        self.set("_udot", dt(&self.get("u")));
        self.set("_uaux", matrix_or_empty(u_aux));
    }

    /// `KanesMethod._initialize_constraint_matrices`.
    fn initialize_constraint_matrices(&self, config: &V, vel: &V, acc: &V, linear_solver: &V) {
        let count = |ok: bool, what: &str| {
            if !ok {
                raise(
                    ErrorKind::ValueError,
                    format!("There must be an equal number of dependent {what}."),
                );
            }
        };
        // Define vector dimensions
        let o = self.get("u").len();
        let m = self.a("_udep").len();
        let p = o - m;

        // Initialize configuration constraints
        let config = matrix_or_empty(config);
        count(
            self.a("_qdep").len() == config.len(),
            "coordinates and configuration constraints",
        );
        self.set("_f_h", matrix_or_empty(&config));

        // Initialize velocity and acceleration constraints
        let mut vel = matrix_or_empty(vel);
        let mut acc = matrix_or_empty(acc);
        count(vel.len() == m, "speeds and velocity constraints");
        count(
            !acc.truthy() || acc.len() == m,
            "speeds and acceleration constraints",
        );
        if !vel.truthy() {
            for name in ["_f_nh", "_k_nh", "_f_dnh", "_k_dnh", "_Ars"] {
                self.set(name, empty());
            }
            return;
        }
        // When calling kanes_equations, another class instance will be
        // created if auxiliary u's are present. In this case, the
        // computation of kinetic differential equation matrices will be
        // skipped as this was computed during the original KanesMethod
        // object, and the qd_u_map will not be available.
        let to_u = |x: V| {
            if self.has_map() {
                sub(&x, &[&self.a("_qdot_u_map")])
            } else {
                x
            }
        };
        vel = to_u(vel);
        let (k_nh, f_nh_neg) = linear_eq_to_matrix(&vel, &self.get("u"));
        self.set("_k_nh", k_nh.clone());
        self.set("_f_nh", -f_nh_neg);

        // If no acceleration constraints given, calculate them.
        if !acc.truthy() {
            let f_dnh = dt(&k_nh) * self.get("u") + dt(&self.a("_f_nh"));
            self.set("_f_dnh", to_u(f_dnh));
            self.set("_k_dnh", k_nh.clone());
        } else {
            acc = to_u(acc);
            let (k_dnh, f_dnh_neg) = linear_eq_to_matrix(&acc, &self.a("_udot"));
            self.set("_k_dnh", k_dnh);
            self.set("_f_dnh", -f_dnh_neg);
        }
        // Form of non-holonomic constraints is B*u + C = 0.
        // We partition B into independent and dependent columns:
        // Ars is then -B_dep.inv() * B_ind, and it relates dependent speeds
        // to independent speeds as: udep = Ars*uind, neglecting the C term.
        let b_ind = cols(&k_nh, 0, p);
        let b_dep = cols(&k_nh, p, o);
        self.set("_Ars", -linear_solve(linear_solver, &b_dep, &b_ind));
    }

    /// `KanesMethod._initialize_kindiffeq_matrices`.
    fn initialize_kindiffeq_matrices(&self, kdeqs: &V, linear_solver: &V) {
        if !kdeqs.truthy() {
            self.set("_qdot_u_map", V(Obj::None));
            for name in ["_f_k", "_k_ku", "_k_kqdot"] {
                let m = empty();
                self.set(&format!("{name}_implicit"), m.clone());
                self.set(name, m);
            }
            return;
        }
        if self.get("q").len() != kdeqs.len() {
            raise(
                ErrorKind::ValueError,
                "There must be an equal number of kinematic differential equations and \
                 coordinates.",
            );
        }
        let u = self.get("u");
        let qdot = self.a("_qdot");
        let kdeqs = matrix(kdeqs);
        let u_zero = zero_dict(&u);
        let uaux_zero = zero_dict(&self.a("_uaux"));
        let qdot_zero = zero_dict(&qdot);
        let xreplace = |m: &V, d: &V| m.m("xreplace", args![d]);

        // Extract the linear coefficient matrices as per the following
        // equation:
        //
        // k_ku(q,t)*u(t) + k_kqdot(q,t)*q'(t) + f_k(q,t) = 0
        let k_ku = kdeqs.m("jacobian", args![u]);
        let k_kqdot = kdeqs.m("jacobian", args![qdot]);
        let f_k = xreplace(&xreplace(&kdeqs, &u_zero), &qdot_zero);

        // The kinematic differential equations should be linear in both q'
        // and u so check for u and q' in the components.
        let all = k_ku
            .m("row_join", args![k_kqdot])
            .m("row_join", args![f_k]);
        let dy_syms = V(find_dynamicsymbols(&all.0, None, None)).members();
        let mut nonlin_vars = u.items();
        nonlin_vars.extend(qdot.items());
        nonlin_vars.retain(|x| dy_syms.contains(x));
        if !nonlin_vars.is_empty() {
            raise(
                ErrorKind::ValueError,
                format!(
                    "The provided kinematic differential equations are nonlinear in {}. They \
                     must be linear in the generalized speeds and derivatives of the \
                     generalized coordinates.",
                    v(nonlin_vars).repr()
                ),
            );
        }
        self.set("_f_k_implicit", xreplace(&f_k, &uaux_zero));
        self.set("_k_ku_implicit", xreplace(&k_ku, &uaux_zero));
        self.set("_k_kqdot_implicit", k_kqdot.clone());

        // Solve for q'(t) such that the coefficient matrices are now in
        // this form:
        //
        // k_kqdot^-1*k_ku*u(t) + I*q'(t) + k_kqdot^-1*f_k = 0
        let f_k_explicit = linear_solve(linear_solver, &k_kqdot, &f_k);
        let k_ku_explicit = linear_solve(linear_solver, &k_kqdot, &k_ku);
        let values = -(&k_ku_explicit * &u + &f_k_explicit);
        let map = dict::<V, V>([]);
        for (k, x) in qdot.items().into_iter().zip(values.items()) {
            map.put(k, x);
        }
        self.set("_qdot_u_map", map);
        self.set("_f_k", xreplace(&f_k_explicit, &uaux_zero));
        self.set("_k_ku", xreplace(&k_ku_explicit, &uaux_zero));
        self.set("_k_kqdot", eye(qdot.len()));
    }

    /// `partial_velocity([msubs(vel, self._qdot_u_map), ...], self.u, N)`, by
    /// velocity, then speed.
    fn partial_velocity(&self, vel_list: Vec<V>) -> Vec<Vec<V>> {
        let partials = call(
            "sympy.physics.vector.functions.partial_velocity",
            args![vel_list, self.get("u"), self.a("_inertial")],
            vec![],
        );
        partials.items().iter().map(V::items).collect()
    }

    /// `KanesMethod._form_fr`: the generalized active force.
    fn form_fr(&self, fl: &V) -> V {
        if !fl.is_none() && (fl.len() == 0 || !is_iterable(&fl.0)) {
            raise(
                ErrorKind::ValueError,
                "Force pairs must be supplied in an non-empty iterable or None.",
            );
        }
        let map = self.a("_qdot_u_map");
        // pull out relevant velocities for constructing partial velocities
        let (vel_list, f_list) = f_list_parser(fl, &self.a("_inertial"));
        let to_u = |l: Vec<V>| -> Vec<V> { l.iter().map(|i| sub(i, &[&map])).collect() };
        let vel_list = to_u(vel_list);
        let f_list = to_u(f_list);

        // Fill Fr with dot product of partial velocities and forces
        let o = self.get("u").len();
        let mut fr = zeros(o, 1);
        let partials = self.partial_velocity(vel_list);
        for i in 0..o {
            let terms = partials.iter().zip(&f_list);
            fr.put(i as i64, sum(terms.map(|(p, f)| p[i].m("dot", args![f]))));
        }
        // In case there are dependent speeds
        if self.a("_udep").truthy() {
            fr = self.with_dependent(&fr);
        }
        self.set("_forcelist", fl.clone());
        self.set("_fr", fr.clone());
        fr
    }

    /// `m[:p, :] + self._Ars.T*m[p:o, :]`: what the rows of the dependent
    /// speeds add to those of the independent ones.
    fn with_dependent(&self, m: &V) -> V {
        let o = self.get("u").len();
        let p = o - self.a("_udep").len();
        rows(m, 0, p) + self.a("_Ars").attr("T") * rows(m, p, o)
    }

    /// `KanesMethod._form_frstar`: the generalized inertia force.
    fn form_frstar(&self, bl: &V) -> V {
        if !is_iterable(&bl.0) {
            type_error("Bodies must be supplied in an iterable.");
        }
        let t = time();
        let n = &self.a("_inertial");
        let map = self.a("_qdot_u_map");
        // Dicts setting things to zero
        let udot_zero = zero_dict(&self.a("_udot"));
        let uaux = self.a("_uaux");
        let uaux_zero = zero_dict(&uaux);
        let uauxdot: Vec<V> = uaux
            .items()
            .iter()
            .map(|i| crate::physics::pyval::f("diff", args![i, t]))
            .collect();
        let uauxdot_zero = zero_dict(&v(uauxdot));
        // Dictionary of q' and q'' to u and u'
        if map.is_none() {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'items'",
            );
        }
        let q_ddot_u_map = dict::<V, V>([]);
        for (k, x) in map.pairs() {
            q_ddot_u_map.put(dt(&k), dt(&x).m("xreplace", args![map]));
        }
        for (k, x) in map.pairs() {
            q_ddot_u_map.put(k, x);
        }

        // Fill up the list of partials: format is a list with num elements
        // equal to number of entries in body list. Each of these elements is a
        // list - either of length 1 for the translational components of
        // particles or of length 2 for the translational and rotational
        // components of rigid bodies. The inner most list is the list of
        // partial velocities.
        let bodies = bl.items();
        let partials: Vec<Vec<Vec<V>>> = bodies
            .iter()
            .map(|body| {
                let vlist = if body.is_a(RIGID_BODY) {
                    vec![
                        body.attr("masscenter").m("vel", args![n]),
                        body.attr("frame").m("ang_vel_in", args![n]),
                    ]
                } else if body.is_a(PARTICLE) {
                    vec![body.attr("point").m("vel", args![n])]
                } else {
                    type_error(
                        "The body list may only contain either RigidBody or Particle as list \
                         elements.",
                    )
                };
                self.partial_velocity(vlist.iter().map(|vel| sub(vel, &[&map])).collect())
            })
            .collect();

        // Compute fr_star in two components:
        // fr_star = -(MM*u' + nonMM)
        let o = self.get("u").len();
        let mut mm = zeros(o, o);
        let mut non_mm = zeros(o, 1);
        let zero_uaux = |x: V| sub(&x, &[&uaux_zero]);
        let zero_udot_uaux = |x: V| sub(&sub(&x, &[&udot_zero]), &[&uaux_zero]);
        let dot = |a: &V, b: &V| a.m("dot", args![b]);
        let add = |m: &V, at: V, x: V| m.put(&at, m.at(&at) + x);
        let at = |j: usize, k: usize| tup(vec![int(j as i64), int(k as i64)]);
        for (body, partials) in bodies.iter().zip(&partials) {
            let mass = zero_uaux(body.attr("mass"));
            if body.is_a(RIGID_BODY) {
                let inertia = zero_uaux(body.attr("central_inertia"));
                let masscenter = body.attr("masscenter");
                let frame = body.attr("frame");
                let vel = zero_uaux(masscenter.m("vel", args![n]));
                let omega = zero_uaux(frame.m("ang_vel_in", args![n]));
                let acc = zero_udot_uaux(masscenter.m("acc", args![n]));
                let inertial_force = dt(&mass) * vel + &mass * acc;
                let inertial_torque = zero_uaux(
                    dot(&inertia.m("dt", args![frame]), &omega)
                        + sub(
                            &dot(&inertia, &frame.m("ang_acc_in", args![n])),
                            &[&udot_zero],
                        )
                        + omega.m("cross", args![dot(&inertia, &omega)]),
                );
                for j in 0..o {
                    let tmp_vel = zero_uaux(partials[0][j].clone());
                    let tmp_ang = zero_uaux(dot(&inertia, &partials[1][j]));
                    for k in 0..o {
                        // translational
                        add(&mm, at(j, k), &mass * dot(&tmp_vel, &partials[0][k]));
                        // rotational
                        add(&mm, at(j, k), dot(&tmp_ang, &partials[1][k]));
                    }
                    let j_ = v(j as i64);
                    add(&non_mm, j_.clone(), dot(&inertial_force, &partials[0][j]));
                    add(&non_mm, j_, dot(&inertial_torque, &partials[1][j]));
                }
            } else {
                let point = body.attr("point");
                let vel = zero_uaux(point.m("vel", args![n]));
                let acc = zero_udot_uaux(point.m("acc", args![n]));
                let inertial_force = dt(&mass) * vel + &mass * acc;
                for j in 0..o {
                    let temp = zero_uaux(partials[0][j].clone());
                    for k in 0..o {
                        add(&mm, at(j, k), &mass * dot(&temp, &partials[0][k]));
                    }
                    add(
                        &non_mm,
                        v(j as i64),
                        dot(&inertial_force, &partials[0][j]),
                    );
                }
            }
        }
        // Compose fr_star out of MM and nonMM
        mm = zero_uaux(sub(&mm, &[&q_ddot_u_map]));
        non_mm = sub(
            &sub(&non_mm, &[&q_ddot_u_map]),
            &[&udot_zero, &uauxdot_zero, &uaux_zero],
        );
        let udot = sub(&matrix(self.a("_udot")), &[&uauxdot_zero]);
        let mut fr_star = -(&mm * udot + &non_mm);

        // If there are dependent speeds, we need to find fr_star_tilde
        if self.a("_udep").truthy() {
            fr_star = self.with_dependent(&fr_star);
            mm = self.with_dependent(&mm);
            non_mm = self.with_dependent(&non_mm);
        }
        self.set("_bodylist", bl.clone());
        self.set("_frstar", fr_star.clone());
        self.set("_k_d", mm);
        self.set("_f_d", -(self.a("_fr") - non_mm));
        fr_star
    }

    /// `KanesMethod.to_linearizer`.
    fn to_linearizer(&self, linear_solver: &V) -> V {
        if self.a("_fr").is_none() || self.a("_frstar").is_none() {
            raise(ErrorKind::ValueError, "Need to compute Fr, Fr* first.");
        }
        let (q, u) = (self.get("q"), self.get("u"));
        let (qdot, udot) = (self.a("_qdot"), self.a("_udot"));
        // Get required equation components. The Kane's method class breaks
        // these into pieces. Need to reassemble
        let f_c = self.a("_f_h");
        let constraint = |f: V, k: V, x: &V| {
            if f.truthy() && k.truthy() {
                f + k * matrix(x)
            } else {
                empty()
            }
        };
        let f_v = constraint(self.a("_f_nh"), self.a("_k_nh"), &u);
        let f_a = constraint(self.a("_f_dnh"), self.a("_k_dnh"), &udot);
        // Dicts to sub to zero, for splitting up expressions
        let u_zero = zero_dict(&u);
        let ud_zero = zero_dict(&udot);
        let qd_zero = zero_dict(&qdot);
        let qd_u_zero = zero_dict(&stack([&qdot, &u]));
        // Break the kinematic differential eqs apart into f_0 and f_1
        let f_k = self.a("_f_k");
        let f_0 = sub(&f_k, &[&u_zero]) + self.a("_k_kqdot") * matrix(&qdot);
        let f_1 = sub(&f_k, &[&qd_zero]) + self.a("_k_ku") * matrix(&u);
        // Break the dynamic differential eqs into f_2 and f_3
        let frstar = self.a("_frstar");
        let f_2 = sub(&frstar, &[&qd_u_zero]);
        let f_3 = sub(&frstar, &[&ud_zero]) + self.a("_fr");
        let f_4 = zeros(f_2.len(), 1);

        // Get the required vector components
        let independent = |all: &V, dep: &V| {
            if dep.truthy() {
                let mut items = all.items();
                items.truncate(items.len() - dep.len());
                v(items)
            } else {
                all.clone()
            }
        };
        let (q_d, u_d) = (self.a("_qdep"), self.a("_udep"));
        let q_i = independent(&q, &q_d);
        let u_i = independent(&u, &u_d);

        // Form dictionary to set auxiliary speeds & their derivatives to 0.
        let uaux = self.a("_uaux");
        let uauxdot = dt(&uaux);
        let uaux_zero = zero_dict(&stack([&uaux, &uauxdot]));

        // Checking for dynamic symbols outside the dynamic differential
        // equations; throws error if there is.
        let sym_list = stack([&q, &qdot, &u, &udot, &uaux, &uauxdot]);
        let others = |m: &V| V(find_dynamicsymbols(&m.0, Some(&sym_list.0), None));
        let outside = ["_k_kqdot", "_k_ku", "_f_k", "_k_dnh", "_f_dnh", "_k_d"];
        if outside.iter().any(|i| others(&self.a(i)).truthy()) {
            raise(
                ErrorKind::ValueError,
                "Cannot have dynamicsymbols outside dynamic forcing vector.",
            );
        }
        // Find all other dynamic symbols, forming the forcing vector r.
        let r = forcing_vector(&others(&sub(&self.a("_f_d"), &[&uaux_zero])));
        call(
            LINEARIZER,
            args![
                f_0, f_1, f_2, f_3, f_4, f_c, f_v, f_a, q, u, q_i, q_d, u_i, u_d, r
            ],
            vec![("linear_solver", linear_solver.0.clone())],
        )
    }

    /// `KanesMethod.kanes_equations`.
    fn kanes_equations(&self, bodies: V, mut loads: V) -> Obj {
        let bodies = if bodies.is_none() {
            self.get("bodies")
        } else {
            bodies
        };
        if loads.is_none() && !self.a("_forcelist").is_none() {
            loads = self.a("_forcelist");
        }
        if matches!(&loads.0, Obj::List(l) if l.borrow().is_empty()) {
            loads = V(Obj::None);
        }
        if !self.a("_k_kqdot").truthy() {
            raise(
                ErrorKind::AttributeError,
                "Create an instance of KanesMethod with kinematic differential equations to \
                 use this method.",
            );
        }
        let fr = self.form_fr(&loads);
        let frstar = self.form_frstar(&bodies);
        let uaux = self.a("_uaux");
        if uaux.truthy() {
            let mut kwargs = vec![
                ("u_auxiliary", uaux.0.clone()),
                ("constraint_solver", self.0.attr("_constraint_solver")),
            ];
            let udep = self.a("_udep");
            if udep.truthy() {
                let velocity = self.a("_k_nh") * self.get("u") + self.a("_f_nh");
                let acceleration = self.a("_k_dnh") * self.a("_udot") + self.a("_f_dnh");
                kwargs.push(("u_dependent", udep.0));
                kwargs.push(("velocity_constraints", velocity.0));
                kwargs.push(("acceleration_constraints", acceleration.0));
            }
            let km = call(
                KANE,
                args![self.a("_inertial"), self.get("q"), uaux],
                kwargs,
            );
            km.set("_qdot_u_map", self.a("_qdot_u_map"));
            self.set("_km", km.clone());
            let fraux = km.m("_form_fr", args![loads]);
            let frstaraux = km.m("_form_frstar", args![bodies]);
            self.set("_aux_eq", &fraux + &frstaraux);
            self.set("_fr", fr.m("col_join", args![fraux]));
            self.set("_frstar", frstar.m("col_join", args![frstaraux]));
        }
        Obj::tuple(vec![self.0.attr("_fr"), self.0.attr("_frstar")])
    }

    /// `KanesMethod.rhs`.
    fn rhs(&self, inv_method: &V) -> V {
        let q = self.get("q");
        let n = q.len();
        let rhs = zeros(n + self.get("u").len(), 1);
        let kdes = self.kindiffdict();
        for (i, q_i) in q.items().iter().enumerate() {
            rhs.put(i as i64, kdes.at(q_i.m("diff", vec![])));
        }
        let mass_matrix = self.get("mass_matrix");
        let forcing = self.get("forcing");
        let accelerations = if inv_method.is_none() {
            mass_matrix.m("LUsolve", args![forcing])
        } else {
            let inverse = mass_matrix.mk(
                "inv",
                args![inv_method],
                vec![("try_block_diag", Obj::Bool(true))],
            );
            inverse * forcing
        };
        let from = Obj::Slice(Rc::new((int(n as i64), Obj::None, Obj::None)));
        rhs.put(tup(vec![from, int(0)]), accelerations);
        rhs
    }

    /// `KanesMethod.kindiffdict`.
    fn kindiffdict(&self) -> V {
        let map = self.a("_qdot_u_map");
        if !map.truthy() {
            raise(
                ErrorKind::AttributeError,
                "Create an instance of KanesMethod with kinematic differential equations to \
                 use this method.",
            );
        }
        map
    }
}

/// `linear_eq_to_matrix(m, list(symbols))`.
fn linear_eq_to_matrix(m: &V, symbols: &V) -> (V, V) {
    let ab = call(
        "sympy.solvers.solveset.linear_eq_to_matrix",
        args![m, symbols.items()],
        vec![],
    );
    (ab.at(0), ab.at(1))
}
