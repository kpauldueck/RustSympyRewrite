//! `sympy.physics.mechanics.lagrange`: Lagrange's method.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::{Args, type_error};
use crate::parsing::instance::Inst;
use crate::parsing::protocol::{getattr, isinstance};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::functions::{
    f_list_parser, find_dynamicsymbols, is_iterable, validate_coordinates,
};
use crate::physics::mechanics::linearize::{LINEARIZER, same_members};
use crate::physics::mechanics::loads::FRAME;
use crate::physics::mechanics::method::{
    check_iterable, dt, empty, eye, forcing_vector, linearize, matrix, matrix_or_empty,
    operating_point, stack, sub, zero_dict, zeros,
};
use crate::physics::pyval::{V, args, call, dict, sum, sympify, v};
use crate::physics::vector::functions::dynamicsymbols;

pub(crate) fn method(_owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let lm = &Lagrange(obj);
    let given = |o: Option<Obj>| V(o.unwrap_or(Obj::None));
    let coordinates = ["q_ind", "qd_ind", "q_dep", "qd_dep", "linear_solver"];
    Some(match name {
        "__init__" => {
            lm.init(args);
            Obj::None
        }
        "form_lagranges_equations" | "_form_eoms" => {
            args.bind::<0>([], 0);
            lm.form_lagranges_equations().0
        }
        "to_linearizer" => {
            let mut given = args.bind(coordinates, 0);
            let solver = given[4].take().unwrap_or_else(|| Obj::str("LU"));
            let [q_ind, qd_ind, q_dep, qd_dep, _] = given.map(|o| V(o.unwrap_or(Obj::None)));
            lm.to_linearizer(&q_ind, &qd_ind, &q_dep, &qd_dep, solver).0
        }
        "linearize" => {
            // the other keywords are for Linearizer.linearize
            let (own, other) = std::mem::take(&mut args.kw)
                .into_iter()
                .partition(|(k, _)| coordinates.contains(&k.as_str()));
            args.kw = own;
            let to_linearizer = args
                .bind(coordinates, 0)
                .into_iter()
                .zip(coordinates)
                .filter_map(|(o, name)| Some((name, o?)))
                .collect();
            let linearizer = V(Obj::Inst(obj.clone())).mk("to_linearizer", vec![], to_linearizer);
            linearize(&linearizer, other)
        }
        "solve_multipliers" => {
            let [op_point, sol_type] = args.bind(["op_point", "sol_type"], 0);
            let sol_type = sol_type.unwrap_or_else(|| Obj::str("dict"));
            lm.solve_multipliers(&given(op_point), &V(sol_type)).0
        }
        "rhs" => {
            let inv_method = args.take("inv_method");
            let inv_method = given(inv_method.or_else(|| args.pos.pop()));
            let (mass, forcing) = (lm.get("mass_matrix_full"), lm.get("forcing_full"));
            let rhs = if inv_method.is_none() {
                mass.m("LUsolve", args![forcing])
            } else {
                let block = ("try_block_diag", Obj::Bool(true));
                mass.mk("inv", args![inv_method], vec![block]) * forcing
            };
            lm.set("_rhs", &rhs);
            rhs.0
        }
        _ => return None,
    })
}

pub(crate) fn property(_owner: &str, name: &str, obj: &Rc<Inst>) -> Option<Obj> {
    let lm = &Lagrange(obj);
    let coneqs = || lm.a("coneqs");
    Some(match name {
        "q" => obj.attr("_q"),
        "u" => obj.attr("_qdots"),
        "bodies" => obj.attr("_bodies"),
        "forcelist" | "loads" => obj.attr("_forcelist"),
        "mass_matrix" => {
            lm.check_formed();
            if coneqs().truthy() {
                let lam = lm.a("lam_coeffs").attr("T");
                lm.a("_m_d").m("row_join", args![lam]).0
            } else {
                obj.attr("_m_d")
            }
        }
        "mass_matrix_full" => {
            lm.check_formed();
            let n = lm.get("q").len();
            let m = coneqs().len();
            let row1 = eye(n).m("row_join", args![zeros(n, n + m)]);
            let row2 = zeros(n, n).m("row_join", args![lm.get("mass_matrix")]);
            let full = row1.m("col_join", args![row2]);
            if coneqs().truthy() {
                let row3 = zeros(m, n)
                    .m("row_join", args![lm.a("_m_cd")])
                    .m("row_join", args![zeros(m, m)]);
                full.m("col_join", args![row3]).0
            } else {
                full.0
            }
        }
        "forcing" => {
            lm.check_formed();
            obj.attr("_f_d")
        }
        "forcing_full" => {
            lm.check_formed();
            let full = lm.a("_qdots").m("col_join", args![lm.get("forcing")]);
            if coneqs().truthy() {
                full.m("col_join", args![lm.a("_f_cd")]).0
            } else {
                full.0
            }
        }
        _ => return None,
    })
}

/// `self`.
struct Lagrange<'a>(&'a Rc<Inst>);

impl Lagrange<'_> {
    /// `self.name`, for an attribute set here.
    fn a(&self, name: &str) -> V {
        V(self.0.attr(name))
    }

    /// `self.name`, which may be a property.
    fn get(&self, name: &str) -> V {
        V(getattr(self.0, name))
    }

    fn set(&self, name: &str, value: &V) {
        self.0.set(name, value.0.clone());
    }

    fn check_formed(&self) {
        if self.a("eom").is_none() {
            raise(
                ErrorKind::ValueError,
                "Need to compute the equations of motion first",
            );
        }
    }

    /// `LagrangesMethod.__init__`.
    fn init(&self, args: &mut Args) {
        let names = [
            "Lagrangian",
            "qs",
            "forcelist",
            "bodies",
            "frame",
            "hol_coneqs",
            "nonhol_coneqs",
        ];
        let [
            lagrangian,
            qs,
            forcelist,
            bodies,
            frame,
            hol_coneqs,
            nonhol_coneqs,
        ] = args.bind(names, 2).map(|o| V(o.unwrap_or(Obj::None)));
        self.set("_L", &matrix(vec![sympify(&lagrangian.0)]));
        self.set("eom", &V(Obj::None));
        for name in ["_m_cd", "_m_d", "_f_cd", "_f_d", "lam_coeffs"] {
            self.set(name, &empty());
        }
        let forcelist = if forcelist.truthy() {
            forcelist
        } else {
            v(Vec::<V>::new())
        };
        check_iterable(&forcelist, "Force pairs");
        self.set("_forcelist", &forcelist);
        if frame.truthy() && !isinstance(&frame.0, FRAME) {
            type_error("frame must be a valid ReferenceFrame");
        }
        self.set("_bodies", &bodies);
        self.set("inertial", &frame);
        for name in ["lam_vec", "_term1", "_term2", "_term3", "_term4"] {
            self.set(name, &empty());
        }
        // Creating the qs, qdots and qdoubledots
        check_iterable(&qs, "Generalized coordinates");
        self.set("_q", &matrix(qs));
        self.set("_qdots", &dt(&self.get("q")));
        self.set("_qdoubledots", &dt(&self.a("_qdots")));
        let q: Vec<Obj> = self.get("q").items().into_iter().map(|x| x.0).collect();
        validate_coordinates(&q, &[], true, true, &[]);

        let hol_coneqs = matrix_or_empty(&hol_coneqs);
        let nonhol_coneqs = matrix_or_empty(&nonhol_coneqs);
        self.set("coneqs", &stack([&dt(&hol_coneqs), &nonhol_coneqs]));
        self.set("_hol_coneqs", &hol_coneqs);
    }

    /// `LagrangesMethod.form_lagranges_equations`.
    fn form_lagranges_equations(&self) -> V {
        let qds = self.a("_qdots");
        let qdoubledots = self.a("_qdoubledots");
        let qdd_zero = zero_dict(&qdoubledots);
        let n = self.get("q").len();
        let jacobian = |m: &V, x: &V| m.m("jacobian", args![x]);

        // Internally we represent the EOM as four terms:
        // EOM = term1 - term2 - term3 - term4 = 0

        // First term
        let l = self.a("_L");
        let term1 = jacobian(&l, &qds);
        let term1 = dt(&term1).attr("T");
        self.set("_term1", &term1);

        // Second term
        let term2 = jacobian(&l, &self.get("q")).attr("T");
        self.set("_term2", &term2);

        // Third term
        let coneqs = self.a("coneqs");
        let term3 = if coneqs.truthy() {
            let m = coneqs.len();
            // Creating the multipliers
            let lam_vec = matrix(dynamicsymbols(&format!("lam1:{}", m + 1)));
            self.set("lam_vec", &lam_vec);
            let lam_coeffs = -jacobian(&coneqs, &qds);
            self.set("lam_coeffs", &lam_coeffs);
            let term3 = lam_coeffs.attr("T") * lam_vec;
            // Extracting the coeffecients of the qdds from the diff coneqs
            let diffconeqs = dt(&coneqs);
            self.set("_m_cd", &jacobian(&diffconeqs, &qdoubledots));
            // The remaining terms i.e. the 'forcing' terms in diff coneqs
            self.set("_f_cd", &-diffconeqs.m("subs", args![qdd_zero]));
            term3
        } else {
            zeros(n, 1)
        };
        self.set("_term3", &term3);

        // Fourth term
        let term4 = zeros(n, 1);
        self.set("_term4", &term4);
        let forcelist = self.get("forcelist");
        if forcelist.truthy() {
            let frame = self.a("inertial");
            for (i, qd) in qds.items().iter().enumerate() {
                let (velocities, forces) = f_list_parser(&forcelist, &frame);
                let terms = velocities.iter().zip(&forces);
                let terms = terms.map(|(v, f)| v.m("diff", args![qd, frame]).m("dot", args![f]));
                term4.put(i as i64, sum(terms));
            }
        }

        // Form the dynamic mass and forcing matrices
        let without_lam = term1 - term2 - term4;
        self.set("_m_d", &jacobian(&without_lam, &qdoubledots));
        self.set("_f_d", &-without_lam.m("subs", args![qdd_zero]));

        // Form the EOM
        let eom = without_lam - term3;
        self.set("eom", &eom);
        eom
    }

    /// `LagrangesMethod.to_linearizer`.
    fn to_linearizer(&self, q_ind: &V, qd_ind: &V, q_dep: &V, qd_dep: &V, linear_solver: Obj) -> V {
        // Compose vectors
        let q = self.get("q");
        let u = self.a("_qdots");
        let ud = dt(&u);
        // Get vector of lagrange multipliers
        let lams = self.a("lam_vec");
        let q_i = matrix_or_empty(q_ind);
        let q_d = matrix_or_empty(q_dep);
        let u_i = matrix_or_empty(qd_ind);
        let u_d = matrix_or_empty(qd_dep);

        // Compose general form equations
        let f_c = self.a("_hol_coneqs");
        let f_v = self.a("coneqs");
        let f_a = dt(&f_v);
        let f_0 = u.clone();
        let f_1 = -&u;
        let f_2 = self.a("_term1");
        let f_3 = -(self.a("_term2") + self.a("_term4"));
        let f_4 = -self.a("_term3");

        // Check that there are an appropriate number of independent and
        // dependent coordinates
        let error = |what: String| -> ! { raise(ErrorKind::ValueError, what) };
        if q_d.len() != f_c.len() || u_d.len() != f_v.len() {
            error(format!(
                "Must supply {} dependent coordinates, and {} dependent speeds",
                f_c.len(),
                f_v.len()
            ));
        }
        for (x, i, d, name) in [(&q, &q_i, &q_d, "q"), (&u, &u_i, &u_d, "qd")] {
            if !same_members(&stack([i, d]).items(), &x.items()) {
                error(format!(
                    "Must partition {name} into {name}_ind and {name}_dep, with no extra or \
                     missing symbols."
                ));
            }
        }

        // Find all other dynamic symbols, forming the forcing vector r.
        let insyms = stack([&q, &u, &ud, &lams]);
        let r = forcing_vector(&V(find_dynamicsymbols(&f_3.0, Some(&insyms.0), None)));
        call(
            LINEARIZER,
            args![
                f_0, f_1, f_2, f_3, f_4, f_c, f_v, f_a, q, u, q_i, q_d, u_i, u_d, r, lams
            ],
            vec![("linear_solver", linear_solver)],
        )
    }

    /// `LagrangesMethod.solve_multipliers`.
    fn solve_multipliers(&self, op_point: &V, sol_type: &V) -> V {
        let lam_vec = self.a("lam_vec");
        // Determine number of multipliers
        let k = lam_vec.len();
        if k == 0 {
            raise(
                ErrorKind::ValueError,
                "System has no lagrange multipliers to solve for.",
            );
        }
        // Compose dict of operating conditions
        // (`iterable` says no to a dict)
        let given = matches!(op_point.0, Obj::None | Obj::Dict(_)) || is_iterable(&op_point.0);
        if !given {
            type_error("op_point must be either a dictionary or an iterable of dictionaries.");
        }
        let op_point = operating_point(op_point);
        // Compose the system to be solved
        let below = -self.a("lam_coeffs").m("row_join", args![zeros(k, k)]);
        let mass_matrix = self.get("mass_matrix").m("col_join", args![below]);
        let force_matrix = self.get("forcing").m("col_join", args![self.a("_f_cd")]);
        // Sub in the operating point
        let mass_matrix = sub(&mass_matrix, &[&op_point]);
        let force_matrix = sub(&force_matrix, &[&op_point]);
        // Solve for the multipliers
        let solution = mass_matrix.m("LUsolve", args![-force_matrix]).items();
        let sol_list = solution[solution.len().saturating_sub(k)..].to_vec();
        if *sol_type == "dict" {
            let out = dict::<V, V>([]);
            for (lam, x) in lam_vec.items().into_iter().zip(sol_list) {
                out.put(lam, x);
            }
            out
        } else if *sol_type == "Matrix" {
            matrix(sol_list)
        } else {
            raise(
                ErrorKind::ValueError,
                format!("Unknown sol_type {}.", sol_type.str()),
            )
        }
    }
}
