//! `sympy.physics.mechanics.linearize`: the linearized form of a system.

use std::rc::Rc;

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::Args;
use crate::parsing::instance::{Inst, int};
use crate::parsing::pyobj::Obj;
use crate::physics::mechanics::functions::{linear_solve, parse_linear_solver};
use crate::physics::mechanics::method::{
    cols, dt, empty, eye, matrix, matrix_or_empty, operating_point, stack, sub, zeros,
};
use crate::physics::pyval::{V, args, tup};

pub(crate) const LINEARIZER: &str = "sympy.physics.mechanics.linearize.Linearizer";
/// The named tuple of `Linearizer.__init__`.
const DIMS: &str = "sympy.physics.mechanics.linearize.dims";

pub(crate) fn method(_owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let l = &Linearizer(obj);
    if name != "__init__" && name != "linearize" {
        args.bind::<0>([], 0);
    }
    match name {
        "__init__" => l.init(args),
        "_setup" => l.setup(),
        "_form_permutation_matrices" => l.form_permutation_matrices(),
        "_form_coefficient_matrices" => l.form_coefficient_matrices(),
        "_form_block_matrices" => l.form_block_matrices(),
        "linearize" => {
            let [op_point, a_and_b, simplify] = args
                .bind(["op_point", "A_and_B", "simplify"], 0)
                .map(|o| V(o.unwrap_or(Obj::None)));
            return Some(l.linearize(&op_point, a_and_b.truthy(), simplify.truthy()));
        }
        _ => return None,
    }
    Some(Obj::None)
}

pub(crate) fn function(path: &str, args: &mut Args) -> Option<Obj> {
    (path == "sympy.physics.mechanics.linearize.permutation_matrix").then(|| {
        let [orig_vec, per_vec] = args
            .bind(["orig_vec", "per_vec"], 2)
            .map(|o| V(o.expect("required")));
        permutation_matrix(&orig_vec, &per_vec).0
    })
}

/// `self`.
struct Linearizer<'a>(&'a Rc<Inst>);

/// `self._dims`.
struct Dims {
    l: usize,
    m: usize,
    n: usize,
    o: usize,
    s: usize,
    k: usize,
}

impl Dims {
    /// `o - m + k != 0`: whether there are dynamic equations.
    fn dynamic(&self) -> bool {
        self.o + self.k != self.m
    }
}

impl Linearizer<'_> {
    fn a(&self, name: &str) -> V {
        V(self.0.attr(name))
    }

    fn set(&self, name: &str, value: V) {
        self.0.set(name, value.0);
    }

    fn dims(&self) -> Dims {
        let Obj::Inst(dims) = self.0.attr("_dims") else {
            unreachable!("__init__ sets it")
        };
        let at = |i: usize| match &dims.args()[i] {
            Obj::Int(n) => n.as_i64().expect("a length") as usize,
            _ => unreachable!("the dimensions are numbers"),
        };
        Dims {
            l: at(0),
            m: at(1),
            n: at(2),
            o: at(3),
            s: at(4),
            k: at(5),
        }
    }

    fn solve(&self, a: &V, b: &V) -> V {
        linear_solve(&self.a("linear_solver"), a, b)
    }

    /// `Linearizer.__init__`.
    fn init(&self, args: &mut Args) {
        let names = [
            "f_0",
            "f_1",
            "f_2",
            "f_3",
            "f_4",
            "f_c",
            "f_v",
            "f_a",
            "q",
            "u",
            "q_i",
            "q_d",
            "u_i",
            "u_d",
            "r",
            "lams",
            "linear_solver",
        ];
        let given = args.bind(names, 10);
        let solver = given[16].clone().unwrap_or_else(|| Obj::str("LU"));
        self.0.set("linear_solver", parse_linear_solver(&solver));
        // Generalized equation form, generalized equation variables
        for (i, name) in names[..16].iter().enumerate() {
            let x = V(given[i].clone().unwrap_or(Obj::None));
            let m = if i < 10 {
                matrix(x)
            } else {
                matrix_or_empty(&x)
            };
            self.set(name, m);
        }
        // Derivatives of generalized equation variables
        let u = self.a("u");
        let qd = dt(&self.a("q"));
        self.set("_qd", qd.clone());
        self.set("_ud", dt(&u));
        // If the user doesn't actually use generalized variables, and the
        // qd and u vectors have any intersecting variables, this can cause
        // problems. We'll fix this with some hackery, and Dummy variables
        let speeds = u.items();
        let no_dup = |var: V| {
            if speeds.contains(&var) {
                V(Obj::Expr(crate::symbol::dummy(None, &[])))
            } else {
                var
            }
        };
        let qd_dup: Vec<V> = qd.items().into_iter().map(no_dup).collect();
        self.set("_qd_dup", matrix(qd_dup));

        // Derive dimension terms
        let dims = ["f_c", "f_v", "q", "u", "r", "lams"].map(|n| int(self.a(n).len() as i64));
        let dims = Inst::with_base(DIMS, Obj::tuple(dims.to_vec()));
        self.0.set("_dims", Obj::Inst(dims));
        for name in [
            "_Pq", "_Pqi", "_Pqd", "_Pu", "_Pui", "_Pud", "_C_0", "_C_1", "_C_2", "perm_mat",
        ] {
            self.0.set(name, Obj::None);
        }
        self.0.set("_setup_done", Obj::Bool(false));
    }

    /// `Linearizer._setup`.
    fn setup(&self) {
        // Calculations here only need to be run once. They are moved out of
        // the __init__ method to increase the speed of Linearizer creation.
        self.form_permutation_matrices();
        self.form_block_matrices();
        self.form_coefficient_matrices();
        self.0.set("_setup_done", Obj::Bool(true));
    }

    /// The permutation of `x` that puts the independent ones first, and its
    /// columns for the independent and the dependent ones.
    fn form_permutation(&self, x: &str, dependent: usize) {
        let part = |suffix: &str| self.a(&format!("{x}{suffix}"));
        let p = permutation_matrix(&self.a(x), &stack([&part("_i"), &part("_d")]));
        let width = self.a(x).len();
        self.set(&format!("_P{x}"), p.clone());
        let (pi, pd) = if dependent > 0 {
            let split = width.saturating_sub(dependent);
            (cols(&p, 0, split), cols(&p, split, width))
        } else {
            (p, empty())
        };
        self.set(&format!("_P{x}i"), pi);
        self.set(&format!("_P{x}d"), pd);
    }

    /// `Linearizer._form_permutation_matrices`.
    fn form_permutation_matrices(&self) {
        let Dims { l, m, n, o, k, .. } = self.dims();
        // Compute permutation matrices
        if n != 0 {
            self.form_permutation("q", l);
        }
        if o != 0 {
            self.form_permutation("u", m);
        }
        // Compute combination permutation matrix for computing A and B
        let p_col1 = stack([&self.a("_Pqi"), &zeros(o + k, minus(n, l))]);
        let p_col2 = stack([&zeros(n, minus(o, m)), &self.a("_Pui"), &zeros(k, minus(o, m))]);
        self.set("perm_mat", beside(p_col1, p_col2));
    }

    /// `Linearizer._form_coefficient_matrices`.
    fn form_coefficient_matrices(&self) {
        let Dims { l, m, n, o, .. } = self.dims();
        let jacobian = |f: &str, x: &str| self.a(f).m("jacobian", args![self.a(x)]);
        // Build up the coefficient matrices C_0, C_1, and C_2
        // If there are configuration constraints (l > 0), form C_0 as normal.
        // If not, C_0 is I_(nxn). Note that this works even if n=0
        self.set(
            "_C_0",
            if l > 0 {
                let f_c_jac_q = jacobian("f_c", "q");
                let pqd = self.a("_Pqd");
                let solution = self.solve(&(&f_c_jac_q * &pqd), &f_c_jac_q);
                (eye(n) - pqd * solution) * self.a("_Pqi")
            } else {
                eye(n)
            },
        );
        // If there are motion constraints (m > 0), form C_1 and C_2 as normal.
        // If not, C_1 is 0, and C_2 is I_(oxo). Note that this works even if
        // o = 0.
        if m > 0 {
            let f_v_jac_u = jacobian("f_v", "u");
            let pud = self.a("_Pud");
            let temp = &f_v_jac_u * &pud;
            self.set(
                "_C_1",
                if n != 0 {
                    let f_v_jac_q = jacobian("f_v", "q");
                    -&pud * self.solve(&temp, &f_v_jac_q)
                } else {
                    zeros(o, n)
                },
            );
            let solution = self.solve(&temp, &f_v_jac_u);
            self.set("_C_2", (eye(o) - pud * solution) * self.a("_Pui"));
        } else {
            self.set("_C_1", zeros(o, n));
            self.set("_C_2", eye(o));
        }
    }

    /// `Linearizer._form_block_matrices`.
    fn form_block_matrices(&self) {
        let dims = self.dims();
        let Dims { m, n, o, s, k, .. } = dims;
        let dynamic = dims.dynamic();
        let f = |i: &str| self.a(&format!("f_{i}"));
        let jacobian = |f: V, x: &str| f.m("jacobian", args![self.a(x)]);
        // Block Matrix Definitions. These are only defined if under certain
        // conditions. If undefined, an empty matrix is used instead
        let set = |defined: bool, name: &str, block: &dyn Fn() -> V| {
            self.set(name, if defined { block() } else { empty() });
        };
        set(n != 0, "_M_qq", &|| jacobian(f("0"), "_qd"));
        set(n != 0, "_A_qq", &|| -jacobian(f("0") + f("1"), "q"));
        let ok = n != 0 && m != 0;
        set(ok, "_M_uqc", &|| jacobian(f("a"), "_qd_dup"));
        set(ok, "_A_uqc", &|| -jacobian(f("a"), "q"));
        let ok = n != 0 && dynamic;
        set(ok, "_M_uqd", &|| jacobian(f("3"), "_qd_dup"));
        set(ok, "_A_uqd", &|| {
            -jacobian(f("2") + f("3") + f("4"), "q")
        });
        let ok = o != 0 && m != 0;
        set(ok, "_M_uuc", &|| jacobian(f("a"), "_ud"));
        set(ok, "_A_uuc", &|| -jacobian(f("a"), "u"));
        let ok = o != 0 && dynamic;
        set(ok, "_M_uud", &|| jacobian(f("2"), "_ud"));
        set(ok, "_A_uud", &|| -jacobian(f("2") + f("3"), "u"));
        set(o != 0 && n != 0, "_A_qu", &|| -jacobian(f("1"), "u"));
        set(k != 0 && dynamic, "_M_uld", &|| jacobian(f("4"), "lams"));
        set(s != 0 && dynamic, "_B_u", &|| -jacobian(f("3"), "r"));
    }

    /// `Linearizer.linearize`.
    fn linearize(&self, op_point: &V, a_and_b: bool, simplify: bool) -> Obj {
        // Run the setup if needed:
        if !self.a("_setup_done").truthy() {
            self.setup();
        }
        // Compose dict of operating conditions
        let op_point = operating_point(op_point);
        let dims = self.dims();
        let Dims { m, n, o, s, k, .. } = dims;
        let dynamic = dims.dynamic();
        let (c_0, c_1, c_2) = (self.a("_C_0"), self.a("_C_1"), self.a("_C_2"));

        // Build up Mass Matrix
        //     |M_qq    0_nxo   0_nxk|
        // M = |M_uqc   M_uuc   0_mxk|
        //     |M_uqd   M_uud   M_uld|
        let mut columns = Vec::new();
        if n != 0 {
            columns.push(stack([
                &self.a("_M_qq"),
                &self.a("_M_uqc"),
                &self.a("_M_uqd"),
            ]));
        }
        if o != 0 {
            columns.push(stack([
                &zeros(n, o),
                &self.a("_M_uuc"),
                &self.a("_M_uud"),
            ]));
        }
        if k != 0 && (o != 0 || n == 0) {
            columns.push(stack([&zeros(n + m, k), &self.a("_M_uld")]));
        }
        if o == 0 && n == 0 {
            // (`col2` was never set)
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'col2' where it is not associated with a value",
            );
        }
        let mass = columns
            .into_iter()
            .reduce(|a, b| a.m("row_join", args![b]))
            .expect("at least one column");
        let mass = sub(&mass, &[&op_point]);

        // Build up state coefficient matrix A
        //     |(A_qq + A_qu*C_1)*C_0       A_qu*C_2|
        // A = |(A_uqc + A_uuc*C_1)*C_0    A_uuc*C_2|
        //     |(A_uqd + A_uud*C_1)*C_0    A_uud*C_2|
        let blocks = [
            (true, "_A_qq", "_A_qu"),
            (m != 0, "_A_uqc", "_A_uuc"),
            (dynamic, "_A_uqd", "_A_uud"),
        ];
        // Col 1 is only defined if n != 0
        let col1 = if n != 0 {
            let [r1, r2, r3] = blocks.map(|(defined, by_q, by_u)| {
                if !defined {
                    return empty();
                }
                let mut block = self.a(by_q);
                if o != 0 {
                    block = block + self.a(by_u) * &c_1;
                }
                block * &c_0
            });
            stack([&r1, &r2, &r3])
        } else {
            empty()
        };
        // Col 2 is only defined if o != 0
        let col2 = if o != 0 {
            let [r1, r2, r3] = blocks.map(|(defined, by_q, by_u)| {
                if defined && (n != 0 || by_q != "_A_qq") {
                    self.a(by_u) * &c_2
                } else {
                    empty()
                }
            });
            stack([&r1, &r2, &r3])
        } else {
            empty()
        };
        let amat = sub(&beside(col1, col2), &[&op_point]);

        // Build up the B matrix if there are forcing variables
        //     |0_(n + m)xs|
        // B = |B_u        |
        let bmat = if s != 0 && dynamic {
            let bmat = zeros(n + m, s).m("col_join", args![self.a("_B_u")]);
            sub(&bmat, &[&op_point])
        } else {
            empty()
        };

        // kwarg A_and_B indicates to return  A, B for forming the equation
        // dx = [A]x + [B]r, where x = [q_indnd, u_indnd]^T,
        let out = if a_and_b {
            let continuous = |x: &V| self.a("perm_mat").attr("T") * self.solve(&mass, x);
            let a_cont = continuous(&amat);
            let b_cont = if bmat.truthy() {
                continuous(&bmat)
            } else {
                bmat
            };
            vec![a_cont, b_cont]
        } else {
            // Otherwise return M, A, B for forming the equation
            // [M]dx = [A]x + [B]r, where x = [q, u]^T
            vec![mass, amat, bmat]
        };
        if simplify {
            for x in &out {
                x.m("simplify", vec![]);
            }
        }
        tup(out.into_iter().map(|x| x.0).collect()).0
    }
}

/// `a.row_join(b)`, or the one that is not empty.
fn beside(a: V, b: V) -> V {
    match (a.truthy(), b.truthy()) {
        (true, true) => a.m("row_join", args![b]),
        (true, false) => a,
        _ => b,
    }
}

/// `a - b` for the size of a matrix.
fn minus(a: usize, b: usize) -> usize {
    a.checked_sub(b).unwrap_or_else(|| {
        raise(
            ErrorKind::ValueError,
            "'cols' of a matrix must be nonnegative",
        )
    })
}

/// `set(a) == set(b)`.
pub(super) fn same_members(a: &[V], b: &[V]) -> bool {
    a.iter().all(|x| b.contains(x)) && b.iter().all(|x| a.contains(x))
}

/// `permutation_matrix(orig_vec, per_vec)`: the matrix `p` with
/// `orig_vec == p*per_vec`.
fn permutation_matrix(orig_vec: &V, per_vec: &V) -> V {
    let (orig_vec, per_vec) = (orig_vec.items(), per_vec.items());
    if !same_members(&orig_vec, &per_vec) {
        raise(
            ErrorKind::ValueError,
            "orig_vec and per_vec must be the same length, and contain the same symbols.",
        );
    }
    let p_matrix = zeros(orig_vec.len(), orig_vec.len());
    for (i, x) in per_vec.iter().enumerate() {
        let j = orig_vec.iter().position(|y| y == x).expect("checked above");
        p_matrix.put(tup(vec![int(i as i64), int(j as i64)]), 1);
    }
    p_matrix
}
