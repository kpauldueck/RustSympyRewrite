//! Differential tests against SymPy: replays `oracle/diff/core_rde.json`
//! (see `oracle/gen_diff_rde.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::Expr;
use rsympy_core::integrals::prde::{self, PolyMatrix};
use rsympy_core::integrals::rde::{self, Frac, Num, Solution};
use rsympy_core::integrals::risch::DifferentialExtension;
use rsympy_core::polys::poly::Poly;

fn items(v: &Value) -> &[Value] {
    match v {
        Value::Tuple(v) | Value::List(v) => v,
        _ => panic!("not a sequence: {v:?}"),
    }
}

fn expr(v: &Value) -> Expr {
    match v {
        Value::Expr(e) => e.clone(),
        Value::Int(i) => Expr::integer(i.clone()),
        _ => panic!("not an expression: {v:?}"),
    }
}

fn poly(v: &Value) -> Poly {
    Poly::of(&expr(v)).expect("a Poly").clone()
}

fn polys(v: &Value) -> Vec<Poly> {
    items(v).iter().map(poly).collect()
}

fn fracs(v: &Value) -> Vec<Frac> {
    let pair = |v: &Value| (poly(&items(v)[0]), poly(&items(v)[1]));
    items(v).iter().map(pair).collect()
}

fn small(v: &Value) -> i64 {
    match v {
        Value::Int(i) => i.as_i64().expect("a small int"),
        _ => panic!("not an int: {v:?}"),
    }
}

fn num(v: &Value) -> Num {
    match v {
        Value::Int(_) => Num::Int(small(v)),
        _ => Num::Expr(expr(v)),
    }
}

/// `(D, level)` or `(D, level, T, exts, extargs)`.
fn extension(v: &Value) -> DifferentialExtension {
    let v = items(v);
    let mut de = DifferentialExtension::blank(polys(&v[0]));
    if v.len() > 2 {
        de.T = items(&v[2]).iter().map(expr).collect();
        let name = |v: &Value| match v {
            Value::Str(s) => Some(s.clone()),
            _ => None,
        };
        let arg = |v: &Value| (*v != Value::None).then(|| expr(v));
        de.exts = Some(items(&v[3]).iter().map(name).collect());
        de.extargs = Some(items(&v[4]).iter().map(arg).collect());
    }
    let de = DifferentialExtension::from_extension(de);
    while de.level() != small(&v[1]) {
        de.decrement_level();
    }
    de
}

fn p(p: Poly) -> Value {
    Value::Expr(p.expr())
}

fn f((a, d): Frac) -> Value {
    Value::Tuple(vec![p(a), p(d)])
}

fn ps(v: Vec<Poly>) -> Value {
    Value::List(v.into_iter().map(p).collect())
}

fn fs(v: Vec<Frac>) -> Value {
    Value::List(v.into_iter().map(f).collect())
}

fn int(n: usize) -> Value {
    Value::Int((n as i64).into())
}

fn n(n: Num) -> Value {
    match n {
        Num::Int(n) => Value::Int(n.into()),
        Num::Expr(e) => Value::Expr(e),
    }
}

fn exprs(v: Vec<Expr>) -> Value {
    Value::Tuple(v.into_iter().map(Value::Expr).collect())
}

fn pairs(v: Vec<(Expr, Expr)>) -> Value {
    Value::List(v.into_iter().map(|(a, b)| exprs(vec![a, b])).collect())
}

/// `(rows, cols, the zero of the ring, items)`.
fn matrix(m: PolyMatrix) -> Value {
    let zero = Poly::with_domain(&Expr::integer(0), &m.gens(), m.domain());
    let all = (0..m.rows).flat_map(|i| (0..m.cols).map(move |j| (i, j)));
    let items = all.map(|(i, j)| m.get(i, j)).collect();
    Value::Tuple(vec![int(m.rows), int(m.cols), p(zero), ps(items)])
}

fn optional<T>(v: Option<T>, f: impl FnOnce(T) -> Value) -> Value {
    v.map_or(Value::None, f)
}

fn solved((h, m): (Vec<Poly>, PolyMatrix)) -> Value {
    Value::Tuple(vec![ps(h), matrix(m)])
}

fn matrix_function(v: &Vector) -> Value {
    let list: Vec<Expr> = items(&v.args[2]).iter().map(expr).collect();
    let (rows, cols) = (small(&v.args[0]) as usize, small(&v.args[1]) as usize);
    let m = PolyMatrix::new(rows, cols, &list, &[v.expr(3)]);
    match v.op.as_str() {
        "nullspace" => Value::List(m.nullspace().into_iter().map(matrix).collect()),
        "rank" => int(m.rank()),
        _ => {
            let (r, pivots) = m.rref();
            let pivots = pivots.into_iter().map(int).collect();
            Value::Tuple(vec![matrix(r), Value::Tuple(pivots)])
        }
    }
}

fn dispatch(v: &Vector) -> Value {
    let a = |i: usize| poly(&v.args[i]);
    match v.op.as_str() {
        "nullspace" | "rref" | "rank" => return matrix_function(v),
        "order_at" => {
            let n = rde::order_at(&a(0), &a(1), &v.expr(2));
            return Value::Int(n.expect("no zero polynomials").into());
        }
        "order_at_oo" => {
            let n = rde::order_at_oo(&a(0), &a(1), &v.expr(2));
            return Value::Int(n.expect("no zero polynomials").into());
        }
        "real_imag" => {
            let (r, i, d) = prde::real_imag(&a(0), &a(1), &v.expr(2));
            return Value::Tuple(vec![p(r), p(i), p(d)]);
        }
        "poly_linear_constraints" => {
            let (q, m) = prde::poly_linear_constraints(&polys(&v.args[0]), &a(1));
            return Value::Tuple(vec![
                Value::Tuple(q.into_iter().map(p).collect()),
                matrix(m),
            ]);
        }
        _ => {}
    }
    let de = &extension(&v.args[0]);
    let z = rsympy_core::symbol::symbol("z");
    match v.op.as_str() {
        "weak_normalizer" => {
            let (q, r) = rde::weak_normalizer(&a(1), &a(2), de, Some(&z));
            Value::Tuple(vec![p(q), f(r)])
        }
        "normal_denom" => {
            let (a, b, c, h) = rde::normal_denom(&a(1), &a(2), &a(3), &a(4), de);
            Value::Tuple(vec![p(a), f(b), f(c), p(h)])
        }
        "rischDE" => f(rde::risch_de(&a(1), &a(2), &a(3), &a(4), de)),
        "special_denom" => {
            let (a, b, c, h) = rde::special_denom(&a(1), &a(2), &a(3), &a(4), &a(5), de, None);
            Value::Tuple(vec![p(a), p(b), p(c), p(h)])
        }
        "bound_degree" => n(rde::bound_degree(&a(1), &a(2), &[a(3)], de, None)),
        "spde" => {
            let (b, c, m, alpha, beta) = rde::spde(&a(1), &a(2), &a(3), &num(&v.args[4]), de);
            Value::Tuple(vec![p(b), p(c), n(m), p(alpha), p(beta)])
        }
        "solve_poly_rde" => p(rde::solve_poly_rde(&a(1), &a(2), &num(&v.args[3]), de)),
        "no_cancel_equal" => match rde::no_cancel_equal(&a(1), &a(2), &num(&v.args[3]), de) {
            Solution::Poly(q) => p(q),
            Solution::Equal(h, m, c) => Value::Tuple(vec![p(h), n(m), p(c)]),
            Solution::Below(..) => unreachable!("no result of no_cancel_equal"),
        },
        "prde_spde" => {
            let (a, b, q, r, m) =
                prde::prde_spde(&a(1), &a(2), &polys(&v.args[3]), &num(&v.args[4]), de);
            Value::Tuple(vec![p(a), p(b), ps(q), ps(r), n(m)])
        }
        "prde_normal_denom" => {
            let (a, b, g, h) = prde::prde_normal_denom(&a(1), &a(2), &fracs(&v.args[3]), de);
            Value::Tuple(vec![p(a), f(b), fs(g), p(h)])
        }
        "prde_special_denom" => {
            let (a, b, g, h) =
                prde::prde_special_denom(&a(1), &a(2), &a(3), &fracs(&v.args[4]), de, None);
            Value::Tuple(vec![p(a), p(b), fs(g), p(h)])
        }
        "prde_linear_constraints" => {
            let (q, m) = prde::prde_linear_constraints(&fracs(&v.args[3]), de);
            Value::Tuple(vec![
                Value::Tuple(q.into_iter().map(p).collect()),
                matrix(m),
            ])
        }
        "prde_no_cancel_b_large" => solved(prde::prde_no_cancel_b_large(
            &a(1),
            &mut polys(&v.args[2]),
            small(&v.args[3]),
            de,
        )),
        "prde_no_cancel_b_small" => solved(prde::prde_no_cancel_b_small(
            &a(1),
            &mut polys(&v.args[2]),
            small(&v.args[3]),
            de,
        )),
        "prde_cancel_liouvillian" => solved(prde::prde_cancel_liouvillian(
            &a(1),
            &polys(&v.args[2]),
            small(&v.args[3]),
            de,
        )),
        "param_poly_rischDE" => solved(prde::param_poly_risch_de(
            &a(1),
            &a(2),
            &polys(&v.args[3]),
            small(&v.args[4]),
            de,
        )),
        "param_rischDE" => {
            let (h, m) = prde::param_risch_de(&a(1), &a(2), &fracs(&v.args[3]), de);
            Value::Tuple(vec![fs(h), matrix(m)])
        }
        "limited_integrate_reduce" => {
            let (a, b, h, n, g, w) =
                prde::limited_integrate_reduce(&a(1), &a(2), &fracs(&v.args[3]), de);
            Value::Tuple(vec![p(a), p(b), p(h), Value::Int(n.into()), f(g), fs(w)])
        }
        "limited_integrate" => optional(
            prde::limited_integrate(&a(1), &a(2), &fracs(&v.args[3]), de),
            |(y, c)| Value::Tuple(vec![f(y), ps(c)]),
        ),
        "parametric_log_deriv" => optional(
            prde::parametric_log_deriv(&a(1), &a(2), &a(3), &a(4), de),
            |(n, m, v)| exprs(vec![n, m, v]),
        ),
        "is_deriv_k" => optional(prde::is_deriv_k(&a(1), &a(2), de), |(ans, u, c)| {
            Value::Tuple(vec![pairs(ans), Value::Expr(u), Value::Expr(c)])
        }),
        "is_log_deriv_k_t_radical" => optional(
            prde::is_log_deriv_k_t_radical(&a(1), &a(2), de, v.args[3] == Value::Bool(true)),
            |(ans, u, n, c)| {
                Value::Tuple(vec![
                    pairs(ans),
                    Value::Expr(u),
                    Value::Expr(n),
                    Value::Expr(c),
                ])
            },
        ),
        "is_log_deriv_k_t_radical_in_field" => optional(
            prde::is_log_deriv_k_t_radical_in_field(&a(1), &a(2), de, None, Some(&z)),
            |(n, u)| exprs(vec![n, u]),
        ),
        "constant_system" => {
            let list = |i: usize| -> Vec<Expr> { items(&v.args[i]).iter().map(expr).collect() };
            let (rows, cols) = (small(&v.args[1]) as usize, small(&v.args[2]) as usize);
            let gens = std::slice::from_ref(de.t());
            let (b, w) = prde::constant_system(
                &PolyMatrix::new(rows, cols, &list(3), gens),
                &PolyMatrix::new(rows, 1, &list(4), gens),
                de,
            );
            Value::Tuple(vec![matrix(b), matrix(w)])
        }
        _ => v.unknown_op(),
    }
}

#[test]
fn rde_matches_sympy() {
    run_partial("rde", 0, dispatch);
}
