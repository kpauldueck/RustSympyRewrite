//! `sympy.polys.subresultants_qq_zz` for the evaluator.

use std::cell::RefCell;
use std::rc::Rc;

use super::areas::Area;
use super::eval::{Args, type_name};
use super::pyobj::Obj;
use super::routes_domains::items;
use super::routes_poly::small;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::polys::subresultants_qq_zz::{self as sr, M, V};

pub(super) const AREA: Area = Area { call, ..Area::NONE };

fn matrix(m: &M) -> Obj {
    Obj::Matrix(Rc::new(RefCell::new(m.to_mat())))
}

fn matrix_arg(o: &Obj) -> M {
    match o {
        Obj::Matrix(m) => M::of(&m.borrow()),
        o => not_ported(format!("a {} for a matrix", type_name(o))),
    }
}

fn list(v: Vec<V>) -> Obj {
    Obj::list(v.into_iter().map(|v| v.0).collect())
}

fn polys(o: &Obj) -> Vec<V> {
    let v = items(o).unwrap_or_else(|| not_ported("a sequence of this type"));
    v.into_iter().map(V).collect()
}

/// `f(p, q, x)` with a list as the result.
type Sequence = fn(&V, &V, &V) -> Vec<V>;

fn sequence(name: &str) -> Option<Sequence> {
    Some(match name {
        "subresultants_sylv" => sr::subresultants_sylv,
        "modified_subresultants_sylv" => sr::modified_subresultants_sylv,
        "subresultants_bezout" => |p, q, x| sr::subresultants_bezout(p, q, x, false),
        "modified_subresultants_bezout" => |p, q, x| sr::subresultants_bezout(p, q, x, true),
        "sturm_q" => |p, q, x| sr::sturm_q(p, q, x, false),
        "euclid_pg" => sr::euclid_pg,
        "euclid_q" => |p, q, x| sr::sturm_q(p, q, x, true),
        "euclid_amv" => sr::euclid_amv,
        "modified_subresultants_pg" => sr::modified_subresultants_pg,
        "subresultants_pg" => sr::subresultants_pg,
        "subresultants_amv_q" => sr::subresultants_amv_q,
        "subresultants_amv" => sr::subresultants_amv,
        "modified_subresultants_amv" => sr::modified_subresultants_amv,
        "subresultants_rem" => sr::subresultants_rem,
        "subresultants_vv_2" => sr::subresultants_vv_2,
        _ => return None,
    })
}

/// `f(p, q, x)` with one value as the result.
fn value(name: &str) -> Option<fn(&V, &V, &V) -> V> {
    Some(match name {
        "res" => sr::res,
        "res_q" => sr::res_q,
        "res_z" => sr::res_z,
        "rem_z" => sr::rem_z,
        "quo_z" => sr::quo_z,
        _ => return None,
    })
}

/// `rotate(L, k)` of a list or of a matrix with one row.
fn rotate(l: &Obj, k: i64, right: bool) -> Obj {
    match l {
        Obj::List(l) => {
            let l = l.borrow();
            Obj::list(if right {
                sr::rotate_r(&l, k)
            } else {
                sr::rotate_l(&l, k)
            })
        }
        l => {
            let row: Vec<Expr> = matrix_arg(l).rows.concat();
            if row.is_empty() {
                return Obj::list(vec![]);
            }
            let row = if right {
                sr::rotate_r(&row, k)
            } else {
                sr::rotate_l(&row, k)
            };
            matrix(&M {
                cols: row.len(),
                rows: vec![row],
            })
        }
    }
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.polys.subresultants_qq_zz.") else {
        return Err(args);
    };
    let need = |o: Option<Obj>| V(o.expect("required"));
    let method = |o: Option<Obj>, default: i64| o.map_or(default, |o| small(&o));
    // (the first two are called p and q or f and g)
    let first = if args.kw.iter().any(|(k, _)| k == "f" || k == "g") {
        ["f", "g"]
    } else {
        ["p", "q"]
    };
    if let Some(f) = sequence(name) {
        let [p, q, x] = args.bind([first[0], first[1], "x"], 3).map(need);
        return Ok(list(f(&p, &q, &x)));
    }
    if let Some(f) = value(name) {
        let [p, q, x] = args.bind([first[0], first[1], "x"], 3).map(need);
        return Ok(f(&p, &q, &x).0);
    }
    Ok(match name {
        "sturm_pg" | "sturm_amv" | "subresultants_vv" | "sylvester" => {
            let [p, q, x, m] = args.bind([first[0], first[1], "x", "method"], 3);
            let [p, q, x] = [p, q, x].map(need);
            match name {
                "sturm_pg" => list(sr::sturm_pg(&p, &q, &x, method(m, 0))),
                "sturm_amv" => list(sr::sturm_amv(&p, &q, &x, method(m, 0))),
                "subresultants_vv" => list(sr::subresultants_vv(&p, &q, &x, method(m, 0))),
                _ => matrix(&sr::sylvester(&p, &q, &x, method(m, 1))),
            }
        }
        "bezout" => {
            let [p, q, x, m] = args.bind(["p", "q", "x", "method"], 3);
            let [p, q, x] = [p, q, x].map(need);
            let prs = matches!(&m, Some(Obj::Str(s)) if &**s == "prs");
            matrix(&sr::bezout(&p, &q, &x, prs))
        }
        "backward_eye" => {
            let [n] = args.bind(["n"], 1).map(need);
            let n = usize::try_from(small(&n.0))
                .unwrap_or_else(|_| not_ported("backward_eye of a negative number"));
            matrix(&sr::backward_eye(n))
        }
        "process_matrix_output" | "sign_seq" => {
            let [seq, x] = args.bind(["poly_seq", "x"], 2).map(need);
            let seq = polys(&seq.0);
            if name == "sign_seq" {
                list(sr::sign_seq(&seq, &x))
            } else if seq.len() < 2 {
                not_ported("process_matrix_output of a short list");
            } else {
                list(sr::process_matrix_output(&seq, &x))
            }
        }
        "compute_sign" => {
            let [base, expo] = args.bind(["base", "expo"], 2).map(need);
            sr::compute_sign(&base, &expo).0
        }
        "pivot" => {
            let [m, i, j] = args.bind(["M", "i", "j"], 3).map(need);
            let at = |v: &V| {
                usize::try_from(small(&v.0)).unwrap_or_else(|_| not_ported("a negative index"))
            };
            matrix(&sr::pivot(&matrix_arg(&m.0), at(&i), at(&j)))
        }
        "rotate_r" | "rotate_l" => {
            let [l, k] = args.bind(["L", "k"], 2).map(need);
            rotate(&l.0, small(&k.0), name == "rotate_r")
        }
        _ => return Err(args),
    })
}
