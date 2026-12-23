//! The names, methods and operators of `sympy.combinatorics` (see
//! `parsing::areas`).

use rsympy_num::Int;

use super::perm_af::{Perm, identity};
use super::tensor_can::{self, Component, Dummies, Sym};
use super::{array_form, permutation};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::areas::Area;
use crate::parsing::dispatch::iterate;
use crate::parsing::eval::{Args, index};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{expr, flag, small};

pub(crate) static AREA: Area = Area {
    call,
    call_object,
    attribute,
    eq,
    ..Area::NONE
};

fn is_perm(o: &Obj) -> Option<&Expr> {
    match o {
        Obj::Expr(e) if e.is_cls(C::Permutation) => Some(e),
        _ => None,
    }
}

fn int(i: usize) -> Obj {
    Obj::Int(Int::from(i as i64))
}

fn ints(v: &[usize]) -> Obj {
    Obj::list(v.iter().map(|&i| int(i)).collect())
}

fn number(o: &Obj) -> usize {
    match usize::try_from(small(o, "a position")) {
        Ok(i) => i,
        Err(_) => crate::error::not_ported("a negative position"),
    }
}

fn numbers(o: &Obj) -> Vec<usize> {
    iterate(o).iter().map(number).collect()
}

/// A Permutation, or a list as `_array_form`.
fn perm(o: &Obj) -> Perm {
    match is_perm(o) {
        Some(e) => array_form(e).to_vec(),
        None => numbers(o),
    }
}

fn perms(o: &Obj) -> Vec<Perm> {
    iterate(o).iter().map(perm).collect()
}

fn sym(o: &Obj) -> Sym {
    match o {
        Obj::None => None,
        o => Some(small(o, "a symmetry")),
    }
}

fn dummies(d: &Obj, m: &Obj) -> Dummies {
    match iterate(d).first() {
        Some(Obj::List(_) | Obj::Tuple(_)) => Dummies::Many(
            iterate(d).iter().map(numbers).collect(),
            iterate(m).iter().map(sym).collect(),
        ),
        None if matches!(m, Obj::List(_) | Obj::Tuple(_)) => {
            Dummies::Many(vec![], iterate(m).iter().map(sym).collect())
        }
        _ => Dummies::One(numbers(d), sym(m)),
    }
}

fn component(o: &Obj) -> Component {
    match iterate(o).as_slice() {
        [base, gens, n, s] => Component {
            tuple_base: matches!(base, Obj::Expr(_)),
            base: numbers(base),
            gens: perms(gens),
            n: number(n),
            sym: sym(s),
        },
        _ => crate::error::not_ported("canonicalize with another kind of component"),
    }
}

fn bsgs((base, gens): (Vec<usize>, Vec<Perm>)) -> Obj {
    let gens = gens.into_iter().map(|p| expr(permutation(p))).collect();
    Obj::tuple(vec![ints(&base), Obj::list(gens)])
}

fn perm_or_zero(p: Option<Perm>) -> Obj {
    p.map_or_else(|| int(0), |p| ints(&p))
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.combinatorics.") else {
        return Err(args);
    };
    Ok(match name {
        "permutations.Permutation" => {
            if !args.kw.is_empty() {
                return Err(args);
            }
            match args.pos.as_slice() {
                [Obj::Int(_)] if index(&args.pos[0]).is_some_and(|i| i.signum() >= 0) => {
                    expr(permutation(identity(number(&args.pos[0]) + 1)))
                }
                [Obj::List(v)] => {
                    // a list that is an array form
                    let v: Option<Vec<usize>> = v
                        .borrow()
                        .iter()
                        .map(|o| match o {
                            Obj::Int(i) => i.as_u64().map(|i| i as usize),
                            _ => None,
                        })
                        .collect();
                    let Some(p) = v.filter(|p| (0..p.len()).all(|i| p.contains(&i))) else {
                        return Err(args);
                    };
                    expr(permutation(p))
                }
                [o] if is_perm(o).is_some() => o.clone(),
                _ => return Err(args),
            }
        }
        "tensor_can.perm_af_direct_product" => {
            let [a, b, signed] = args.bind(["gens1", "gens2", "signed"], 2);
            let (a, b) = (a.expect("required"), b.expect("required"));
            let r = tensor_can::perm_af_direct_product(&perms(&a), &perms(&b), flag(signed, true));
            Obj::list(r.iter().map(|p| ints(p)).collect())
        }
        "tensor_can.dummy_sgs" => {
            let [d, s, n] = args
                .bind(["dummies", "sym", "n"], 3)
                .map(|o| o.expect("required"));
            let r = tensor_can::dummy_sgs(&numbers(&d), sym(&s), number(&n));
            Obj::list(r.iter().map(|p| ints(p)).collect())
        }
        "tensor_can.get_symmetric_group_sgs" => {
            let [n, antisym] = args.bind(["n", "antisym"], 1);
            bsgs(tensor_can::get_symmetric_group_sgs(
                number(&n.expect("required")),
                flag(antisym, false),
            ))
        }
        "tensor_can.bsgs_direct_product" => {
            let [b1, g1, b2, g2, signed] =
                args.bind(["base1", "gens1", "base2", "gens2", "signed"], 4);
            let get = |o: &Option<Obj>| o.clone().expect("required");
            bsgs(tensor_can::bsgs_direct_product(
                &numbers(&get(&b1)),
                &perms(&get(&g1)),
                &numbers(&get(&b2)),
                &perms(&get(&g2)),
                flag(signed, true),
            ))
        }
        "tensor_can.canonicalize" | "testutil.canonicalize_naive" => {
            let [g, d, m, v @ ..] = args.pos.as_slice() else {
                return Err(args);
            };
            let v: Vec<Component> = v.iter().map(component).collect();
            let f = if name == "tensor_can.canonicalize" {
                tensor_can::canonicalize
            } else {
                tensor_can::canonicalize_naive
            };
            perm_or_zero(f(&perm(g), &dummies(d, m), &v))
        }
        "testutil.graph_certificate" => {
            let Some(Obj::Dict(d)) = args.pos.first() else {
                return Err(args);
            };
            let gr: Vec<(usize, Vec<usize>)> = d
                .borrow()
                .iter()
                .map(|(k, v)| (number(k), numbers(v)))
                .collect();
            perm_or_zero(tensor_can::graph_certificate(&gr))
        }
        _ => return Err(args),
    })
}

/// `p(*i)`.
fn call_object(o: &Obj, args: Args) -> Result<Obj, Args> {
    let Some(p) = is_perm(o).map(array_form) else {
        return Err(args);
    };
    let n = p.len();
    let i: Option<Vec<usize>> = args
        .pos
        .iter()
        .map(|o| match o {
            Obj::Int(i) => i.as_u64().map(|i| i as usize).filter(|i| *i < n),
            _ => None,
        })
        .collect();
    let Some(i) = i.filter(|_| args.kw.is_empty()) else {
        return Err(args);
    };
    match i[..] {
        [] => Err(args),
        [i] => Ok(int(p[i])),
        _ if (1..i.len()).any(|k| i[..k].contains(&i[k])) => Err(args),
        _ => {
            // self*Permutation(Cycle(*i), size=self.size)
            let mut cycle = identity(n);
            for (k, &a) in i.iter().enumerate() {
                cycle[a] = i[(k + 1) % i.len()];
            }
            Ok(expr(permutation(p.iter().map(|&x| cycle[x]).collect())))
        }
    }
}

fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    let p = array_form(is_perm(o)?);
    Some(match name {
        "_array_form" | "array_form" => ints(p),
        "size" | "_size" => int(p.len()),
        "cyclic_form" => Obj::list(super::cyclic_form(p).iter().map(|c| ints(c)).collect()),
        _ => return None,
    })
}

fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (a, b) {
        (Obj::Expr(x), Obj::Expr(y)) if is_perm(a).or(is_perm(b)).is_some() => Some(x == y),
        _ => None,
    }
}
