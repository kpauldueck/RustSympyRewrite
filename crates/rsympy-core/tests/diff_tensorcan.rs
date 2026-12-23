//! Replays oracle/diff/core_tensorcan.json: `combinatorics.tensor_can` and
//! the permutation groups under it.

mod common;

use std::rc::Rc;

use common::{Value, Vector};
use rsympy_core::combinatorics::group::{Group, P};
use rsympy_core::combinatorics::perm::Af;
use rsympy_core::combinatorics::tensor_can::*;
use rsympy_num::Int;

fn num(v: &Value) -> usize {
    match v {
        Value::Int(i) => i.as_u64().expect("small") as usize,
        _ => panic!("not an int: {v:?}"),
    }
}

fn items(v: &Value) -> &[Value] {
    match v {
        Value::List(v) | Value::Tuple(v) => v,
        _ => panic!("not a list: {v:?}"),
    }
}

fn nums(v: &Value) -> Vec<usize> {
    items(v).iter().map(num).collect()
}

fn lists(v: &Value) -> Vec<Vec<usize>> {
    items(v).iter().map(nums).collect()
}

fn gens(v: &Value) -> Vec<P> {
    lists(v).into_iter().map(Rc::new).collect()
}

fn sym(v: &Value) -> Sym {
    match v {
        Value::None => None,
        v => Some(num(v) as i64),
    }
}

fn flag(v: &Value) -> bool {
    *v == Value::Bool(true)
}

fn int(i: usize) -> Value {
    Value::Int(Int::from(i as i64))
}

fn list(v: &[usize]) -> Value {
    Value::List(v.iter().map(|&i| int(i)).collect())
}

fn list2<T: AsRef<Vec<usize>>>(v: &[T]) -> Value {
    Value::List(v.iter().map(|p| list(p.as_ref())).collect())
}

fn bsgs((b, g): (Vec<usize>, Vec<P>)) -> Value {
    Value::Tuple(vec![list(&b), list2(&g)])
}

fn can(p: Option<Af>) -> Value {
    p.map_or(int(0), |p| list(&p))
}

fn tensor(v: &Vector) -> (Af, Dummies, Vec<Counted>) {
    let dummies = match &v.args[2] {
        Value::List(m) => Dummies::Many(lists(&v.args[1]), m.iter().map(sym).collect()),
        m => Dummies::One(nums(&v.args[1]), sym(m)),
    };
    let comps = items(&v.args[3])
        .iter()
        .map(|c| {
            let c = items(c);
            (nums(&c[0]), gens(&c[1]), num(&c[2]), sym(&c[3]))
        })
        .collect();
    (nums(&v.args[0]), dummies, comps)
}

#[test]
fn tensorcan() {
    common::run("tensorcan", |v| {
        let a = &v.args;
        match v.op.as_str() {
            "canonicalize" => {
                let (g, d, c) = tensor(v);
                can(canonicalize(&g, &d, &c))
            }
            "canonicalize_naive" => {
                let (g, d, c) = tensor(v);
                can(canonicalize_naive(&g, &d, &c))
            }
            "dummy_sgs" => list2(&dummy_sgs(&nums(&a[0]), sym(&a[1]), num(&a[2]))),
            "sym_sgs" => bsgs(symmetric_group_sgs(num(&a[0]), flag(&a[1]))),
            "direct_product" => bsgs(bsgs_direct_product(
                &nums(&a[0]),
                &gens(&a[1]),
                &nums(&a[2]),
                &gens(&a[3]),
                flag(&a[4]),
            )),
            "minimal" => Value::Bool(is_minimal_bsgs(&nums(&a[0]), &gens(&a[1]))),
            "get_minimal" => {
                get_minimal_bsgs(&gens(&a[1])).map_or(Value::None, bsgs)
            }
            "transversals" => Value::List(
                get_transversals(&nums(&a[0]), &gens(&a[1]))
                    .iter()
                    .map(|t| {
                        Value::List(
                            t.items()
                                .map(|(k, p)| Value::Tuple(vec![int(k), list(p)]))
                                .collect(),
                        )
                    })
                    .collect(),
            ),
            "tensor_gens" => {
                let (n, b, g) = tensor_gens(&(nums(&a[0]), gens(&a[1]), lists(&a[2]), sym(&a[3])));
                Value::Tuple(vec![int(n), list(&b), list2(&g)])
            }
            "canonical_free" => list(&canonical_free(
                &nums(&a[0]),
                &gens(&a[1]),
                &nums(&a[2]),
                num(&a[3]),
            )),
            "incremental" => {
                let (b, g, _) = Group::new(gens(&a[0])).schreier_sims_incremental(&nums(&a[1]), None);
                bsgs((b, g))
            }
            "generate" => list2(&Group::new(gens(&a[0])).generate()),
            "graph" => {
                let items: Vec<_> = items(&a[0])
                    .iter()
                    .map(|kv| {
                        let kv = items(kv);
                        (num(&kv[0]), nums(&kv[1]))
                    })
                    .collect();
                can(graph_certificate(&items))
            }
            _ => v.unknown_op(),
        }
    });
}
