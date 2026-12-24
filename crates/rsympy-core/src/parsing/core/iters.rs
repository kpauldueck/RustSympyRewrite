//! `sympy.utilities.enumerative`'s visitors on the state that
//! `multiset_partitions_taocp` yields, and functions that take a `range`.

use crate::error::not_ported;

use super::super::dispatch;
use super::super::eval::{Args, index};
use super::super::instance::Instance;
use super::super::pyobj::Obj;
use super::super::utilities::enumerative;
use super::{int, required};

const COMPONENT: &str = "sympy.utilities.enumerative.PartComponent";

pub(super) const CLASSES: &[&str] = &[COMPONENT];

fn number(o: &Obj) -> i64 {
    (index(o).and_then(|i| i.as_i64())).unwrap_or_else(|| not_ported("a state of this form"))
}

/// `[(ps.c, ps.v) for ps in pstack[f[i]: f[i + 1]] if ps.v > 0]` for each
/// part `i` of `state = [f, lpart, pstack]`.
fn parts(state: &Obj) -> Vec<Vec<(i64, i64)>> {
    let state = dispatch::iterate(state);
    let [f, lpart, pstack] = state.as_slice() else {
        not_ported("a state of this form")
    };
    let f: Vec<usize> = (dispatch::iterate(f).iter())
        .map(|i| number(i) as usize)
        .collect();
    let pstack = dispatch::iterate(pstack);
    let part = |i: usize| {
        (pstack[f[i]..f[i + 1]].iter())
            .map(|p| match p {
                Obj::Inst(p) if p.is(COMPONENT) => (number(&p.get("c")), number(&p.get("v"))),
                _ => not_ported("a state of this form"),
            })
            .filter(|p| p.1 > 0)
            .collect()
    };
    (0..=number(lpart) as usize).map(part).collect()
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.utilities.enumerative.multiset_partitions_taocp" => {
            let [m] = args.bind(["multiplicities"], 1);
            let m: Vec<i64> = dispatch::iterate(&required(m)).iter().map(number).collect();
            // (the states it yields are one list that changes)
            let mut out = vec![];
            enumerative::multiset_partitions_taocp(&m, &mut |s| {
                let component = |p: &enumerative::PartComponent| {
                    let slots = vec![("c", int(p.c as i64)), ("u", int(p.u)), ("v", int(p.v))];
                    Obj::Inst(Instance::new(COMPONENT, Obj::None, slots))
                };
                out.push(Obj::list(vec![
                    Obj::list(s.f.iter().map(|&i| int(i as i64)).collect()),
                    int(s.lpart as i64),
                    Obj::list(s.pstack.iter().map(component).collect()),
                ]));
            });
            Obj::list(out)
        }
        "sympy.utilities.enumerative.factoring_visitor" => {
            let [state, primes] = args.bind(["state", "primes"], 2);
            let primes = dispatch::iterate(&required(primes));
            let factor = |part: Vec<(i64, i64)>| {
                part.into_iter().fold(int(1), |f, (c, v)| {
                    let power = dispatch::binary("**", &primes[c as usize], &int(v));
                    dispatch::binary("*", &f, &power)
                })
            };
            Obj::list(parts(&required(state)).into_iter().map(factor).collect())
        }
        "sympy.utilities.enumerative.list_visitor" => {
            let [state, components] = args.bind(["state", "components"], 2);
            let components = dispatch::iterate(&required(components));
            let list = |part: Vec<(i64, i64)>| {
                let part = part.into_iter();
                let items = part.flat_map(|(c, v)| {
                    std::iter::repeat_n(components[c as usize].clone(), v as usize)
                });
                Obj::list(items.collect())
            };
            Obj::list(parts(&required(state)).into_iter().map(list).collect())
        }
        "sympy.combinatorics.permutations.Permutation" => match args.pos.as_slice() {
            [o @ Obj::PyRange(..)] => {
                args.pos[0] = Obj::list(dispatch::iterate(o));
                dispatch::call(&dispatch::object(target, true), args.pos, args.kw)
            }
            _ => return Err(args),
        },
        "sympy.utilities.iterables.ordered" | "sympy.utilities.iterables.default_sort_key" => {
            crate::ctx::warn_deprecated();
            let name = target.rsplit('.').next().expect("a name");
            super::function_kw(&format!("sympy.core.sorting.{name}"), args)
        }
        "builtins.sorted" => {
            let key = args.kw.iter().position(|(k, v)| {
                k == "key"
                    && matches!(v, Obj::Entry(e)
                        if e.target == "sympy.utilities.iterables.default_sort_key")
            });
            let Some(i) = key else {
                return Err(args);
            };
            crate::ctx::warn_deprecated();
            args.kw[i].1 = dispatch::object("sympy.core.sorting.default_sort_key", false);
            super::function_kw(target, args)
        }
        _ => return Err(args),
    })
}
