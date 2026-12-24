//! The objects of `sympy.utilities.enumerative`: `PartComponent` and
//! `MultisetPartitionTraverser`, and the functions that read a state.
//!
//! The algorithms are in [`super::enumerative`]; here an object's
//! attributes are read into its [`State`] and written back.

use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, index, type_name};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{ObjectArea, isinstance};
use crate::parsing::pyobj::{Obj, PyIter};

use super::enumerative::{Counts, PartComponent, Seen, State};
use super::generator;

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.utilities.enumerative.",
    method,
    function,
    ..ObjectArea::NONE
};

const COMPONENT: &str = "sympy.utilities.enumerative.PartComponent";

fn small(o: &Obj) -> i64 {
    index(o)
        .and_then(|i| i.as_i64())
        .unwrap_or_else(|| not_ported(format!("a {} as a multiplicity", type_name(o))))
}

fn component(p: &PartComponent) -> Obj {
    Obj::Inst(Inst::new(
        COMPONENT,
        Obj::None,
        vec![("c", int(p.c as i64)), ("u", int(p.u)), ("v", int(p.v))],
    ))
}

/// `[f, lpart, pstack]`.
fn state_list(s: &State) -> Obj {
    let f = s.f.iter().map(|&i| int(i as i64)).collect();
    let pstack = s.pstack.iter().map(component).collect();
    Obj::list(vec![Obj::list(f), int(s.lpart as i64), Obj::list(pstack)])
}

/// The state that [`state_list`] wrote.
fn read_state(o: &Obj) -> State {
    let v = dispatch::iterate(o);
    let [f, lpart, pstack] = v.as_slice() else {
        raise(ErrorKind::ValueError, "not three values to unpack");
    };
    State {
        f: dispatch::iterate(f)
            .iter()
            .map(|i| small(i) as usize)
            .collect(),
        lpart: small(lpart) as usize,
        pstack: dispatch::iterate(pstack).iter().map(read_part).collect(),
        ..State::default()
    }
}

fn read_part(o: &Obj) -> PartComponent {
    PartComponent {
        c: small(&o.attr("c")) as usize,
        u: small(&o.attr("u")),
        v: small(&o.attr("v")),
    }
}

/// Runs `f` on the state of `t`, and gives `t` what it has become.
fn on_state<T>(t: &Rc<Inst>, f: impl FnOnce(&mut State) -> T) -> T {
    let mut s = State {
        k1: small(&t.get("k1")),
        k2: small(&t.get("k2")),
        p1: small(&t.get("p1")),
        discarded: small(&t.get("discarded")),
        ..State::default()
    };
    let out = f(&mut s);
    for (name, v) in [
        ("k1", s.k1),
        ("k2", s.k2),
        ("p1", s.p1),
        ("discarded", s.discarded),
    ] {
        t.set(name, int(v));
    }
    // (nothing was enumerated: the lists stay)
    if !s.f.is_empty() {
        let v = dispatch::iterate(&state_list(&s));
        for (name, v) in ["f", "lpart", "pstack"].into_iter().zip(v) {
            t.set(name, v);
        }
    }
    out
}

fn key(k: &[i64]) -> Obj {
    Obj::tuple(k.iter().map(|&i| int(i)).collect())
}

fn multiplicities(o: Option<Obj>) -> Vec<i64> {
    let v: Vec<i64> = dispatch::iterate(&required(o)).iter().map(small).collect();
    if v.iter().any(|&i| i < 0) {
        not_ported("negative multiplicities");
    }
    if v.iter().sum::<i64>() == 0 {
        raise(ErrorKind::IndexError, "list assignment index out of range");
    }
    v
}

/// What goes through the states, and gives each to a function.
type Walk<'a> = dyn FnMut(&mut State, &mut dyn FnMut(&State)) + 'a;

fn required(o: Option<Obj>) -> Obj {
    o.expect("a required argument")
}

fn method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    if owner == COMPONENT {
        return part_method(name, obj, args);
    }
    let states = |f: &mut Walk<'_>| {
        let mut out = Vec::new();
        on_state(obj, |s| f(s, &mut |s| out.push(state_list(s))));
        generator(out)
    };
    Some(match name {
        "__init__" => {
            args.bind::<0>([], 0);
            obj.set("debug", Obj::Bool(false));
            for name in ["k1", "k2", "p1"] {
                obj.set(name, int(0));
            }
            obj.set("pstack", Obj::None);
            obj.set("f", Obj::None);
            obj.set("lpart", int(0));
            obj.set("discarded", int(0));
            obj.set("dp_stack", Obj::list(vec![]));
            if obj.find("dp_map").is_none() {
                obj.set("dp_map", dict(vec![]));
            }
            Obj::None
        }
        "enum_all" => {
            let m = multiplicities(args.bind(["multiplicities"], 1)[0].take());
            states(&mut |s, visit| s.enum_all(&m, visit))
        }
        "enum_small" => {
            let [m, ub] = args.bind(["multiplicities", "ub"], 2);
            let (m, ub) = (multiplicities(m), small(&required(ub)));
            states(&mut |s, visit| s.enum_small(&m, ub, visit))
        }
        "enum_large" => {
            let [m, lb] = args.bind(["multiplicities", "lb"], 2);
            let (m, lb) = (multiplicities(m), small(&required(lb)));
            states(&mut |s, visit| s.enum_large(&m, lb, visit))
        }
        "enum_range" => {
            let [m, lb, ub] = args.bind(["multiplicities", "lb", "ub"], 3);
            let m = multiplicities(m);
            let (lb, ub) = (small(&required(lb)), small(&required(ub)));
            states(&mut |s, visit| s.enum_range(&m, lb, ub, visit))
        }
        "count_partitions_slow" => {
            let m = multiplicities(args.bind(["multiplicities"], 1)[0].take());
            let n = int(on_state(obj, |s| s.count_partitions_slow(&m)));
            obj.set("pcount", n.clone());
            n
        }
        "count_partitions" => {
            let m = multiplicities(args.bind(["multiplicities"], 1)[0].take());
            let numbers = |k: &Obj| dispatch::iterate(k).iter().map(small).collect();
            let map = obj.get("dp_map");
            let map: Vec<Seen> = map
                .as_dict()
                .borrow()
                .iter()
                .map(|(k, v)| (numbers(k), small(v)))
                .collect();
            let mut counts = Counts::new(map);
            let n = int(on_state(obj, |s| s.count_partitions(&m, &mut counts)));
            let seen = |(k, n): &Seen| Obj::tuple(vec![key(k), int(*n)]);
            let stack = counts.dp_stack.iter();
            obj.set(
                "dp_stack",
                Obj::list(
                    stack
                        .map(|v| Obj::list(v.iter().map(seen).collect()))
                        .collect(),
                ),
            );
            let map = counts.dp_map.iter();
            obj.set(
                "dp_map",
                dict(map.map(|(k, n)| (key(k), int(*n))).collect()),
            );
            obj.set("pcount", n.clone());
            n
        }
        _ => return None,
    })
}

fn dict(v: Vec<(Obj, Obj)>) -> Obj {
    Obj::Dict(Rc::new(std::cell::RefCell::new(v)))
}

fn part_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let part = |o: &Rc<Inst>| ["c", "u", "v"].map(|n| o.get(n));
    Some(match name {
        "__init__" => {
            args.bind::<0>([], 0);
            for name in ["c", "u", "v"] {
                obj.set(name, int(0));
            }
            Obj::None
        }
        "__repr__" => {
            let [c, u, v] = part(obj).map(|o| small(&o));
            Obj::str(&format!("c:{c} u:{u} v:{v}"))
        }
        "__eq__" | "__ne__" => {
            let [other] = args.bind(["other"], 1).map(required);
            let same = match &other {
                Obj::Inst(o) if isinstance(&other, COMPONENT) => {
                    read_part(&Obj::Inst(obj.clone())) == read_part(&Obj::Inst(o.clone()))
                }
                _ => false,
            };
            Obj::Bool(same == (name == "__eq__"))
        }
        _ => return None,
    })
}

fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path.rsplit('.').next()? {
        "multiset_partitions_taocp" => {
            let m = multiplicities(args.bind(["multiplicities"], 1)[0].take());
            let states = super::enumerative::states(&m).map(|s| state_list(&s));
            Obj::Iter(Rc::new(PyIter::new(states)))
        }
        "part_key" => {
            let [part] = args.bind(["part"], 1).map(required);
            let v = dispatch::iterate(&part);
            Obj::tuple(v.iter().flat_map(|o| [o.attr("u"), o.attr("v")]).collect())
        }
        "list_visitor" => {
            let [state, components] = args.bind(["state", "components"], 2).map(required);
            let part = |part: Vec<(usize, i64)>| {
                let items = part.into_iter().flat_map(|(c, n)| {
                    let item = dispatch::subscript(&components, &int(c as i64));
                    vec![item; n as usize]
                });
                Obj::list(items.collect())
            };
            Obj::list(read_state(&state).parts().into_iter().map(part).collect())
        }
        "factoring_visitor" => {
            let [state, primes] = args.bind(["state", "primes"], 2).map(required);
            let factor = |part: Vec<(usize, i64)>| {
                part.into_iter().fold(Obj::Int(Int::ONE), |a, (c, n)| {
                    let p = dispatch::subscript(&primes, &int(c as i64));
                    dispatch::binary("*", &a, &dispatch::binary("**", &p, &int(n)))
                })
            };
            Obj::list(read_state(&state).parts().into_iter().map(factor).collect())
        }
        _ => return None,
    })
}
