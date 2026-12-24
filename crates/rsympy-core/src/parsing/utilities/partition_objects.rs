//! The objects of `sympy.utilities.enumerative`: `PartComponent`, the
//! `MultisetPartitionTraverser` and the visitors.
//!
//! Like SymPy's, a generator yields the same `f` and `pstack` again and
//! again and goes on to change them, so `list(g)` holds the last state many
//! times over; use each state (`list_visitor`) before asking for the next.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_num::Int;

use super::enumerative::{self, DpMap, Generator, Level, PartComponent, State, Which};
use super::small;
use crate::error::{ErrorKind, catch, not_ported, raise, reraise};
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{self, Args, py_eq, type_name};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::{self, ObjectArea};
use crate::parsing::pyobj::{Obj, PyIter};

pub(crate) const PART: &str = "sympy.utilities.enumerative.PartComponent";
pub(crate) const TRAVERSER: &str = "sympy.utilities.enumerative.MultisetPartitionTraverser";

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.utilities.enumerative.",
    method: |owner, name, obj, args| match owner {
        PART => part_method(name, obj, args),
        TRAVERSER => traverser_method(name, obj, args),
        _ => None,
    },
    function,
    ..ObjectArea::NONE
};

/// A Python int; SymPy's numbers would stay what they are in the results.
fn py_int(o: &Obj, what: &str) -> i64 {
    match o {
        Obj::Int(_) => small(o, what),
        _ => not_ported(format!("{what} that is a {}", type_name(o))),
    }
}

fn list(items: Vec<Obj>) -> Obj {
    Obj::list(items)
}

// ---------------------------------------------------------------------------
// PartComponent

fn new_part(p: PartComponent) -> Obj {
    let attributes = vec![("c", int(p.c)), ("u", int(p.u)), ("v", int(p.v))];
    Obj::Inst(Inst::new(PART, Obj::None, attributes))
}

fn part_inst(o: &Obj) -> &Rc<Inst> {
    match o {
        Obj::Inst(i) if i.is(PART) => i,
        o => not_ported(format!("a part with a {}", type_name(o))),
    }
}

fn read_part(o: &Obj) -> PartComponent {
    let i = part_inst(o);
    let get = |name: &str| py_int(&i.attr(name), "a PartComponent's number");
    PartComponent {
        c: get("c"),
        u: get("u"),
        v: get("v"),
    }
}

/// Changes the object to `p`.
fn write_part(o: &Obj, p: PartComponent) {
    let i = part_inst(o);
    i.set("c", int(p.c));
    i.set("u", int(p.u));
    i.set("v", int(p.v));
}

fn part_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "__init__" => {
            let [] = args.bind([], 0);
            write_part(&Obj::Inst(obj.clone()), PartComponent::default());
            Obj::None
        }
        "__repr__" => {
            let PartComponent { c, u, v } = read_part(&Obj::Inst(obj.clone()));
            Obj::str(&format!("c:{c} u:{u} v:{v}"))
        }
        "__eq__" | "__ne__" => {
            let [other] = args.bind(["other"], 1);
            let other = other.expect("required");
            let same = protocol::isinstance(&other, obj.path())
                && ["c", "u", "v"]
                    .iter()
                    .all(|n| py_eq(&obj.attr(n), &eval::getattr(&other, n)));
            Obj::Bool(same == (name == "__eq__"))
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// a State and its objects

/// `len(multiplicities)` ints.
fn multiplicities(o: &Obj) -> Vec<i64> {
    match o {
        Obj::List(_) | Obj::Tuple(_) => dispatch::iterate(o)
            .iter()
            .map(|k| py_int(k, "a multiplicity"))
            .collect(),
        o => not_ported(format!("multiplicities in a {}", type_name(o))),
    }
}

/// The items of `f` and `pstack`.
fn arrays(f: &Obj, pstack: &Obj) -> (Vec<i64>, Vec<PartComponent>) {
    let f = f.as_list().borrow();
    let f = f.iter().map(|i| py_int(i, "an index")).collect();
    let pstack = pstack.as_list().borrow();
    (f, pstack.iter().map(read_part).collect())
}

/// Writes the items into the same objects.
fn write_arrays(s: &State, f: &Obj, pstack: &Obj) {
    *f.as_list().borrow_mut() = s.f.iter().map(|i| int(*i)).collect();
    for (o, p) in pstack.as_list().borrow().iter().zip(&s.pstack) {
        write_part(o, *p);
    }
}

fn new_arrays(s: &State) -> (Obj, Obj) {
    (
        list(s.f.iter().map(|i| int(*i)).collect()),
        list(s.pstack.iter().map(|p| new_part(*p)).collect()),
    )
}

const COUNTERS: [&str; 5] = ["k1", "k2", "p1", "lpart", "discarded"];

/// What `self` holds.
fn load(obj: &Rc<Inst>) -> State {
    let [k1, k2, p1, lpart, discarded] =
        COUNTERS.map(|n| py_int(&obj.attr(n), "a traverser's counter"));
    let (f, pstack) = match (obj.attr("f"), obj.attr("pstack")) {
        (Obj::None, _) | (_, Obj::None) => (vec![], vec![]),
        (f, pstack) => arrays(&f, &pstack),
    };
    if obj.attr("debug").truthy() {
        not_ported("MultisetPartitionTraverser with debug");
    }
    State {
        f,
        lpart,
        pstack,
        k1,
        k2,
        p1,
        discarded,
        pcount: Int::from(0),
        made: false,
    }
}

fn store(obj: &Rc<Inst>, s: &State) {
    if s.made {
        let (f, pstack) = new_arrays(s);
        obj.set("pstack", pstack);
        obj.set("f", f);
    } else if !matches!(obj.attr("f"), Obj::None) {
        write_arrays(s, &obj.attr("f"), &obj.attr("pstack"));
    }
    let values = [s.k1, s.k2, s.p1, s.lpart, s.discarded];
    for (name, v) in COUNTERS.iter().zip(values) {
        obj.set(name, int(v));
    }
}

/// Runs `f` on the state of `self`, which also changes if `f` raises.
fn with_state<T>(obj: &Rc<Inst>, f: impl FnOnce(&mut State) -> T) -> T {
    let mut s = load(obj);
    let r = catch(|| f(&mut s));
    store(obj, &s);
    r.unwrap_or_else(|e| reraise(e))
}

/// The methods `decrement_part*(part, ...)`: `f` changes the parts.
fn with_part<T>(part: &Obj, f: impl FnOnce(&mut [PartComponent]) -> T) -> T {
    let objects = part.as_list().borrow().clone();
    let twice = |(i, o): (usize, &Obj)| {
        objects[..i]
            .iter()
            .any(|p| Rc::ptr_eq(part_inst(p), part_inst(o)))
    };
    if objects.iter().enumerate().any(twice) {
        not_ported("a part that has one PartComponent twice");
    }
    let mut items: Vec<PartComponent> = objects.iter().map(read_part).collect();
    let r = f(&mut items);
    for (o, p) in objects.iter().zip(items) {
        write_part(o, p);
    }
    r
}

// ---------------------------------------------------------------------------
// MultisetPartitionTraverser

fn traverser_method(name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    let one = |args: &mut Args| {
        let [m] = args.bind(["multiplicities"], 1);
        m.expect("required")
    };
    let given = |o: Option<Obj>| py_int(&o.expect("required"), "a bound");
    Some(match name {
        "__init__" => {
            let [] = args.bind([], 0);
            obj.set("debug", Obj::Bool(false));
            for name in ["k1", "k2", "p1"] {
                obj.set(name, int(0));
            }
            obj.set("pstack", Obj::None);
            obj.set("f", Obj::None);
            obj.set("lpart", int(0));
            obj.set("discarded", int(0));
            obj.set("dp_stack", list(vec![]));
            if obj.find("dp_map").is_none() {
                obj.set("dp_map", Obj::dict(vec![]));
            }
            Obj::None
        }
        "db_trace" => {
            let [_msg] = args.bind(["msg"], 1);
            if obj.attr("debug").truthy() {
                not_ported("MultisetPartitionTraverser with debug");
            }
            Obj::None
        }
        "_initialize_enumeration" => {
            let m = multiplicities(&one(args));
            with_state(obj, |s| s.initialize(&m));
            Obj::None
        }
        "spread_part_multiplicity" => {
            let [] = args.bind([], 0);
            Obj::Bool(with_state(obj, State::spread))
        }
        "top_part" => {
            let [] = args.bind([], 0);
            let top = load(obj).top();
            let pstack = obj.attr("pstack");
            let part = pstack.as_list().borrow()[top].to_vec();
            list(part)
        }
        "decrement_part" => {
            let [part] = args.bind(["part"], 1);
            Obj::Bool(with_part(
                &part.expect("required"),
                enumerative::decrement_part,
            ))
        }
        "decrement_part_small" => {
            let [part, ub] = args.bind(["part", "ub"], 2);
            let (part, ub) = (part.expect("required"), given(ub));
            Obj::Bool(decrement_part_small(obj, &part, ub))
        }
        "decrement_part_large" => {
            let [part, amt, lb] = args.bind(["part", "amt", "lb"], 3);
            let (part, amt, lb) = (part.expect("required"), given(amt), given(lb));
            Obj::Bool(decrement_part_large(obj, &part, amt, lb))
        }
        "decrement_part_range" => {
            let [part, lb, ub] = args.bind(["part", "lb", "ub"], 3);
            let (part, lb, ub) = (part.expect("required"), given(lb), given(ub));
            Obj::Bool(
                decrement_part_small(obj, &part, ub) && decrement_part_large(obj, &part, 0, lb),
            )
        }
        "enum_all" => enumerate(obj, Which::All, one(args)),
        "enum_small" => {
            let [m, ub] = args.bind(["multiplicities", "ub"], 2);
            enumerate(obj, Which::Small(given(ub)), m.expect("required"))
        }
        "enum_large" => {
            let [m, lb] = args.bind(["multiplicities", "lb"], 2);
            enumerate(obj, Which::Large(given(lb)), m.expect("required"))
        }
        "enum_range" => {
            let [m, lb, ub] = args.bind(["multiplicities", "lb", "ub"], 3);
            let which = Which::Range(given(lb), given(ub));
            enumerate(obj, which, m.expect("required"))
        }
        "count_partitions_slow" => {
            let m = multiplicities(&one(args));
            obj.set("pcount", int(0));
            with_state(obj, |s| {
                let r = catch(|| s.count_slow(&m));
                obj.set("pcount", Obj::Int(s.pcount.clone()));
                r.unwrap_or_else(|e| reraise(e));
            });
            obj.attr("pcount")
        }
        "count_partitions" => count_partitions(obj, &multiplicities(&one(args))),
        _ => return None,
    })
}

fn decrement_part_small(obj: &Rc<Inst>, part: &Obj, ub: i64) -> bool {
    // (the part's objects may be those of pstack: the counters alone are
    // stored)
    let mut s = load(obj);
    let r = with_part(part, |p| s.decrement_part_small(p, ub));
    for (name, v) in [("k1", s.k1), ("k2", s.k2), ("p1", s.p1)] {
        obj.set(name, int(v));
    }
    r
}

fn decrement_part_large(obj: &Rc<Inst>, part: &Obj, amt: i64, lb: i64) -> bool {
    let lpart = py_int(&obj.attr("lpart"), "a traverser's counter");
    with_part(part, |p| {
        enumerative::decrement_part_large(p, lpart, amt, lb)
    })
}

/// A generator method: it works on what `self` holds when it goes on.
fn enumerate(obj: &Rc<Inst>, which: Which, given: Obj) -> Obj {
    let obj = obj.clone();
    let mut generator: Option<Generator> = None;
    let mut over = false;
    Obj::Iter(Rc::new(PyIter::new(std::iter::from_fn(move || {
        if over {
            return None;
        }
        // (over if this raises)
        over = true;
        let g = generator.get_or_insert_with(|| Generator::new(which, multiplicities(&given)));
        if !with_state(&obj, |s| g.resume(s)) {
            return None;
        }
        over = false;
        Some(list(["f", "lpart", "pstack"].map(|n| obj.attr(n)).to_vec()))
    }))))
}

/// `count_partitions(multiplicities)`.
fn count_partitions(obj: &Rc<Inst>, m: &[i64]) -> Obj {
    let key_obj = |k: &[i64]| Obj::tuple(k.iter().map(|i| int(*i)).collect());
    let dp_map = obj.attr("dp_map");
    let mut map = DpMap::default();
    for (k, n) in dp_map.as_dict().borrow().iter() {
        let (Obj::Tuple(k), Obj::Int(n)) = (k, n) else {
            not_ported("a dp_map with other items");
        };
        let k = k.iter().map(|i| py_int(i, "a part's key")).collect();
        map.set(k, n.clone());
    }
    let mut stack: Vec<Level> = vec![];
    obj.set("pcount", int(0));
    let r = catch(|| {
        with_state(obj, |s| {
            let r = catch(|| s.count(m, &mut stack, &mut map));
            obj.set("pcount", Obj::Int(s.pcount.clone()));
            r.unwrap_or_else(|e| reraise(e));
        });
    });
    let level = |l: &Level| {
        let pair = |(k, n): &(Vec<i64>, Int)| Obj::tuple(vec![key_obj(k), Obj::Int(n.clone())]);
        list(l.iter().map(pair).collect())
    };
    obj.set("dp_stack", list(stack.iter().map(level).collect()));
    *dp_map.as_dict().borrow_mut() = map
        .items
        .iter()
        .map(|(k, n)| (key_obj(k), Obj::Int(n.clone())))
        .collect();
    r.unwrap_or_else(|e| reraise(e));
    obj.attr("pcount")
}

// ---------------------------------------------------------------------------
// functions

/// `multiset_partitions_taocp(multiplicities)`.
fn taocp(given: Obj) -> Obj {
    struct Running {
        g: Generator,
        s: State,
        f: Obj,
        pstack: Obj,
    }
    let running: RefCell<Option<Running>> = RefCell::new(None);
    let mut over = false;
    Obj::Iter(Rc::new(PyIter::new(std::iter::from_fn(move || {
        if over {
            return None;
        }
        over = true;
        let mut running = running.borrow_mut();
        let go_on = if let Some(r) = running.as_mut() {
            (r.s.f, r.s.pstack) = arrays(&r.f, &r.pstack);
            let result = catch(|| r.g.resume(&mut r.s));
            write_arrays(&r.s, &r.f, &r.pstack);
            result.unwrap_or_else(|e| reraise(e))
        } else {
            let mut g = Generator::new(Which::Taocp, multiplicities(&given));
            let mut s = State::default();
            let go_on = g.resume(&mut s);
            let (f, pstack) = new_arrays(&s);
            *running = Some(Running { g, s, f, pstack });
            go_on
        };
        let r = running.as_ref().filter(|_| go_on)?;
        over = false;
        Some(list(vec![r.f.clone(), int(r.s.lpart), r.pstack.clone()]))
    }))))
}

/// `(ps.c, ps.v)` of the parts of a state, those with `ps.v > 0`.
fn state_parts(state: &Obj) -> Vec<Vec<(Obj, i64)>> {
    let v = dispatch::iterate(state);
    let [f, lpart, pstack] = v.as_slice() else {
        raise(ErrorKind::ValueError, "a state has three items");
    };
    let f = |i: i64| py_int(&eval::subscript(f, &int(i)), "an index");
    let pstack = pstack.as_list().borrow();
    (0..=py_int(lpart, "lpart"))
        .map(|i| {
            pstack[enumerative::slice(pstack.len(), f(i), f(i + 1))]
                .iter()
                .map(|ps| (part_inst(ps).attr("c"), read_part(ps).v))
                .filter(|(_, v)| *v > 0)
                .collect()
        })
        .collect()
}

fn function(path: &str, args: &mut Args) -> Option<Obj> {
    Some(match path.strip_prefix(OBJECTS.prefix)? {
        "multiset_partitions_taocp" => {
            let [m] = args.bind(["multiplicities"], 1);
            taocp(m.expect("required"))
        }
        "factoring_visitor" => {
            let [state, primes] = args.bind(["state", "primes"], 2);
            let (state, primes) = (state.expect("required"), primes.expect("required"));
            let factor = |part: Vec<(Obj, i64)>| {
                part.into_iter().fold(int(1), |factor, (c, v)| {
                    let power = eval::binop(Kind::Pow, &eval::subscript(&primes, &c), &int(v));
                    eval::binop(Kind::Mult, &factor, &power)
                })
            };
            list(state_parts(&state).into_iter().map(factor).collect())
        }
        "list_visitor" => {
            let [state, components] = args.bind(["state", "components"], 2);
            let (state, components) = (state.expect("required"), components.expect("required"));
            let part = |part: Vec<(Obj, i64)>| {
                let repeated = |(c, v): (Obj, i64)| {
                    vec![eval::subscript(&components, &c); usize::try_from(v).expect("positive")]
                };
                list(part.into_iter().flat_map(repeated).collect())
            };
            list(state_parts(&state).into_iter().map(part).collect())
        }
        "part_key" => {
            let [part] = args.bind(["part"], 1);
            let part = dispatch::iterate(&part.expect("required"));
            let part: Vec<PartComponent> = part.iter().map(read_part).collect();
            let key = enumerative::part_key(&part);
            Obj::tuple(key.into_iter().map(int).collect())
        }
        _ => return None,
    })
}
