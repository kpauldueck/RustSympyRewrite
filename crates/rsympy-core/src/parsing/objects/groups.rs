//! `PermutationGroup`, `Coset`, `SymmetricPermutationGroup`, the groups with
//! names and the helpers of `combinatorics.util` and `testutil`.

use rsympy_num::HashSet;

use rsympy_num::Int;

use crate::combinatorics::group::{self as gr, Group, P, Prec, Transversal};
use crate::combinatorics::named;
use crate::combinatorics::perm::{self as pm};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::parsing::dispatch;

use super::super::eval::{Args, index, py_eq, sympify_strict, type_error};
use super::super::routes::{as_int, expr, flag, given};
use super::perm::{af, af_obj, array_form, point, point_obj, points, usizes};
use super::random::Random;
use super::*;

pub(crate) const GROUP: &str = "sympy.combinatorics.perm_groups.PermutationGroup";
pub(super) const COSET: &str = "sympy.combinatorics.perm_groups.Coset";
pub(super) const SYMMETRIC: &str = "sympy.combinatorics.perm_groups.SymmetricPermutationGroup";

pub(super) fn p_obj(p: &P) -> Obj {
    af_obj(p.to_vec())
}

pub(super) fn p(o: &Obj) -> P {
    Rc::new(af(o))
}

pub(super) fn ps(o: &Obj) -> Vec<P> {
    items(o).iter().map(p).collect()
}

pub(super) fn ps_obj(v: &[P]) -> Obj {
    Obj::list(v.iter().map(p_obj).collect())
}

/// The object for a group; it keeps what was computed.
pub(in crate::parsing) fn obj(g: &Group) -> Obj {
    let i = Instance::plain(GROUP, g.gens.iter().map(p_obj).collect());
    i.cached(|| g.clone());
    Obj::Inst(i)
}

fn objs(v: &[Group]) -> Obj {
    Obj::list(v.iter().map(obj).collect())
}

/// The group of a `PermutationGroup` object.
pub(super) fn read(i: &Rc<Instance>) -> Group {
    let g = i.cached(|| Group::with(i.args().iter().map(p).collect(), false, None));
    (*g).clone()
}

/// `PermutationGroup(*args)` with what it remembers of its own answers, as far
/// as that changes the type or the way of later ones.
pub(crate) fn with_state(args: Vec<Obj>, state: &[(String, Obj)]) -> Obj {
    const CHOSEN: [&str; 3] = ["_elements", "_random_gens", "_fp_presentation"];
    let i = Instance::plain(GROUP, args);
    let g = read(&i);
    let get = |name: &str| {
        let v = state.iter().find(|(k, _)| k == name).map(|(_, v)| v);
        v.filter(|v| v.truthy())
    };
    if get("_base").is_some() || get("_strong_gens").is_some() {
        let all = [
            "_base",
            "_strong_gens",
            "_strong_gens_slp",
            "_basic_orbits",
            "_transversals",
            "_transversal_slp",
        ]
        .map(|name| match get(name) {
            Some(v) => v,
            None => not_ported(format!("a PermutationGroup without {name}")),
        });
        g.set_bsgs(read_bsgs(g.degree, all));
    }
    for (k, v) in state {
        match (k.as_str(), v) {
            (_, Obj::None) => {}
            ("_is_sym", Obj::Bool(b)) => g.is_sym.set(Some(*b)),
            ("_is_alt", Obj::Bool(b)) => g.is_alt.set(Some(*b)),
            ("_is_abelian", Obj::Bool(b)) => g.is_abelian.set(Some(*b)),
            ("_is_transitive", Obj::Bool(b)) => g.is_transitive.set(Some(*b)),
            ("_is_primitive", Obj::Bool(b)) => g.is_primitive.set(Some(*b)),
            ("_is_nilpotent", Obj::Bool(b)) => g.is_nilpotent.set(Some(*b)),
            ("_is_solvable", Obj::Bool(b)) => g.is_solvable.set(Some(*b)),
            ("_is_perfect", Obj::Bool(b)) => g.is_perfect.set(Some(*b)),
            ("_is_cyclic", Obj::Bool(b)) => g.is_cyclic.set(Some(*b)),
            ("_is_dihedral", Obj::Bool(b)) => g.is_dihedral.set(Some(*b)),
            ("_order", Obj::Int(n)) => g.set_order(n.clone()),
            ("_order", Obj::Expr(n)) if n.is_a(Tag::Integer) => {
                g.set_order(n.p());
                g.order_sympy.set(true);
            }
            // (a group has more than one base)
            (k, v) if k == "_order" || CHOSEN.contains(&k) && v.truthy() => {
                not_ported(format!("a PermutationGroup that has {k}"));
            }
            _ => {}
        }
    }
    Obj::Inst(i)
}

/// The attributes `_base`, `_strong_gens`, `_strong_gens_slp`,
/// `_basic_orbits`, `_transversals` and `_transversal_slp`.
fn read_bsgs(degree: usize, state: [&Obj; 6]) -> gr::Bsgs {
    let [base, gens, words, orbits, transversals, slps] = state;
    let pairs = |o: &Obj| match o {
        Obj::Dict(d) => d.borrow().clone(),
        o => not_ported(format!("a {} where a dict is due", type_name(o))),
    };
    let transversal = |(t, slp): (Obj, Obj)| {
        let slp = pairs(&slp);
        let at = |k: &Obj| {
            let word = slp.iter().find(|(x, _)| py_eq(x, k));
            word.map_or_else(
                || not_ported("a transversal without a word"),
                |w| usizes(&w.1),
            )
        };
        let each = pairs(&t).into_iter();
        let each = each.map(|(k, v)| (small(&k) as usize, p(&v), at(&k)));
        gr::Transversal::of(degree, each.collect())
    };
    gr::Bsgs {
        base: usizes(base),
        strong_gens: ps(gens),
        words: pairs(words).iter().map(|(k, v)| (p(k), ps(v))).collect(),
        orbits: items(orbits).iter().map(usizes).collect(),
        transversals: (items(transversals).into_iter())
            .zip(items(slps))
            .map(transversal)
            .collect(),
    }
}

pub(in crate::parsing) fn is_group(o: &Obj) -> bool {
    matches!(o, Obj::Inst(i) if i.is(GROUP))
}

pub(super) fn group(o: &Obj) -> Group {
    match o {
        Obj::Inst(i) if i.is(GROUP) => read(i),
        o => not_ported(format!(
            "a {} where a PermutationGroup is due",
            type_name(o)
        )),
    }
}

/// What the methods take as a group: one, a list, or a permutation.
fn as_group(o: &Obj) -> Group {
    if is_group(o) {
        return group(o);
    }
    if array_form(o).is_some() {
        return Group::new(vec![p(o)]);
    }
    new(vec![o.clone()], true, None)
}

/// `PermutationGroup(*args)`.
fn new(args: Vec<Obj>, dups: bool, degree: Option<usize>) -> Group {
    let args = match args.first() {
        Some(o @ (Obj::List(_) | Obj::Tuple(_))) => items(o),
        Some(Obj::Expr(e)) if e.is_cls(C::Tuple) => items(&args[0]),
        Some(Obj::Inst(i)) if i.is(GROUP) => i.args(),
        _ => args,
    };
    let gens = (args.iter())
        .map(|a| match a {
            Obj::Inst(i) if i.is(CYCLE) => Rc::new(super::perm::new(std::slice::from_ref(a), None)),
            a => match array_form(a) {
                Some(f) => Rc::new(f.to_vec()),
                None => attribute_error(a, "size"),
            },
        })
        .collect();
    Group::with(gens, dups, degree)
}

fn transversal_obj(t: &Transversal) -> Obj {
    dict(t.items().map(|(x, q)| (point_obj(x), p_obj(q))).collect())
}

fn transversals(degree: usize, o: &Obj) -> Vec<Transversal> {
    let all = match o {
        // (a dict from 0 on, or a list)
        Obj::Dict(d) => d.borrow().iter().map(|(_, v)| v.clone()).collect(),
        o => items(o),
    };
    (all.iter())
        .map(|t| match t {
            Obj::Dict(d) => Transversal::given(
                degree,
                d.borrow().iter().map(|(k, v)| (point(k), p(v))).collect(),
            ),
            _ => not_ported("a transversal that is no dict"),
        })
        .collect()
}

fn point_set(v: impl IntoIterator<Item = usize>) -> Obj {
    Obj::set(v.into_iter().map(point_obj).collect())
}

fn distr(o: &Obj) -> Vec<Vec<P>> {
    items(o).iter().map(ps).collect()
}

fn lists(v: &[Vec<P>]) -> Obj {
    Obj::list(v.iter().map(|g| ps_obj(g)).collect())
}

fn point_lists(v: &[Vec<usize>]) -> Obj {
    Obj::list(v.iter().map(|g| points(g)).collect())
}

/// `d[key]` of a dict.
fn entry(o: &Obj, key: &Obj) -> Obj {
    let Obj::Dict(d) = o else {
        not_ported("prescribed random numbers that are no dict")
    };
    let d = d.borrow();
    match d.iter().find(|(k, _)| py_eq(k, key)) {
        Some((_, v)) => v.clone(),
        None => raise(ErrorKind::KeyError, format!("{key:?}")),
    }
}

fn prec(o: &Obj) -> Prec {
    let at = |k: &str| small(&entry(o, &Obj::str(k)));
    Prec {
        s: at("s") as usize,
        t: at("t") as usize,
        x: at("x"),
        e: at("e"),
    }
}

fn vector(o: &Obj) -> Vec<Option<i64>> {
    items(o)
        .iter()
        .map(|x| (!is_none(x)).then(|| small(x)))
        .collect()
}

fn count(o: Option<Obj>, default: usize) -> usize {
    given(o).map_or(default, |o| point(&o))
}

fn order_obj(g: &Group) -> Obj {
    let o = g.order();
    if g.order_sympy.get() {
        expr(Expr::integer(o))
    } else {
        Obj::Int(o)
    }
}

/// `_orbit(degree, generators, alpha, action)`.
fn orbit(degree: usize, gens: &[P], alpha: &Obj, action: Option<Obj>) -> Obj {
    let action = match given(action) {
        None => "tuples".to_string(),
        Some(Obj::Str(s)) => s.to_string(),
        Some(_) => not_ported("an action of this kind"),
    };
    let start = match index(alpha) {
        Some(_) => vec![point(alpha)],
        None => usizes(alpha),
    };
    // (these points stay the objects that were given)
    let given: Vec<Obj> = match index(alpha) {
        Some(_) => vec![alpha.clone()],
        None => items(alpha),
    };
    let own = |x: usize| {
        let at = start.iter().position(|&s| s == x);
        at.map_or_else(|| point_obj(x), |i| given[i].clone())
    };
    if start.len() == 1 || action == "union" {
        let mut orb = start.clone();
        let mut used: HashSet<usize> = start.iter().copied().collect();
        let mut k = 0;
        while k < orb.len() {
            for g in gens {
                let t = g[orb[k]];
                if used.insert(t) {
                    orb.push(t);
                }
            }
            k += 1;
        }
        orb.retain({
            let mut seen = HashSet::default();
            move |x| seen.insert(*x)
        });
        if orb.iter().any(|&x| x >= degree) {
            raise(ErrorKind::IndexError, "list index out of range");
        }
        return Obj::set(orb.iter().map(|&x| own(x)).collect());
    }
    let sets = match action.as_str() {
        "tuples" => false,
        "sets" => true,
        _ => return Obj::None,
    };
    let norm = |mut v: Vec<usize>| {
        if sets {
            v.sort_unstable();
            v.dedup();
        }
        v
    };
    let mut orb = vec![norm(start.clone())];
    let mut used: HashSet<Vec<usize>> = orb.iter().cloned().collect();
    let mut k = 0;
    while k < orb.len() {
        for g in gens {
            let t = norm(orb[k].iter().map(|&x| g[x]).collect());
            if used.insert(t.clone()) {
                orb.push(t);
            }
        }
        k += 1;
    }
    let tuple = |(i, v): (usize, &Vec<usize>)| {
        let mut v = v.clone();
        if sets {
            // tuple(frozenset(...))
            let s: crate::combinatorics::pyset::PySet<usize> = v.into_iter().collect();
            v = s.to_vec();
        }
        let point = |&x: &usize| if i == 0 { own(x) } else { point_obj(x) };
        Obj::tuple(v.iter().map(point).collect())
    };
    Obj::set(orb.iter().enumerate().map(tuple).collect())
}

fn transversal_answer(t: &Transversal, pairs: bool, af: bool, slp: bool) -> Obj {
    let one = |q: &P| if af { points(q) } else { p_obj(q) };
    let tr = Obj::list(
        t.items()
            .map(|(x, q)| {
                if pairs {
                    Obj::tuple(vec![point_obj(x), one(q)])
                } else {
                    one(q)
                }
            })
            .collect(),
    );
    if !slp {
        return tr;
    }
    let words = (t.points.iter())
        .map(|&x| (point_obj(x), points(&t.words[x])))
        .collect();
    Obj::tuple(vec![tr, dict(words)])
}

pub(super) fn attribute(i: &Rc<Instance>, name: &str) -> Option<Obj> {
    if i.is(COSET) {
        let args = i.args();
        let dir = args[3].as_expr()?.name()?.to_string();
        return Some(match name {
            "is_left_coset" => Obj::Bool(dir == "-"),
            "is_right_coset" => Obj::Bool(dir == "+"),
            "_dir" => args[3].clone(),
            "args" => Obj::tuple(args),
            _ => return None,
        });
    }
    if i.is(SYMMETRIC) {
        let deg = i.args()[0].clone();
        return Some(match name {
            "degree" | "_deg" => deg,
            "identity" => af_obj(pm::identity(point(&deg))),
            "args" => Obj::tuple(vec![deg]),
            _ => return None,
        });
    }
    let g = read(i);
    Some(match name {
        "args" => Obj::tuple(i.args()),
        "generators" | "_generators" => ps_obj(&g.gens),
        "degree" | "_degree" if g.degree_sympy.get() => {
            expr(Expr::integer(Int::from(g.degree as i64)))
        }
        "degree" | "_degree" => point_obj(g.degree),
        "_r" => point_obj(g.gens.len()),
        "is_group" => Obj::Bool(true),
        "identity" => p_obj(&g.identity()),
        "base" => points(&g.base()),
        "strong_gens" => ps_obj(&g.strong_gens()),
        "basic_orbits" => point_lists(&g.bsgs().orbits),
        "basic_transversals" => {
            Obj::list(g.bsgs().transversals.iter().map(transversal_obj).collect())
        }
        "basic_stabilizers" => objs(&g.basic_stabilizers()),
        "elements" => ps_obj(g.elements()),
        "is_trivial" => Obj::Bool(g.is_trivial()),
        "is_abelian" => Obj::Bool(g.is_abelian()),
        "is_perfect" => Obj::Bool(g.is_perfect()),
        "is_nilpotent" => Obj::Bool(g.is_nilpotent()),
        "is_solvable" | "is_polycyclic" => Obj::Bool(g.is_solvable()),
        "is_symmetric" => Obj::Bool(g.is_symmetric()),
        "is_alternating" => Obj::Bool(g.is_alternating()),
        "is_cyclic" => Obj::Bool(g.is_cyclic()),
        "_is_abelian" => g.is_abelian.get().map_or(Obj::None, Obj::Bool),
        "_random_gens" => Obj::list(g.random_gens().iter().map(|a| points(a)).collect()),
        "is_dihedral" => Obj::Bool(g.is_dihedral()),
        "transitivity_degree" => point_obj(g.transitivity_degree()),
        "max_div" => point_obj(g.max_div()),
        _ => return None,
    })
}

/// `g in G` and `G.contains`.
fn contains_obj(g: &Group, x: &Obj, strict: bool) -> bool {
    array_form(x).is_some_and(|a| g.contains(&Rc::new(a.to_vec()), strict))
}

pub(super) fn contains(i: &Rc<Instance>, x: &Obj) -> bool {
    let Some(a) = array_form(x) else {
        type_error(format!(
            "A {} contains only Permutations as elements",
            i.class_name()
        ));
    };
    if i.is(SYMMETRIC) {
        return point(&i.args()[0]) == a.len();
    }
    contains_obj(&read(i), x, true)
}

pub(super) fn method(i: &Rc<Instance>, name: &str, mut args: Args) -> Option<Obj> {
    let args = &mut args;
    if i.is(COSET) {
        return (name == "as_list").then(|| {
            let a = i.args();
            let (g, h) = (p(&a[0]), group(&a[1]));
            let right = matches!(attribute(i, "is_right_coset"), Some(Obj::Bool(true)));
            let v: Vec<P> = (h.elements().iter())
                .map(|h| {
                    if right {
                        gr::mul(h, &g)
                    } else {
                        gr::mul(&g, h)
                    }
                })
                .collect();
            ps_obj(&v)
        });
    }
    if i.is(SYMMETRIC) {
        return (name == "order").then(|| {
            let n = sympify_strict(&i.args()[0]);
            match n.is_a(Tag::Integer).then(|| n.p()) {
                Some(n) if n >= Int::ZERO => {
                    expr(Expr::integer(pm::factorial(point(&Obj::Int(n)))))
                }
                _ => not_ported("the order of a group of a symbolic degree"),
            }
        });
    }
    let g = read(i);
    Some(match name {
        "copy" => Obj::Inst(i.clone()),
        "has" => Obj::Bool(args.pos.iter().any(|x| match array_form(x) {
            Some(a) => g.gens.iter().any(|q| **q == a),
            None => not_ported("PermutationGroup.has of another object"),
        })),
        "order" => order_obj(&g),
        "equals" => {
            let [x] = args.bind(["other"], 1);
            let x = required(x);
            Obj::Bool(is_group(&x) && g.equals(&group(&x)))
        }
        "contains" => {
            let [x, strict] = args.bind(["g", "strict"], 1);
            Obj::Bool(contains_obj(&g, &required(x), flag(strict, true)))
        }
        "generate" => {
            let [method, af] = args.bind(["method", "af"], 0);
            let v = match given(method) {
                None => g.generate(),
                Some(Obj::Str(s)) if &*s == "coset" => g.generate(),
                Some(Obj::Str(s)) if &*s == "dimino" => g.generate_dimino(),
                Some(_) => raise(
                    ErrorKind::NotImplementedError,
                    "No generation defined for the method",
                ),
            };
            elements(&v, flag(af, false))
        }
        "generate_dimino" | "generate_schreier_sims" => {
            let [af] = args.bind(["af"], 0);
            let v = if name == "generate_dimino" {
                g.generate_dimino()
            } else {
                g.generate()
            };
            elements(&v, flag(af, false))
        }
        "orbit" => {
            let [alpha, action] = args.bind(["alpha", "action"], 1);
            orbit(g.degree, &g.gens, &required(alpha), action)
        }
        "orbits" => Obj::list(
            g.orbits()
                .iter()
                .map(|o| point_set(o.iter().copied()))
                .collect(),
        ),
        "orbit_rep" => {
            let [a, b, v] = args.bind(["alpha", "beta", "schreier_vector"], 2);
            let v = given(v).map(|v| vector(&v));
            let r = g.orbit_rep(point(&required(a)), point(&required(b)), v.as_deref());
            r.map_or(Obj::Bool(false), |r| p_obj(&r))
        }
        "orbit_transversal" => {
            let [a, pairs] = args.bind(["alpha", "pairs"], 1);
            let t = Transversal::new(g.degree, &g.gens, point(&required(a)));
            transversal_answer(&t, flag(pairs, false), false, false)
        }
        "schreier_vector" => {
            let [a] = args.bind(["alpha"], 1);
            let v = g.schreier_vector(point(&required(a)));
            Obj::list(v.into_iter().map(|x| x.map_or(Obj::None, int)).collect())
        }
        "stabilizer" => {
            let [a] = args.bind(["alpha"], 1);
            obj(&g.stabilizer(point(&required(a))))
        }
        "pointwise_stabilizer" => {
            let [a, inc] = args.bind(["points", "incremental"], 1);
            obj(&g.pointwise_stabilizer(&usizes(&required(a)), flag(inc, true)))
        }
        "is_subgroup" => {
            let [h, strict] = args.bind(["G", "strict"], 1);
            Obj::Bool(match required(h) {
                Obj::Inst(h) if h.is(SYMMETRIC) => point(&h.args()[0]) == g.degree,
                h if is_group(&h) => g.is_subgroup(&group(&h), flag(strict, true)),
                _ => false,
            })
        }
        "is_normal" => {
            let [h, strict] = args.bind(["gr", "strict"], 1);
            Obj::Bool(g.is_normal(&group(&required(h)), flag(strict, true)))
        }
        "is_transitive" => {
            let [strict] = args.bind(["strict"], 0);
            Obj::Bool(if flag(strict, true) {
                g.is_transitive()
            } else {
                g.is_transitive_up_to_fixed()
            })
        }
        "is_primitive" => {
            let [r] = args.bind(["randomized"], 0);
            Obj::Bool(g.is_primitive(flag(r, true)))
        }
        "minimal_block" => {
            let [pts] = args.bind(["points"], 1);
            let b = g.minimal_block(&usizes(&required(pts)));
            b.map_or(Obj::Bool(false), |b| points(&b))
        }
        "minimal_blocks" => {
            let [r] = args.bind(["randomized"], 0);
            let b = g.minimal_blocks(flag(r, true));
            b.map_or(Obj::Bool(false), |b| point_lists(&b))
        }
        "is_elementary" => {
            let [q] = args.bind(["p"], 1);
            Obj::Bool(g.is_elementary(&as_int(&required(q))))
        }
        "is_alt_sym" => {
            let [eps, rp] = args.bind(["eps", "_random_prec"], 0);
            if let Some(rp) = given(rp) {
                let n = small(&entry(&rp, &Obj::str("N_eps")));
                return Some(Obj::Bool(
                    (0..n).any(|k| gr::check_cycles_alt_sym(&af(&entry(&rp, &int(k))))),
                ));
            }
            Obj::Bool(g.is_alt_sym(epsilon(eps)))
        }
        "_eval_is_alt_sym_naive" => {
            let [s, a] = args.bind(["only_sym", "only_alt"], 0);
            Obj::Bool(g.alt_sym_naive(flag(s, false), flag(a, false)))
        }
        "_eval_is_alt_sym_monte_carlo" => {
            let [eps, perms] = args.bind(["eps", "perms"], 0);
            Obj::Bool(match given(perms) {
                Some(v) => ps(&v).iter().any(|q| gr::check_cycles_alt_sym(q)),
                None => g.alt_sym_monte_carlo(epsilon(eps)),
            })
        }
        "center" => obj(&g.center()),
        "centralizer" => {
            let [x] = args.bind(["other"], 1);
            obj(&g.centralizer(&as_group(&required(x))))
        }
        "normal_closure" => {
            let [x, k] = args.bind(["other", "k"], 1);
            obj(&g.normal_closure(&as_group(&required(x)), count(k, 10)))
        }
        "commutator" => {
            let [a, b] = args.bind(["G", "H"], 2);
            obj(&g.commutator(&group(&required(a)), &group(&required(b))))
        }
        "derived_subgroup" => obj(&g.derived_subgroup()),
        "derived_series" => objs(&g.derived_series()),
        "lower_central_series" => objs(&g.lower_central_series()),
        "composition_series" => objs(&g.composition_series()),
        "abelian_invariants" => Obj::list(ints(g.abelian_invariants())),
        "coset_factor" => {
            let [x, by_index] = args.bind(["g", "factor_index"], 1);
            let x = required(x);
            let f = g.coset_factor(&form(&x));
            if flag(by_index, false) || f.is_empty() {
                points(&f)
            } else {
                let b = g.bsgs();
                Obj::list(
                    (b.transversals.iter().zip(&f))
                        .map(|(t, &k)| p_obj(t.get(k)))
                        .collect(),
                )
            }
        }
        "coset_rank" => {
            let [x] = args.bind(["g"], 1);
            g.coset_rank(&form(&required(x)))
                .map_or(Obj::None, Obj::Int)
        }
        "coset_unrank" => {
            let [r, af] = args.bind(["rank", "af"], 1);
            let r = match required(r) {
                // (it is only divided)
                Obj::Bool(b) => Int::from(i64::from(b)),
                r => as_int(&r),
            };
            match g.coset_unrank(&r) {
                None => Obj::None,
                Some(q) if flag(af, false) => points(&q),
                Some(q) => p_obj(&q),
            }
        }
        "coset_transversal" => {
            let [h] = args.bind(["H"], 1);
            ps_obj(&g.coset_transversal(&group(&required(h))))
        }
        "_coset_representative" => {
            let [x, h] = args.bind(["g", "H"], 2);
            p_obj(&g.coset_representative(&p(&required(x)), &group(&required(h))))
        }
        "coset_table" => {
            let [h] = args.bind(["H"], 1);
            let t = g.coset_table(&group(&required(h)));
            t.map_or(Obj::None, |t| point_lists(&t))
        }
        "generator_product" => {
            let [x, original] = args.bind(["g", "original"], 1);
            ps_obj(&g.generator_product(&p(&required(x)), flag(original, false)))
        }
        "index" => {
            let [h] = args.bind(["H"], 1);
            let h = group(&required(h));
            if !h.is_subgroup(&g, true) {
                return Some(Obj::None);
            }
            super::super::eval::binop(Kind::FloorDiv, &order_obj(&g), &order_obj(&h))
        }
        "subgroup" => {
            let [gens] = args.bind(["gens"], 1);
            let gens = required(gens);
            let gens = items(&gens);
            if !gens.iter().all(|x| contains(i, x)) {
                value_error("The group does not contain the supplied generators");
            }
            obj(&new(vec![Obj::list(gens)], true, None))
        }
        "conjugacy_class" => {
            let [x] = args.bind(["x"], 1);
            perm_set(&g.conjugacy_class(&p(&required(x))))
        }
        "conjugacy_classes" => {
            Obj::list(g.conjugacy_classes().iter().map(|c| perm_set(c)).collect())
        }
        "make_perm" => {
            let [n, seed] = args.bind(["n", "seed"], 1);
            let (n, seed) = (required(n), given(seed));
            let (n, seed) = match n {
                Obj::List(_) | Obj::Tuple(_) => {
                    if seed.is_some() {
                        value_error("If n is a sequence, seed should be None");
                    }
                    (items(&n).len() as i64, Some(n))
                }
                n => (small(&n), seed),
            };
            let mut random = Random::new(seed.as_ref());
            let mut result = g.identity();
            for _ in 0..n {
                result = gr::rmul(&[&result, &g.gens[random.below(g.gens.len())]]);
            }
            p_obj(&result)
        }
        "random" => {
            let [af] = args.bind(["af"], 0);
            let q = g.random();
            if flag(af, false) {
                points(&q)
            } else {
                p_obj(&q)
            }
        }
        "random_pr" => {
            let [gens, times, rp] = args.bind(["gen_count", "iterations", "_random_prec"], 0);
            let rp = given(rp).map(|o| prec(&o));
            p_obj(&g.random_pr(count(gens, 11), count(times, 50), rp))
        }
        "_random_pr_init" => {
            let [r, n, rp] = args.bind(["r", "n", "_random_prec_n"], 2);
            let n = count(n, 0);
            let rp = given(rp).map(|o| (0..n).map(|k| prec(&entry(&o, &int(k as i64)))).collect());
            let rp: Option<Vec<Prec>> = rp;
            g.random_pr_init(count(r, 0), n, rp.as_deref());
            Obj::None
        }
        "random_stab" => {
            let [a, v, rp] = args.bind(["alpha", "schreier_vector", "_random_prec"], 1);
            let v = given(v).map(|v| vector(&v));
            let rand = given(rp).map(|o| p(&entry(&o, &Obj::str("rand"))));
            p_obj(&g.random_stab(point(&required(a)), v.as_deref(), rand))
        }
        "schreier_sims" => {
            g.bsgs();
            Obj::None
        }
        "_schreier_sims" => {
            let [base] = args.bind(["base"], 0);
            g.compute_bsgs(&given(base).map(|b| usizes(&b)).unwrap_or_default());
            Obj::None
        }
        "schreier_sims_incremental" => {
            let [base, gens, slp] = args.bind(["base", "gens", "slp_dict"], 0);
            let base = given(base).map(|b| usizes(&b)).unwrap_or_default();
            let gens = given(gens).map(|v| ps(&v));
            let (b, s, words) = g.schreier_sims_incremental(&base, gens.as_deref());
            let mut out = vec![points(&b), ps_obj(&s)];
            if flag(slp, false) {
                // the new generators first, then those there were
                let gens = gens.unwrap_or_else(|| g.gens.clone());
                let (old, new): (Vec<&P>, Vec<&P>) = s.iter().partition(|q| gens.contains(q));
                let mut keys: Vec<&P> = Vec::new();
                for q in new.into_iter().chain(old) {
                    if !keys.contains(&q) {
                        keys.push(q);
                    }
                }
                out.push(dict(
                    keys.into_iter()
                        .map(|q| (p_obj(q), ps_obj(&words[q])))
                        .collect(),
                ));
            }
            Obj::tuple(out)
        }
        "schreier_sims_random" => {
            let [base, gens, consec, rp] =
                args.bind(["base", "gens", "consec_succ", "_random_prec"], 0);
            let list = given(base);
            let base = list.as_ref().map(usizes).unwrap_or_default();
            let gens = given(gens).map(|v| ps(&v));
            let rp = given(rp).map(|o| ps(&entry(&o, &Obj::str("g"))));
            let (b, s) = g.schreier_sims_random(
                &base,
                gens.as_deref(),
                given(consec).map_or(10, |c| small(&c)),
                rp,
            );
            // (the base points are added to the list given)
            let b = match (list, points(&b)) {
                (Some(Obj::List(l)), Obj::List(all)) => {
                    *l.borrow_mut() = all.borrow().clone();
                    Obj::List(l)
                }
                (_, b) => b,
            };
            Obj::tuple(vec![b, ps_obj(&s)])
        }
        "baseswap" => {
            let [base, strong, pos, r, tr, orb, d] = args.bind(
                [
                    "base",
                    "strong_gens",
                    "pos",
                    "randomized",
                    "transversals",
                    "basic_orbits",
                    "strong_gens_distr",
                ],
                3,
            );
            if given(orb).is_some() {
                not_ported("baseswap with given orbits");
            }
            let (base, strong) = (usizes(&required(base)), ps(&required(strong)));
            // (generators or points of another degree: a list index past
            // the end in SymPy, or nobody knows)
            if base.iter().any(|&b| b >= g.degree) || strong.iter().any(|s| s.len() > g.degree) {
                crate::error::raise(
                    crate::error::ErrorKind::IndexError,
                    "list index out of range",
                )
            }
            if strong.iter().any(|s| s.len() != g.degree) {
                not_ported("baseswap with generators of another degree");
            }
            let (b, s) = g.baseswap(
                &base,
                &strong,
                point(&required(pos)),
                flag(r, false),
                (
                    given(tr).map(|t| transversals(g.degree, &t)),
                    given(d).map(|d| distr(&d)),
                ),
            );
            Obj::tuple(vec![points(&b), ps_obj(&s)])
        }
        "subgroup_search" => {
            let [prop, base, strong, tests, init] =
                args.bind(["prop", "base", "strong_gens", "tests", "init_subgroup"], 1);
            if given(tests).is_some() {
                not_ported("subgroup_search with tests");
            }
            let prop = required(prop);
            let check = |q: &P| -> bool {
                super::super::eval::call(&prop, vec![p_obj(q)], vec![]).truthy()
            };
            let base = given(base).map(|b| (usizes(&b), ps(&required(strong))));
            let init = given(init).map(|o| group(&o));
            obj(&g.subgroup_search(&check, base, None, init))
        }
        "_distinct_primes_lemma" => return Some(distinct_primes(args)),
        _ => return None,
    })
}

fn distinct_primes(args: &mut Args) -> Obj {
    let [v] = args.bind(["primes"], 1);
    if gr::distinct_primes_lemma(items(&required(v)).iter().map(as_int).collect()) {
        Obj::Bool(true)
    } else {
        Obj::None
    }
}

fn epsilon(o: Option<Obj>) -> f64 {
    match given(o) {
        None => 0.05,
        Some(Obj::Float(x)) => x,
        Some(_) => not_ported("a probability that is no float"),
    }
}

/// `g.list()` or the list `g`.
fn form(o: &Obj) -> Vec<usize> {
    match array_form(o) {
        Some(a) => a.to_vec(),
        None => usizes(o),
    }
}

fn perm_set(v: &[P]) -> Obj {
    Obj::set(v.iter().map(p_obj).collect())
}

fn elements(v: &[P], af: bool) -> Obj {
    if af {
        return Obj::list(v.iter().map(|q| points(q)).collect());
    }
    ps_obj(v)
}

pub(super) fn iterate(i: &Rc<Instance>) -> Vec<Obj> {
    if !i.is(GROUP) {
        type_error(format!("'{}' object is not iterable", i.class_name()));
    }
    i.args()
}

/// `a * b` where one is a group.
pub(super) fn mul(a: &Obj, b: &Obj) -> Obj {
    if let (Obj::Inst(_), Some(_)) = (a, array_form(b)) {
        return coset(b, a, None, "+");
    }
    if let (Some(_), Obj::Inst(_)) = (array_form(a), b) {
        return coset(a, b, None, "-");
    }
    if is_group(a) && !is_group(b) {
        attribute_error(b, "generators");
    }
    obj(&group(a).product(&group(b)))
}

/// `Coset(g, H, G, dir)`.
fn coset(g: &Obj, h: &Obj, big: Option<Obj>, dir: &str) -> Obj {
    let unsupported = || -> ! { raise(ErrorKind::NotImplementedError, "") };
    let Some(a) = array_form(g) else {
        unsupported();
    };
    if !is_group(h) {
        unsupported();
    }
    let hg = group(h);
    let big = match big {
        Some(big) => {
            let ok = match &big {
                Obj::Inst(b) if b.is(SYMMETRIC) => point(&b.args()[0]) == hg.degree,
                o if is_group(o) => hg.is_subgroup(&group(o), true),
                _ => unsupported(),
            };
            if !ok {
                value_error("H must be a subgroup of G.");
            }
            let Obj::Inst(b) = &big else {
                unsupported();
            };
            if !contains(b, g) {
                value_error("g must be an element of G.");
            }
            big
        }
        None => {
            if a.len() != hg.degree {
                value_error("The size of the permutation and the degree of the group should match");
            }
            let n = expr(Expr::integer(Int::from(a.len() as i64)));
            Obj::Inst(Instance::plain(SYMMETRIC, vec![n]))
        }
    };
    if dir != "+" && dir != "-" {
        value_error(format!("dir must be one of '+' or '-' not {dir}"));
    }
    let dir = crate::testing::parse(&format!("Symbol('{dir}')"));
    Obj::Inst(Instance::plain(
        COSET,
        vec![g.clone(), h.clone(), big, Obj::Expr(dir)],
    ))
}

fn size(o: Option<Obj>) -> usize {
    let n = small(&required(o));
    if n < 0 {
        not_ported("a group of a negative size");
    }
    n as usize
}

fn af_list(v: Vec<pm::Af>) -> Obj {
    Obj::list(v.into_iter().map(af_obj).collect())
}

/// A function or class of `sympy.combinatorics.<name>`.
pub(super) fn call(name: &str, mut args: Args) -> Result<Obj, Args> {
    let a = &mut args;
    let (module, f) = name.split_once('.').unwrap_or(("", name));
    Ok(match (module, f) {
        ("perm_groups", "PermutationGroup") => {
            let dups = flag(a.take("dups"), true);
            let degree = given(a.take("degree")).map(|d| point(&d));
            // (`degree` is taken only when the sizes vary; else
            // Basic.__new__ refuses it)
            if degree.is_some() {
                let gens = match &a.pos[..] {
                    [one @ (Obj::List(_) | Obj::Tuple(_))] => items(one),
                    v => v.to_vec(),
                };
                let sizes: Option<Vec<usize>> = gens
                    .iter()
                    .map(|g| array_form(g).map(|f| f.len()))
                    .collect();
                if sizes.is_some_and(|s| s.windows(2).all(|w| w[0] == w[1])) {
                    type_error("Basic.__new__() got an unexpected keyword argument 'degree'");
                }
            }
            a.no_more_keywords();
            obj(&new(std::mem::take(&mut a.pos), dups, degree))
        }
        ("perm_groups", "PermutationGroup._distinct_primes_lemma") => distinct_primes(a),
        ("perm_groups", "SymmetricPermutationGroup") => {
            let [deg] = a.bind(["deg"], 1);
            let deg = Obj::Expr(sympify_strict(&required(deg)));
            Obj::Inst(Instance::plain(SYMMETRIC, vec![deg]))
        }
        ("perm_groups", "Coset") => {
            let [g, h, big, dir] = a.bind(["g", "H", "G", "dir"], 2);
            let dir = match given(dir) {
                None => "+".to_string(),
                Some(Obj::Str(s)) => s.to_string(),
                Some(Obj::Expr(e)) if e.is_a(Tag::Symbol) => {
                    e.name().expect("a Symbol").to_string()
                }
                Some(o) => type_error(format!(
                    "dir must be of type basestring or Symbol, not {}",
                    type_name(&o)
                )),
            };
            coset(&required(g), &required(h), given(big), &dir)
        }
        ("perm_groups", "_orbit") => {
            let [n, gens, alpha, action] = a.bind(["degree", "generators", "alpha", "action"], 3);
            orbit(size(n), &ps(&required(gens)), &required(alpha), action)
        }
        ("perm_groups", "_orbits") => {
            let [n, gens] = a.bind(["degree", "generators"], 2);
            let v = gr::orbits(size(n), &ps(&required(gens)));
            Obj::list(v.iter().map(|o| point_set(o.iter().copied())).collect())
        }
        ("perm_groups", "_orbit_transversal") => {
            let [n, gens, alpha, pairs, af, slp] =
                a.bind(["degree", "generators", "alpha", "pairs", "af", "slp"], 4);
            let t = Transversal::new(size(n), &ps(&required(gens)), point(&required(alpha)));
            transversal_answer(&t, flag(pairs, false), flag(af, false), flag(slp, false))
        }
        ("perm_groups", "_stabilizer") => {
            let [n, gens, alpha] = a.bind(["degree", "generators", "alpha"], 3);
            ps_obj(&gr::stabilizer(
                size(n),
                &ps(&required(gens)),
                point(&required(alpha)),
            ))
        }
        ("named_groups", "AbelianGroup") => {
            let n: Vec<usize> = a.pos.iter().map(|o| size(Some(o.clone()))).collect();
            let g = named::abelian_group(&n);
            if a.pos.iter().any(|n| matches!(n, Obj::Expr(_))) {
                g.degree_sympy.set(true);
                g.order_sympy.set(true);
            }
            obj(&g)
        }
        ("named_groups", "RubikGroup") => {
            let [n] = a.bind(["n"], 1);
            let n = small(&required(n));
            if n <= 1 {
                value_error("Invalid cube. n has to be greater than 1");
            }
            let gens = named::rubik(n as usize).into_iter().map(Rc::new).collect();
            obj(&Group::new(gens))
        }
        ("named_groups", "set_alternating_group_properties" | "set_symmetric_group_properties") => {
            let [g, n, degree] = a.bind(["G", "n", "degree"], 3).map(required);
            let n = usize::try_from(small(&n)).unwrap_or(0);
            // (it sets attributes, which any object may have)
            if is_group(&g) {
                let g = group(&g);
                if as_int(&degree).as_i64() != i64::try_from(g.degree).ok() {
                    not_ported("a degree that is not the group's");
                }
                match f.contains("alternating") {
                    true => named::alternating_properties(&g, n),
                    false => named::symmetric_properties(&g, n),
                }
            }
            Obj::None
        }
        ("named_groups", _) => {
            let [n] = a.bind(["n"], 1);
            let sympy = matches!(n, Some(Obj::Expr(_)));
            let n = size(n);
            let g = match f {
                "SymmetricGroup" => named::symmetric_group(n),
                "AlternatingGroup" => named::alternating_group(n),
                "CyclicGroup" => named::cyclic_group(n),
                "DihedralGroup" => named::dihedral_group(n),
                _ => not_ported(format!("the function {name}")),
            };
            // (these keep the number as it was given, but not the small ones)
            let kept = match f {
                "AlternatingGroup" | "DihedralGroup" => n > 2,
                _ => true,
            };
            if sympy && kept {
                g.degree_sympy.set(true);
                if matches!(f, "CyclicGroup" | "DihedralGroup") {
                    g.order_sympy.set(true);
                }
            }
            obj(&g)
        }
        ("group_constructs", "DirectProduct") => {
            let groups: Vec<Group> = a.pos.iter().map(group).collect();
            obj(&named::direct_product(&groups))
        }
        ("generators", "rubik_cube_generators") => af_list(named::rubik_cube_generators()),
        ("generators", _) => {
            let [n] = a.bind(["n"], 1);
            let n = size(n);
            if matches!(f, "symmetric" | "alternating") && n > 9 {
                not_ported("the permutations of this many points");
            }
            af_list(match f {
                "symmetric" => named::symmetric(n),
                "cyclic" => named::cyclic(n),
                "alternating" => named::alternating(n),
                "dihedral" => named::dihedral(n),
                "rubik" => named::rubik(n),
                _ => not_ported(format!("the function {name}")),
            })
        }
        ("galois", "find_transitive_subgroups_of_S6") => {
            let report = flag(a.take("print_report"), false);
            a.no_more_keywords();
            // (what is no member of the enumeration is never looked for)
            let member = |name: &str| {
                let path = "sympy.combinatorics.galois.S6TransitiveSubgroups";
                dispatch::attribute(&dispatch::object(path, true), name)
            };
            const NAMES: [&str; 16] = [
                "C6", "S3", "D6", "A4", "G18", "A4xC2", "S4m", "S4p", "G36m", "G36p", "S4xC2",
                "PSL2F5", "G72", "PGL2F5", "A6", "S6",
            ];
            let targets: Vec<&str> = (NAMES.into_iter())
                .filter(|n| a.pos.iter().any(|t| py_eq(t, &member(n))))
                .collect();
            let mut found = Vec::new();
            for (name, g) in named::transitive_subgroups_of_s6(&targets) {
                let g = g.map_or(Obj::None, |g| obj(&g));
                if report {
                    let print = dispatch::object("builtins.print", false);
                    let line = |o: Obj| dispatch::call(&print, vec![o], vec![]);
                    let text = crate::physics::py::str(&member(name));
                    line(Obj::str(&"=".repeat(40)));
                    line(Obj::str(&format!("{text}:")));
                    line(dispatch::attribute(&g, "generators"));
                }
                found.push((member(name), g));
            }
            dict(found)
        }
        ("galois", _) => {
            // `Class.member.get_perm_group()`, or a function
            let (class, member) = match f.strip_suffix(".get_perm_group") {
                Some(f) => f.split_once('.').unwrap_or(("", f)),
                None => ("", f),
            };
            match named::galois(class, member) {
                Some(g) => obj(&g),
                None => not_ported(format!("the function {name}")),
            }
        }
        ("group_numbers", "_holder_formula") => {
            let [v] = a.bind(["prime_factors"], 1);
            let v: Vec<Int> = items(&required(v)).iter().map(as_int).collect();
            Obj::Int(named::holder_formula(&v))
        }
        ("group_numbers", _) => {
            let [n] = a.bind(["n"], 1);
            let n = as_int(&required(n));
            if !n.is_positive() {
                value_error(format!("n must be a positive integer, not {n}"));
            }
            let fs = gr::factors(&n);
            let nilpotent = || named::is_nilpotent_number(&fs);
            match f {
                "is_nilpotent_number" => Obj::Bool(nilpotent()),
                "is_abelian_number" => Obj::Bool(fs.iter().all(|f| f.1 < 3) && nilpotent()),
                "is_cyclic_number" => Obj::Bool(fs.iter().all(|f| f.1 == 1) && nilpotent()),
                "groups_count" => Obj::Int(named::groups_count(&n, &fs)),
                _ => not_ported(format!("the function {name}")),
            }
        }
        ("util", _) => util(f, a),
        ("testutil", _) => testutil(f, a),
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// combinatorics.util and testutil

fn util(f: &str, a: &mut Args) -> Obj {
    match f {
        "_base_ordering" => {
            let [base, n] = a.bind(["base", "degree"], 2);
            int_list(gr::base_ordering(&usizes(&required(base)), size(n)))
        }
        "_check_cycles_alt_sym" => {
            let [q] = a.bind(["perm"], 1);
            Obj::Bool(gr::check_cycles_alt_sym(&af(&required(q))))
        }
        "_distribute_gens_by_base" => {
            let [base, gens] = a.bind(["base", "gens"], 2);
            lists(&gr::distribute_gens(
                &usizes(&required(base)),
                &ps(&required(gens)),
            ))
        }
        "_strong_gens_from_distr" => {
            let [d] = a.bind(["strong_gens_distr"], 1);
            ps_obj(&gr::strong_gens_from_distr(&distr(&required(d))))
        }
        "_orbits_transversals_from_bsgs" => {
            let [base, d, only, slp] =
                a.bind(["base", "strong_gens_distr", "transversals_only", "slp"], 2);
            let tr = gr::transversals_from_bsgs(&usizes(&required(base)), &distr(&required(d)));
            let dicts = Obj::list(tr.iter().map(transversal_obj).collect());
            if flag(only, false) {
                return dicts;
            }
            let orbits: Vec<Vec<usize>> = tr.iter().map(|t| t.points.clone()).collect();
            let mut out = vec![point_lists(&orbits), dicts];
            if flag(slp, false) {
                let words = |t: &Transversal| {
                    dict(
                        (t.points.iter())
                            .map(|&x| (point_obj(x), points(&t.words[x])))
                            .collect(),
                    )
                };
                out.push(Obj::list(tr.iter().map(words).collect()));
            }
            Obj::tuple(out)
        }
        "_handle_precomputed_bsgs" => {
            let [base, strong, tr, orbits, d] = a.bind(
                [
                    "base",
                    "strong_gens",
                    "transversals",
                    "basic_orbits",
                    "strong_gens_distr",
                ],
                2,
            );
            let base = usizes(&required(base));
            let d = match given(d) {
                Some(d) => d,
                None => lists(&gr::distribute_gens(&base, &ps(&required(strong)))),
            };
            let (tr, orbits) = match (given(tr), given(orbits)) {
                (Some(tr), Some(o)) => (tr, o),
                (Some(tr), None) => {
                    let keys = |t: &Obj| Obj::list(items(t));
                    let o = Obj::list(items(&tr).iter().map(keys).collect());
                    (tr, o)
                }
                (None, o) => {
                    let t = gr::transversals_from_bsgs(&base, &distr(&d));
                    let points: Vec<Vec<usize>> = t.iter().map(|t| t.points.clone()).collect();
                    (
                        Obj::list(t.iter().map(transversal_obj).collect()),
                        o.unwrap_or_else(|| point_lists(&points)),
                    )
                }
            };
            Obj::tuple(vec![tr, orbits, d])
        }
        "_remove_gens" => {
            let [base, strong, orbits, d] = a.bind(
                ["base", "strong_gens", "basic_orbits", "strong_gens_distr"],
                2,
            );
            ps_obj(&gr::remove_gens(
                &usizes(&required(base)),
                &ps(&required(strong)),
                given(orbits).map(|o| items(&o).iter().map(usizes).collect()),
                given(d).map(|d| distr(&d)),
            ))
        }
        "_strip" => {
            let [g, base, _orbits, tr] = a.bind(["g", "base", "orbits", "transversals"], 4);
            let g = p(&required(g));
            let tr = transversals(g.len(), &required(tr));
            let (h, j) = gr::strip(&g, &usizes(&required(base)), &tr);
            Obj::tuple(vec![p_obj(&h), point_obj(j)])
        }
        _ => not_ported(format!("the function {f}")),
    }
}

/// The elements of `g` that commute with the generators of `other`.
fn naive_centralizer(g: &Group, other: &Group) -> Vec<P> {
    let mut v = g.generate_dimino();
    v.retain(|x| other.gens.iter().all(|y| pm::commutes(x, y)));
    v
}

fn testutil(f: &str, a: &mut Args) -> Obj {
    match f {
        "_cmp_perm_lists" => {
            let [x, y] = a.bind(["first", "second"], 2);
            let set = |o: Obj| -> HashSet<Vec<usize>> { items(&o).iter().map(form).collect() };
            Obj::Bool(set(required(x)) == set(required(y)))
        }
        "_naive_list_centralizer" => {
            let [g, x, af] = a.bind(["self", "other", "af"], 2);
            let v = naive_centralizer(&group(&required(g)), &as_group(&required(x)));
            elements(&v, flag(af, false))
        }
        "_verify_bsgs" => {
            let [g, base, gens] = a.bind(["group", "base", "gens"], 3);
            let mut g = group(&required(g));
            let base = usizes(&required(base));
            let d = gr::distribute_gens(&base, &ps(&required(gens)));
            for (gens, &b) in d.into_iter().zip(&base) {
                if g.order() != Group::new(gens).order() {
                    return Obj::Bool(false);
                }
                g = g.stabilizer(b);
            }
            Obj::Bool(g.order() == 1)
        }
        "_verify_centralizer" => {
            let [g, x, c] = a.bind(["group", "arg", "centr"], 2);
            let (g, x) = (group(&required(g)), as_group(&required(x)));
            let c = given(c).map_or_else(|| g.centralizer(&x), |c| group(&c));
            let c: HashSet<P> = c.generate_dimino().into_iter().collect();
            Obj::Bool(c == naive_centralizer(&g, &x).into_iter().collect())
        }
        "_verify_normal_closure" => {
            let [g, x, c] = a.bind(["group", "arg", "closure"], 2);
            let (g, x) = (group(&required(g)), as_group(&required(x)));
            let c = given(c).map_or_else(|| g.normal_closure(&x, 10), |c| group(&c));
            let mut all: Vec<P> = Vec::new();
            for el in g.generate_dimino() {
                all.extend(x.gens.iter().map(|q| Rc::new(pm::conjugate(q, &el))));
            }
            Obj::Bool(c.is_subgroup(&Group::new(all), true))
        }
        _ => not_ported(format!("the function {f}")),
    }
}
