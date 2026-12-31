//! The objects of `fp_groups`, `coset_table`, `rewritingsystem`,
//! `homomorphisms` and `pc_groups`.
//!
//! A [`Session`] reads the objects a call is about into the structures of
//! `combinatorics` and writes back what the call changed in them: SymPy's
//! objects keep what they computed.

use std::cell::RefCell;

use crate::combinatorics::coset::{self, CosetTable, Options, Rows};
use crate::combinatorics::fp::{self, FpGroup, FpSubgroup, MinWord, Order};
use crate::combinatorics::free::{self, Dict, Free, W};
use crate::combinatorics::homs::{self, El, Gp, Hom, HomData, Sub};
use crate::combinatorics::pc::{self, Collector};
use crate::combinatorics::rewriting::{Automaton, Name, Rewriting, State};
use crate::expr::Expr;
use crate::numbers::s;

use super::super::eval::Args;
use super::super::instance::MadeClass;
use super::super::routes::{as_int, expr, flag, given};
use super::free::{bind_generators, group_for, space, word_in, word_obj, words_obj};
use super::groups::{self, p, ps, ps_obj};
use super::perm::{array_form, point, point_obj, points, usizes};
use super::*;

pub(super) const FP_GROUP: &str = "sympy.combinatorics.fp_groups.FpGroup";
pub(super) const FP_SUBGROUP: &str = "sympy.combinatorics.fp_groups.FpSubgroup";
pub(super) const TABLE: &str = "sympy.combinatorics.coset_table.CosetTable";
pub(super) const REWRITING: &str = "sympy.combinatorics.rewritingsystem.RewritingSystem";
pub(super) const MACHINE: &str = "sympy.combinatorics.rewritingsystem_fsm.StateMachine";
pub(super) const STATE: &str = "sympy.combinatorics.rewritingsystem_fsm.State";
pub(super) const DEQUE: &str = "collections.deque";
pub(super) const HOM: &str = "sympy.combinatorics.homomorphisms.GroupHomomorphism";
pub(super) const PC_GROUP: &str = "sympy.combinatorics.pc_groups.PolycyclicGroup";
pub(super) const COLLECTOR: &str = "sympy.combinatorics.pc_groups.Collector";

/// The classes that this module answers for.
pub(super) const OURS: &[&str] = &[
    FP_GROUP,
    FP_SUBGROUP,
    TABLE,
    REWRITING,
    MACHINE,
    STATE,
    DEQUE,
    HOM,
    PC_GROUP,
    COLLECTOR,
];

pub(super) fn ours(i: &Instance) -> bool {
    OURS.contains(&i.path())
}

type Inst = Rc<Instance>;

#[derive(Default)]
struct Session {
    groups: RefCell<Vec<(Inst, FpGroup)>>,
    subgroups: RefCell<Vec<(Inst, Rc<FpSubgroup>)>>,
    homs: RefCell<Vec<(Inst, Hom)>>,
}

fn inst<'a>(o: &'a Obj, class: &str) -> &'a Inst {
    match o {
        Obj::Inst(i) if i.is(class) => i,
        o => not_ported(format!("a {} where a {class} is due", type_name(o))),
    }
}

fn is(o: &Obj, class: &str) -> bool {
    matches!(o, Obj::Inst(i) if i.is(class))
}

fn maybe(i: &Instance, name: &str) -> Option<Obj> {
    i.find(name).filter(|v| !is_none(v))
}

fn order_obj(o: &Order) -> Obj {
    match o {
        Order::Int(i) => Obj::Int(i.clone()),
        Order::Integer(i) => expr(Expr::integer(i.clone())),
        Order::Float(x) => Obj::Float(*x),
        Order::Rational(a, b) => expr(crate::ops::div(
            &Expr::integer(a.clone()),
            &Expr::integer(b.clone()),
        )),
        Order::Infinity => expr(s::infinity()),
    }
}

fn read_order(o: &Obj) -> Order {
    match o {
        Obj::Int(i) => Order::Int(i.clone()),
        Obj::Float(x) => Order::Float(*x),
        Obj::Expr(e) if *e == s::infinity() => Order::Infinity,
        o => Order::Integer(as_int(o)),
    }
}

/// The object of the free group of a presentation, and its relators.
fn parts(i: &Inst) -> (Inst, Rc<Vec<W>>) {
    let g = inst(&i.get("free_group"), super::free::GROUP).clone();
    let relators = words(&g, &i.get("relators"));
    (g, Rc::new(relators))
}

/// The words of a list; they are of the group `g`.
fn words(g: &Inst, o: &Obj) -> Vec<W> {
    items(o).iter().map(|x| the_word(g, x)).collect()
}

fn the_word(g: &Inst, o: &Obj) -> W {
    word_in(g, o).unwrap_or_else(|| not_ported("a word of another group"))
}

/// The column of a letter in a coset table.
fn column(g: &Inst, o: &Obj) -> usize {
    (the_word(g, o).as_letter())
        .unwrap_or_else(|| raise(ErrorKind::KeyError, "a word that is no generator"))
}

fn optional<T>(v: &Option<T>, f: impl FnOnce(&T) -> Obj) -> Obj {
    v.as_ref().map_or(Obj::None, f)
}

// ---------------------------------------------------------------------------
// coset tables

fn read_table(i: &Inst) -> CosetTable {
    let (g, relators) = parts(inst(&i.get("fp_group"), FP_GROUP));
    let grp = inst(&i.get("_grp"), super::free::GROUP).clone();
    let rows = |name: &str| -> Vec<Vec<Obj>> { items(&i.get(name)).iter().map(items).collect() };
    CosetTable {
        free: space(&g).free.clone(),
        relators,
        subgroup: words(&g, &i.get("subgroup")),
        limit: point(&i.get("coset_table_limit")),
        p: usizes(&i.get("p")),
        table: read_rows(&i.get("table")),
        deduction_stack: (items(&i.get("deduction_stack")).iter())
            .map(|d| {
                let d = items(d);
                (point(&d[0]), column(&g, &d[1]))
            })
            .collect(),
        words: (rows("P").iter())
            .map(|r| r.iter().map(|w| word_in(&grp, w)).collect())
            .collect(),
        p_p: match i.get("p_p") {
            Obj::Dict(d) => (d.borrow().iter())
                .map(|(k, w)| (point(k), the_word(&grp, w)))
                .collect(),
            _ => vec![],
        },
        grp: space(&grp).free.clone(),
        grp_gens: space(&grp).gens.clone(),
    }
}

fn read_rows(o: &Obj) -> Rows {
    (items(o).iter())
        .map(|r| {
            (items(r).iter())
                .map(|x| (!is_none(x)).then(|| point(x)))
                .collect()
        })
        .collect()
}

fn rows_obj(rows: &Rows) -> Obj {
    let row = |r: &Vec<Option<usize>>| {
        Obj::list(r.iter().map(|x| optional(x, |x| point_obj(*x))).collect())
    };
    Obj::list(rows.iter().map(row).collect())
}

fn write_table(i: &Inst, c: &CosetTable) {
    // (in place, for those who hold the list)
    match (i.find("p"), points(&c.p)) {
        (Some(Obj::List(old)), Obj::List(new)) => {
            *old.borrow_mut() = new.borrow().clone();
        }
        (_, new) => i.set("p", new),
    }
    i.set("table", rows_obj(&c.table));
    let a = items(&i.get("A"));
    i.set(
        "deduction_stack",
        Obj::list(
            (c.deduction_stack.iter())
                .map(|&(alpha, x)| Obj::tuple(vec![point_obj(alpha), a[x].clone()]))
                .collect(),
        ),
    );
    let grp = inst(&i.get("_grp"), super::free::GROUP).clone();
    let row = |r: &Vec<Option<W>>| {
        Obj::list(
            r.iter()
                .map(|w| optional(w, |w| word_obj(&grp, w)))
                .collect(),
        )
    };
    i.set("P", Obj::list(c.words.iter().map(row).collect()));
    i.set(
        "p_p",
        dict(
            (c.p_p.iter())
                .map(|(k, w)| (point_obj(*k), word_obj(&grp, w)))
                .collect(),
        ),
    );
}

fn new_table(group: &Inst, subgroup: Option<Obj>, c: &CosetTable) -> Inst {
    let g = group_for(&c.free);
    let a: Vec<Obj> = (space(&g).gens.iter())
        .flat_map(|w| [word_obj(&g, w), word_obj(&g, &free::inv(w))])
        .collect();
    let places = |flip: usize| {
        dict(
            (a.iter().enumerate())
                .map(|(k, x)| (x.clone(), point_obj(k ^ flip)))
                .collect(),
        )
    };
    let grp = group_for(&c.grp);
    bind_generators(&grp, &c.grp_gens);
    let i = Instance::new(
        TABLE,
        Obj::None,
        vec![
            ("fp_group", Obj::Inst(group.clone())),
            (
                "subgroup",
                subgroup.unwrap_or_else(|| words_obj(&g, &c.subgroup)),
            ),
            ("coset_table_limit", point_obj(c.limit)),
            ("p", Obj::None),
            ("A", Obj::list(a.clone())),
            ("P", Obj::None),
            ("table", Obj::None),
            ("A_dict", places(0)),
            ("A_dict_inv", places(1)),
            ("deduction_stack", Obj::None),
            ("_grp", Obj::Inst(grp)),
            ("p_p", Obj::None),
        ],
    );
    write_table(&i, c);
    i
}

/// `C.<name>` that `define_schreier_generators` or `reidemeister_relators`
/// sets.
fn schreier_state(i: &Inst, name: &str) -> Obj {
    i.find(name).unwrap_or_else(|| {
        let e = format!("'CosetTable' object has no attribute '{name}'");
        raise(ErrorKind::AttributeError, e)
    })
}

fn schreier_group(i: &Inst) -> Inst {
    let g = schreier_state(i, "_schreier_free_group");
    inst(&g, super::free::GROUP).clone()
}

/// `define_schreier_generators(C, homomorphism)`.
fn define_schreier(i: &Inst, homomorphism: bool) {
    let c = read_table(i);
    let s = fp::define_schreier_generators(&c, homomorphism);
    let g = group_for(&s.free);
    let gens = generators_of(&s.free);
    bind_generators(&g, &gens);
    let row = |r: &Vec<Option<W>>| {
        let words = r.iter().map(|w| optional(w, |w| word_obj(&g, w)));
        Obj::list(words.collect())
    };
    i.set("P", Obj::list(s.p.iter().map(row).collect()));
    i.set("_schreier_generators", words_obj(&g, &gens));
    if homomorphism {
        let (free, _) = parts(inst(&i.get("fp_group"), FP_GROUP));
        let of = s.names.iter().zip(&s.elements);
        let of = of.map(|(name, w)| (Obj::str(name), word_obj(&free, w)));
        i.set("_schreier_gen_elem", dict(of.collect()));
    }
    i.set("_schreier_free_group", Obj::Inst(g));
}

/// What [`define_schreier`] wrote.
fn read_schreier(i: &Inst) -> (Inst, fp::Schreier) {
    let g = schreier_group(i);
    let s = fp::Schreier {
        free: space(&g).free.clone(),
        p: (items(&i.get("P")).iter())
            .map(|r| items(r).iter().map(|w| word_in(&g, w)).collect())
            .collect(),
        names: vec![],
        elements: vec![],
    };
    (g, s)
}

// ---------------------------------------------------------------------------
// rewriting systems

fn read_rules(g: &Inst, o: &Obj) -> Dict<W, W> {
    let Obj::Dict(d) = o else {
        not_ported("rules that are no dict");
    };
    let d = d.borrow();
    (d.iter())
        .map(|(a, b)| (the_word(g, a), the_word(g, b)))
        .collect()
}

fn rules_obj(g: &Inst, d: &Dict<W, W>) -> Obj {
    dict(
        d.iter()
            .map(|(a, b)| (word_obj(g, a), word_obj(g, b)))
            .collect(),
    )
}

fn read_name(g: &Inst, o: &Obj) -> Name {
    match o {
        Obj::Str(_) => Name::Start,
        o => Name::Word(the_word(g, o)),
    }
}

fn name_obj(g: &Inst, n: &Name) -> Obj {
    match n {
        Name::Start => Obj::str("start"),
        Name::Word(w) => word_obj(g, w),
    }
}

fn read_rewriting(g: &Inst, i: &Inst) -> Rewriting {
    let machine = maybe(i, "reduction_automaton").map(|m| {
        let m = inst(&m, MACHINE).clone();
        let Obj::Dict(states) = m.get("states") else {
            not_ported("states that are no dict");
        };
        let read = |s: &Obj| {
            let s = inst(s, STATE);
            let Obj::Dict(t) = s.get("transitions") else {
                not_ported("transitions that are no dict");
            };
            let transitions = (t.borrow().iter())
                .map(|(l, n)| (the_word(g, l), read_name(g, n)))
                .collect();
            State {
                kind: match s.get("state_type") {
                    Obj::Str(t) => t.chars().next().unwrap_or(' '),
                    _ => ' ',
                },
                rh_rule: maybe(s, "rh_rule").map(|w| the_word(g, &w)),
                transitions,
            }
        };
        let states = (states.borrow().iter())
            .map(|(n, s)| (read_name(g, n), read(s)))
            .collect();
        Automaton {
            name: match m.get("name") {
                Obj::Str(t) => t.to_string(),
                _ => not_ported("the name of an automaton"),
            },
            alphabet: words(g, &m.get("automaton_alphabet")),
            states,
        }
    });
    Rewriting {
        is_confluent: maybe(i, "_is_confluent").map(|o| o.truthy()),
        maxeqns: point(&i.get("maxeqns")),
        tidyint: point(&i.get("tidyint")),
        max_exceeded: i.get("_max_exceeded").truthy(),
        automaton: machine,
        new_rules: read_rules(g, &i.get("_new_rules")),
        rules: read_rules(g, &i.get("rules")),
        cache: (inst(&i.get("rules_cache"), DEQUE).args().iter())
            .map(|p| {
                let p = items(p);
                (the_word(g, &p[0]), the_word(g, &p[1]))
            })
            .collect(),
        changed: false,
    }
}

fn write_rewriting(g: &Inst, i: &Inst, r: &Rewriting) {
    i.set("_is_confluent", r.is_confluent.map_or(Obj::None, Obj::Bool));
    i.set("maxeqns", point_obj(r.maxeqns));
    i.set("tidyint", point_obj(r.tidyint));
    i.set("_max_exceeded", Obj::Bool(r.max_exceeded));
    let machine = maybe(i, "reduction_automaton");
    let machine = match (&machine, &r.automaton) {
        (Some(m), Some(_)) => Some(inst(m, MACHINE).clone()),
        (None, Some(a)) => {
            let alphabet = words_obj(g, &a.alphabet);
            let m = Instance::new(
                MACHINE,
                Obj::None,
                vec![
                    ("name", Obj::str(&a.name)),
                    ("automaton_alphabet", alphabet),
                    ("states", dict(vec![])),
                ],
            );
            Some(m)
        }
        _ => None,
    };
    if let (Some(m), Some(a)) = (&machine, &r.automaton) {
        let Obj::Dict(old) = m.get("states") else {
            not_ported("states that are no dict");
        };
        let old: Vec<(Name, Obj)> = (old.borrow().iter())
            .map(|(n, s)| (read_name(g, n), s.clone()))
            .collect();
        let states = (a.states.iter())
            .map(|(n, s)| {
                let state = match old.iter().find(|p| p.0 == *n) {
                    Some((_, Obj::Inst(i))) => i.clone(),
                    _ => Instance::new(
                        STATE,
                        Obj::None,
                        vec![
                            ("name", name_obj(g, n)),
                            ("transitions", Obj::None),
                            ("state_machine", Obj::Inst(m.clone())),
                        ],
                    ),
                };
                let to = (s.transitions.iter())
                    .map(|(l, n)| (word_obj(g, l), name_obj(g, n)))
                    .collect();
                state.set("transitions", dict(to));
                state.set("state_type", Obj::str(&s.kind.to_string()));
                state.set("rh_rule", optional(&s.rh_rule, |w| word_obj(g, w)));
                (name_obj(g, n), Obj::Inst(state))
            })
            .collect();
        m.set("states", dict(states));
    }
    i.set("reduction_automaton", machine.map_or(Obj::None, Obj::Inst));
    i.set("_new_rules", rules_obj(g, &r.new_rules));
    i.set("rules", rules_obj(g, &r.rules));
    let pairs = (r.cache.iter())
        .map(|(a, b)| Obj::tuple(vec![word_obj(g, a), word_obj(g, b)]))
        .collect();
    match maybe(i, "rules_cache") {
        Some(Obj::Inst(d)) => d.set_base(Obj::list(pairs)),
        _ => i.set(
            "rules_cache",
            Obj::Inst(Instance::new(
                DEQUE,
                Obj::list(pairs),
                vec![("maxlen", int(50))],
            )),
        ),
    }
}

// ---------------------------------------------------------------------------
// the session

impl Session {
    fn fp(&self, i: &Inst) -> FpGroup {
        let known =
            |v: &[(Inst, FpGroup)]| (v.iter().find(|p| Rc::ptr_eq(&p.0, i))).map(|p| p.1.clone());
        if let Some(g) = known(&self.groups.borrow()) {
            return g;
        }
        let (free, relators) = parts(i);
        let gens = words(&free, &i.get("generators"));
        let g = FpGroup::with(&space(&free).free, gens, relators.to_vec());
        self.groups.borrow_mut().push((i.clone(), g.clone()));
        g.standardized.set(i.get("_is_standardized").truthy());
        *g.order.borrow_mut() = maybe(i, "_order").map(|o| read_order(&o));
        *g.table.borrow_mut() = maybe(i, "_coset_table").map(|c| read_table(inst(&c, TABLE)));
        *g.rewriting.borrow_mut() =
            maybe(i, "_rewriting_system").map(|r| read_rewriting(&free, inst(&r, REWRITING)));
        if let Some(t) = maybe(i, "_perm_isomorphism") {
            let t = self.hom(inst(&t, HOM));
            let Gp::Perm(p) = &t.codomain else {
                not_ported("this _perm_isomorphism");
            };
            *g.perm.borrow_mut() = Some((p.clone(), t.data.clone()));
        }
        g
    }

    fn fp_obj(&self, g: &FpGroup) -> Inst {
        let known = (self.groups.borrow().iter())
            .find(|p| Rc::ptr_eq(&p.1.0, &g.0))
            .map(|p| p.0.clone());
        if let Some(i) = known {
            return i;
        }
        let free = group_for(&g.free);
        bind_generators(&free, &g.generators);
        let relators = words_obj(&free, &g.relators);
        let relators = match g.relators_tuple.get() {
            true => Obj::tuple(items(&relators)),
            false => relators,
        };
        let i = Instance::new(
            FP_GROUP,
            Obj::None,
            vec![
                ("free_group", Obj::Inst(free.clone())),
                ("relators", relators),
                ("generators", free.get("generators")),
            ],
        );
        let class = MadeClass {
            name: "FpGroupElement".to_string(),
            bases: vec![super::free::ELEMENT.to_string()],
            attributes: RefCell::new(vec![("group".to_string(), Obj::Inst(i.clone()))]),
        };
        i.set("dtype", Obj::MadeClass(Rc::new(class)));
        i.set("_coset_table", Obj::None);
        i.set("_is_standardized", Obj::Bool(false));
        i.set("_order", Obj::None);
        i.set("_center", Obj::None);
        let r = Instance::new(
            REWRITING,
            Obj::None,
            vec![
                ("group", Obj::Inst(i.clone())),
                ("alphabet", i.get("generators")),
            ],
        );
        i.set("_rewriting_system", Obj::Inst(r));
        i.set("_perm_isomorphism", Obj::None);
        g.with_rewriting(|r| r.changed = true);
        self.groups.borrow_mut().push((i.clone(), g.clone()));
        i
    }

    fn gp(&self, o: &Obj) -> Option<Gp> {
        Some(match o {
            Obj::Inst(i) if i.is(groups::GROUP) => Gp::Perm(groups::read(i)),
            Obj::Inst(i) if i.is(super::free::GROUP) => {
                let s = space(i);
                Gp::Free(s.free.clone(), s.gens.clone())
            }
            Obj::Inst(i) if i.is(FP_GROUP) => Gp::Fp(self.fp(i)),
            _ => return None,
        })
    }

    fn a_gp(&self, o: &Obj) -> Gp {
        self.gp(o)
            .unwrap_or_else(|| not_ported(format!("a {} as a group", type_name(o))))
    }

    fn gp_obj(&self, g: &Gp) -> Obj {
        match g {
            Gp::Perm(g) => groups::obj(g),
            Gp::Free(f, _) => Obj::Inst(group_for(f)),
            Gp::Fp(g) => Obj::Inst(self.fp_obj(g)),
        }
    }

    /// The element `o` of the group; `None` if it is of another one.
    fn el(&self, g: &Gp, o: &Obj) -> Option<El> {
        match g {
            Gp::Perm(_) => array_form(o).map(|_| El::P(p(o))),
            g => word_in(&group_for(&g.free()), o).map(El::W),
        }
    }

    fn the_el(&self, g: &Gp, o: &Obj) -> El {
        self.el(g, o)
            .unwrap_or_else(|| not_ported("an element of another group"))
    }

    fn el_obj(&self, g: &Gp, x: &El) -> Obj {
        match x {
            El::P(p) => groups::p_obj(p),
            El::W(w) => word_obj(&group_for(&g.free()), w),
        }
    }

    fn pairs(&self, from: &Gp, to: &Gp, o: &Obj) -> Dict<El, El> {
        let Obj::Dict(d) = o else {
            not_ported("images that are no dict");
        };
        let d = d.borrow();
        (d.iter())
            .map(|(a, b)| (self.the_el(from, a), self.the_el(to, b)))
            .collect()
    }

    fn pairs_obj(&self, from: &Gp, to: &Gp, d: &Dict<El, El>) -> Obj {
        dict(
            (d.iter())
                .map(|(a, b)| (self.el_obj(from, a), self.el_obj(to, b)))
                .collect(),
        )
    }

    fn sub(&self, o: &Obj) -> Sub {
        if groups::is_group(o) {
            return Sub::Perm(groups::group(o));
        }
        Sub::Fp(self.fp_sub(inst(o, FP_SUBGROUP)))
    }

    fn fp_sub(&self, i: &Inst) -> Rc<FpSubgroup> {
        let known = (self.subgroups.borrow().iter())
            .find(|p| Rc::ptr_eq(&p.0, i))
            .map(|p| p.1.clone());
        if let Some(g) = known {
            return g;
        }
        let parent = self.a_gp(&i.get("parent"));
        let free = group_for(&parent.free());
        let word = |o: &Obj| match o {
            Obj::Tuple(t) => MinWord::Pair(the_word(&free, &t[0]), the_word(&free, &t[1])),
            o => MinWord::Word(the_word(&free, o)),
        };
        let g = Rc::new(FpSubgroup {
            generators: words(&free, &i.get("generators")),
            normal: i.get("normal").truthy(),
            c: RefCell::new(maybe(i, "C").map(|c| read_table(inst(&c, TABLE)))),
            min_words: RefCell::new(
                maybe(i, "_min_words").map(|v| items(&v).iter().map(word).collect()),
            ),
            parent,
        });
        self.subgroups.borrow_mut().push((i.clone(), g.clone()));
        g
    }

    fn sub_obj(&self, g: &Sub) -> Obj {
        let g = match g {
            Sub::Perm(g) => return groups::obj(g),
            Sub::Fp(g) => g,
        };
        let known = (self.subgroups.borrow().iter())
            .find(|p| Rc::ptr_eq(&p.1, g))
            .map(|p| p.0.clone());
        if let Some(i) = known {
            return Obj::Inst(i);
        }
        let free = group_for(&g.parent.free());
        let i = Instance::new(
            FP_SUBGROUP,
            Obj::None,
            vec![
                ("parent", self.gp_obj(&g.parent)),
                ("generators", words_obj(&free, &g.generators)),
                ("_min_words", Obj::None),
                ("C", Obj::None),
                ("normal", Obj::Bool(g.normal)),
            ],
        );
        self.subgroups.borrow_mut().push((i.clone(), g.clone()));
        Obj::Inst(i)
    }

    fn hom(&self, i: &Inst) -> Hom {
        let known = (self.homs.borrow().iter())
            .find(|p| Rc::ptr_eq(&p.0, i))
            .map(|p| p.1.clone());
        if let Some(t) = known {
            return t;
        }
        let domain = self.a_gp(&i.get("domain"));
        let codomain = self.a_gp(&i.get("codomain"));
        let data = Rc::new(HomData {
            images: self.pairs(&domain, &codomain, &i.get("images")),
            inverses: RefCell::new(
                maybe(i, "_inverses").map(|d| self.pairs(&codomain, &domain, &d)),
            ),
            kernel: RefCell::new(maybe(i, "_kernel").map(|k| self.sub(&k))),
            image: RefCell::new(maybe(i, "_image").map(|k| self.sub(&k))),
        });
        let t = Hom {
            domain,
            codomain,
            data,
        };
        self.homs.borrow_mut().push((i.clone(), t.clone()));
        t
    }

    fn hom_obj(&self, t: &Hom) -> Obj {
        let known = (self.homs.borrow().iter())
            .find(|p| Rc::ptr_eq(&p.1.data, &t.data))
            .map(|p| p.0.clone());
        if let Some(i) = known {
            return Obj::Inst(i);
        }
        let i = Instance::new(
            HOM,
            Obj::None,
            vec![
                ("domain", self.gp_obj(&t.domain)),
                ("codomain", self.gp_obj(&t.codomain)),
                (
                    "images",
                    self.pairs_obj(&t.domain, &t.codomain, &t.data.images),
                ),
                ("_inverses", Obj::None),
                ("_kernel", Obj::None),
                ("_image", Obj::None),
            ],
        );
        self.homs.borrow_mut().push((i.clone(), t.clone()));
        Obj::Inst(i)
    }

    /// Writes what was computed into the objects.
    fn finish(&self) {
        let (mut a, mut b, mut c) = (0, 0, 0);
        loop {
            let g = self.groups.borrow().get(a).cloned();
            let u = self.subgroups.borrow().get(b).cloned();
            let t = self.homs.borrow().get(c).cloned();
            if let Some((i, g)) = g {
                a += 1;
                self.write_fp(&i, &g);
            } else if let Some((i, u)) = u {
                b += 1;
                if maybe(&i, "C").is_none()
                    && let Some(c) = &*u.c.borrow()
                {
                    let parent = inst(&i.get("parent"), FP_GROUP).clone();
                    let table = new_table(&parent, Some(i.get("generators")), c);
                    i.set("C", Obj::Inst(table));
                }
                if maybe(&i, "_min_words").is_none()
                    && let Some(v) = &*u.min_words.borrow()
                {
                    let free = group_for(&u.parent.free());
                    let word = |w: &MinWord| match w {
                        MinWord::Word(w) => word_obj(&free, w),
                        MinWord::Pair(r, p) => {
                            Obj::tuple(vec![word_obj(&free, r), word_obj(&free, p)])
                        }
                    };
                    i.set("_min_words", Obj::list(v.iter().map(word).collect()));
                }
            } else if let Some((i, t)) = t {
                c += 1;
                if maybe(&i, "_inverses").is_none()
                    && let Some(d) = &*t.data.inverses.borrow()
                {
                    i.set("_inverses", self.pairs_obj(&t.codomain, &t.domain, d));
                }
                for (name, g) in [("_kernel", &t.data.kernel), ("_image", &t.data.image)] {
                    if maybe(&i, name).is_none()
                        && let Some(g) = &*g.borrow()
                    {
                        i.set(name, self.sub_obj(g));
                    }
                }
            } else {
                return;
            }
        }
    }

    fn write_fp(&self, i: &Inst, g: &FpGroup) {
        if maybe(i, "_order").is_none()
            && let Some(o) = &*g.order.borrow()
        {
            i.set("_order", order_obj(o));
        }
        if let Some(c) = &*g.table.borrow() {
            match maybe(i, "_coset_table") {
                None => {
                    let c = new_table(i, Some(Obj::list(vec![])), c);
                    i.set("_coset_table", Obj::Inst(c));
                }
                Some(o) if i.get("_is_standardized").truthy() != g.standardized.get() => {
                    write_table(inst(&o, TABLE), c);
                }
                _ => {}
            }
            i.set("_is_standardized", Obj::Bool(g.standardized.get()));
        }
        if let Some(r) = &mut *g.rewriting.borrow_mut()
            && r.changed
        {
            r.changed = false;
            let free = group_for(&g.free);
            write_rewriting(&free, inst(&i.get("_rewriting_system"), REWRITING), r);
        }
        if maybe(i, "_perm_isomorphism").is_none()
            && let Some((p, data)) = &*g.perm.borrow()
        {
            let t = self.hom_obj(&Hom {
                domain: Gp::Fp(g.clone()),
                codomain: Gp::Perm(p.clone()),
                data: data.clone(),
            });
            i.set("_perm_isomorphism", t);
        }
    }
}

// ---------------------------------------------------------------------------
// dispatch

/// The options of an enumeration.
fn options<'a>(
    max_cosets: Option<Obj>,
    draft: &'a Option<CosetTable>,
    incomplete: Option<Obj>,
) -> Options<'a> {
    Options {
        max_cosets: given(max_cosets).map(|m| point(&m)),
        draft: draft.as_ref(),
        incomplete: flag(incomplete, false),
        modified: false,
    }
}

fn read_draft(o: Option<Obj>) -> Option<CosetTable> {
    given(o).map(|c| read_table(inst(&c, TABLE)))
}

fn by_relators(o: Option<Obj>) -> bool {
    match o {
        None => true,
        Some(Obj::Str(t)) => &*t == "relator_based",
        Some(_) => false,
    }
}

const NAMES: [&str; 5] = ["H", "strategy", "max_cosets", "draft", "incomplete"];

fn list_of(v: Vec<Obj>) -> Obj {
    Obj::list(v)
}

fn unwrap_perm(g: &Gp, name: &str, what: &str) -> crate::combinatorics::group::Group {
    let Gp::Fp(g) = g else {
        unreachable!("an FpGroup");
    };
    if g.order().is_infinite() {
        raise(
            ErrorKind::NotImplementedError,
            format!("{what} is not implemented for infinite groups ({name})"),
        );
    }
    g.to_perm_group().0
}

fn fp_attribute(z: &Session, i: &Inst, name: &str) -> Option<Obj> {
    if !matches!(
        name,
        "identity"
            | "is_group"
            | "is_FpGroup"
            | "is_PermutationGroup"
            | "is_abelian"
            | "is_nilpotent"
            | "is_solvable"
            | "is_cyclic"
            | "elements"
    ) {
        return None;
    }
    let g = z.fp(i);
    let free = group_for(&g.free);
    let perm = || g.to_perm_group().0;
    Some(match name {
        "identity" => word_obj(&free, &free::identity()),
        "is_group" | "is_FpGroup" => Obj::Bool(true),
        "is_PermutationGroup" => Obj::Bool(false),
        "is_abelian" => Obj::Bool(perm().is_abelian()),
        "is_nilpotent" => Obj::Bool(perm().is_nilpotent()),
        "is_solvable" => Obj::Bool(perm().is_solvable()),
        "is_cyclic" if g.generators.len() <= 1 => Obj::Bool(true),
        "is_cyclic" => Obj::Bool(
            unwrap_perm(&Gp::Fp(g.clone()), name, "Check for infinite Cyclic group").is_cyclic(),
        ),
        _ => {
            let (p, t) = g.to_perm_group();
            let v = (p.elements().iter())
                .map(|x| z.el_obj(&t.domain, &t.invert(&El::P(x.clone()))))
                .collect();
            list_of(v)
        }
    })
}

fn fp_method(z: &Session, i: &Inst, name: &str, args: &mut Args) -> Option<Obj> {
    let g = z.fp(i);
    let free = group_for(&g.free);
    let word = |w: &W| word_obj(&free, w);
    // the generators of a subgroup of the isomorphic permutation group
    let back = |h: &crate::combinatorics::group::Group| {
        let t = g.to_perm_group().1;
        let v = (h.gens.iter())
            .map(|x| z.el_obj(&t.domain, &t.invert(&El::P(x.clone()))))
            .collect();
        list_of(v)
    };
    let perm = || g.to_perm_group().0;
    let image = |o: Option<Obj>| {
        let t = g.to_perm_group().1;
        let one = |o: &Obj| t.apply(&El::W(the_word(&free, o))).p();
        let o = required(o);
        let v = match &o {
            Obj::List(_) | Obj::Tuple(_) => items(&o).iter().map(one).collect(),
            o => vec![one(o)],
        };
        crate::combinatorics::group::Group::new(v)
    };
    Some(match name {
        "make_confluent" => {
            g.with_rewriting(|r| r.make_confluent(false));
            Obj::None
        }
        "reduce" => {
            let [w] = args.bind(["word"], 1);
            word(&g.reduce(&the_word(&free, &required(w))))
        }
        "equals" => {
            let [a, b] = args.bind(["word1", "word2"], 2);
            let (a, b) = (the_word(&free, &required(a)), the_word(&free, &required(b)));
            g.equals(&a, &b).map_or(Obj::None, Obj::Bool)
        }
        "subgroup" => {
            let [gens, c, hom] = args.bind(["gens", "C", "homomorphism"], 1);
            let gens = items(&required(gens));
            if !gens.iter().all(|x| super::free::word(x).is_some()) {
                value_error("Generators must be `FreeGroupElement`s");
            }
            let Some(gens) = gens
                .iter()
                .map(|x| word_in(&free, x))
                .collect::<Option<Vec<W>>>()
            else {
                value_error("Given generators are not members of the group");
            };
            let hom = flag(hom, false);
            let (h, elements) = g.subgroup(&gens, read_draft(c), hom);
            let o = Obj::Inst(z.fp_obj(&h));
            if !hom {
                return Some(o);
            }
            let (from, to) = (Gp::Fp(h), Gp::Fp(g.clone()));
            let images = elements.into_iter().map(El::W).collect();
            let t = homs::homomorphism(&from, &to, from.generators(), images, false);
            Obj::tuple(vec![o, z.hom_obj(&t)])
        }
        "coset_enumeration" | "coset_table" => {
            let [h, strategy, max, draft, incomplete] = args.bind(NAMES, 1);
            let h = required(h);
            let draft = read_draft(draft);
            let o = options(max, &draft, incomplete);
            // (`if not H`)
            let v = match name == "coset_table" && !h.truthy() {
                true => vec![],
                false => words(&free, &h),
            };
            let strategy = by_relators(strategy);
            if name == "coset_table" {
                return Some(rows_obj(&g.coset_table(&v, strategy, &o)));
            }
            let c = g.coset_enumeration(&v, strategy, &o);
            Obj::Inst(new_table(i, Some(h), &c))
        }
        "standardize_coset_table" => {
            let mut c = g.table.borrow_mut();
            let Some(c) = &mut *c else {
                raise(
                    ErrorKind::AttributeError,
                    "'NoneType' object has no attribute 'standardize'",
                );
            };
            c.standardize();
            g.standardized.set(true);
            Obj::None
        }
        "order" => order_obj(&g.order()),
        "index" => {
            let [h, strategy] = args.bind(["H", "strategy"], 1);
            let h = required(h);
            if matches!(&h, Obj::List(l) if l.borrow().is_empty()) {
                return Some(order_obj(&g.order()));
            }
            order_obj(&g.index(&words(&free, &h), by_relators(strategy)))
        }
        "_is_infinite" => {
            if g.is_infinite() {
                Obj::Bool(true)
            } else {
                Obj::None
            }
        }
        "_finite_index_subgroup" if args.pos.is_empty() && args.kw.is_empty() => {
            match g.finite_index_subgroup() {
                None => Obj::tuple(vec![Obj::None, Obj::None]),
                Some((gens, c)) => {
                    let gens = words_obj(&free, &gens);
                    let c = new_table(i, Some(gens.clone()), &c);
                    Obj::tuple(vec![gens, Obj::Inst(c)])
                }
            }
        }
        "most_frequent_generator" => word(&g.most_frequent_generator()),
        "random" => word(&g.random()),
        "_to_perm_group" => {
            let (p, t) = g.to_perm_group();
            Obj::tuple(vec![groups::obj(&p), z.hom_obj(&t)])
        }
        "derived_series" => list_of(perm().derived_series().iter().map(back).collect()),
        "lower_central_series" => list_of(perm().lower_central_series().iter().map(back).collect()),
        "center" => back(&perm().center()),
        "derived_subgroup" => back(&perm().derived_subgroup()),
        "centralizer" => {
            let [o] = args.bind(["other"], 1);
            let h = image(o);
            back(&perm().centralizer(&h))
        }
        "normal_closure" => {
            let [o] = args.bind(["other"], 1);
            let h = image(o);
            back(&perm().normal_closure(&h, 10))
        }
        "abelian_invariants" => Obj::list(ints(
            unwrap_perm(&Gp::Fp(g.clone()), name, "abelian invariants").abelian_invariants(),
        )),
        "composition_series" => list_of(
            (unwrap_perm(&Gp::Fp(g.clone()), name, "composition series").composition_series())
                .iter()
                .map(groups::obj)
                .collect(),
        ),
        _ => return None,
    })
}

/// The letters of the word `o`, for a scan.
fn letters(g: &Inst, o: Option<Obj>) -> Vec<usize> {
    the_word(g, &required(o)).letters()
}

fn table_method(i: &Inst, name: &str, args: &mut Args) -> Option<Obj> {
    let mut c = read_table(i);
    let g = inst(
        &inst(&i.get("fp_group"), FP_GROUP).get("free_group"),
        super::free::GROUP,
    )
    .clone();
    let grp = inst(&i.get("_grp"), super::free::GROUP).clone();
    let full = |r: Result<(), coset::Full>| {
        if let Err(e) = r {
            e.raise();
        }
    };
    let pair = |args: &mut Args, names: [&str; 2]| {
        let [a, b] = args.bind(names, 2);
        (point(&required(a)), point(&required(b)))
    };
    let sets = |o: Option<Obj>| -> Vec<Vec<usize>> {
        (items(&required(o)).iter())
            .map(|w| the_word(&g, w).letters())
            .collect()
    };
    let r = match name {
        "copy" => {
            let group = inst(&i.get("fp_group"), FP_GROUP).clone();
            return Some(Obj::Inst(new_table(
                &group,
                Some(i.get("subgroup")),
                &c.copy(),
            )));
        }
        "is_complete" => return Some(Obj::Bool(c.is_complete())),
        "conjugates" => {
            let [r] = args.bind(["R"], 1);
            let sets = c.conjugates(&words(&g, &required(r)));
            let set = |v: &Vec<W>| Obj::set(v.iter().map(|w| word_obj(&g, w)).collect());
            return Some(Obj::list(sets.iter().map(set).collect()));
        }
        "coset_representative" => {
            let [k] = args.bind(["coset"], 1);
            let w = c.coset_representative(point(&required(k)));
            return Some(optional(&w, |w| word_obj(&g, w)));
        }
        "define" | "modified_define" | "define_c" => {
            let [alpha, x, modified] = args.bind(["alpha", "x", "modified"], 2);
            let (alpha, x) = (point(&required(alpha)), column(&g, &required(x)));
            full(if name == "define_c" {
                c.define_c(alpha, x)
            } else {
                c.define(alpha, x, name == "modified_define" || flag(modified, false))
            });
            Obj::None
        }
        "scan_c" | "scan_and_fill_c" => {
            let [alpha, w] = args.bind(["alpha", "word"], 2);
            full(c.scan_c(point(&required(alpha)), &letters(&g, w), name != "scan_c"));
            Obj::None
        }
        "scan_and_fill" => {
            let [alpha, w] = args.bind(["alpha", "word"], 2);
            full(c.scan(point(&required(alpha)), &letters(&g, w), None, true));
            Obj::None
        }
        "scan" => {
            let [alpha, w, y, fill, modified] =
                args.bind(["alpha", "word", "y", "fill", "modified"], 2);
            let y = given(y)
                .filter(|_| flag(modified, false))
                .map(|y| the_word(&grp, &y));
            let alpha = point(&required(alpha));
            full(c.scan(alpha, &letters(&g, w), y.as_ref(), flag(fill, false)));
            Obj::None
        }
        "modified_scan" | "modified_scan_and_fill" => {
            let [alpha, w, y, fill] = args.bind(["alpha", "w", "y", "fill"], 3);
            let fill = name == "modified_scan_and_fill" || flag(fill, false);
            let y = the_word(&grp, &required(y));
            full(c.scan(point(&required(alpha)), &letters(&g, w), Some(&y), fill));
            Obj::None
        }
        "scan_check" => {
            let [alpha, w] = args.bind(["alpha", "word"], 2);
            Obj::Bool(c.scan_check(point(&required(alpha)), &letters(&g, w)))
        }
        "coincidence" | "coincidence_c" => {
            let (a, b) = pair(args, ["alpha", "beta"]);
            if name == "coincidence" {
                c.coincidence(a, b);
            } else {
                c.coincidence_c(a, b);
            }
            Obj::None
        }
        "modified_coincidence" => {
            let [a, b, w] = args.bind(["alpha", "beta", "w"], 3);
            let w = the_word(&grp, &required(w));
            c.modified_coincidence(point(&required(a)), point(&required(b)), &w);
            Obj::None
        }
        // (it gives nothing back)
        "modified_rep" => {
            let [k] = args.bind(["k"], 1);
            c.rep(point(&required(k)), true);
            Obj::None
        }
        "rep" => {
            let [k, modified] = args.bind(["k", "modified"], 1);
            point_obj(c.rep(point(&required(k)), flag(modified, false)))
        }
        "look_ahead" => {
            c.look_ahead();
            Obj::None
        }
        "process_deductions" | "process_deductions_check" => {
            let [a, b] = args.bind(["R_c_x", "R_c_x_inv"], 2);
            let (a, b) = (sets(a), sets(b));
            if name == "process_deductions" {
                c.process_deductions(&a, &b);
                Obj::None
            } else {
                Obj::Bool(c.process_deductions_check(&a, &b))
            }
        }
        "switch" => {
            let (a, b) = pair(args, ["beta", "gamma"]);
            if a.max(b) >= c.table.len() {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            c.switch(a, b);
            Obj::None
        }
        "standardize" => {
            c.standardize();
            Obj::None
        }
        "compress" => {
            c.compress();
            Obj::None
        }
        _ => return None,
    };
    write_table(i, &c);
    Some(r)
}

fn rewriting_method(z: &Session, i: &Inst, name: &str, args: &mut Args) -> Option<Obj> {
    let g = z.fp(inst(&i.get("group"), FP_GROUP));
    let free = group_for(&g.free);
    let word = |w: &W| word_obj(&free, w);
    let some = |b: Option<bool>| b.map_or(Obj::None, Obj::Bool);
    Some(match name {
        "set_max" => {
            let [n] = args.bind(["n"], 1);
            g.with_rewriting(|r| r.set_max(point(&required(n))));
            Obj::None
        }
        "is_confluent" => some(g.with_rewriting(Rewriting::confluent)),
        "make_confluent" => {
            let [check] = args.bind(["check"], 0);
            some(g.with_rewriting(|r| r.make_confluent(flag(check, false))))
        }
        "_check_confluence" => some(g.with_rewriting(|r| r.make_confluent(true))),
        "add_rule" => {
            let [a, b, check] = args.bind(["w1", "w2", "check"], 2);
            let (a, b) = (the_word(&free, &required(a)), the_word(&free, &required(b)));
            let keys = g.with_rewriting(|r| r.add_rule(&a, &b, flag(check, false)));
            // (what it had worked out before it stopped is kept)
            let keys = keys.unwrap_or_else(|e| {
                z.finish();
                e.raise()
            });
            Obj::set(keys.iter().map(word).collect())
        }
        "reduce" => {
            let [w, exclude] = args.bind(["word", "exclude"], 1);
            let w = the_word(&free, &required(w));
            let exclude = given(exclude).map(|w| the_word(&free, &w));
            word(&g.with_rewriting(|r| r.reduce(&w, exclude.as_ref())))
        }
        "reduce_using_automaton" => {
            let [w] = args.bind(["word"], 1);
            let w = the_word(&free, &required(w));
            word(&g.with_rewriting(|r| r.reduce_using_automaton(&w)))
        }
        _ => return None,
    })
}

fn hom_method(z: &Session, i: &Inst, name: &str, args: &mut Args) -> Option<Obj> {
    let t = z.hom(i);
    let some = |b: Option<bool>| b.map_or(Obj::None, Obj::Bool);
    Some(match name {
        "invert" => {
            let [g] = args.bind(["g"], 1);
            let one = |o: &Obj| z.el_obj(&t.domain, &t.invert(&z.the_el(&t.codomain, o)));
            match required(g) {
                o @ Obj::List(_) => list_of(items(&o).iter().map(one).collect()),
                o if array_form(&o).is_some() || super::free::word(&o).is_some() => one(&o),
                _ => Obj::None,
            }
        }
        "kernel" => z.sub_obj(&t.kernel()),
        "image" => z.sub_obj(&t.image()),
        "is_injective" => Obj::Bool(t.is_injective()),
        "is_surjective" => some(t.is_surjective()),
        "is_isomorphism" => some(t.is_isomorphism()),
        "is_trivial" => Obj::Bool(t.is_trivial()),
        "compose" => {
            let [o] = args.bind(["other"], 1);
            z.hom_obj(&t.compose(&z.hom(inst(&required(o), HOM))))
        }
        "restrict_to" => {
            let [h] = args.bind(["H"], 1);
            let h = required(h);
            if !groups::is_group(&h) {
                value_error("Given H is not a subgroup of the domain");
            }
            z.hom_obj(&t.restrict_to(&groups::group(&h)))
        }
        "invert_subgroup" => {
            let [h] = args.bind(["H"], 1);
            groups::obj(&t.invert_subgroup(&groups::group(&required(h))))
        }
        _ => return None,
    })
}

/// `homomorphism(elem)`.
fn apply(z: &Session, t: &Hom, o: &Obj) -> Obj {
    if let Obj::List(_) | Obj::Tuple(_) = o {
        if matches!(t.domain, Gp::Perm(_)) {
            type_error("A PermutationGroup contains only Permutations as elements");
        }
        return list_of(items(o).iter().map(|x| apply(z, t, x)).collect());
    }
    match z.el(&t.domain, o) {
        Some(x) => z.el_obj(&t.codomain, &t.apply(&x)),
        None if matches!(t.domain, Gp::Perm(_)) => {
            type_error("A PermutationGroup contains only Permutations as elements")
        }
        None => value_error("The supplied element does not belong to the domain"),
    }
}

// ---------------------------------------------------------------------------
// polycyclic groups

fn read_collector(i: &Inst) -> (Inst, Collector) {
    let free = inst(&i.get("free_group"), super::free::GROUP).clone();
    let presentation = match i.find("pc_presentation") {
        Some(Obj::Dict(d)) => (d.borrow().iter())
            .map(|(k, v)| (the_word(&free, k), word_in(&free, v)))
            .collect(),
        _ => Dict::default(),
    };
    let c = Collector {
        pcgs: ps(&i.get("pcgs")),
        series: items(&i.get("pc_series"))
            .iter()
            .map(groups::group)
            .collect(),
        relative_order: items(&i.get("relative_order")).iter().map(small).collect(),
        free: space(&free).free.clone(),
        gens: space(&free).gens.clone(),
        presentation,
    };
    (free, c)
}

fn collector_obj(pcgs: Obj, series: Obj, relative: Obj, free: Option<&Inst>) -> Obj {
    let series_of = |o: &Obj| -> Vec<_> { items(o).iter().map(groups::group).collect() };
    let orders: Vec<i64> = items(&relative).iter().map(small).collect();
    let free = free.map(|g| (space(g).free.clone(), space(g).gens.clone()));
    let c = Collector::new(&ps(&pcgs), &series_of(&series), &orders, free);
    let free = group_for(&c.free);
    bind_generators(&free, &c.gens);
    let index = (c.free.symbols.iter().enumerate())
        .map(|(k, s)| (expr(s.clone()), point_obj(k)))
        .collect();
    Obj::Inst(Instance::new(
        COLLECTOR,
        Obj::None,
        vec![
            ("pcgs", pcgs),
            ("pc_series", series),
            ("relative_order", relative),
            ("free_group", Obj::Inst(free.clone())),
            ("index", dict(index)),
            ("pc_presentation", relators_obj(&free, &c)),
        ],
    ))
}

fn relators_obj(free: &Inst, c: &Collector) -> Obj {
    dict(
        (c.presentation.iter())
            .map(|(k, w)| {
                let w = w.as_ref().map_or(Obj::tuple(vec![]), |w| word_obj(free, w));
                (word_obj(free, k), w)
            })
            .collect(),
    )
}

fn pc_group_obj(pcgs: Obj, series: Obj, relative: Obj, collector: Option<Obj>) -> Obj {
    let collector = collector
        .unwrap_or_else(|| collector_obj(pcgs.clone(), series.clone(), relative.clone(), None));
    Obj::Inst(Instance::new(
        PC_GROUP,
        Obj::None,
        vec![
            ("pcgs", pcgs),
            ("pc_series", series),
            ("relative_order", relative),
            ("collector", collector),
        ],
    ))
}

fn collector_method(i: &Inst, name: &str, args: &mut Args) -> Option<Obj> {
    let (free, mut c) = read_collector(i);
    let element = |args: &mut Args| {
        let [x] = args.bind(["element"], 1);
        p(&required(x))
    };
    let sylls = |v: &[(usize, i64)]| {
        Obj::tuple(
            v.iter()
                .map(|&(s, e)| Obj::tuple(vec![expr(c.free.symbols[s].clone()), int(e)]))
                .collect(),
        )
    };
    let word = |o: Option<Obj>| the_word(&free, &required(o));
    // a word of a group that shares symbols with the collector's
    let foreign = |o: Option<Obj>| {
        let o = required(o);
        let Some((g, w)) = super::free::word(&o) else {
            not_ported("a word of this shape");
        };
        let from = &space(&g).free.symbols;
        let place = |k: usize| {
            let found = c.free.symbols.iter().position(|x| *x == from[k]);
            found.unwrap_or_else(|| raise(ErrorKind::KeyError, from[k].to_string()))
        };
        free::word(w.0.iter().map(|&(k, e)| (place(k), e)).collect())
    };
    Some(match name {
        "exponent_vector" => int_list(c.exponent_vector(&element(args))),
        "depth" => point_obj(c.depth(&element(args))),
        "leading_exponent" => c.leading_exponent(&element(args)).map_or(Obj::None, int),
        "minimal_uncollected_subword" => {
            let [w] = args.bind(["word"], 1);
            c.uncollected(&foreign(w)).map_or(Obj::None, |v| sylls(&v))
        }
        "collected_word" => {
            let [w] = args.bind(["word"], 1);
            word_obj(&free, &c.collected_word(&word(w)))
        }
        "subword_index" => {
            let [a, b] = args.bind(["word", "w"], 2);
            let (a, b) = c
                .subword_index(&foreign(a), &foreign(b))
                .map_or((-1, -1), |(a, b)| (a as i64, b as i64));
            Obj::tuple(vec![int(a), int(b)])
        }
        "map_relation" => {
            let [w] = args.bind(["w"], 1);
            let w = c.map_relation(&word(w));
            w.map_or(Obj::tuple(vec![]), |w| word_obj(&free, &w))
        }
        "relations" => {
            let split = |power: bool| {
                dict(
                    (c.presentation.iter())
                        .filter(|(k, _)| (k.0.len() == 1) == power)
                        .map(|(k, w)| {
                            let w = w
                                .as_ref()
                                .map_or(Obj::tuple(vec![]), |w| word_obj(&free, w));
                            (word_obj(&free, k), w)
                        })
                        .collect(),
                )
            };
            Obj::tuple(vec![split(true), split(false)])
        }
        "pc_relators" => {
            c.find_relators();
            let d = relators_obj(&free, &c);
            i.set("pc_presentation", d.clone());
            d
        }
        "induced_pcgs" => {
            let [gens] = args.bind(["gens"], 1);
            let gens = required(gens);
            // (`while G`)
            let given = if gens.truthy() { ps(&gens) } else { vec![] };
            let out = ps_obj(&c.induced_pcgs(&given));
            if let Obj::List(v) = &gens {
                v.borrow_mut().clear(); // it works through the list it was given
            }
            out
        }
        "_sift" => {
            let [v, g] = args.bind(["z", "g"], 2);
            let v: Vec<_> = (items(&required(v)).iter())
                .map(|x| array_form(x).map(|_| p(x)))
                .collect();
            groups::p_obj(&c.sift(&v, &p(&required(g))))
        }
        "constructive_membership_test" => {
            let [v, g] = args.bind(["ipcgs", "g"], 2);
            c.membership(&ps(&required(v)), &p(&required(g)));
            Obj::Bool(false)
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------

pub(super) fn attribute(i: &Inst, name: &str) -> Option<Obj> {
    let z = Session::default();
    let v = match i.path() {
        FP_GROUP => fp_attribute(&z, i, name),
        TABLE => match name {
            "omega" => Some(points(&read_table(i).omega())),
            "n" => Some(point_obj(read_table(i).n())),
            "coset_table_max_limit" => Some(point_obj(coset::MAX_LIMIT)),
            "max_stack_size" => Some(point_obj(coset::max_stack())),
            _ => None,
        },
        REWRITING if name == "is_confluent" => rewriting_method(
            &z,
            i,
            name,
            &mut Args {
                name: name.to_string(),
                pos: vec![],
                kw: vec![],
            },
        ),
        PC_GROUP if matches!(name, "is_group" | "is_solvable") => Some(Obj::Bool(true)),
        _ => None,
    };
    z.finish();
    v
}

pub(super) fn method(i: &Inst, name: &str, mut args: Args) -> Option<Obj> {
    let args = &mut args;
    let z = Session::default();
    let v = match i.path() {
        FP_GROUP => fp_method(&z, i, name, args),
        TABLE => table_method(i, name, args),
        REWRITING if name != "is_confluent" => rewriting_method(&z, i, name, args),
        HOM => hom_method(&z, i, name, args),
        COLLECTOR => collector_method(i, name, args),
        PC_GROUP => match name {
            "length" => Some(point_obj(items(&i.get("pcgs")).len())),
            "is_prime_order" => Some(Obj::Bool(
                (items(&i.get("relative_order")).iter())
                    .all(|n| rsympy_ntheory::isprime(&as_int(n))),
            )),
            _ => None,
        },
        FP_SUBGROUP => {
            let g = z.fp_sub(i);
            match name {
                "order" => Some(order_obj(&g.order())),
                "to_FpGroup" => Some(match &g.parent {
                    Gp::Free(..) => Obj::Inst(group_for(&g.free_names())),
                    _ => type_error(
                        "FpGroup.subgroup() missing 1 required positional argument: 'gens'",
                    ),
                }),
                _ => None,
            }
        }
        _ => None,
    };
    z.finish();
    v
}

/// `i(*args)`.
pub(super) fn call_inst(i: &Inst, args: &Args) -> Obj {
    if !i.is(HOM) {
        not_ported(format!("calling a {}", i.class_name()));
    }
    let [g] = args.pos.as_slice() else {
        type_error("GroupHomomorphism.__call__() takes 2 positional arguments");
    };
    let z = Session::default();
    let v = apply(&z, &z.hom(i), g);
    z.finish();
    v
}

pub(super) fn contains(i: &Inst, x: &Obj) -> bool {
    let z = Session::default();
    let v = match i.path() {
        FP_GROUP => word_in(&parts(i).0, x).is_some(),
        FP_SUBGROUP => {
            let g = z.fp_sub(i);
            g.contains(&the_word(&group_for(&g.parent.free()), x))
        }
        _ => not_ported(format!("in for a {}", i.class_name())),
    };
    z.finish();
    v
}

pub(super) fn py_str(i: &Inst) -> Option<String> {
    let z = Session::default();
    Some(match i.path() {
        FP_GROUP => z.fp(i).text(),
        FP_SUBGROUP => z.fp_sub(i).text(),
        TABLE => {
            let c = read_table(i);
            let g = z.fp(inst(&i.get("fp_group"), FP_GROUP));
            let v: Vec<String> = c.subgroup.iter().map(|w| free::text(&c.free, w)).collect();
            format!(
                "Coset Table on {} with [{}] as subgroup generators",
                g.text(),
                v.join(", ")
            )
        }
        MACHINE => match i.get("name") {
            Obj::Str(t) => t.to_string(),
            _ => return None,
        },
        _ => return None,
    })
}

/// The methods of `PermutationGroup` that make objects of this module.
pub(super) fn group_method(i: &Inst, name: &str, args: &mut Args) -> Option<Obj> {
    let g = groups::read(i);
    let z = Session::default();
    let v = match name {
        "presentation" => z.gp_obj(&homs::presentation(&g)),
        "strong_presentation" => z.gp_obj(&homs::strong_presentation(&g)),
        "sylow_subgroup" => {
            let [q] = args.bind(["p"], 1);
            let q = as_int(&required(q));
            if !rsympy_ntheory::isprime(&q) {
                value_error("p must be a prime");
            }
            let q = q
                .as_usize()
                .unwrap_or_else(|| not_ported("so large a prime"));
            groups::obj(&homs::sylow_subgroup(&g, q))
        }
        "_p_elements_group" => {
            let [q] = args.bind(["p"], 1);
            groups::obj(&homs::p_elements_group(&g, point(&required(q))))
        }
        "_verify" => {
            let [k, phi, y, alpha] = args.bind(["K", "phi", "z", "alpha"], 4).map(required);
            let (k, phi) = (groups::group(&k), z.hom(inst(&phi, HOM)));
            match homs::verify(&g, &k, &phi, &p(&y), point(&alpha)) {
                Ok(rels) => {
                    let Gp::Free(free, _) = &phi.domain else {
                        not_ported("PermutationGroup._verify for words of a presentation");
                    };
                    let rels = words_obj(&group_for(free), &rels);
                    Obj::tuple(vec![Obj::Bool(true), rels])
                }
                Err(perm) => Obj::tuple(vec![Obj::Bool(false), groups::p_obj(&perm)]),
            }
        }
        "polycyclic_group" => {
            let (pcgs, series, relative) = pc::polycyclic(&g);
            let series = Obj::list(series.iter().map(groups::obj).collect());
            pc_group_obj(ps_obj(&pcgs), series, int_list(relative), None)
        }
        _ => return None,
    };
    z.finish();
    Some(v)
}

/// A function or class of the modules.
pub(super) fn call(module: &str, f: &str, a: &mut Args) -> Option<Obj> {
    let z = Session::default();
    let v = call_in(&z, module, f, a);
    z.finish();
    v
}

fn call_in(z: &Session, module: &str, f: &str, a: &mut Args) -> Option<Obj> {
    let relators = |g: &Inst, o: &Obj| words(g, o);
    Some(match (module, f) {
        ("fp_groups", "FpGroup" | "fp_group" | "xfp_group") => {
            let [g, r] = a.bind(["fr_grp", "relators"], if f == "FpGroup" { 2 } else { 1 });
            let r = r.unwrap_or_else(|| Obj::tuple(vec![]));
            let g = required(g);
            if let Obj::Str(_) | Obj::Entry(_) = g {
                let class = match g {
                    Obj::Str(_) => "str",
                    _ => "function",
                };
                raise(
                    ErrorKind::AttributeError,
                    format!("'{class}' object has no attribute 'generators'"),
                );
            }
            let free = inst(&g, super::free::GROUP).clone();
            let g = FpGroup::with(
                &space(&free).free,
                space(&free).gens.clone(),
                relators(&free, &r),
            );
            let i = z.fp_obj(&g);
            i.set("relators", r);
            match f {
                "FpGroup" => Obj::Inst(i),
                _ => raise(ErrorKind::TypeError, "'method' object is not iterable"),
            }
        }
        ("fp_groups", "FpSubgroup") => {
            let [g, gens, normal] = a.bind(["G", "gens", "normal"], 2);
            let g = required(g);
            let parent = z.a_gp(&g);
            let v = words(&group_for(&parent.free()), &required(gens));
            let normal = normal.unwrap_or(Obj::Bool(false));
            z.sub_obj(&Sub::Fp(Rc::new(FpSubgroup::new(
                &parent,
                &v,
                normal.truthy(),
            ))))
        }
        ("fp_groups", "low_index_subgroups") => {
            let [g, n, y] = a.bind(["G", "N", "Y"], 2);
            let g = required(g);
            let g = inst(&g, FP_GROUP);
            let (free, r) = parts(g);
            let y = y.map(|y| words(&free, &y)).unwrap_or_default();
            let v = coset::low_index_subgroups(&space(&free).free, &r, point(&required(n)), &y);
            // (the copies of a table share its subgroup)
            let subgroup = Obj::list(vec![]);
            let one = |c: &CosetTable| Obj::Inst(new_table(g, Some(subgroup.clone()), c));
            Obj::list(v.iter().map(one).collect())
        }
        ("fp_groups", "simplify_presentation") => {
            let change = flag(a.take("change_gens"), false);
            match a.pos.as_slice() {
                [g] => {
                    if !is(g, FP_GROUP) {
                        type_error("The argument must be an instance of FpGroup");
                    }
                    let g = z.fp(inst(g, FP_GROUP));
                    let (free, gens, rels) =
                        fp::simplify_presentation(&g.free, &g.generators, &g.relators, change);
                    let g = if gens.is_empty() {
                        FpGroup::new(&crate::combinatorics::free::FreeGroup::named(&[]), vec![])
                    } else {
                        FpGroup::with(&free, generators_of(&free), rels)
                    };
                    Obj::Inst(z.fp_obj(&g))
                }
                [gens, rels] => {
                    let v = items(gens);
                    let Some((g, _)) = v.first().and_then(super::free::word) else {
                        return Some(Obj::tuple(vec![gens.clone(), rels.clone()]));
                    };
                    let (free, new, r) = fp::simplify_presentation(
                        &space(&g).free,
                        &words(&g, gens),
                        &words(&g, rels),
                        change,
                    );
                    let to = group_for(&free);
                    if change {
                        bind_generators(&to, &new);
                    }
                    let new = words_obj(&to, &new);
                    let new = if change || matches!(gens, Obj::Tuple(_)) {
                        Obj::tuple(items(&new))
                    } else {
                        new
                    };
                    Obj::tuple(vec![new, words_obj(&to, &r)])
                }
                _ => raise(ErrorKind::RuntimeError, "Not enough arguments"),
            }
        }
        ("fp_groups", "elimination_technique_1") => {
            let [gens, rels, _one] = a.bind(["gens", "rels", "identity"], 3);
            let gens = required(gens);
            let Some((g, _)) = items(&gens).first().and_then(super::free::word) else {
                not_ported("elimination_technique_1 without generators");
            };
            let (new, rels) =
                fp::elimination_technique_1(&words(&g, &gens), &words(&g, &required(rels)));
            Obj::tuple(vec![words_obj(&g, &new), words_obj(&g, &rels)])
        }
        ("fp_groups", "_simplify_relators") => {
            let [rels] = a.bind(["rels"], 1);
            let rels = required(rels);
            match items(&rels).first().and_then(super::free::word) {
                Some((g, _)) => words_obj(&g, &fp::simplify_relators(&words(&g, &rels))),
                None if items(&rels).is_empty() => Obj::list(vec![]),
                None => not_ported("relators that are no words"),
            }
        }
        ("fp_groups", "define_schreier_generators") => {
            let [c, homomorphism] = a.bind(["C", "homomorphism"], 1);
            let c = required(c);
            define_schreier(inst(&c, TABLE), flag(homomorphism, false));
            Obj::None
        }
        ("fp_groups", "reidemeister_relators") => {
            let [c] = a.bind(["C"], 1);
            let c = required(c);
            let i = inst(&c, TABLE);
            let (g, s) = read_schreier(i);
            let (gens, rels) = fp::reidemeister_relators(&read_table(i), &s);
            i.set("_schreier_generators", words_obj(&g, &gens));
            i.set("_reidemeister_relators", words_obj(&g, &rels));
            Obj::None
        }
        ("fp_groups", "elimination_technique_2") => {
            let [c] = a.bind(["C"], 1);
            let c = required(c);
            let i = inst(&c, TABLE);
            let g = schreier_group(i);
            let read = |name: &str| words(&g, &schreier_state(i, name));
            let (rels, gens) = (read("_reidemeister_relators"), read("_schreier_generators"));
            let (gens, rels) = fp::elimination_technique_2(&gens, &rels);
            let (gens, rels) = (words_obj(&g, &gens), words_obj(&g, &rels));
            i.set("_schreier_generators", gens.clone());
            i.set("_reidemeister_relators", rels.clone());
            Obj::tuple(vec![gens, rels])
        }
        ("fp_groups", "rewrite") => {
            let [c, alpha, w] = a.bind(["C", "alpha", "w"], 3);
            let c = required(c);
            let i = inst(&c, TABLE);
            let (g, s) = read_schreier(i);
            let (free, _) = parts(inst(&i.get("fp_group"), FP_GROUP));
            let w = the_word(&free, &required(w));
            let alpha = point(&required(alpha));
            word_obj(&g, &fp::rewrite(&read_table(i), &s.p, alpha, &w))
        }
        ("fp_groups", "first_in_class") => {
            let [c, y] = a.bind(["C", "Y"], 1);
            let c = required(c);
            let i = inst(&c, TABLE);
            let (free, _) = parts(inst(&i.get("fp_group"), FP_GROUP));
            let y = y.map(|y| words(&free, &y)).unwrap_or_default();
            let y: Vec<_> = y.iter().map(|w| w.letters()).collect();
            Obj::Bool(coset::first_in_class(&read_table(i), &y))
        }
        ("fp_groups", "reidemeister_presentation") => {
            let [g, h, c, hom] = a.bind(["fp_grp", "H", "C", "homomorphism"], 2);
            let g = required(g);
            let (free, r) = parts(inst(&g, FP_GROUP));
            let mut c = read_draft(c).unwrap_or_else(|| {
                let h = words(&free, &required(h));
                coset::enumerate_r(&space(&free).free, &r, &h, &Options::default())
            });
            let hom = flag(hom, false);
            let p = fp::reidemeister_presentation(&mut c, hom);
            let to = group_for(&p.free);
            bind_generators(&to, &p.gens);
            let words = |g: &Inst, v: &[W]| Obj::tuple(v.iter().map(|w| word_obj(g, w)).collect());
            let mut out = vec![words(&to, &p.gens), words(&to, &p.rels)];
            if hom {
                out.push(words_obj(&free, &p.elements));
            }
            Obj::tuple(out)
        }
        ("coset_table", "CosetTable") => {
            let [g, h, max] = a.bind(["fp_grp", "subgroup", "max_cosets"], 2);
            let (g, h) = (required(g), required(h));
            let g = inst(&g, FP_GROUP);
            let (free, r) = parts(g);
            let max = given(max).map(|m| point(&m));
            let c = CosetTable::new(&space(&free).free, &r, &words(&free, &h), max);
            Obj::Inst(new_table(g, Some(h), &c))
        }
        (
            "coset_table",
            "coset_enumeration_r" | "coset_enumeration_c" | "modified_coset_enumeration_r",
        ) => {
            let [g, y, max, draft, incomplete, modified] = a.bind(
                [
                    "fp_grp",
                    "Y",
                    "max_cosets",
                    "draft",
                    "incomplete",
                    "modified",
                ],
                2,
            );
            let (g, y) = (required(g), required(y));
            let g = inst(&g, FP_GROUP);
            let (free, r) = parts(g);
            let draft = read_draft(draft);
            let mut o = options(max, &draft, incomplete);
            o.modified = f.starts_with("modified") || flag(modified, false);
            let v = words(&free, &y);
            let f = if f == "coset_enumeration_c" {
                coset::enumerate_c
            } else {
                coset::enumerate_r
            };
            let c = f(&space(&free).free, &r, &v, &o);
            Obj::Inst(new_table(g, Some(y), &c))
        }
        ("homomorphisms", "homomorphism") => {
            let [g, h, gens, images, check] =
                a.bind(["domain", "codomain", "gens", "images", "check"], 3);
            let (g, h) = (required(g), required(h));
            let Some(domain) = z.gp(&g) else {
                type_error("The domain must be a group");
            };
            let Some(codomain) = z.gp(&h) else {
                type_error("The codomain must be a group");
            };
            let gens: Option<Vec<El>> = items(&required(gens))
                .iter()
                .map(|x| z.el(&domain, x))
                .collect();
            let Some(gens) = gens else {
                value_error("The supplied generators must be a subset of the domain's generators");
            };
            let images = images.map(|v| items(&v)).unwrap_or_default();
            let images: Option<Vec<El>> = images.iter().map(|x| z.el(&codomain, x)).collect();
            let Some(images) = images else {
                if matches!(codomain, Gp::Perm(_)) {
                    type_error("A PermutationGroup contains only Permutations as elements");
                }
                value_error("The images must be elements of the codomain");
            };
            let t = homs::homomorphism(&domain, &codomain, gens, images, flag(check, true));
            z.hom_obj(&t)
        }
        ("homomorphisms", "GroupHomomorphism") => {
            let [g, h, images] = a.bind(["domain", "codomain", "images"], 3);
            let slots = vec![
                ("domain", required(g)),
                ("codomain", required(h)),
                ("images", required(images)),
                ("_inverses", Obj::None),
                ("_kernel", Obj::None),
                ("_image", Obj::None),
            ];
            Obj::Inst(Instance::new(HOM, Obj::None, slots))
        }
        ("homomorphisms", "group_isomorphism" | "is_isomorphic") => {
            let [g, h, iso] = a.bind(["G", "H", "isomorphism"], 2);
            let group = |o: Option<Obj>| {
                z.gp(&required(o)).unwrap_or_else(|| {
                    type_error("The group must be a PermutationGroup or an FpGroup")
                })
            };
            let (g, h) = (group(g), group(h));
            let iso = f == "group_isomorphism" && flag(iso, true);
            let (yes, t) = homs::group_isomorphism(&g, &h, iso);
            if iso {
                Obj::tuple(vec![Obj::Bool(yes), optional(&t, |t| z.hom_obj(t))])
            } else {
                Obj::Bool(yes)
            }
        }
        ("homomorphisms", "orbit_homomorphism" | "block_homomorphism") => {
            let [g, v] = a.bind(["group", "omega"], 2);
            let g = groups::group(&required(g));
            let v = usizes(&required(v));
            if f == "block_homomorphism" && (v.len() < g.degree || v.iter().any(|&b| b >= v.len()))
            {
                crate::error::raise(
                    crate::error::ErrorKind::IndexError,
                    "list index out of range",
                )
            }
            if f == "block_homomorphism" && v.len() != g.degree {
                not_ported("blocks for more points than the group has");
            }
            z.hom_obj(&if f == "orbit_homomorphism" {
                homs::orbit_homomorphism(&g, &v)
            } else {
                homs::block_homomorphism(&g, &v)
            })
        }
        ("pc_groups", "PolycyclicGroup") => {
            let [g, series, relative, c] = a.bind(
                ["pc_sequence", "pc_series", "relative_order", "collector"],
                3,
            );
            pc_group_obj(required(g), required(series), required(relative), given(c))
        }
        ("pc_groups", "Collector") => {
            let [g, series, relative, free, _p] = a.bind(
                [
                    "pcgs",
                    "pc_series",
                    "relative_order",
                    "free_group_",
                    "pc_presentation",
                ],
                3,
            );
            let free = given(free);
            let free = free.as_ref().map(|g| inst(g, super::free::GROUP));
            collector_obj(required(g), required(series), required(relative), free)
        }
        _ => return None,
    })
}

/// The generators as the group's own object has them.
fn generators_of(free: &Free) -> Vec<W> {
    space(&group_for(free)).gens.clone()
}
