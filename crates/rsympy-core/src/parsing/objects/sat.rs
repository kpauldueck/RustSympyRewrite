//! `SATSolver` of `sympy.logic.algorithms.dpll2` as the object that its
//! callers see: with its heap, its scores and its watched literals.
//! (`logic::dpll2` is the solver that `satisfiable` runs.)

use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;

use super::{dict, int, items, required};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::eval::{Args, py_eq};
use crate::parsing::ext::PyObject;
use crate::parsing::pyobj::Obj;
use crate::py::PyIntSet;

pub(super) const SOLVER: &str = "sympy.logic.algorithms.dpll2.SATSolver";
const LEVEL: &str = "sympy.logic.algorithms.dpll2.Level";

/// `Level(decision, flipped)`.
struct Level {
    decision: i64,
    var_settings: RefCell<PyIntSet>,
    flipped: bool,
}

impl Level {
    fn new(decision: i64, flipped: bool) -> Rc<Level> {
        let var_settings = RefCell::new(PyIntSet::new());
        Rc::new(Level {
            decision,
            var_settings,
            flipped,
        })
    }
}

/// A `dict` with ints for keys, in insertion order.
struct IntDict<T>(Vec<(i64, T)>);

impl<T> IntDict<T> {
    fn find(&self, k: i64) -> Option<&T> {
        self.0.iter().find(|p| p.0 == k).map(|p| &p.1)
    }

    /// `d[k]` of a `defaultdict`.
    fn at(&mut self, k: i64, default: impl FnOnce() -> T) -> &mut T {
        let i = self.0.iter().position(|p| p.0 == k).unwrap_or_else(|| {
            self.0.push((k, default()));
            self.0.len() - 1
        });
        &mut self.0[i].1
    }

    fn obj(&self, f: impl Fn(&T) -> Obj) -> Vec<(Obj, Obj)> {
        self.0.iter().map(|(k, v)| (int(*k), f(v))).collect()
    }
}

struct State {
    symbols: Vec<Obj>,
    interval: i64,
    simple: bool,
    var_settings: PyIntSet,
    is_unsatisfied: bool,
    unit_prop_queue: Vec<i64>,
    sentinels: IntDict<PyIntSet>,
    occurrence_count: IntDict<i64>,
    variable_set: Vec<bool>,
    clauses: Vec<Vec<i64>>,
    /// As `heapq` lays it out.
    lit_heap: Vec<(f64, i64)>,
    lit_scores: IntDict<f64>,
    levels: Vec<Rc<Level>>,
    num_decisions: i64,
    num_learned_clauses: i64,
    original_num_clauses: usize,
}

struct Solver(Rc<RefCell<State>>);

fn literals(set: &PyIntSet) -> Vec<i64> {
    set.iter()
        .map(|l| l.as_i64().expect("a small int"))
        .collect()
}

fn number(o: &Obj) -> i64 {
    match o {
        Obj::Int(i) => i.as_i64().unwrap_or_else(|| not_ported("a large literal")),
        _ => not_ported("a SATSolver of other than ints"),
    }
}

/// `list(clause)`
fn clause(o: &Obj) -> Vec<i64> {
    let v: Vec<i64> = items(o).iter().map(number).collect();
    match o {
        Obj::Set(_) | Obj::FrozenSet(_) => literals(&int_set(&v)),
        _ => v,
    }
}

fn int_set(v: &[i64]) -> PyIntSet {
    let mut set = PyIntSet::new();
    for i in v {
        set.add((*i).into());
    }
    set
}

fn set_obj(s: &PyIntSet) -> Obj {
    Obj::Set(Rc::new(literals(s).into_iter().map(int).collect()))
}

fn ints(v: &[i64]) -> Obj {
    Obj::list(v.iter().copied().map(int).collect())
}

/// `heapq.heappush(heap, item)`.
fn push(heap: &mut Vec<(f64, i64)>, item: (f64, i64)) {
    heap.push(item);
    let last = heap.len() - 1;
    sift_down(heap, 0, last);
}

fn sift_down(heap: &mut [(f64, i64)], start: usize, mut pos: usize) {
    let new = heap[pos];
    while pos > start {
        let parent = (pos - 1) >> 1;
        if new >= heap[parent] {
            break;
        }
        heap[pos] = heap[parent];
        pos = parent;
    }
    heap[pos] = new;
}

/// `heapq.heappop(heap)`.
fn pop(heap: &mut Vec<(f64, i64)>) -> (f64, i64) {
    let last = heap.pop().expect("it is not empty");
    if heap.is_empty() {
        return last;
    }
    let top = std::mem::replace(&mut heap[0], last);
    // _siftup(heap, 0)
    let (end, mut pos) = (heap.len(), 0);
    let mut child = 1;
    while child < end {
        let right = child + 1;
        if right < end && heap[child] >= heap[right] {
            child = right;
        }
        heap[pos] = heap[child];
        pos = child;
        child = 2 * pos + 1;
    }
    heap[pos] = last;
    sift_down(heap, 0, pos);
    top
}

impl State {
    fn new(clauses: &Obj, variables: &Obj, var_settings: &Obj, symbols: Option<Obj>) -> State {
        let symbols = match symbols {
            Some(s) => items(&s),
            None => {
                let mut v: Vec<i64> = items(variables).iter().map(number).collect();
                v.sort_unstable();
                v.into_iter().map(int).collect()
            }
        };
        let clauses: Vec<Vec<i64>> = items(clauses).iter().map(clause).collect();
        let mut s = State {
            symbols,
            interval: 500,
            simple: false,
            var_settings: int_set(&clause(var_settings)),
            is_unsatisfied: false,
            unit_prop_queue: vec![],
            sentinels: IntDict(vec![]),
            occurrence_count: IntDict(vec![]),
            variable_set: vec![false; items(variables).len() + 1],
            original_num_clauses: clauses.len(),
            clauses,
            lit_heap: vec![],
            lit_scores: IntDict(vec![]),
            levels: vec![Level::new(0, false)],
            num_decisions: 0,
            num_learned_clauses: 0,
        };
        for i in 0..s.clauses.len() {
            // Handle the unit clauses
            if let [lit] = s.clauses[i][..] {
                s.unit_prop_queue.push(lit);
                continue;
            }
            s.watch(i);
        }
        for var in 1..s.variable_set.len() as i64 {
            for lit in [var, -var] {
                let score = -*s.occurrence_count.at(lit, || 0) as f64;
                // (float(-0) is 0.0)
                *s.lit_scores.at(lit, || 0.0) = score + 0.0;
            }
            s.unset(var);
        }
        s
    }

    /// Makes the first and the last literal of a clause its sentinels.
    fn watch(&mut self, i: usize) {
        let clause = self.clauses[i].clone();
        let (Some(first), Some(last)) = (clause.first(), clause.last()) else {
            raise(ErrorKind::IndexError, "list index out of range");
        };
        for lit in [first, last] {
            self.sentinels.at(*lit, PyIntSet::new).add(i.into());
        }
        for lit in clause {
            *self.occurrence_count.at(lit, || 0) += 1;
        }
    }

    fn level(&self) -> &Rc<Level> {
        let level = self.levels.last();
        level.unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
    }

    fn variable(&mut self, lit: i64) -> &mut bool {
        let var = self.variable_set.get_mut(lit.unsigned_abs() as usize);
        var.unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
    }

    fn clause(&self, cls: i64) -> &[i64] {
        let n = self.clauses.len() as i64;
        let k = if cls < 0 { cls + n } else { cls };
        match usize::try_from(k).ok().and_then(|k| self.clauses.get(k)) {
            Some(c) => c,
            None => raise(ErrorKind::IndexError, "list index out of range"),
        }
    }

    /// `_vsids_lit_unset(lit)`.
    fn unset(&mut self, lit: i64) {
        for lit in [lit.abs(), -lit.abs()] {
            let Some(score) = self.lit_scores.find(lit) else {
                raise(ErrorKind::KeyError, lit.to_string());
            };
            push(&mut self.lit_heap, (*score, lit));
        }
    }

    fn clause_sat(&self, cls: i64) -> bool {
        let mut lits = self.clause(cls).iter();
        lits.any(|l| self.var_settings.contains(&(*l).into()))
    }

    fn is_sentinel(&mut self, lit: i64, cls: i64) -> bool {
        self.sentinels.at(lit, PyIntSet::new).contains(&cls.into())
    }

    fn assign(&mut self, lit: i64) {
        self.var_settings.add(lit.into());
        self.level().var_settings.borrow_mut().add(lit.into());
        *self.variable(lit) = true;
        for cls in literals(self.sentinels.at(-lit, PyIntSet::new)) {
            if self.clause_sat(cls) {
                continue;
            }
            let mut other = None;
            for new in self.clause(cls).to_vec() {
                if new == -lit {
                    continue;
                }
                if self.is_sentinel(new, cls) {
                    other = Some(new);
                } else if !*self.variable(new) {
                    self.sentinels.at(-lit, PyIntSet::new).discard(&cls.into());
                    self.sentinels.at(new, PyIntSet::new).add(cls.into());
                    other = None;
                    break;
                }
            }
            // Check if no sentinel update exists
            self.unit_prop_queue.extend(other);
        }
    }

    fn undo(&mut self) {
        let lits = literals(&self.level().var_settings.borrow());
        for lit in lits {
            self.var_settings.discard(&lit.into());
            self.unset(lit);
            *self.variable(lit) = false;
        }
        self.levels.pop();
    }

    fn unit_prop(&mut self) -> bool {
        let result = !self.unit_prop_queue.is_empty();
        while let Some(next) = self.unit_prop_queue.pop() {
            if self.var_settings.contains(&(-next).into()) {
                self.is_unsatisfied = true;
                self.unit_prop_queue.clear();
                return false;
            }
            self.assign(next);
        }
        result
    }

    fn simplify(&mut self) {
        while self.unit_prop() {}
    }

    fn calculate(&mut self) -> i64 {
        // Clean out the front of the heap as long the variables are set
        while let Some((_, lit)) = self.lit_heap.first().copied() {
            pop(&mut self.lit_heap);
            if !*self.variable(lit) {
                return lit;
            }
        }
        0
    }

    fn clause_added(&mut self, cls: &[i64]) {
        self.num_learned_clauses += 1;
        for lit in cls {
            if self.lit_scores.find(*lit).is_none() {
                raise(ErrorKind::KeyError, lit.to_string());
            }
            *self.lit_scores.at(*lit, || 0.0) += 1.0;
        }
    }

    fn learn(&mut self, cls: Vec<i64>) {
        self.clauses.push(cls.clone());
        self.watch(self.clauses.len() - 1);
        self.clause_added(&cls);
    }

    fn conflict(&self) -> Vec<i64> {
        self.levels.iter().skip(1).map(|l| -l.decision).collect()
    }

    fn flip(&mut self) {
        let lit = -self.level().decision;
        self.undo();
        self.levels.push(Level::new(lit, true));
    }

    /// `next(self._find_model())` of a generator that has given a model
    /// before if `started`.
    fn next_model(&mut self, started: bool) -> Option<Obj> {
        let mut flipped = started;
        if started {
            while self.level().flipped {
                self.undo();
            }
            if self.levels.len() == 1 {
                return None;
            }
            self.flip();
        } else {
            // Check if unit prop says the theory is unsat right off the bat
            self.simplify();
            if self.is_unsatisfied {
                return None;
            }
        }
        loop {
            if self.interval == 0 {
                raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
            }
            let lit = if std::mem::take(&mut flipped) {
                self.level().decision
            } else {
                // Pick a literal to set
                let lit = self.calculate();
                self.num_decisions += 1;
                if lit == 0 {
                    return Some(self.model());
                }
                self.levels.push(Level::new(lit, false));
                lit
            };
            self.assign(lit);
            self.simplify();
            // Check if we've made the theory unsat
            if std::mem::take(&mut self.is_unsatisfied) {
                // We unroll all of the decisions until we can flip a literal
                while self.level().flipped {
                    self.undo();
                    // If we've unrolled all the way, the theory is unsat
                    if self.levels.len() == 1 {
                        return None;
                    }
                }
                if self.simple {
                    self.learn(self.conflict());
                }
                self.flip();
                flipped = true;
            }
        }
    }

    fn model(&self) -> Obj {
        let mut model: Vec<(Obj, Obj)> = vec![];
        for lit in literals(&self.var_settings) {
            let Some(symbol) = self.symbols.get(lit.unsigned_abs() as usize - 1) else {
                raise(ErrorKind::IndexError, "list index out of range");
            };
            let value = Obj::Bool(lit > 0);
            match model.iter_mut().find(|(k, _)| py_eq(k, symbol)) {
                Some(p) => p.1 = value,
                None => model.push((symbol.clone(), value)),
            }
        }
        dict(model)
    }
}

/// `SATSolver(...)`.
pub(super) fn call(target: &str, args: &mut Args) -> Option<Obj> {
    if target == LEVEL {
        let [decision, flipped] = args.bind(["decision", "flipped"], 1);
        let flipped = flipped.is_some_and(|f| f.truthy());
        return Some(Obj::Py(Level::new(number(&required(decision)), flipped)));
    }
    if target != SOLVER {
        return None;
    }
    let names = [
        "clauses",
        "variables",
        "var_settings",
        "symbols",
        "heuristic",
        "clause_learning",
        "INTERVAL",
        "lra_theory",
    ];
    let [
        clauses,
        variables,
        set,
        symbols,
        heuristic,
        learning,
        interval,
        lra,
    ] = args.bind(names, 3);
    let given = |o: Option<Obj>| o.filter(|o| !matches!(o, Obj::None));
    if given(lra).is_some() {
        not_ported("a SATSolver with a theory");
    }
    let mut s = State::new(
        &required(clauses),
        &required(variables),
        &required(set),
        given(symbols),
    );
    let text = |o: Option<Obj>, default: &str| match o {
        None => default.to_string(),
        Some(Obj::Str(s)) => s.to_string(),
        Some(_) => String::new(),
    };
    s.simple = match text(learning, "none").as_str() {
        "none" => false,
        "simple" => true,
        _ => raise(ErrorKind::NotImplementedError, ""),
    };
    if text(heuristic, "vsids") != "vsids" {
        raise(ErrorKind::NotImplementedError, "");
    }
    if let Some(n) = interval {
        s.interval = number(&n);
    }
    Some(Obj::Py(Rc::new(Solver(Rc::new(RefCell::new(s))))))
}

impl PyObject for Solver {
    fn class(&self) -> &'static str {
        SOLVER
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of a SATSolver")
    }

    fn eq(&self, other: &Obj) -> bool {
        let Obj::Py(o) = other else { return false };
        let other = o.as_any().downcast_ref::<Solver>();
        other.is_some_and(|o| Rc::ptr_eq(&self.0, &o.0))
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        let s = self.0.borrow();
        let defaults = |class: &str, v: Vec<(Obj, Obj)>| Some(super::facts::default_dict(class, v));
        Some(match name {
            "var_settings" => set_obj(&s.var_settings),
            "heuristic" => Obj::str("vsids"),
            "is_unsatisfied" => Obj::Bool(s.is_unsatisfied),
            "_unit_prop_queue" => ints(&s.unit_prop_queue),
            "INTERVAL" => int(s.interval),
            "symbols" => Obj::list(s.symbols.clone()),
            "sentinels" => return defaults("set", s.sentinels.obj(set_obj)),
            "occurrence_count" => return defaults("int", s.occurrence_count.obj(|n| int(*n))),
            "variable_set" => Obj::list(s.variable_set.iter().map(|b| Obj::Bool(*b)).collect()),
            "clauses" => Obj::list(s.clauses.iter().map(|c| ints(c)).collect()),
            "lit_heap" => {
                let item =
                    |&(score, lit): &(f64, i64)| Obj::tuple(vec![Obj::Float(score), int(lit)]);
                Obj::list(s.lit_heap.iter().map(item).collect())
            }
            "lit_scores" => dict(s.lit_scores.obj(|x| Obj::Float(*x))),
            "levels" => {
                let level = |l: &Rc<Level>| Obj::Py(l.clone());
                Obj::list(s.levels.iter().map(level).collect())
            }
            "_current_level" => Obj::Py(s.level().clone()),
            "num_decisions" => int(s.num_decisions),
            "num_learned_clauses" => int(s.num_learned_clauses),
            "original_num_clauses" => int(s.original_num_clauses as i64),
            "lra" => Obj::None,
            _ => return None,
        })
    }

    fn method(&self, name: &str, mut args: Args) -> Obj {
        if name == "_find_model" {
            args.bind::<0>([], 0);
            let (solver, mut started, mut done) = (self.0.clone(), false, false);
            return Obj::iter(std::iter::from_fn(move || {
                if done {
                    return None;
                }
                let model = solver
                    .borrow_mut()
                    .next_model(std::mem::replace(&mut started, true));
                done = model.is_none();
                model
            }));
        }
        let mut s = self.0.borrow_mut();
        let one = |args: &mut Args, name: &str| {
            let [x] = args.bind([name], 1);
            required(x)
        };
        match name {
            "_clause_sat" => return Obj::Bool(s.clause_sat(number(&one(&mut args, "cls")))),
            "_is_sentinel" => {
                let [lit, cls] = args.bind(["lit", "cls"], 2).map(|o| number(&required(o)));
                return Obj::Bool(s.is_sentinel(lit, cls));
            }
            "_assign_literal" => s.assign(number(&one(&mut args, "lit"))),
            "_vsids_lit_unset" | "heur_lit_unset" => s.unset(number(&one(&mut args, "lit"))),
            "_vsids_lit_assigned" | "heur_lit_assigned" => drop(one(&mut args, "lit")),
            "_vsids_clause_added" | "heur_clause_added" => {
                s.clause_added(&clause(&one(&mut args, "cls")));
            }
            "_simple_add_learned_clause" => s.learn(clause(&one(&mut args, "cls"))),
            _ => {
                let known = [
                    "_undo",
                    "_simplify",
                    "_unit_prop",
                    "_pure_literal",
                    "_vsids_decay",
                    "_vsids_calculate",
                    "heur_calculate",
                    "_simple_compute_conflict",
                    "_simple_clean_clauses",
                ];
                if !known.contains(&name) {
                    not_ported(format!("the method {name} of a SATSolver"));
                }
                args.bind::<0>([], 0);
                match name {
                    "_undo" => s.undo(),
                    "_simplify" => s.simplify(),
                    "_unit_prop" => return Obj::Bool(s.unit_prop()),
                    "_pure_literal" => return Obj::Bool(false),
                    "_vsids_decay" => s.lit_scores.0.iter_mut().for_each(|p| p.1 /= 2.0),
                    "_vsids_calculate" | "heur_calculate" => return int(s.calculate()),
                    "_simple_compute_conflict" => return ints(&s.conflict()),
                    _ => {}
                }
            }
        }
        Obj::None
    }
}

impl PyObject for Level {
    fn class(&self) -> &'static str {
        LEVEL
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        not_ported("the text of a Level")
    }

    fn eq(&self, other: &Obj) -> bool {
        let Obj::Py(o) = other else { return false };
        let other = o.as_any().downcast_ref::<Level>();
        other.is_some_and(|o| std::ptr::eq(self, o))
    }

    fn truthy(&self) -> bool {
        true
    }

    fn attribute(&self, name: &str) -> Option<Obj> {
        Some(match name {
            "decision" => int(self.decision),
            "var_settings" => set_obj(&self.var_settings.borrow()),
            "flipped" => Obj::Bool(self.flipped),
            _ => return None,
        })
    }
}
