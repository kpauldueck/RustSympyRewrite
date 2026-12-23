//! `sympy.assumptions.cnf`: conjunctive normal forms of propositions, as the
//! solvers take them.
//!
//! The clauses are Python sets ([`crate::pyhash`]), so that the variables of
//! an [`EncodedCNF`] get the numbers SymPy gives them.

use std::cell::Cell;

use super::relation::equality::binrelpred;
use super::{P, apply, arguments, facts, function, is_applied, is_predicate};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::logic::boolalg::{and, combinations, not, or};
use crate::numbers::s;
use crate::py::PyDict;
use crate::pyhash::{FrozenSet, PyHash, PySet, str_hash, tuple_hash};

/// `Literal`: a proposition or its negation.
#[derive(Clone, Debug)]
pub struct Literal {
    pub lit: Expr,
    pub is_not: bool,
    hash: i64,
}

impl Literal {
    /// `Literal(lit, is_Not)`.
    pub fn new(lit: &Expr, is_not: bool) -> Literal {
        if lit.is_cls(C::Not) {
            return Literal::plain(lit.arg(0).clone(), true);
        }
        Literal::plain(lit.clone(), is_not)
    }

    fn plain(lit: Expr, is_not: bool) -> Literal {
        thread_local! {
            static NAME: i64 = str_hash("Literal");
        }
        let hash = tuple_hash([NAME.with(|n| *n), lit.py_hash(), i64::from(is_not)]);
        Literal { lit, is_not, hash }
    }

    /// `~self`.
    pub fn invert(&self) -> Literal {
        Literal::new(&self.lit, !self.is_not)
    }

    /// `self.rcall(expr)`: for a predicate, `Q.p` becomes `Q.p(expr)`.
    pub fn rcall(&self, expr: &Expr) -> Literal {
        Literal::new(&apply(&self.lit, vec![expr.clone()]), self.is_not)
    }

    /// The literal as a proposition.
    pub fn to_expr(&self) -> Expr {
        if self.is_not {
            not(&self.lit)
        } else {
            self.lit.clone()
        }
    }
}

impl PartialEq for Literal {
    fn eq(&self, other: &Literal) -> bool {
        self.is_not == other.is_not && self.lit == other.lit
    }
}

impl Eq for Literal {}

impl PyHash for Literal {
    fn py_hash(&self) -> i64 {
        self.hash
    }
}

/// A clause of a [`CNF`]: a disjunction.
pub type Clause = FrozenSet<Literal>;

/// `frozenset(items)`.
pub fn clause(items: impl IntoIterator<Item = Literal>) -> Clause {
    items.into_iter().collect::<PySet<_>>().into()
}

/// A negation normal form: what [`to_nnf`] gives, with the args of `AND` and
/// `OR` as they were given (`_args`).
#[derive(Clone, Debug)]
pub enum Nnf {
    Literal(Literal),
    Or(Vec<Nnf>),
    And(Vec<Nnf>),
}

impl Nnf {
    /// `~self`.
    fn invert(&self) -> Nnf {
        let all = |args: &[Nnf]| args.iter().map(Nnf::invert).collect();
        match self {
            Nnf::Literal(l) => Nnf::Literal(l.invert()),
            Nnf::Or(args) => Nnf::And(all(args)),
            Nnf::And(args) => Nnf::Or(all(args)),
        }
    }
}

/// `to_NNF(expr, composite_map)`, with `get_composite_predicates()` or
/// without a map.
pub fn to_nnf(expr: &Expr, composite: bool) -> Nnf {
    let nnf = |e: &Expr| to_nnf(e, composite);
    let all = |args: &[Expr]| args.iter().map(nnf).collect::<Vec<_>>();
    let applied;
    let expr = match binrelpred(expr.cls()) {
        Some(pred) => {
            applied = apply(&pred.expr(), expr.args().to_vec());
            &applied
        }
        None => expr,
    };
    match expr.cls() {
        // Strategy: negate the NNF of expr
        C::Not => return nnf(expr.arg(0)).invert(),
        C::Or => return Nnf::Or(argset(expr.args()).iter().map(nnf).collect()),
        C::And => return Nnf::And(argset(expr.args()).iter().map(nnf).collect()),
        C::Nand => return Nnf::And(all(expr.args())).invert(),
        C::Nor => return Nnf::Or(all(expr.args())).invert(),
        C::Xor | C::Xnor => {
            let args = all(expr.args());
            let mut cnfs = Vec::new();
            for i in (0..=args.len()).step_by(2) {
                for neg in combinations(args.len(), i) {
                    let clause = args.iter().enumerate().map(|(j, a)| {
                        if neg.contains(&j) {
                            a.invert()
                        } else {
                            a.clone()
                        }
                    });
                    cnfs.push(Nnf::Or(clause.collect()));
                }
            }
            let cnfs = Nnf::And(cnfs);
            return if expr.is_cls(C::Xnor) {
                cnfs.invert()
            } else {
                cnfs
            };
        }
        C::Implies => {
            return Nnf::Or(vec![nnf(expr.arg(0)).invert(), nnf(expr.arg(1))]);
        }
        C::Equivalent => {
            let args = all(expr.args());
            let n = args.len();
            let pairs = (0..n).map(|i| {
                let (a, b) = (&args[i], &args[(i + 1) % n]);
                Nnf::Or(vec![a.invert(), b.clone()])
            });
            return Nnf::And(pairs.collect());
        }
        C::ITE => {
            let (l, m, r) = (nnf(expr.arg(0)), nnf(expr.arg(1)), nnf(expr.arg(2)));
            return Nnf::And(vec![Nnf::Or(vec![l.invert(), m]), Nnf::Or(vec![l, r])]);
        }
        _ => {}
    }
    let parts = |p: &Expr| {
        P::of(p)
            .filter(|_| composite)
            .and_then(facts::composite_predicate)
    };
    if is_applied(expr) {
        if let Some(parts) = parts(function(expr)) {
            // newpred.rcall(*args)
            let newpred = parts
                .iter()
                .map(|p| apply(&p.expr(), arguments(expr).to_vec()));
            return nnf(&or(newpred.collect()));
        }
    } else if is_predicate(expr)
        && let Some(parts) = parts(expr)
    {
        return nnf(&or(parts.iter().map(|p| p.expr()).collect()));
    }
    Nnf::Literal(Literal::new(expr, false))
}

thread_local! {
    /// How [`argset`] orders the args it adds, and whether that mattered.
    static INSERTION: Cell<(Insertion, bool)> = const { Cell::new((Insertion::Sorted, false)) };
}

/// An order to add the args of an `And` or `Or` to their set in.
#[derive(Clone, Copy, PartialEq)]
enum Insertion {
    Sorted,
    Reversed,
    Rotated,
}

/// `expr._argset` of an And or Or with these args. SymPy's set was filled in
/// the order the args came to the constructor, which only shows where hashes
/// collide and is not known here: see [`in_any_order`].
pub(crate) fn argset(args: &[Expr]) -> PySet<Expr> {
    let (order, _) = INSERTION.get();
    let set: PySet<Expr> = match order {
        Insertion::Sorted => args.iter().cloned().collect(),
        Insertion::Reversed => args.iter().rev().cloned().collect(),
        Insertion::Rotated => {
            let (a, b) = args.split_at(args.len() / 2);
            b.iter().chain(a).cloned().collect()
        }
    };
    if !set.is_settled() {
        INSERTION.set((order, true));
    }
    set
}

/// What `f` gives for each order that [`argset`] may add args in: one result
/// if the order cannot be seen, else three, to compare.
pub(crate) fn in_any_order<T>(f: impl Fn() -> T) -> Vec<T> {
    /// (`f` may unwind with a Python exception.)
    struct Restore((Insertion, bool));
    impl Drop for Restore {
        fn drop(&mut self) {
            INSERTION.set(self.0);
        }
    }
    let _restore = Restore(INSERTION.replace((Insertion::Sorted, false)));
    let mut results = vec![f()];
    if INSERTION.get().1 {
        for order in [Insertion::Reversed, Insertion::Rotated] {
            INSERTION.set((order, true));
            results.push(f());
        }
    }
    results
}

/// `distribute_AND_over_OR(expr)`.
pub fn distribute_and_over_or(expr: &Nnf) -> CNF {
    let (args, join): (_, fn(&CNF, &CNF) -> CNF) = match expr {
        Nnf::Literal(l) => {
            return CNF {
                clauses: [clause([l.clone()])].into_iter().collect(),
            };
        }
        Nnf::Or(args) => (args, CNF::or),
        Nnf::And(args) => (args, CNF::and),
    };
    let mut cnfs = args.iter().map(distribute_and_over_or);
    let first = cnfs.next().expect("no empty And or Or").copy();
    cnfs.fold(first, |b, rest| join(&b, &rest))
}

/// `CNF`: a set of clauses.
#[derive(Clone, Debug, Default)]
pub struct CNF {
    pub clauses: PySet<Clause>,
}

impl CNF {
    /// `CNF()`.
    pub fn new() -> CNF {
        CNF::default()
    }

    /// `CNF.from_prop(prop)`.
    pub fn from_prop(prop: &Expr) -> CNF {
        let mut res = CNF::new();
        res.add(prop);
        res
    }

    /// `CNF.to_CNF(expr)`.
    pub fn to_cnf(expr: &Expr) -> CNF {
        distribute_and_over_or(&to_nnf(expr, true))
    }

    /// `self.add(prop)`.
    pub fn add(&mut self, prop: &Expr) {
        self.add_clauses(&CNF::to_cnf(prop).clauses);
    }

    /// `self.add_clauses(clauses)`.
    pub fn add_clauses(&mut self, clauses: &PySet<Clause>) {
        self.clauses.update(clauses);
    }

    /// `self.extend(props)`.
    pub fn extend(&mut self, props: &[Expr]) {
        for p in props {
            self.add(p);
        }
    }

    fn copy(&self) -> CNF {
        CNF {
            clauses: self.clauses.copy(),
        }
    }

    /// `self.all_predicates()`.
    pub fn all_predicates(&self) -> PySet<Expr> {
        let mut predicates = PySet::new();
        for c in self.clauses.iter() {
            predicates.update(&c.iter().map(|arg| arg.lit.clone()).collect());
        }
        predicates
    }

    /// `self._or(cnf)`.
    pub fn or(&self, cnf: &CNF) -> CNF {
        let mut clauses = PySet::new();
        for a in self.clauses.iter() {
            for b in cnf.clauses.iter() {
                let tmp = a.union(b);
                clauses.add(tmp.copy().into());
            }
        }
        CNF { clauses }
    }

    /// `self._and(cnf)`.
    pub fn and(&self, cnf: &CNF) -> CNF {
        CNF {
            clauses: self.clauses.union(&cnf.clauses),
        }
    }

    /// `self._not()`. `IndexError` for the empty CNF.
    pub fn not(&self) -> CNF {
        let negated = |c: &Clause| CNF {
            clauses: c.iter().map(|x| clause([x.invert()])).collect(),
        };
        let clss: Vec<&Clause> = self.clauses.iter().collect();
        let Some((last, rest)) = clss.split_last() else {
            crate::error::raise(crate::ErrorKind::IndexError, "list index out of range");
        };
        rest.iter().fold(negated(last), |ll, c| ll.or(&negated(c)))
    }

    /// `self.rcall(expr)`.
    pub fn rcall(&self, expr: &Expr) -> CNF {
        let clauses = self
            .clauses
            .iter()
            .map(|c| Nnf::Or(c.iter().map(|l| Nnf::Literal(l.rcall(expr))).collect()));
        distribute_and_over_or(&Nnf::And(clauses.collect()))
    }

    /// `CNF.CNF_to_cnf(cnf)`: the CNF as an expression.
    pub fn to_expr(&self) -> Expr {
        let clauses = self
            .clauses
            .iter()
            .map(|c| or(c.iter().map(Literal::to_expr).collect()));
        and(clauses.collect())
    }
}

/// A clause of an [`EncodedCNF`], whose literals are numbers. (0 is
/// `False`.)
#[derive(Clone, Debug)]
pub enum EncodedClause {
    Set(PySet<i64>),
    List(Vec<i64>),
}

impl EncodedClause {
    pub fn literals(&self) -> Vec<i64> {
        match self {
            EncodedClause::Set(s) => s.iter().copied().collect(),
            EncodedClause::List(l) => l.clone(),
        }
    }
}

/// `EncodedCNF`: a CNF whose propositions are numbered from 1.
#[derive(Clone, Debug, Default)]
pub struct EncodedCNF {
    pub data: Vec<EncodedClause>,
    pub encoding: PyDict<Expr, i64>,
    pub symbols: Vec<Expr>,
}

impl EncodedCNF {
    /// `EncodedCNF(data, encoding)`.
    pub fn new(data: Vec<EncodedClause>, encoding: PyDict<Expr, i64>) -> EncodedCNF {
        let symbols = encoding.keys().cloned().collect();
        EncodedCNF {
            data,
            encoding,
            symbols,
        }
    }

    /// A new `EncodedCNF()` after `from_cnf(cnf)`.
    pub fn from_cnf(cnf: &CNF) -> EncodedCNF {
        let symbols: Vec<Expr> = cnf.all_predicates().iter().cloned().collect();
        let encoding = symbols.iter().cloned().zip(1..).collect();
        let mut enc = EncodedCNF {
            data: Vec::new(),
            encoding,
            symbols,
        };
        enc.add_from_cnf(cnf);
        enc
    }

    /// `self.copy()`.
    pub fn copy(&self) -> EncodedCNF {
        let data = self.data.iter().map(|c| {
            EncodedClause::Set(match c {
                EncodedClause::Set(s) => s.copy(),
                EncodedClause::List(l) => l.iter().copied().collect(),
            })
        });
        EncodedCNF::new(data.collect(), self.encoding.clone())
    }

    /// `self.add_prop(prop)`.
    pub fn add_prop(&mut self, prop: &Expr) {
        self.add_from_cnf(&CNF::from_prop(prop));
    }

    /// `self.add_from_cnf(cnf)`.
    pub fn add_from_cnf(&mut self, cnf: &CNF) {
        for clause in cnf.clauses.iter() {
            let encoded = self.encode(clause);
            self.data.push(EncodedClause::Set(encoded));
        }
    }

    /// `self.encode(clause)`.
    pub fn encode(&mut self, clause: &Clause) -> PySet<i64> {
        let mut out = PySet::new();
        for arg in clause.iter() {
            let value = if arg.lit == s::false_() {
                0
            } else {
                self.encode_arg(arg)
            };
            out.add(value);
        }
        out
    }

    fn encode_arg(&mut self, arg: &Literal) -> i64 {
        let value = match self.encoding.get(&arg.lit) {
            Some(value) => *value,
            None => {
                let value = self.symbols.len() as i64 + 1;
                self.symbols.push(arg.lit.clone());
                self.encoding.insert(arg.lit.clone(), value);
                value
            }
        };
        if arg.is_not { -value } else { value }
    }
}
