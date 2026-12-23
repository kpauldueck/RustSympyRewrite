//! `sympy/simplify/cse_main.py`: common subexpression elimination.
//! (The optimizations of `cse_opts.py` are `sub_pre` and `sub_post` in
//! [`crate::simplify`].)

use std::collections::{HashMap, HashSet};
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// `Unevaluated(func, args)`: equal only to itself, as in Python.
struct Unevaluated {
    func: C,
    args: Vec<Node>,
}

/// What the algorithm walks over.
#[derive(Clone)]
enum Node {
    Basic(Expr),
    Uneval(Rc<Unevaluated>),
}

impl PartialEq for Node {
    fn eq(&self, other: &Node) -> bool {
        match (self, other) {
            (Node::Basic(a), Node::Basic(b)) => a == b,
            (Node::Uneval(a), Node::Uneval(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Eq for Node {}

impl Hash for Node {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            Node::Basic(e) => e.hash(state),
            Node::Uneval(u) => Rc::as_ptr(u).hash(state),
        }
    }
}

fn uneval(func: C, args: Vec<Node>) -> Node {
    Node::Uneval(Rc::new(Unevaluated { func, args }))
}

impl Node {
    fn args(&self) -> Vec<Node> {
        match self {
            Node::Basic(e) => e.args().iter().cloned().map(Node::Basic).collect(),
            Node::Uneval(u) => u.args.clone(),
        }
    }

    /// `symbol in self.free_symbols`.
    fn has_free(&self, x: &Expr) -> bool {
        match self {
            Node::Basic(e) => e.free_symbols().contains(x),
            Node::Uneval(u) => u.args.iter().any(|a| a.has_free(x)),
        }
    }
}

/// `list(expr)` if `iterable(expr)`.
fn items(e: &Expr) -> Option<Vec<Expr>> {
    match e.cls() {
        C::Tuple | C::TupleArg | C::ExprCondPair | C::FiniteSet => Some(e.args().to_vec()),
        C::Dict => Some(e.args().iter().map(|p| p.arg(0).clone()).collect()),
        C::Range | C::Naturals | C::Naturals0 | C::Integers | C::Rationals | C::ProductSet => {
            not_ported("cse of an iterable set")
        }
        _ => None,
    }
}

/// `OrderedSet` of function or argument numbers.
type Numbers = Vec<usize>;

fn insert(v: &mut Numbers, i: usize) {
    if !v.contains(&i) {
        v.push(i);
    }
}

fn difference(a: &Numbers, b: &Numbers) -> Numbers {
    a.iter().copied().filter(|x| !b.contains(x)).collect()
}

fn intersection(a: &Numbers, b: &Numbers) -> Numbers {
    a.iter().copied().filter(|x| b.contains(x)).collect()
}

/// `FuncArgTracker`: manages a mapping from functions to arguments and an
/// inverse mapping from arguments to functions.
#[derive(Default)]
struct FuncArgTracker {
    /// To minimize the number of symbolic comparisons, all function
    /// arguments get assigned a value number.
    value_numbers: HashMap<Node, usize>,
    value_number_to_value: Vec<Node>,
    // Both of these maps use integer indices for arguments / functions.
    arg_to_funcset: Vec<Numbers>,
    func_to_argset: Vec<Numbers>,
}

impl FuncArgTracker {
    fn new(funcs: &[Expr]) -> FuncArgTracker {
        let mut t = FuncArgTracker::default();
        for (i, func) in funcs.iter().enumerate() {
            let mut argset = Numbers::new();
            for a in func.args() {
                let n = t.get_or_add_value_number(Node::Basic(a.clone()));
                insert(&mut argset, n);
                insert(&mut t.arg_to_funcset[n], i);
            }
            t.func_to_argset.push(argset);
        }
        t
    }

    fn get_args_in_value_order(&self, argset: &Numbers) -> Vec<Node> {
        let mut v = argset.clone();
        v.sort_unstable();
        v.iter()
            .map(|n| self.value_number_to_value[*n].clone())
            .collect()
    }

    fn get_or_add_value_number(&mut self, value: Node) -> usize {
        let n = self.value_numbers.len();
        *self.value_numbers.entry(value.clone()).or_insert_with(|| {
            self.value_number_to_value.push(value);
            self.arg_to_funcset.push(Numbers::new());
            n
        })
    }

    /// Remove the function `i` from the argument to function mapping.
    fn stop_arg_tracking(&mut self, i: usize) {
        for a in &self.func_to_argset[i] {
            self.arg_to_funcset[*a].retain(|f| *f != i);
        }
    }

    /// The functions from `min` on that have at least two arguments in
    /// common with `argset`, with the number of them, in the order in which
    /// `match_common_args` tries them: smaller matches first.
    fn get_common_arg_candidates(&self, argset: &Numbers, min: usize) -> Numbers {
        let mut count: HashMap<usize, usize> = HashMap::new();
        for a in argset {
            for f in &self.arg_to_funcset[*a] {
                if *f >= min {
                    *count.entry(*f).or_default() += 1;
                }
            }
        }
        let mut v: Vec<(usize, usize)> = count.into_iter().map(|(f, n)| (n, f)).collect();
        v.retain(|(n, _)| *n >= 2);
        v.sort_unstable();
        v.into_iter().map(|(_, f)| f).collect()
    }

    /// The functions among `restrict` whose arguments contain `argset`.
    fn get_subset_candidates(&self, argset: &Numbers, restrict: &Numbers) -> Numbers {
        let mut out = intersection(&self.arg_to_funcset[argset[0]], restrict);
        for a in &argset[1..] {
            out = intersection(&out, &self.arg_to_funcset[*a]);
        }
        out
    }

    /// Update a function with a new set of arguments.
    fn update_func_argset(&mut self, i: usize, new: Numbers) {
        for a in difference(&self.func_to_argset[i], &new) {
            self.arg_to_funcset[a].retain(|f| *f != i);
        }
        for a in difference(&new, &self.func_to_argset[i]) {
            insert(&mut self.arg_to_funcset[a], i);
        }
        self.func_to_argset[i] = new;
    }

    /// `func_to_argset[i]` with `com_args` replaced by one argument.
    fn combine(&mut self, i: usize, com_args: &Numbers, by: usize) {
        let mut new = difference(&self.func_to_argset[i], com_args);
        insert(&mut new, by);
        self.update_func_argset(i, new);
    }
}

type OptSubs = HashMap<Expr, Node>;

/// `match_common_args(func_class, funcs, opt_subs)`: recognize and extract
/// common subexpressions of function arguments within a set of calls of an
/// associative and commutative function.
fn match_common_args(func: C, mut funcs: Vec<Expr>, opt_subs: &mut OptSubs) {
    // Sort to ensure that whole-function subexpressions come before the items
    // that use them.
    funcs.sort_by_key(|f| f.args().len());
    let mut t = FuncArgTracker::new(&funcs);
    let mut changed: HashSet<usize> = HashSet::new();
    for (i, whole) in funcs.iter().enumerate() {
        let argset = t.func_to_argset[i].clone();
        let mut candidates = t.get_common_arg_candidates(&argset, i + 1);
        while !candidates.is_empty() {
            let j = candidates.remove(0);
            let com_args = intersection(&t.func_to_argset[i], &t.func_to_argset[j]);
            if com_args.len() <= 1 {
                // This may happen if a set of common arguments was already
                // combined in a previous iteration.
                continue;
            }
            // For all sets, replace the common symbols by the function
            // over them, to allow recursive matches.
            let number = if difference(&t.func_to_argset[i], &com_args).is_empty() {
                // Treat the whole expression as a CSE.
                //
                // The reason this needs to be done is somewhat subtle. Within
                // tree_cse(), to_eliminate only contains expressions that are
                // seen more than once. The problem is unevaluated expressions
                // do not compare equal to the evaluated equivalent. So
                // tree_cse() won't mark the whole as a CSE if we use an
                // unevaluated version.
                t.get_or_add_value_number(Node::Basic(whole.clone()))
            } else {
                // com_func needs to be unevaluated to allow for recursive matches.
                let com_func = uneval(func, t.get_args_in_value_order(&com_args));
                let number = t.get_or_add_value_number(com_func);
                t.combine(i, &com_args, number);
                changed.insert(i);
                number
            };
            t.combine(j, &com_args, number);
            changed.insert(j);
            for k in t.get_subset_candidates(&com_args, &candidates) {
                t.combine(k, &com_args, number);
                changed.insert(k);
            }
        }
        if changed.contains(&i) {
            let args = t.get_args_in_value_order(&t.func_to_argset[i]);
            opt_subs.insert(whole.clone(), uneval(func, args));
        }
        t.stop_arg_tracking(i);
    }
}

/// The state of `opt_cse`'s `_find_opts`.
#[derive(Default)]
struct FindOpts {
    opt_subs: OptSubs,
    adds: Vec<Expr>,
    muls: Vec<Expr>,
    in_adds_or_muls: HashSet<Expr>,
    seen_subexp: HashSet<Expr>,
}

impl FindOpts {
    fn find(&mut self, e: &Expr) {
        if e.is_Atom() || e.is_Order() {
            return;
        }
        if let Some(v) = items(e) {
            v.iter().for_each(|x| self.find(x));
            return;
        }
        if !self.seen_subexp.insert(e.clone()) {
            return;
        }
        e.args().iter().for_each(|x| self.find(x));
        let mut e = e.clone();
        if e.could_extract_minus_sign() {
            let neg = if e.is_Add() {
                crate::add::add(e.args().iter().map(ops::neg).collect())
            } else {
                ops::neg(&e)
            };
            if !neg.is_Atom() {
                let args = [s::negative_one(), neg.clone()].map(Node::Basic);
                self.opt_subs.insert(e, uneval(C::Mul, args.to_vec()));
                self.seen_subexp.insert(neg.clone());
                e = neg;
            }
        }
        if e.is_Mul() || e.is_Add() {
            // (SymPy also collects the ones with a single argument, which
            // no Mul or Add here has)
            if self.in_adds_or_muls.insert(e.clone()) {
                let list = if e.is_Mul() {
                    &mut self.muls
                } else {
                    &mut self.adds
                };
                list.push(e);
            }
        } else if e.is_Pow() && e.arg(1).could_extract_minus_sign() {
            let p = ops::pow(e.arg(0), &ops::neg(e.arg(1)));
            let args = [p, s::negative_one()].map(Node::Basic);
            self.opt_subs.insert(e, uneval(C::Pow, args.to_vec()));
        }
    }
}

/// `opt_cse(exprs)`: find optimization opportunities in Adds, Muls, Pows
/// and negative coefficient Muls.
fn opt_cse(exprs: &[Option<Expr>]) -> OptSubs {
    let mut f = FindOpts::default();
    exprs.iter().flatten().for_each(|e| f.find(e));
    let FindOpts {
        mut opt_subs,
        adds,
        muls,
        ..
    } = f;
    // split muls into commutative
    let mut commutative_muls: Vec<Expr> = Vec::new();
    let mut known = HashSet::new();
    for m in muls {
        let (c, nc) = m.args_cnc(true);
        if c.is_empty() {
            continue;
        }
        let several = c.len() > 1;
        let c_mul = crate::mul::mul(c);
        if !nc.is_empty() {
            let nc_mul = crate::mul::mul(nc);
            let new = if c_mul == s::one() {
                nc_mul
            } else {
                crate::mul::mul_with(vec![c_mul.clone(), nc_mul], false)
            };
            opt_subs.insert(m, Node::Basic(new));
        }
        if several && known.insert(c_mul.clone()) {
            commutative_muls.push(c_mul);
        }
    }
    match_common_args(C::Add, adds, &mut opt_subs);
    match_common_args(C::Mul, commutative_muls, &mut opt_subs);
    opt_subs
}

/// The symbols for the common subexpressions.
pub enum Symbols {
    /// `numbered_symbols()`: x0, x1, ...
    Numbered(u64),
    /// The same without the ones listed.
    NumberedExcept(u64, Vec<Expr>),
    /// Some symbols given.
    Given(std::collections::VecDeque<Expr>),
}

impl Iterator for Symbols {
    type Item = Expr;

    fn next(&mut self) -> Option<Expr> {
        match self {
            Symbols::Numbered(n) => {
                *n += 1;
                Some(crate::symbol::symbol(&format!("x{}", *n - 1)))
            }
            Symbols::NumberedExcept(n, except) => loop {
                *n += 1;
                let x = crate::symbol::symbol(&format!("x{}", *n - 1));
                if !except.contains(&x) {
                    break Some(x);
                }
            },
            Symbols::Given(v) => v.pop_front(),
        }
    }
}

struct TreeCse<'a> {
    opt_subs: OptSubs,
    canonical: bool,
    ignore: &'a [Expr],
    symbols: Symbols,
    to_eliminate: HashSet<Node>,
    seen_subexp: HashSet<Node>,
    excluded_symbols: HashSet<String>,
    replacements: Vec<(Expr, Expr)>,
    subs: HashMap<Node, Expr>,
}

impl TreeCse<'_> {
    fn opt_sub(&self, e: &Node) -> Option<Node> {
        match e {
            Node::Basic(e) => self.opt_subs.get(e).cloned(),
            Node::Uneval(_) => None,
        }
    }

    fn find_repeated(&mut self, e: &Node) {
        if let Node::Basic(e) = e {
            if e.is_Atom() || e.is_Order() {
                if e.is_Symbol() {
                    let name = e.symbol_data().map(|d| d.name.to_string());
                    self.excluded_symbols.extend(name);
                }
                return;
            }
            if let Some(v) = items(e) {
                v.into_iter()
                    .for_each(|x| self.find_repeated(&Node::Basic(x)));
                return;
            }
        }
        if self.seen_subexp.contains(e) && !self.ignore.iter().any(|x| e.has_free(x)) {
            self.to_eliminate.insert(e.clone());
            return;
        }
        self.seen_subexp.insert(e.clone());
        let e = self.opt_sub(e).unwrap_or_else(|| e.clone());
        e.args().iter().for_each(|x| self.find_repeated(x));
    }

    fn rebuild(&mut self, orig: &Node) -> Expr {
        if let Node::Basic(e) = orig {
            if e.args().is_empty() {
                return e.clone();
            }
            if items(e).is_some() {
                let args = e.args().iter().cloned().map(Node::Basic);
                return e.func(args.map(|a| self.rebuild(&a)).collect());
            }
        }
        if let Some(x) = self.subs.get(orig) {
            return x.clone();
        }
        let e = self.opt_sub(orig).unwrap_or_else(|| orig.clone());
        let new = match &e {
            Node::Uneval(u) => {
                let args = u.args.iter().map(|a| self.rebuild(a)).collect();
                match u.func {
                    C::Add => crate::add::add(args),
                    C::Mul => crate::mul::mul(args),
                    _ => crate::power::pow(&args[0], &args[1]),
                }
            }
            Node::Basic(e) => {
                // If enabled, parse Muls and Adds arguments by order to ensure
                // replacement order independent from hashes
                let sorted = self.canonical && (e.is_Mul() || e.is_Add());
                let args = if sorted && e.is_Mul() {
                    let (c, nc) = e.args_cnc(true);
                    let mut args = if c == [s::one()] {
                        Vec::new()
                    } else {
                        crate::compare::ordered(c)
                    };
                    args.extend(nc);
                    args
                } else if sorted {
                    crate::compare::ordered(e.args().to_vec())
                } else {
                    e.args().to_vec()
                };
                let each = args.iter().cloned().map(Node::Basic);
                let new: Vec<Expr> = each.map(|a| self.rebuild(&a)).collect();
                // (otherwise SymPy compares a list with a tuple: they differ)
                if sorted && new == args {
                    e.clone()
                } else {
                    e.func(new)
                }
            }
        };
        if !self.to_eliminate.contains(orig) {
            return new;
        }
        // Remove symbols from the generator that conflict with names in the
        // expressions.
        let excluded = &self.excluded_symbols;
        let free = |x: &Expr| {
            let Some(d) = x.symbol_data() else {
                not_ported("cse with symbols that are no Symbols");
            };
            !excluded.contains(&*d.name)
        };
        let Some(sym) = self.symbols.find(free) else {
            raise(
                ErrorKind::ValueError,
                "Symbols iterator ran out of symbols.",
            );
        };
        self.subs.insert(orig.clone(), sym.clone());
        self.replacements.push((sym.clone(), new));
        sym
    }
}

/// One `(preprocessor, postprocessor)` pair.
pub type Optimization<'a> = (
    Option<Box<dyn Fn(&Expr) -> Expr + 'a>>,
    Option<Box<dyn Fn(&Expr) -> Expr + 'a>>,
);

/// `basic_optimizations`.
pub fn basic_optimizations() -> Vec<Optimization<'static>> {
    vec![
        (
            Some(Box::new(crate::simplify::sub_pre)),
            Some(Box::new(crate::simplify::sub_post)),
        ),
        (
            Some(Box::new(|e| {
                crate::exprtools::factor_terms(e, false, false, false, true)
            })),
            None,
        ),
    ]
}

/// The options of [`cse`].
pub struct Options<'a> {
    pub symbols: Symbols,
    pub optimizations: Vec<Optimization<'a>>,
    /// `order='canonical'`, and not `'none'`.
    pub canonical: bool,
    pub ignore: Vec<Expr>,
}

pub fn preprocess(e: &Expr, optimizations: &[Optimization]) -> Expr {
    let pre = optimizations.iter().filter_map(|o| o.0.as_ref());
    pre.fold(e.clone(), |e, f| f(&e))
}

pub fn postprocess(e: &Expr, optimizations: &[Optimization]) -> Expr {
    let post = optimizations.iter().rev().filter_map(|o| o.1.as_ref());
    post.fold(e.clone(), |e, f| f(&e))
}

/// `cse(exprs, symbols, optimizations, None, order, ignore)`: the
/// replacements and the reduced expressions. An expression that is not a
/// SymPy object (`None` here) stays as it is.
pub fn cse(exprs: &[Option<Expr>], options: Options) -> (Vec<(Expr, Expr)>, Vec<Option<Expr>>) {
    let opt = &options.optimizations;
    if !opt.is_empty() && exprs.contains(&None) {
        not_ported("cse: an optimization of a Python object");
    }
    // Preprocess the expressions to give us better optimization opportunities.
    let of = |f: &dyn Fn(&Expr) -> Expr, v: &[Option<Expr>]| -> Vec<Option<Expr>> {
        v.iter().map(|e| e.as_ref().map(f)).collect()
    };
    let reduced = of(&|e| preprocess(e, opt), exprs);
    if reduced.iter().flatten().any(has_matrix) {
        not_ported("cse of matrix expressions");
    }
    // Find other optimization opportunities, then the main CSE algorithm.
    let mut t = TreeCse {
        opt_subs: opt_cse(&reduced),
        canonical: options.canonical,
        ignore: &options.ignore,
        symbols: options.symbols,
        to_eliminate: HashSet::new(),
        seen_subexp: HashSet::new(),
        excluded_symbols: HashSet::new(),
        replacements: Vec::new(),
        subs: HashMap::new(),
    };
    for e in reduced.iter().flatten() {
        t.find_repeated(&Node::Basic(e.clone()));
    }
    let mut out = Vec::new();
    for e in &reduced {
        out.push(e.as_ref().map(|e| t.rebuild(&Node::Basic(e.clone()))));
    }
    // Postprocess the expressions to return the expressions to canonical form.
    let replacements = t.replacements.into_iter();
    let replacements = replacements.map(|(x, e)| (x, postprocess(&e, opt)));
    (replacements.collect(), of(&|e| postprocess(e, opt), &out))
}

/// Whether a matrix expression (`rows` and `cols`) is part of `e`.
fn has_matrix(e: &Expr) -> bool {
    let is_matrix = |e: &Expr| {
        let name = e.class_name();
        name.starts_with("Mat") || name.ends_with("Matrix") || name == "Inverse"
    };
    crate::traversal::preorder_traversal(e, crate::traversal::Keys::None).any(|e| is_matrix(&e))
}

/// `reps_toposort(r)`: sort replacements so (k1, v1) appears before
/// (k2, v2) if k1 is in v2's free symbols.
pub fn reps_toposort(r: Vec<(Expr, Expr)>) -> Vec<(Expr, Expr)> {
    let n = r.len();
    let mut edges = Vec::new();
    for (i, (k, _)) in r.iter().enumerate() {
        for (j, (_, v)) in r.iter().enumerate() {
            if v.free_symbols().contains(k) {
                edges.push((i, j));
            }
        }
    }
    crate::derivative::topological_sort(n, edges, &|i| i)
        .into_iter()
        .map(|i| r[i].clone())
        .collect()
}

/// `cse_release_variables(r, e)` for some replacements: `(a, b)` where `a`
/// is a symbol and `b` is either an expression or None, which is used when
/// a symbol is no longer needed for subsequent expressions; and the symbols
/// of the expressions.
pub fn cse_release_variables(
    r: &[(Expr, Expr)],
    e: Vec<Expr>,
) -> (Vec<(Expr, Option<Expr>)>, Vec<Expr>) {
    let name = |i| crate::symbol::symbol(&format!("_{i}"));
    let esyms: Vec<Expr> = (0..e.len()).map(name).collect();
    let mut in_use: Vec<Expr> = r.iter().map(|x| x.0.clone()).collect();
    // sort e so those with most sub-expressions appear first
    let weight = |e: &Expr| -> i64 {
        let free = e.free_symbols();
        let used = r.iter().filter(|x| free.contains(&x.0));
        -used.map(|x| crate::simptools::count_ops(&x.1)).sum::<i64>()
    };
    let mut last: Vec<(Expr, Expr)> = esyms.iter().cloned().zip(e).collect();
    last.sort_by_key(|x| weight(&x.1));
    let mut rv = Vec::new();
    for (x, p) in r.iter().chain(&last).rev() {
        let free = p.free_symbols();
        let (mut c, rest): (Vec<Expr>, Vec<Expr>) =
            in_use.into_iter().partition(|x| free.contains(x));
        in_use = rest;
        // sorting for canonical results
        c.sort_by_key(Expr::to_string);
        rv.extend(c.into_iter().map(|x| (x, None)));
        rv.push((x.clone(), Some(p.clone())));
    }
    rv.reverse();
    (rv, esyms)
}
