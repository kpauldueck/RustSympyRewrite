//! `sympy.simplify.cse_main` and `cse_opts`: common subexpression
//! elimination.
//!
//! [`cse`] is SymPy's `cse(exprs, ...)` for a list of expressions, before
//! `postprocess` (which the caller applies: [`cse_separate`],
//! [`cse_release_variables`] or its own). [`opt_cse`] finds the
//! optimization opportunities, [`tree_cse`] does the elimination.
//!
//! SymPy's `FuncArgTracker` keeps `OrderedSet`s of argument and function
//! numbers, but every place that reads one sorts it or only asks for
//! membership, so [`FuncArgTracker`] has plain sorted sets.
//!
//! A matrix in `exprs` is handled as the tuple of its entries, and is a
//! matrix of the same class again in the answer.

use rsympy_num::InOrder;
use rsympy_num::{HashMap, HashSet};
use std::collections::BTreeSet;
use std::hash::{Hash, Hasher};
use std::rc::Rc;

use crate::basic::{Pattern, atoms, xreplace};
use crate::compare;
use crate::containers::tuple;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::generated::{ClassId as C, Tag};
use crate::generated_function::FUNCTION_INFO;
use crate::matrices::expressions::matrix_symbol;
use crate::matrices::{Mat, MatClass};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::symbol::symbol;

// ---------------------------------------------------------------------------
// cse_opts

/// `cse_opts.sub_pre(e)`: replaces `y - x` with `-(x - y)` if -1 can be
/// extracted from `y - x`.
pub fn sub_pre(e: &Expr) -> Expr {
    let adds = || Pattern::Class(C::Add);
    // replacing Add, A, from which -1 can be extracted with -1*-A
    let mut reps = PyDict::new();
    let mut ignore = HashSet::default();
    for a in atoms(e, &[adds()]) {
        if !a.could_extract_minus_sign() {
            continue;
        }
        let na = ops::neg(&a);
        if na.is_Mul() {
            ignore.insert(a);
            continue;
        }
        reps.insert(a, crate::mul::from_args(vec![s::negative_one(), na], None));
    }
    let e = xreplace(e, &reps);

    // repeat again for persisting Adds but mark these with a leading 1, -1
    // e.g. y - x -> 1*-1*(x - y)
    let mut negs = PyDict::new();
    let mut again = atoms(&e, &[adds()]);
    compare::sorted_default(&mut again);
    for a in again {
        if ignore.contains(&a) {
            continue;
        }
        if let Some(r) = reps.get(&a) {
            negs.insert(a, r.clone());
        } else if a.could_extract_minus_sign() {
            let factors = vec![s::one(), s::negative_one(), ops::neg(&a)];
            negs.insert(a, crate::mul::from_args(factors, None));
        }
    }
    xreplace(&e, &negs)
}

/// `cse_opts.sub_post(e)`: replaces `1*-1*x` with `-x`.
pub fn sub_post(e: &Expr) -> Expr {
    let mut replacements = Vec::new();
    // (a node that stands in several places is replaced everywhere at once)
    let mut walked = HashSet::default();
    let mut stack = vec![e];
    while let Some(node) = stack.pop() {
        if node.args().is_empty() || node.holders() > 1 && !walked.insert(node.address()) {
            continue;
        }
        stack.extend(node.args().iter().rev());
        if node.is_Mul()
            && let [one, minus, rest @ ..] = node.args()
            && one.is_cls(C::One)
            && minus.is_cls(C::NegativeOne)
        {
            let rest = crate::mul::from_args(rest.to_vec(), None);
            replacements.push((node.clone(), ops::neg(&rest)));
        }
    }
    let mut e = e.clone();
    for (node, replacement) in replacements {
        let mut rule = PyDict::new();
        rule.insert(node, replacement);
        e = xreplace(&e, &rule);
    }
    e
}

// ---------------------------------------------------------------------------
// pre- and postprocessing

/// A preprocessor or postprocessor of [`Optimization`].
pub type Transformation<'a> = Rc<dyn Fn(&Expr) -> Expr + 'a>;

/// A `(preprocessor, postprocessor)` pair; `None` leaves the expression as
/// it is.
pub type Optimization<'a> = (Option<Transformation<'a>>, Option<Transformation<'a>>);

/// `cse_main.basic_optimizations`, which `optimizations='basic'` stands for.
pub fn basic_optimizations<'a>() -> Vec<Optimization<'a>> {
    vec![
        (Some(Rc::new(sub_pre)), Some(Rc::new(sub_post))),
        (
            Some(Rc::new(|e: &Expr| {
                factor_terms(e, false, false, false, true)
            })),
            None,
        ),
    ]
}

/// `preprocess_for_cse(expr, optimizations)`.
pub fn preprocess_for_cse(expr: &Expr, optimizations: &[Optimization]) -> Expr {
    let pre = optimizations.iter().filter_map(|(pre, _)| pre.as_ref());
    pre.fold(expr.clone(), |e, f| f(&e))
}

/// `postprocess_for_cse(expr, optimizations)`: the postprocessors in
/// reversed order.
pub fn postprocess_for_cse(expr: &Expr, optimizations: &[Optimization]) -> Expr {
    let post = optimizations.iter().rev().filter_map(|(_, p)| p.as_ref());
    post.fold(expr.clone(), |e, f| f(&e))
}

// ---------------------------------------------------------------------------
// idioms for `postprocess`

/// A replacement `(symbol, subexpression)`.
pub type Replacement = (Expr, Expr);

/// `reps_toposort(r)`: sorts replacements so that `(k1, v1)` appears before
/// `(k2, v2)` if `k1` is in `v2`'s free symbols.
pub fn reps_toposort(r: &[Replacement]) -> Vec<Replacement> {
    let mut edges = Vec::new();
    for (c1, (k1, _)) in r.iter().enumerate() {
        for (c2, (_, v2)) in r.iter().enumerate() {
            if v2.free_symbols().contains(k1) {
                edges.push((c1, c2));
            }
        }
    }
    crate::derivative::topological_sort(r.len(), edges, &|i| i)
        .into_iter()
        .map(|i| r[i].clone())
        .collect()
}

/// `cse_separate(r, e)`: moves the expressions of the form
/// `Eq(symbol, expr)` to the replacements.
pub fn cse_separate(r: &[Replacement], e: &[Expr]) -> (Vec<Replacement>, Vec<Expr>) {
    let (defs, rest): (Vec<Expr>, Vec<Expr>) = e
        .iter()
        .cloned()
        .partition(|w| w.is_cls(C::Equality) && w.arg(0).is_Symbol());
    let mut r = r.to_vec();
    r.extend(defs.iter().map(|w| (w.arg(0).clone(), w.arg(1).clone())));
    (reps_toposort(&r), rest)
}

/// `cse_release_variables(r, e)` for a non-empty `r`: the definitions in the
/// order in which to evaluate them, with `(symbol, None)` where a symbol is
/// no longer needed, and the symbols that hold the values of `e`.
pub fn cse_release_variables(
    r: &[Replacement],
    e: &[Expr],
) -> (Vec<(Expr, Option<Expr>)>, Vec<Expr>) {
    if e.is_empty() {
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 2, got 0)",
        );
    }
    let esyms: Vec<Expr> = (0..e.len()).map(|i| symbol(&format!("_{i}"))).collect();
    let s: Vec<Expr> = r.iter().map(|(s, _)| s.clone()).collect();
    let mut in_use: HashSet<Expr> = s.iter().cloned().collect();
    let used = |x: &Expr, in_use: &HashSet<Expr>| -> Vec<Expr> {
        let mut free = x.free_symbols();
        free.retain(|f| in_use.contains(f));
        free
    };
    // sort e so those with most sub-expressions appear first
    let mut keyed: Vec<(i64, Expr, Expr)> = e
        .iter()
        .zip(&esyms)
        .map(|(x, sym)| {
            let ops: i64 = used(x, &in_use)
                .iter()
                .map(|f| {
                    let i = s.iter().position(|k| k == f).expect("in use");
                    crate::simptools::count_ops(&r[i].1)
                })
                .sum();
            (-ops, x.clone(), sym.clone())
        })
        .collect();
    keyed.in_order_by_key(|k| k.0);

    let definitions = r
        .iter()
        .cloned()
        .chain(keyed.into_iter().map(|(_, x, sym)| (sym, x)));
    let mut rv = Vec::new();
    for (sym, p) in definitions.collect::<Vec<_>>().into_iter().rev() {
        // sorting for canonical results
        let mut c: Vec<(String, Expr)> = used(&p, &in_use)
            .into_iter()
            .map(|f| (f.to_string(), f))
            .collect();
        c.in_order_by(|a, b| a.0.cmp(&b.0));
        for (_, f) in c {
            in_use.remove(&f);
            rv.push((f, None));
        }
        rv.push((sym, Some(p)));
    }
    rv.reverse();
    (rv, esyms)
}

// ---------------------------------------------------------------------------
// the tree with unevaluated nodes

/// `cse_main.Unevaluated`: a function call that is not made. Two of them
/// are only equal if they are the same object.
#[derive(Debug)]
pub struct Unevaluated {
    /// `Add`, `Mul` or `Pow`.
    pub func: C,
    pub args: Vec<CseNode>,
}

impl Unevaluated {
    /// `func(*args)`.
    fn call(&self, args: Vec<Expr>) -> Expr {
        match self.func {
            C::Add => crate::add::add(args),
            C::Mul => crate::mul::mul(args),
            C::Pow => crate::power::pow(&args[0], &args[1]),
            _ => unreachable!("cse makes Add, Mul and Pow"),
        }
    }

    /// `self.as_unevaluated_basic()`.
    pub fn as_unevaluated_basic(&self) -> Expr {
        let mut args = Vec::new();
        for a in &self.args {
            match a {
                CseNode::Basic(e) => args.push(e.clone()),
                CseNode::Unevaluated(_) => {
                    raise(ErrorKind::SympifyError, "cannot sympify an Unevaluated")
                }
            }
        }
        match self.func {
            C::Add => crate::add::add_with(args, false),
            C::Mul => crate::mul::mul_with(args, false),
            C::Pow => crate::power::pow_with(&args[0], &args[1], false),
            _ => unreachable!("cse makes Add, Mul and Pow"),
        }
    }
}

/// An expression or an [`Unevaluated`].
#[derive(Clone, Debug)]
pub enum CseNode {
    Basic(Expr),
    Unevaluated(Rc<Unevaluated>),
}

impl PartialEq for CseNode {
    fn eq(&self, other: &CseNode) -> bool {
        match (self, other) {
            (CseNode::Basic(a), CseNode::Basic(b)) => a == b,
            (CseNode::Unevaluated(a), CseNode::Unevaluated(b)) => Rc::ptr_eq(a, b),
            _ => false,
        }
    }
}

impl Eq for CseNode {}

impl Hash for CseNode {
    fn hash<H: Hasher>(&self, state: &mut H) {
        match self {
            CseNode::Basic(e) => e.hash(state),
            CseNode::Unevaluated(u) => Rc::as_ptr(u).hash(state),
        }
    }
}

impl CseNode {
    fn unevaluated(func: C, args: Vec<CseNode>) -> CseNode {
        CseNode::Unevaluated(Rc::new(Unevaluated { func, args }))
    }

    /// `self.args`.
    fn args(&self) -> Vec<CseNode> {
        match self {
            CseNode::Basic(e) => e.args().iter().cloned().map(CseNode::Basic).collect(),
            CseNode::Unevaluated(u) => u.args.clone(),
        }
    }

    /// `symbol in self.free_symbols`.
    fn has_free_symbol(&self, symbol: &Expr) -> bool {
        match self {
            CseNode::Basic(e) => e.free_symbols().contains(symbol),
            CseNode::Unevaluated(u) => u.args.iter().any(|a| a.has_free_symbol(symbol)),
        }
    }
}

/// What [`opt_cse`] returns: the expressions to replace before the
/// elimination.
pub type OptSubs = PyDict<Expr, CseNode>;

/// `list(expr)` if `iterable(expr)`.
fn iterate(e: &Expr) -> Option<Vec<Expr>> {
    if !FUNCTION_INFO[e.cls() as usize].iterable {
        return None;
    }
    match e.cls() {
        C::ImmutableDenseMatrix => Some(e.as_mat().expect("a matrix").flat()),
        C::Tuple | C::FiniteSet | C::EmptySet | C::ExprCondPair => Some(e.args().to_vec()),
        _ if e.class_name() == "TupleArg" => Some(e.args().to_vec()),
        // (its keys)
        C::Dict => Some(e.args().iter().map(|kv| kv.arg(0).clone()).collect()),
        _ => not_ported(format!("cse of a {}", e.class_name())),
    }
}

// ---------------------------------------------------------------------------
// FuncArgTracker, match_common_args

/// `FuncArgTracker`: a mapping from functions to arguments and the inverse
/// one, on numbers.
struct FuncArgTracker {
    value_numbers: HashMap<CseNode, usize>,
    value_number_to_value: Vec<CseNode>,
    arg_to_funcset: Vec<BTreeSet<usize>>,
    func_to_argset: Vec<BTreeSet<usize>>,
}

impl FuncArgTracker {
    fn new(funcs: &[Expr]) -> FuncArgTracker {
        let mut t = FuncArgTracker {
            value_numbers: HashMap::default(),
            value_number_to_value: Vec::new(),
            arg_to_funcset: Vec::new(),
            func_to_argset: Vec::new(),
        };
        for (func_i, func) in funcs.iter().enumerate() {
            let mut func_argset = BTreeSet::new();
            for func_arg in func.args() {
                let arg_number = t.get_or_add_value_number(CseNode::Basic(func_arg.clone()));
                func_argset.insert(arg_number);
                t.arg_to_funcset[arg_number].insert(func_i);
            }
            t.func_to_argset.push(func_argset);
        }
        t
    }

    /// `get_args_in_value_order(argset)`.
    fn get_args_in_value_order(&self, argset: &BTreeSet<usize>) -> Vec<CseNode> {
        argset
            .iter()
            .map(|n| self.value_number_to_value[*n].clone())
            .collect()
    }

    /// `get_or_add_value_number(value)`.
    fn get_or_add_value_number(&mut self, value: CseNode) -> usize {
        if let Some(n) = self.value_numbers.get(&value) {
            return *n;
        }
        let n = self.value_numbers.len();
        self.value_numbers.insert(value.clone(), n);
        self.value_number_to_value.push(value);
        self.arg_to_funcset.push(BTreeSet::new());
        n
    }

    /// `stop_arg_tracking(func_i)`.
    fn stop_arg_tracking(&mut self, func_i: usize) {
        for arg in &self.func_to_argset[func_i] {
            self.arg_to_funcset[*arg].remove(&func_i);
        }
    }

    /// `get_common_arg_candidates(argset, min_func_i)`: for each function
    /// from `min_func_i` on, how many arguments it has in common with
    /// `argset`, where they are at least 2.
    fn get_common_arg_candidates(
        &self,
        argset: &BTreeSet<usize>,
        min_func_i: usize,
    ) -> HashMap<usize, usize> {
        let mut count_map: HashMap<usize, usize> = HashMap::default();
        for arg in argset {
            for func_i in self.arg_to_funcset[*arg].range(min_func_i..) {
                *count_map.entry(*func_i).or_default() += 1;
            }
        }
        count_map.retain(|_, n| *n >= 2);
        count_map
    }

    /// `get_subset_candidates(argset, restrict_to_funcset)`: the functions
    /// of `restrict_to_funcset` whose arguments contain `argset`.
    fn get_subset_candidates(
        &self,
        argset: &BTreeSet<usize>,
        restrict_to_funcset: &[usize],
    ) -> Vec<usize> {
        restrict_to_funcset
            .iter()
            .copied()
            .filter(|f| {
                argset
                    .iter()
                    .all(|arg| self.arg_to_funcset[*arg].contains(f))
            })
            .collect()
    }

    /// `update_func_argset(func_i, new_argset)`.
    fn update_func_argset(&mut self, func_i: usize, new_args: BTreeSet<usize>) {
        let old_args = std::mem::take(&mut self.func_to_argset[func_i]);
        for deleted_arg in old_args.difference(&new_args) {
            self.arg_to_funcset[*deleted_arg].remove(&func_i);
        }
        for added_arg in new_args.difference(&old_args) {
            self.arg_to_funcset[*added_arg].insert(func_i);
        }
        self.func_to_argset[func_i] = new_args;
    }
}

/// `match_common_args(func_class, funcs, opt_subs)`: recognizes and
/// extracts common subexpressions of the arguments of a set of Adds or Muls.
pub fn match_common_args(func_class: C, funcs: &[Expr], opt_subs: &mut OptSubs) {
    // Sort to ensure that whole-function subexpressions come before the
    // items that use them.
    let mut funcs = funcs.to_vec();
    funcs.in_order_by_key(|f| f.args().len());
    let mut arg_tracker = FuncArgTracker::new(&funcs);
    let mut changed = HashSet::default();

    for (i, func) in funcs.iter().enumerate() {
        let counts = arg_tracker.get_common_arg_candidates(&arg_tracker.func_to_argset[i], i + 1);
        // Sort the candidates in order of match size. This makes us try
        // combining smaller matches first.
        let mut candidates: Vec<(usize, usize)> = counts.into_iter().map(|(k, n)| (n, k)).collect();
        candidates.sort_unstable();
        let candidates: Vec<usize> = candidates.into_iter().map(|(_, k)| k).collect();

        for (at, &j) in candidates.iter().enumerate() {
            let com_args: BTreeSet<usize> = arg_tracker.func_to_argset[i]
                .intersection(&arg_tracker.func_to_argset[j])
                .copied()
                .collect();
            if com_args.len() <= 1 {
                // This may happen if a set of common arguments was already
                // combined in a previous iteration.
                continue;
            }

            // For all sets, replace the common symbols by the function over
            // them, to allow recursive matches.
            let replaced = |t: &mut FuncArgTracker, func_i: usize, by: usize| {
                let mut argset: BTreeSet<usize> = t.func_to_argset[func_i]
                    .difference(&com_args)
                    .copied()
                    .collect();
                argset.insert(by);
                t.update_func_argset(func_i, argset);
            };
            let com_func_number = if arg_tracker.func_to_argset[i].len() > com_args.len() {
                // com_func needs to be unevaluated to allow for recursive
                // matches.
                let com_func = CseNode::unevaluated(
                    func_class,
                    arg_tracker.get_args_in_value_order(&com_args),
                );
                let number = arg_tracker.get_or_add_value_number(com_func);
                replaced(&mut arg_tracker, i, number);
                changed.insert(i);
                number
            } else {
                // Treat the whole expression as a CSE. (Within tree_cse(),
                // to_eliminate only contains expressions that are seen more
                // than once, and unevaluated expressions do not compare
                // equal to the evaluated equivalent.)
                arg_tracker.get_or_add_value_number(CseNode::Basic(func.clone()))
            };
            replaced(&mut arg_tracker, j, com_func_number);
            changed.insert(j);

            for k in arg_tracker.get_subset_candidates(&com_args, &candidates[at + 1..]) {
                replaced(&mut arg_tracker, k, com_func_number);
                changed.insert(k);
            }
        }

        if changed.contains(&i) {
            let args = arg_tracker.get_args_in_value_order(&arg_tracker.func_to_argset[i]);
            opt_subs.insert(funcs[i].clone(), CseNode::unevaluated(func_class, args));
        }
        arg_tracker.stop_arg_tracking(i);
    }
}

// ---------------------------------------------------------------------------
// opt_cse

/// An `OrderedSet` of expressions.
type OrderedSet = PyDict<Expr, ()>;

#[derive(Default)]
struct FindOpts {
    opt_subs: OptSubs,
    adds: OrderedSet,
    muls: OrderedSet,
    seen_subexp: HashSet<Expr>,
    /// Sums and products of one argument, inner ones first.
    collapsible_subexp: Vec<Expr>,
}

impl FindOpts {
    /// `_find_opts(expr)` in `opt_cse`.
    fn run(&mut self, expr: &Expr) {
        if expr.is_Atom() || expr.is_Order() {
            return;
        }
        if let Some(items) = iterate(expr) {
            items.iter().for_each(|i| self.run(i));
            return;
        }
        if !self.seen_subexp.insert(expr.clone()) {
            return;
        }
        expr.args().iter().for_each(|a| self.run(a));

        let mut expr = expr.clone();
        if !expr.is_a(Tag::MatrixExpr) && expr.could_extract_minus_sign() {
            // (-expr does not always work rigorously for some expressions
            // containing UnevaluatedExpr)
            let neg_expr = if expr.is_Add() {
                crate::add::add(expr.args().iter().map(ops::neg).collect())
            } else {
                ops::neg(&expr)
            };
            if !neg_expr.is_Atom() {
                let factors = [s::negative_one(), neg_expr.clone()].map(CseNode::Basic);
                self.opt_subs
                    .insert(expr, CseNode::unevaluated(C::Mul, factors.to_vec()));
                self.seen_subexp.insert(neg_expr.clone());
                expr = neg_expr;
            }
        }

        if expr.is_Mul() || expr.is_Add() {
            if expr.args().len() == 1 {
                // (its argument has been here before)
                self.collapsible_subexp.push(expr);
            } else if expr.is_Mul() {
                self.muls.insert(expr, ());
            } else {
                self.adds.insert(expr, ());
            }
        } else if expr.is_Pow() || expr.is_cls(C::MatPow) {
            let (base, exp) = (expr.arg(0), expr.arg(1));
            if exp.could_extract_minus_sign() {
                let inverse = crate::power::pow(base, &ops::neg(exp));
                let args = [inverse, s::negative_one()].map(CseNode::Basic);
                self.opt_subs
                    .insert(expr, CseNode::unevaluated(C::Pow, args.to_vec()));
            }
        }
    }
}

/// `opt_cse(exprs, order)`: optimization opportunities in Adds, Muls, Pows
/// and Muls with a negative coefficient. (SymPy does not use `order`.)
pub fn opt_cse(exprs: &[Expr]) -> OptSubs {
    let mut found = FindOpts::default();
    exprs.iter().for_each(|e| found.run(e));
    let FindOpts {
        mut opt_subs,
        adds,
        muls,
        collapsible_subexp,
        ..
    } = found;

    // Handle collapsing of multinary operations with single arguments
    for e in collapsible_subexp {
        let arg = CseNode::Basic(e.arg(0).clone());
        let inner = opt_subs.get(e.arg(0)).unwrap_or(&arg).clone();
        opt_subs.insert(e, inner);
    }

    // split muls into commutative
    let mut commutative_muls = OrderedSet::new();
    for m in muls.keys() {
        let (c, nc) = m.args_cnc(true);
        if c.is_empty() {
            continue;
        }
        let several = c.len() > 1;
        let c_mul = m.func(c);
        if !nc.is_empty() {
            let new_obj = if c_mul.is_cls(C::One) {
                m.func(nc)
            } else if m.is_cls(C::MatMul) {
                m.func([vec![c_mul.clone()], nc].concat())
            } else {
                let nc_mul = m.func(nc);
                crate::mul::mul_with(vec![c_mul.clone(), nc_mul], false)
            };
            opt_subs.insert(m.clone(), CseNode::Basic(new_obj));
        }
        if several {
            commutative_muls.insert(c_mul, ());
        }
    }

    let list = |set: &OrderedSet| set.keys().cloned().collect::<Vec<_>>();
    match_common_args(C::Add, &list(&adds), &mut opt_subs);
    match_common_args(C::Mul, &list(&commutative_muls), &mut opt_subs);
    opt_subs
}

// ---------------------------------------------------------------------------
// tree_cse

/// The `order` argument: how the arguments of an Add or Mul are processed.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum Order {
    /// In canonical order (`'canonical'`).
    #[default]
    Canonical,
    /// As they are stored (`'none'`).
    None,
}

/// The symbols that name the subexpressions.
pub type Symbols<'a> = Box<dyn Iterator<Item = Expr> + 'a>;

/// `numbered_symbols()`: `x0`, `x1`, ...
pub fn numbered_symbols<'a>() -> Symbols<'a> {
    Box::new((0u64..).map(|i| symbol(&format!("x{i}"))))
}

struct TreeCse<'a> {
    symbols: Symbols<'a>,
    opt_subs: &'a OptSubs,
    order: Order,
    ignore: &'a [Expr],
    to_eliminate: HashSet<CseNode>,
    seen_subexp: HashSet<CseNode>,
    excluded_symbols: HashSet<String>,
    replacements: Vec<Replacement>,
    subs: HashMap<CseNode, Expr>,
}

impl TreeCse<'_> {
    /// `opt_subs.get(expr, expr)`.
    fn optimized(&self, expr: &CseNode) -> CseNode {
        match expr {
            CseNode::Basic(e) => self.opt_subs.get(e).unwrap_or(expr).clone(),
            CseNode::Unevaluated(_) => expr.clone(),
        }
    }

    /// `_find_repeated(expr)`.
    fn find_repeated(&mut self, expr: &CseNode) {
        if let CseNode::Basic(e) = expr {
            if e.class_name() == "ComplexRootOf" {
                return;
            }
            if e.is_Atom()
                || e.is_Order()
                || e.is_cls(C::MatrixSymbol)
                || e.is_cls(C::MatrixElement)
            {
                if e.is_Symbol() {
                    let name = e.name().expect("a Symbol has a name");
                    self.excluded_symbols.insert(name.to_string());
                }
                return;
            }
            if let Some(items) = iterate(e) {
                for i in items {
                    self.find_repeated(&CseNode::Basic(i));
                }
                return;
            }
        }
        if self.seen_subexp.contains(expr) && !self.ignore.iter().any(|i| expr.has_free_symbol(i)) {
            self.to_eliminate.insert(expr.clone());
            return;
        }
        self.seen_subexp.insert(expr.clone());
        for a in self.optimized(expr).args() {
            self.find_repeated(&a);
        }
    }

    /// `_rebuild(expr)`.
    fn rebuild(&mut self, orig_expr: &CseNode) -> Expr {
        if let CseNode::Basic(e) = orig_expr {
            if e.args().is_empty() {
                return e.clone();
            }
            if FUNCTION_INFO[e.cls() as usize].iterable {
                let args = e.args().to_vec();
                let new_args = args
                    .into_iter()
                    .map(|a| self.rebuild(&CseNode::Basic(a)))
                    .collect();
                return e.func(new_args);
            }
        }
        if let Some(sym) = self.subs.get(orig_expr) {
            return sym.clone();
        }

        let new_expr = match self.optimized(orig_expr) {
            CseNode::Unevaluated(u) => {
                let new_args = u.args.iter().map(|a| self.rebuild(a)).collect();
                u.call(new_args)
            }
            CseNode::Basic(e) => self.rebuild_args(&e),
        };

        if self.to_eliminate.contains(orig_expr) {
            // Symbols that conflict with names in the expressions are left
            // out.
            let excluded = &self.excluded_symbols;
            let Some(sym) = self.symbols.find(|sym| match sym.name() {
                Some(name) => !excluded.contains(name),
                None => raise(ErrorKind::AttributeError, "object has no attribute 'name'"),
            }) else {
                raise(
                    ErrorKind::ValueError,
                    "Symbols iterator ran out of symbols.",
                );
            };
            let sym = match orig_expr {
                CseNode::Basic(e) if e.is_a(Tag::MatrixExpr) => {
                    let (rows, cols) = crate::matrices::expressions::shape(e);
                    let name = crate::symbol::str(sym.name().expect("checked above"));
                    matrix_symbol(&name, &rows, &cols)
                }
                _ => sym,
            };
            self.subs.insert(orig_expr.clone(), sym.clone());
            self.replacements.push((sym.clone(), new_expr));
            return sym;
        }
        new_expr
    }

    /// The part of `_rebuild` for a SymPy object: `expr` with rebuilt args.
    fn rebuild_args(&mut self, expr: &Expr) -> Expr {
        // If enabled, parse Muls and Adds arguments by order to ensure
        // replacement order independent from hashes
        let ordered = if self.order == Order::None {
            None
        } else if expr.is_Mul() {
            let (c, mut nc) = expr.args_cnc(true);
            Some(if matches!(c.as_slice(), [one] if one.is_cls(C::One)) {
                nc
            } else {
                let mut args = compare::ordered(c);
                args.append(&mut nc);
                args
            })
        } else if expr.is_Add() {
            Some(compare::ordered(expr.args().to_vec()))
        } else {
            None
        };
        // (SymPy compares the list `new_args` with `args`, so a tuple, which
        // is what `expr.args` is, always differs)
        let is_list = ordered.is_some();
        let args = ordered.unwrap_or_else(|| expr.args().to_vec());
        let new_args: Vec<Expr> = args
            .iter()
            .map(|a| self.rebuild(&CseNode::Basic(a.clone())))
            .collect();
        if is_list && new_args == args {
            return expr.clone();
        }
        expr.func(new_args)
    }
}

/// `tree_cse(exprs, symbols, opt_subs, order, ignore)`: raw CSE on the
/// expression tree, taking `opt_subs` into account.
pub fn tree_cse(
    exprs: &[Expr],
    symbols: Symbols,
    opt_subs: &OptSubs,
    order: Order,
    ignore: &[Expr],
) -> (Vec<Replacement>, Vec<Expr>) {
    let mut tree = TreeCse {
        symbols,
        opt_subs,
        order,
        ignore,
        to_eliminate: HashSet::default(),
        seen_subexp: HashSet::default(),
        excluded_symbols: HashSet::default(),
        replacements: Vec::new(),
        subs: HashMap::default(),
    };
    let nodes: Vec<CseNode> = exprs.iter().cloned().map(CseNode::Basic).collect();
    nodes.iter().for_each(|e| tree.find_repeated(e));
    let reduced_exprs = nodes.iter().map(|e| tree.rebuild(e)).collect();
    (tree.replacements, reduced_exprs)
}

// ---------------------------------------------------------------------------
// cse

/// The options of [`cse`]; the default is SymPy's.
#[derive(Default)]
pub struct CseOptions<'a> {
    /// `None` for `x0`, `x1`, ...
    pub symbols: Option<Symbols<'a>>,
    pub optimizations: Vec<Optimization<'a>>,
    pub order: Order,
    /// Substitutions containing any of these symbols are left out.
    pub ignore: Vec<Expr>,
}

/// `cse(exprs, ...)` before `postprocess`: the replacements and the reduced
/// expressions.
pub fn cse(exprs: &[Expr], options: CseOptions) -> (Vec<Replacement>, Vec<Expr>) {
    let CseOptions {
        symbols,
        optimizations,
        order,
        ignore,
    } = options;
    let as_tuple = |e: &Expr| match e.as_mat() {
        None => e.clone(),
        Some(m) if m.cls.is_sparse() => {
            let index = |i: usize| Expr::integer(i as i64);
            let item = |((i, j), v)| tuple(vec![tuple(vec![index(i), index(j)]), v]);
            tuple(m.todok().into_iter().map(item).collect())
        }
        Some(m) => tuple(m.flat()),
    };
    // Preprocess the expressions to give us better optimization
    // opportunities.
    let reduced_exprs: Vec<Expr> = exprs
        .iter()
        .map(|e| preprocess_for_cse(&as_tuple(e), &optimizations))
        .collect();
    // Find other optimization opportunities.
    let opt_subs = opt_cse(&reduced_exprs);
    // Main CSE algorithm.
    let symbols = symbols.unwrap_or_else(numbered_symbols);
    let (replacements, reduced_exprs) =
        tree_cse(&reduced_exprs, symbols, &opt_subs, order, &ignore);
    // Postprocess the expressions to return the expressions to canonical
    // form.
    (
        replacements
            .into_iter()
            .map(|(sym, subtree)| (sym, postprocess_for_cse(&subtree, &optimizations)))
            .collect(),
        reduced_exprs
            .iter()
            .zip(exprs)
            .map(|(e, original)| matrix_back(postprocess_for_cse(e, &optimizations), original))
            .collect(),
    )
}

/// The matrix of the reduced entries `e`, if `original` is a matrix.
fn matrix_back(e: Expr, original: &Expr) -> Expr {
    let Some(m) = original.as_mat() else {
        return e;
    };
    let (rows, cols) = m.shape();
    if !m.cls.is_sparse() {
        return Mat::new(MatClass::ImmutableDense, rows, cols, e.args().to_vec()).to_expr();
    }
    let index = |i: &Expr| i.p().as_i64().expect("an index") as usize;
    let mut back = Mat::from_dok(MatClass::Sparse, rows, cols, vec![]);
    for item in e.args() {
        let place = item.arg(0);
        back.set(
            index(place.arg(0)),
            index(place.arg(1)),
            item.arg(1).clone(),
        );
    }
    back.to_expr()
}
