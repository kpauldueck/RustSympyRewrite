//! `sympy.core.traversal`: walking an expression tree.
//!
//! Ported from `sympy/core/traversal.py`: [`iterargs`] and
//! [`iterfreeargs`] (breadth first), [`preorder_traversal`] (with
//! `skip()`), [`postorder_traversal`], [`walk`] and [`bottom_up`].
//!
//! Without `keys`, SymPy's `preorder_traversal` walks the `_argset`
//! frozenset of a `LatticeOp` (`Min`, `Max`, `And`, `Or`, ...) instead of
//! its `args`, so its order there depends on Python's string hashing; rsympy
//! walks `args`. Every other order is SymPy's.

use crate::basic::Pattern;
use crate::binding::{as_dummy, canonical_variables, has_bound_symbols};
use crate::compare::{SortKey, ordered, ordered_with};
use crate::expr::Expr;

/// The `keys` argument of [`preorder_traversal`] and
/// [`postorder_traversal`].
#[derive(Clone, Copy)]
pub enum Keys<'a> {
    /// `keys=None`: args in storage order.
    None,
    /// `keys=True`: `ordered(args)` with its default keys.
    Default,
    /// `keys=[k1, k2, ...]`: `ordered(args, keys, default=False)`.
    With(&'a [&'a dyn Fn(&Expr) -> SortKey]),
}

impl Keys<'_> {
    /// `args` sorted as the traversals sort them.
    fn order(&self, args: &[Expr]) -> Vec<Expr> {
        match self {
            Keys::None => args.to_vec(),
            Keys::Default => ordered(args.to_vec()),
            Keys::With(keys) => ordered_with(args.to_vec(), keys, false),
        }
    }
}

/// `iterargs(expr)`: `expr` and all its subexpressions, breadth first.
pub fn iterargs(expr: &Expr) -> IterArgs {
    IterArgs {
        args: vec![expr.clone()],
        i: 0,
    }
}

/// The generator [`iterargs`] returns.
pub struct IterArgs {
    args: Vec<Expr>,
    i: usize,
}

impl Iterator for IterArgs {
    type Item = Expr;

    fn next(&mut self) -> Option<Expr> {
        // args = [expr]; for i in args: yield i; args.extend(i.args)
        rsympy_num::limit::tick();
        let i = self.args.get(self.i)?.clone();
        self.i += 1;
        self.args.extend(i.args().iter().cloned());
        Some(i)
    }
}

/// `iterfreeargs(expr)`: like [`iterargs`], but for an object with bound
/// symbols it also yields the subexpressions of its canonical form
/// (`as_dummy()`) that do not contain the canonical variables.
pub fn iterfreeargs(expr: &Expr) -> IterFreeArgs {
    IterFreeArgs {
        args: vec![expr.clone()],
        i: 0,
        inner: None,
    }
}

/// The generator [`iterfreeargs`] returns.
pub struct IterFreeArgs {
    args: Vec<Expr>,
    i: usize,
    /// The walk over the canonical form of the item yielded last: the
    /// remaining nodes of `iterfreeargs(i.as_dummy(), _first=False)`, the
    /// one seen last, and `void`.
    inner: Option<(IterArgs, Expr, Vec<Pattern>)>,
}

impl Iterator for IterFreeArgs {
    type Item = Expr;

    fn next(&mut self) -> Option<Expr> {
        // `for i in args: yield i; if _first and hasattr(i,
        // 'bound_symbols'): ...; args.extend(i.args)`: the work after the
        // yield of the previous item happens when the next one is asked
        // for, so a caller that stops early never reaches it.
        if self.inner.is_none() && self.i > 0 {
            let last = &self.args[self.i - 1];
            if has_bound_symbols(last) {
                let void = canonical_variables(last)
                    .into_iter()
                    .map(|(_, v)| Pattern::Expr(v))
                    .collect();
                let walk = iterargs(&as_dummy(last));
                self.inner = Some((walk, last.clone(), void));
            } else {
                let args = last.args().to_vec();
                self.args.extend(args);
            }
        }
        if let Some((walk, last, void)) = &mut self.inner {
            for i in walk.by_ref() {
                *last = i.clone();
                if !crate::basic::has(&i, void) {
                    return Some(i);
                }
            }
            // The inner loop reuses the name `i`, so the args added next are
            // those of the last node it saw, not those of the item.
            let args = last.args().to_vec();
            self.args.extend(args);
            self.inner = None;
        }
        let i = self.args.get(self.i)?.clone();
        self.i += 1;
        Some(i)
    }
}

/// `preorder_traversal(node, keys)`: each node, then the preorder
/// traversal of each of its args. [`PreorderTraversal::skip`] drops the
/// subtrees of the node yielded last.
pub fn preorder_traversal<'a>(node: &Expr, keys: Keys<'a>) -> PreorderTraversal<'a> {
    PreorderTraversal {
        stack: vec![node.clone()],
        pending: None,
        skip_flag: false,
        keys,
    }
}

/// The iterator [`preorder_traversal`] returns.
pub struct PreorderTraversal<'a> {
    /// Nodes still to yield, the next one last.
    stack: Vec<Expr>,
    /// The node yielded last, whose args are pushed when the next node is
    /// asked for (unless `skip()` was called in between).
    pending: Option<Expr>,
    skip_flag: bool,
    keys: Keys<'a>,
}

impl PreorderTraversal<'_> {
    /// `pt.skip()`: do not descend into the node yielded last.
    pub fn skip(&mut self) {
        self.skip_flag = true;
    }
}

impl Iterator for PreorderTraversal<'_> {
    type Item = Expr;

    fn next(&mut self) -> Option<Expr> {
        rsympy_num::limit::tick();
        if let Some(node) = self.pending.take() {
            if self.skip_flag {
                self.skip_flag = false;
            } else {
                // (LatticeOp's `_argset` is walked as `args`: see the
                // module docs.)
                match self.keys {
                    Keys::None => self.stack.extend(node.args().iter().rev().cloned()),
                    _ => self
                        .stack
                        .extend(self.keys.order(node.args()).into_iter().rev()),
                }
            }
        }
        let node = self.stack.pop()?;
        self.pending = Some(node.clone());
        Some(node)
    }
}

/// `postorder_traversal(node, keys)`: the postorder traversal of each arg,
/// then the node itself.
pub fn postorder_traversal(node: &Expr, keys: Keys<'_>) -> Vec<Expr> {
    let mut out = Vec::new();
    postorder(node, &keys, &mut out);
    out
}

fn postorder(node: &Expr, keys: &Keys<'_>, out: &mut Vec<Expr>) {
    if matches!(keys, Keys::None) {
        node.args().iter().for_each(|a| postorder(a, keys, out));
    } else {
        for arg in keys.order(node.args()) {
            postorder(&arg, keys, out);
        }
    }
    out.push(node.clone());
}

/// `walk(e, *target)`: `e` and, depth first, the args reached through
/// nodes for which `target` holds (`isinstance(e, target)`).
pub fn walk(e: &Expr, target: &dyn Fn(&Expr) -> bool) -> Vec<Expr> {
    let mut out = Vec::new();
    walk_into(e, target, &mut out);
    out
}

fn walk_into(e: &Expr, target: &dyn Fn(&Expr) -> bool, out: &mut Vec<Expr>) {
    if target(e) {
        out.push(e.clone());
        for i in e.args() {
            walk_into(i, target, out);
        }
    }
}

/// `bottom_up(rv, F, atoms)`: applies `f` to every subexpression with
/// args, from the leaves up (and to the leaves too when `atoms`).
pub fn bottom_up(rv: &Expr, f: &dyn Fn(&Expr) -> Expr, atoms: bool) -> Expr {
    let mut rv = rv.clone();
    if !rv.args().is_empty() {
        let args: Vec<Expr> = rv.args().iter().map(|a| bottom_up(a, f, atoms)).collect();
        if args.as_slice() != rv.args() {
            rv = rv.func(args);
        }
        rv = f(&rv);
    } else if atoms {
        rv = f(&rv);
    }
    rv
}

/// `use(expr, func, level)`: applies `f` to the subexpressions `level`
/// steps below `expr`. An atom above that level stays as it is.
pub fn use_at_level(expr: &Expr, f: &dyn Fn(&Expr) -> Expr, level: usize) -> Expr {
    if level == 0 {
        return f(expr);
    }
    if expr.is_Atom() {
        return expr.clone();
    }
    expr.func(
        expr.args()
            .iter()
            .map(|a| use_at_level(a, f, level - 1))
            .collect(),
    )
}
