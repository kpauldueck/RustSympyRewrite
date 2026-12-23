//! `Basic.replace`, `Basic.find` and `Basic.count` (`sympy/core/basic.py`)
//! for queries that are a class or a callable. (An expression query goes
//! through `match`, which is not part of this module.)

use crate::basic::Pattern;
use crate::expr::Expr;
use crate::traversal::{Keys, preorder_traversal};

/// `e.replace(query, value, simultaneous=simultaneous)` for two callables:
/// `value(x)` for every subexpression `x` with `query(x)`, from the leaves
/// up. When `simultaneous`, a subexpression that a replacement below it
/// turned into one of its own args is not matched again.
pub fn replace(
    e: &Expr,
    query: &dyn Fn(&Expr) -> bool,
    value: &dyn Fn(&Expr) -> Expr,
    simultaneous: bool,
) -> Expr {
    let mut rv = e.clone();
    // Apply F to args and then to result.
    let args = e.args();
    if !args.is_empty() {
        let newargs: Vec<Expr> = args
            .iter()
            .map(|a| replace(a, query, value, simultaneous))
            .collect();
        if newargs.as_slice() != args {
            rv = rv.func(newargs.clone());
            if simultaneous {
                // if rv is something that was already
                // matched (that was changed) then skip
                // applying F again
                for (e, new) in args.iter().zip(&newargs) {
                    if rv == *e && e != new {
                        return rv;
                    }
                }
            }
        }
    }
    // rec_replace(rv)
    if query(&rv) { value(&rv) } else { rv }
}

/// `e.replace(cls, value)` for a class: `value(*x.args)` for every instance
/// `x` of `cls`.
pub fn replace_class(
    e: &Expr,
    cls: &Pattern,
    value: &dyn Fn(Vec<Expr>) -> Expr,
    simultaneous: bool,
) -> Expr {
    replace(
        e,
        &|x| cls.isinstance(x),
        &|x| value(x.args().to_vec()),
        simultaneous,
    )
}

/// `e.find(query, group=True)`: the matching subexpressions with how often
/// each occurs, in preorder (`find(query)` is the set of them).
pub fn find(e: &Expr, query: &dyn Fn(&Expr) -> bool) -> Vec<(Expr, usize)> {
    let mut out: Vec<(Expr, usize)> = Vec::new();
    for x in preorder_traversal(e, Keys::None).filter(|x| query(x)) {
        match out.iter_mut().find(|(y, _)| *y == x) {
            Some((_, n)) => *n += 1,
            None => out.push((x, 1)),
        }
    }
    out
}

/// `e.count(query)`: the number of matching subexpressions.
pub fn count(e: &Expr, query: &dyn Fn(&Expr) -> bool) -> usize {
    preorder_traversal(e, Keys::None)
        .filter(|x| query(x))
        .count()
}
