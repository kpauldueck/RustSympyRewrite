//! `Basic.rewrite`: rewriting an expression in terms of other functions,
//! through the `_eval_rewrite_as_<rule>` methods of its nodes.

use crate::basic::{Pattern, has};
use crate::expr::Expr;
use crate::functions::{Hints, eval_rewrite_as_of, eval_rewrite_of};

impl Expr {
    /// `self.rewrite(rule)` for a rule named `rule` (`rule.__name__`:
    /// "exp", "cos", "sqrt", "Pow", ...).
    pub fn rewrite(&self, rule: &str) -> Expr {
        rewrite(self, &[], rule, true, &Hints::default())
    }
}

/// `expr.rewrite(pattern, rule, deep=deep, **hints)`: with an empty
/// `pattern` (classes), every node is rewritten.
pub fn rewrite(expr: &Expr, pattern: &[Pattern], rule: &str, deep: bool, hints: &Hints) -> Expr {
    // Special case: map `abs` to `Abs`
    let rule = if rule == "abs" { "Abs" } else { rule };
    let present: Vec<Pattern> = pattern
        .iter()
        .filter(|p| has(expr, std::slice::from_ref(p)))
        .cloned()
        .collect();
    if !pattern.is_empty() && present.is_empty() {
        return expr.clone();
    }
    // hereafter, empty pattern is interpreted as all pattern.
    rewrite_node(expr, &present, rule, deep, hints)
}

/// `Basic._rewrite(pattern, rule, method, deep=deep, **hints)`. (The
/// recursive calls do not pass `deep` on, so it is `True` below the root.)
fn rewrite_node(e: &Expr, pattern: &[Pattern], rule: &str, deep: bool, hints: &Hints) -> Expr {
    let args: Vec<Expr> = if deep {
        e.args()
            .iter()
            .map(|a| rewrite_node(a, pattern, rule, true, hints))
            .collect()
    } else {
        e.args().to_vec()
    };
    if pattern.is_empty() || pattern.iter().any(|p| p.isinstance(e)) {
        let rewritten = match eval_rewrite_as_of(e, rule, &args, hints) {
            Some(rewritten) => rewritten,
            None => eval_rewrite_of(e, rule, &args, hints),
        };
        if let Some(rewritten) = rewritten {
            return rewritten;
        }
    }
    if args.is_empty() {
        return e.clone();
    }
    e.func(args)
}
