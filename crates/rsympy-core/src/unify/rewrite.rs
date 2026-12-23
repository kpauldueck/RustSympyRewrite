//! `sympy.unify.rewrite`: rewriting with patterns.

use std::rc::Rc;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::Tag;
use crate::py::PyDict;
use crate::strategies::branch::BRule;
use crate::strategies::tools::subs;

use super::usympy::{rebuild, unify};

/// `condition(*values)`: called with the variables' values in their order.
pub type Condition = Rc<dyn Fn(&[Expr]) -> bool>;

/// `rewriterule(source, target, variables, condition, assume)`: a
/// branching rule that turns what matches `source` into `target`. The
/// `variables` match anything (that `condition` and the assumptions
/// `assume` allow).
pub fn rewriterule(
    source: &Expr,
    target: &Expr,
    variables: &[Expr],
    condition: Option<Condition>,
    assume: Option<Expr>,
) -> BRule<Expr> {
    let (source, target) = (source.clone(), target.clone());
    let variables = variables.to_vec();
    Rc::new(move |expr: &Expr| {
        let matches = unify(&source, expr, &PyDict::new(), &variables);
        let (target, variables) = (target.clone(), variables.clone());
        let (condition, assume) = (condition.clone(), assume.clone());
        Box::new(matches.filter_map(move |m| {
            if let Some(condition) = &condition {
                let values: Vec<Expr> = variables
                    .iter()
                    .map(|v| m.get(v).unwrap_or(v).clone())
                    .collect();
                if !condition(&values) {
                    return None;
                }
            }
            if assume.is_some() {
                not_ported("rewriterule with assume: sympy.assumptions.ask");
            }
            let expr2 = subs(&m)(&target);
            Some(if expr2.is_a(Tag::Expr) {
                rebuild(&expr2)
            } else {
                expr2
            })
        }))
    })
}
