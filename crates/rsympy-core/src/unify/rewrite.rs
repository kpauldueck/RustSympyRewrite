//! `sympy.unify.rewrite`: rewriting with patterns.

use std::rc::Rc;

use crate::assumptions::ask;
use crate::basic::xreplace;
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
/// `variables` match anything that `condition` and `assume` allow. `assume`
/// is SymPy's `assume` and the `assumptions` that its rule takes when it
/// runs (`true` by default).
pub fn rewriterule(
    source: &Expr,
    target: &Expr,
    variables: &[Expr],
    condition: Option<Condition>,
    assume: Option<(Expr, Expr)>,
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
            if let Some((assume, assumptions)) = &assume {
                let proposition = xreplace(assume, &m);
                if ask(&proposition, assumptions) != Some(true) {
                    return None;
                }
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
