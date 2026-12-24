//! The `_eval_simplify` methods, by the class that defines them.

use crate::expand::expand_log;
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::functions::{call, head_of, hook_owner};
use crate::generated::{ClassId as C, Tag};
use crate::generated_function::Hook;

use super::bessel::besselsimp;
use super::combsimp::combsimp;
use super::pipeline::{SimplifyOptions, simplify_with};
use super::special::inversecombine;
use super::{stages, sums};

/// `e._eval_simplify(**kwargs)`; `None` when `e` has no such method.
pub(super) fn eval_simplify(e: &Expr, opts: &SimplifyOptions) -> Option<Expr> {
    if e.is_a(Tag::Vector) || e.is_a(Tag::Dyadic) {
        // BasisDependent.simplify(**kwargs)
        let f = |v: &Expr| simplify_with(v, opts);
        return Some(crate::vector::basisdependent::map_components(e, f));
    }
    Some(match hook_owner(head_of(e), Hook::EvalSimplify) {
        "" => return None,
        "Atom" | "BooleanAtom" => e.clone(),
        "Relational" | "Equality" | "Unequality" | "BooleanFunction" | "And" | "Or" | "Xor" => {
            crate::logic::simplify::eval_simplify(e, opts)
        }
        "ExprCondPair" | "FiniteSet" => {
            e.func(e.args().iter().map(|a| simplify_with(a, opts)).collect())
        }
        "Piecewise" => crate::functions::piecewise::piecewise_simplify(e, opts),
        "CombinatorialFunction" => {
            // combinatorial function with non-integer arguments is
            // automatically passed to gammasimp
            let expr = combsimp(e);
            if opts.is_no_worse(&expr, e) {
                expr
            } else {
                e.clone()
            }
        }
        "AlgebraicNumber" => {
            let a = crate::polys::algebraicnumber::number(e).expect("an AlgebraicNumber");
            // measure(r) < ratio*measure(self.root)
            a.eval_simplify(|r, root| opts.is_simpler(r, root))
        }
        "log" => log_eval_simplify(e, opts),
        // XXX include doit?
        "sign" => e.func(vec![factor_terms(e.arg(0), false, false, false, true)]),
        "Sum" => sums::sum_eval_simplify(e, opts),
        "Product" => sums::product_eval_simplify(e, opts),
        "Integral" => {
            let expr = factor_terms(e, false, false, false, true);
            if expr.is_cls(C::Integral) {
                let args = expr.args().iter().map(|i| simplify_with(i, opts));
                expr.func(args.collect())
            } else {
                simplify_with(&expr, opts)
            }
        }
        "MatrixBase" => {
            let m = e.as_mat().expect("a matrix");
            m.applyfunc(&mut |x| simplify_with(x, opts)).to_expr()
        }
        "MatrixExpr" if !e.is_Atom() => {
            e.func(e.args().iter().map(|x| simplify_with(x, opts)).collect())
        }
        "MatrixExpr" | "MatrixSymbol" => e.clone(),
        "BesselBase" => besselsimp(e),
        "hyper" => stages::hyperexpand(e),
        _ => head_of(e).eval_simplify(e, opts),
    })
}

/// `log._eval_simplify(**kwargs)`.
fn log_eval_simplify(e: &Expr, opts: &SimplifyOptions) -> Expr {
    if e.args().len() == 2 {
        // it's unevaluated
        return simplify_with(&call(C::Log, e.args().to_vec()), opts);
    }
    let mut expr = call(C::Log, vec![simplify_with(e.arg(0), opts)]);
    if opts.inverse {
        expr = inversecombine(&expr);
    }
    expr = expand_log(&expr, true, false, false);
    opts.min(vec![expr, e.clone()])
}
