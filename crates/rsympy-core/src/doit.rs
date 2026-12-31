//! `doit(**hints)`: evaluating what is not evaluated by default.
//!
//! `Basic.doit` and `AssocOp.doit` rebuild an object from its evaluated
//! args; `Derivative` and `Subs` have their own, in their modules. The
//! engines behind `Integral` and `Limit` are not ported: only the answers
//! those methods give before reaching them are.

use crate::error::not_ported;
use crate::expr::Expr;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::generated_function::{FUNCTION_INFO, Hook};
use crate::ops;

#[doc(hidden)]
impl Expr {
    /// `self.doit(**hints)`.
    pub fn doit(&self, hints: &Hints) -> Expr {
        doit(self, hints)
    }
}

fn args(e: &Expr, hints: &Hints) -> Vec<Expr> {
    e.args().iter().map(|a| a.doit(hints)).collect()
}

fn doit(e: &Expr, hints: &Hints) -> Expr {
    if let Some(v) = crate::parsing::areas::overridden(e, "doit", vec![], hints) {
        // (what holds it sympifies the number)
        let v = match v {
            v @ (crate::parsing::Obj::Int(_) | crate::parsing::Obj::Float(_)) => {
                crate::parsing::Obj::Expr(crate::parsing::eval::sympify_expr(&v))
            }
            v => v,
        };
        return crate::parsing::areas::optional(v, "doit").expect("doit gives an object");
    }
    let matrices = [
        C::MatTrace,
        C::MatDeterminant,
        C::MatPermanent,
        C::DotProduct,
        C::MatrixElement,
    ];
    if e.is_a(Tag::MatrixExpr) && !e.info().area || matrices.contains(&e.cls()) {
        return crate::matrices::expressions::doit_with(e, hints);
    }
    if crate::tensor::array::expressions::is_codegen(e) {
        return crate::tensor::array::expressions::doit(e, hints);
    }
    let deep = crate::derivative::is_deep(hints);
    match FUNCTION_INFO[e.cls() as usize].hook(Hook::Doit) {
        "Atom" => e.clone(),
        "Basic" if deep => e.func(args(e, hints)),
        "Basic" => e.clone(),
        // self.func(*terms, evaluate=True)
        "AssocOp" => {
            let terms = if deep {
                args(e, hints)
            } else {
                e.args().to_vec()
            };
            match e.cls() {
                C::Add => crate::add::add_with(terms, true),
                C::Mul => crate::mul::mul_with(terms, true),
                _ if e.is_a(Tag::Application) => {
                    crate::functions::call_with(e.cls(), terms, Some(true))
                }
                _ => e.func(terms),
            }
        }
        "Derivative" => crate::derivative::doit(e, hints),
        "ArrayComprehension" => crate::tensor::array::comprehension::doit(e),
        "Subs" => crate::subs_node::doit(e, hints),
        "LeviCivita" => crate::functions::tensor::eval_levicivita(e.args()),
        "beta" => crate::functions::special::betas::beta_doit(e, hints),
        "sign" => {
            // super().doit(): without the hints
            let s = e.func(args(e, &Hints::default()));
            if s == *e && e.arg(0).is_zero() == Some(false) {
                return ops::div(e.arg(0), &crate::functions::abs(e.arg(0)));
            }
            s
        }
        "Piecewise" => {
            let pairs = e
                .args()
                .iter()
                .map(|ec| {
                    if !deep {
                        return crate::derivative::pair(ec.arg(0), ec.arg(1));
                    }
                    let newe = ec.arg(0).doit(hints);
                    let value = if newe != *e { &newe } else { ec.arg(0) };
                    crate::derivative::pair(value, &ec.arg(1).doit(hints))
                })
                .collect();
            crate::functions::call(C::Piecewise, pairs)
        }
        "RootSum" => {
            let roots = crate::derivative::is_on(hints, "roots");
            let r = crate::polys::rootoftools::RootSum::of(e).expect("a RootSum");
            r.doit(roots)
        }
        "Integral" => crate::integrals::doit(e, hints),
        "LaplaceTransform"
        | "InverseLaplaceTransform"
        | "IntegralTransform"
        | "HankelTypeTransform" => crate::integrals::transforms::doit_hook(e, hints),
        "Sum" => crate::concrete::summations::doit(e, hints),
        "Product" => crate::concrete::products::doit(e, hints),
        "Limit" => crate::limit::doit(e, hints),
        "Tensor" | "TensMul" | "TensAdd" | "PartialDerivative" => {
            crate::tensor::tensor::doit(e, hints)
        }
        "ImageSet" => crate::sets::arith::doit(e),
        "Probability" | "Expectation" | "Moment" | "CentralMoment" => {
            crate::stats::symbolic_probability::doit(e, hints)
        }
        "Density" => crate::stats::rv::density_doit_hints(e, hints).expr("Density.doit"),
        "Gradient" | "Divergence" | "Curl" | "Laplacian" => {
            crate::vector::operators::operator_doit(e)
        }
        "BasisDependent" | "Cross" => crate::vector::basisdependent::doit(e, hints),
        "Dot" => crate::vector::vector::dot_of(e.arg(0), e.arg(1)),
        "UnevaluatedExpr" => {
            if deep {
                e.arg(0).doit(hints)
            } else {
                e.arg(0).clone()
            }
        }
        o => not_ported(format!("{o}.doit")),
    }
}
