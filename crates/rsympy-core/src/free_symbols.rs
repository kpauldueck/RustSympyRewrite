//! `free_symbols` of the classes that override `Basic.free_symbols`
//! because they bind symbols or count as symbols themselves.

use rsympy_num::HashSet;

use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::{ClassId as C, Method};
use crate::py::PyDict;

/// `e.free_symbols` (in first-seen order) for a class with its own version;
/// `None` when `Basic.free_symbols` applies.
pub(crate) fn overridden(e: &Expr) -> Option<Vec<Expr>> {
    // (most nodes, and the class's table need not be looked at)
    if matches!(
        e.cls(),
        C::Add | C::Mul | C::Pow | C::Integer | C::Rational | C::Sin | C::Cos | C::AppliedUndef
    ) {
        return None;
    }
    let args = e.args();
    let mut out: Vec<Expr> = Vec::new();
    match e.method_owner(Method::FreeSymbols) {
        // XXX Workaround for limitations on the content of args
        "BaseScalarField" => {}
        // self._coords.free_symbols
        "Point" if e.is_cls(C::DiffgeomPoint) => {
            out = args[1].free_symbols();
        }
        "Basic" => return None,
        "Quantity" => {}
        // CRootOf currently only works with univariate expressions
        // whose poly attribute should be a PurePoly with no free symbols
        "ComplexRootOf" => (),
        // (the alias is not free)
        "AlgebraicNumber" => (),
        "RootSum" => {
            let r = crate::polys::rootoftools::RootSum::of(e).expect("a RootSum");
            out = r.free_symbols();
        }
        "Symbol" | "Idx" | "MatrixSymbol" | "BaseVector" | "BaseScalar" => out.push(e.clone()),
        // set().union(*(i.free_symbols for i in self if i.is_Matrix...))
        "MatrixBase" => {
            for x in e.as_mat().expect("a matrix").flat() {
                out.extend(x.free_symbols());
            }
        }
        // self.expr.free_symbols - set(self.variables)
        "ArrayComprehension" => {
            return Some(crate::tensor::array::comprehension::free_symbols(e));
        }
        "Lambda" => out = crate::functions::lambda::free_symbols(e),
        // self.expr.free_symbols | set(self.variables)
        "Order" => {
            out = args[0].free_symbols();
            out.extend(args[1..].iter().map(|x| x.arg(0).clone()));
        }
        // self.expr.free_symbols (sympy.physics.quantum.operator)
        "DifferentialOperator" => out = args[0].free_symbols(),
        // isyms - z.free_symbols | z0.free_symbols
        "Limit" => {
            let z = args[1].free_symbols();
            out = args[0].free_symbols();
            out.retain(|x| !z.contains(x));
            out.extend(args[2].free_symbols());
        }
        // {self} joins the base's symbols and the indices' when the base
        // has any
        "Indexed" => {
            let base = args[0].free_symbols();
            if !base.is_empty() {
                out.push(e.clone());
                out.extend(base);
            }
            for i in &args[1..] {
                out.extend(i.free_symbols());
            }
        }
        // the function's, and those of symbolic counts
        "Derivative" => {
            out = args[0].free_symbols();
            for vc in &args[1..] {
                out.extend(vc.arg(1).free_symbols());
            }
        }
        // self.expr.free_symbols - set(self.variables) |
        // set(self.point.free_symbols)
        "Subs" => {
            out = args[0].free_symbols();
            out.retain(|x| !args[1].args().contains(x));
            out.extend(args[2].free_symbols());
        }
        "CodeBlock" => out = crate::codegen::ast::code_block_free_symbols(e),
        "ConditionSet" => out = crate::sets::conditionset::free_symbols(e),
        // self.function.free_symbols.union({self.transform_variable})
        // - {self.function_variable}
        "IntegralTransform" => {
            out = args[0].free_symbols();
            out.push(args[2].clone());
            out.retain(|x| *x != args[1]);
        }
        "Poly" | "PurePoly" => {
            let p = crate::polys::Poly::of(e).expect("a Poly");
            out = if p.pure {
                p.free_symbols_in_domain()
            } else {
                p.free_symbols()
            };
        }
        "SeqBase" => out = crate::series::sequences::free_symbols(e),
        "SeriesBase" => out = crate::series::series_class::free_symbols(e),
        "ExprWithLimits" | "Integral" => out = expr_with_limits(e),
        "RandomSymbol" | "RandomIndexedSymbol" => out = crate::stats::rv::free_symbols(e),
        _ if e.is_a(crate::generated::Tag::GeometryEntity) => {
            out = crate::geometry::entity::class(e).free_symbols(e);
        }
        o => not_ported(format!("{o}.free_symbols")),
    }
    let mut seen = HashSet::default();
    out.retain(|x| seen.insert(x.clone()));
    Some(out)
}

/// `ExprWithLimits.free_symbols`.
fn expr_with_limits(e: &Expr) -> Vec<Expr> {
    let (function, limits) = (e.arg(0), &e.args()[1..]);
    // mask off non-symbol integration variables that have more than
    // themself as a free symbol
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    for l in limits {
        let v = l.arg(0);
        let r = if v.free_symbols() == [v.clone()] {
            v.clone()
        } else {
            crate::symbol::dummy(None, &[])
        };
        reps.insert(v.clone(), r);
    }
    let mut isyms = function.xreplace(&reps).free_symbols();
    for xab in limits {
        let v = reps.get(xab.arg(0)).expect("a variable").clone();
        if xab.args().len() == 1 {
            isyms.push(v);
            continue;
        }
        // take out the target symbol
        isyms.retain(|x| *x != v);
        // add in the new symbols
        for i in &xab.args()[1..] {
            isyms.extend(i.free_symbols());
        }
    }
    let back: PyDict<Expr, Expr> = reps.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
    isyms
        .into_iter()
        .map(|x| back.get(&x).cloned().unwrap_or(x))
        .collect()
}
