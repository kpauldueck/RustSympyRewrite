//! What the evaluator sees of `stats::matrix`, `stats::ensembles` and
//! `stats::symbolic_multivariate` (see `parsing::areas`).

use super::routes::kwargs;
use super::stochastic::symbol_converter;
use super::{ensembles, matrix, mx, rv, symbolic_multivariate as sm};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::ops;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, expr_binop, num, sympify_expr, sympify_strict};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{basic, expr, given, pair};
use crate::parsing::{matobj, routes_matrices};

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    call_object,
    binop,
    unary,
    subscript,
    ..Area::NONE
};

/// Whether `o` is an object of one of this package's MatrixExpr classes,
/// which inherit their operators and most methods.
fn is_matrix_expr(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if is_matrix_class(e))
}

fn is_matrix_class(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::RandomMatrixSymbol | C::ExpectationMatrix | C::VarianceMatrix | C::CrossCovarianceMatrix
    )
}

/// `MatrixExpr.__add__`, ...
fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    if !is_matrix_expr(a) && !is_matrix_expr(b) {
        return None;
    }
    if matobj::is_matrix(a) || matobj::is_matrix(b) {
        return Some(matobj::binop(op, a, b));
    }
    let operand = |o: &Obj| match o {
        Obj::Expr(e) => Some(e.clone()),
        o => num(o).map(|_| sympify_strict(o)),
    };
    Some(expr(expr_binop(op, &operand(a)?, &operand(b)?)))
}

/// `MatrixExpr.__neg__`, ...
fn unary(op: Kind, a: &Obj) -> Option<Obj> {
    match a {
        Obj::Expr(e) if is_matrix_class(e) && op == Kind::USub => Some(expr(ops::neg(e))),
        _ => None,
    }
}

/// `MatrixExpr.__getitem__`.
fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    match obj {
        Obj::Expr(e) if is_matrix_class(e) => Some(routes_matrices::subscript(e, index)),
        _ => None,
    }
}

/// A SymPy object or a Python value, matrices made immutable.
fn sympified(o: &Obj) -> Expr {
    mx::immutable(o).unwrap_or_else(|| sympify_strict(o))
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if target == "sympy.stats.rv.RandomMatrixSymbol" {
        let [sym, n, m, ps] = args.bind(["symbol", "n", "m", "pspace"], 3);
        let [n, m] = [n, m].map(|o| sympify_strict(&o.expect("required")));
        let sym = symbol_converter(&sym.expect("required"));
        let ps = given(ps).map_or_else(rv::empty_pspace, |p| sympify_expr(&p));
        return Ok(expr(matrix::random_matrix_symbol(&sym, &n, &m, &ps)));
    }
    if let Some(name) = target.strip_prefix("sympy.stats.matrix_distributions.") {
        return matrix_call(name, args);
    }
    if let Some(name) = target.strip_prefix("sympy.stats.random_matrix_models.") {
        return ensemble_call(name, args);
    }
    if target == "sympy.stats.random_matrix.RandomMatrixPSpace" {
        let [sym, model] = args.bind(["sym", "model"], 1);
        let sym = symbol_converter(&sym.expect("required"));
        let model = given(model).as_ref().map(sympify_expr);
        return Ok(expr(ensembles::pspace(&sym, model.as_ref())));
    }
    if let Some(name) = target.strip_prefix("sympy.stats.symbolic_multivariate_probability.") {
        let (cls, params, n): (C, [&str; 3], usize) = match name {
            "ExpectationMatrix" => (C::ExpectationMatrix, ["expr", "condition", ""], 1),
            "VarianceMatrix" => (C::VarianceMatrix, ["arg", "condition", ""], 1),
            "CrossCovarianceMatrix" => (C::CrossCovarianceMatrix, ["arg1", "arg2", "condition"], 2),
            _ => return Err(args),
        };
        let bound = args.bind(params, n);
        let v: Vec<Expr> = bound
            .into_iter()
            .filter_map(given)
            .map(|o| sympified(&o))
            .collect();
        return Ok(expr(sm::new(cls, &v).unwrap_or_else(|| {
            raise(ErrorKind::TypeError, "too many positional arguments")
        })));
    }
    Err(args)
}

fn matrix_call(name: &str, mut args: Args) -> Result<Obj, Args> {
    let made = |cls: C, args: &[Option<Obj>]| {
        let args: Vec<Obj> = args.iter().map(|a| a.clone().expect("required")).collect();
        matrix::matrix_rv(cls, &symbol_converter(&args[0]), &args[1..])
    };
    let cls = match name {
        "MatrixGammaDistribution" => C::MatrixGammaDistribution,
        "WishartDistribution" => C::WishartDistribution,
        "MatrixNormalDistribution" => C::MatrixNormalDistribution,
        "MatrixStudentTDistribution" => C::MatrixStudentTDistribution,
        "MatrixDistribution" => C::MatrixDistribution,
        "MatrixPSpace" => {
            let [sym, dist, n, m] = args.bind(["sym", "distribution", "dim_n", "dim_m"], 4);
            let sym = symbol_converter(&sym.expect("required"));
            let [n, m] = [n, m].map(|o| sympify_strict(&o.expect("required")));
            let dist = basic(dist, "MatrixPSpace");
            return Ok(expr(matrix::matrix_pspace(&sym, &dist, &n, &m)));
        }
        "MatrixGamma" => {
            let v = args.bind(["symbol", "alpha", "beta", "scale_matrix"], 4);
            return Ok(expr(made(C::MatrixGammaDistribution, &v)));
        }
        "Wishart" => {
            let v = args.bind(["symbol", "n", "scale_matrix"], 3);
            return Ok(expr(made(C::WishartDistribution, &v)));
        }
        "MatrixNormal" => {
            let names = [
                "symbol",
                "location_matrix",
                "scale_matrix_1",
                "scale_matrix_2",
            ];
            return Ok(expr(made(
                C::MatrixNormalDistribution,
                &args.bind(names, 4),
            )));
        }
        "MatrixStudentT" => {
            let names = [
                "symbol",
                "nu",
                "location_matrix",
                "scale_matrix_1",
                "scale_matrix_2",
            ];
            return Ok(expr(made(
                C::MatrixStudentTDistribution,
                &args.bind(names, 5),
            )));
        }
        _ => return Err(args),
    };
    args.no_more_keywords();
    Ok(expr(matrix::new_distribution(cls, &args.pos)))
}

fn ensemble_call(name: &str, mut args: Args) -> Result<Obj, Args> {
    let one = |args: &mut Args| {
        let [mat] = args.bind(["mat"], 1);
        let o = mat.expect("required");
        mx::immutable(&o).unwrap_or_else(|| sympify_expr(&o))
    };
    match name {
        "joint_eigen_distribution" => {
            return Ok(expr(ensembles::joint_eigen_distribution(&one(&mut args))));
        }
        "level_spacing_distribution" => {
            return Ok(expr(ensembles::level_spacing_distribution(&one(&mut args))));
        }
        "JointEigenDistribution" => {
            return Ok(expr(ensembles::joint_eigen_of_matrix(&one(&mut args))));
        }
        _ => {}
    }
    let (base, is_model) = match name.strip_suffix("Model") {
        Some(base) => (base, true),
        None => (name, false),
    };
    let cls = match base {
        "RandomMatrixEnsemble" if is_model => C::RandomMatrixEnsembleModel,
        "GaussianEnsemble" => C::GaussianEnsembleModel,
        "GaussianUnitaryEnsemble" => C::GaussianUnitaryEnsembleModel,
        "GaussianOrthogonalEnsemble" => C::GaussianOrthogonalEnsembleModel,
        "GaussianSymplecticEnsemble" => C::GaussianSymplecticEnsembleModel,
        "CircularEnsemble" => C::CircularEnsembleModel,
        "CircularUnitaryEnsemble" => C::CircularUnitaryEnsembleModel,
        "CircularOrthogonalEnsemble" => C::CircularOrthogonalEnsembleModel,
        "CircularSymplecticEnsemble" => C::CircularSymplecticEnsembleModel,
        _ => return Err(args),
    };
    // (dim=None is a SympifyError)
    let [sym, dim] = args.bind(["sym", "dim"], if is_model { 1 } else { 2 });
    let sym = symbol_converter(&sym.expect("required"));
    let dim = sympify_strict(&dim.unwrap_or(Obj::None));
    Ok(expr(if is_model {
        ensembles::model(cls, &sym, &dim)
    } else {
        ensembles::ensemble(cls, &sym, &dim)
    }))
}

fn is_dist(e: &Expr) -> bool {
    e.is_a(Tag::MatrixDistribution)
}

fn no_pdf() -> ! {
    raise(
        ErrorKind::AttributeError,
        "'MatrixDistribution' object has no attribute 'pdf'",
    )
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(e) = obj.as_expr() else {
        return Err(args);
    };
    let is_model = e.is_a(Tag::RandomMatrixEnsembleModel);
    if e.is_cls(C::MatrixDistribution) && name == "check" {
        args.no_more_keywords();
        return Ok(Obj::None);
    }
    if e.is_cls(C::MatrixDistribution) && name == "pdf" {
        no_pdf();
    }
    if (name == "pdf" && is_dist(e)) || (name == "density" && is_model) {
        let [x] = args.bind([if is_model { "expr" } else { "x" }], 1);
        let x = matrix::matrix_parameter(&x.expect("required"));
        return Ok(expr(if is_model {
            ensembles::density(e, &x)
        } else {
            matrix::pdf(e, &x)
        }));
    }
    if name == "expand" && args.pos.is_empty() && args.kw.is_empty() {
        return match sm::expand(e) {
            Some(v) => Ok(expr(v)),
            None => Err(args),
        };
    }
    if name == "doit" && is_matrix_class(e) && args.pos.is_empty() {
        return Ok(expr(e.doit(&kwargs(&mut args))));
    }
    if is_matrix_class(e) && !matches!(name, "doit" | "expand" | "rewrite") {
        return routes_matrices::method(e, name, args);
    }
    Err(args)
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let e = obj.as_expr()?;
    let i = match (e.cls(), name) {
        (C::MatrixPSpace | C::RandomMatrixSymbol, "symbol") => 0,
        (C::RandomMatrixPSpace, "symbol" | "distribution") => raise(
            ErrorKind::AttributeError,
            format!("'RandomMatrixPSpace' object has no attribute '{name}'"),
        ),
        (C::MatrixPSpace, "distribution") => 1,
        (C::MatrixPSpace, "domain") => return Some(expr(rv::domain(e))),
        (C::MatrixPSpace, "value") => return Some(expr(rv::value(e))),
        (C::RandomMatrixPSpace, "model") => {
            return Some(e.args().get(1).map_or(Obj::None, |m| expr(m.clone())));
        }
        (C::RandomMatrixSymbol, "pspace") => 3,
        (C::RandomMatrixSymbol, "name") => return Some(Obj::str(e.arg(0).name()?)),
        (C::RandomMatrixSymbol, "shape") => return Some(pair(e.arg(1).clone(), e.arg(2).clone())),
        (C::RandomMatrixSymbol, "rows") => 1,
        (C::RandomMatrixSymbol, "cols") => 2,
        (C::RandomMatrixSymbol, "free_symbols") => {
            return Some(Obj::Set(std::rc::Rc::new(vec![obj.clone()])));
        }
        (C::ExpectationMatrix | C::VarianceMatrix | C::CrossCovarianceMatrix, _) => {
            let (n, m) = match name {
                "shape" | "rows" | "cols" => sm::shape(e),
                _ => return routes_matrices::attribute(e, name),
            };
            let one = || Obj::Int(1.into());
            if e.is_cls(C::CrossCovarianceMatrix) && sm::is_scalar(e) {
                // (Python ints, not Integers)
                return Some(match name {
                    "shape" => Obj::tuple(vec![one(), one()]),
                    _ => one(),
                });
            }
            return Some(match name {
                "shape" => pair(n, m),
                "rows" => expr(n),
                _ => expr(m),
            });
        }
        (C::RandomMatrixSymbol, _) => return routes_matrices::attribute(e, name),
        (_, "symbol") if e.is_a(Tag::RandomMatrixEnsembleModel) => 0,
        (_, "dimension") if e.is_a(Tag::RandomMatrixEnsembleModel) => 1,
        (_, "normalization_constant") if e.is_a(Tag::RandomMatrixEnsembleModel) => {
            return Some(expr(ensembles::normalization_constant(e)));
        }
        // (no such attributes, and no names of its arguments)
        (C::MatrixDistribution, _) => return None,
        _ if is_dist(e) => {
            return Some(match name {
                "set" => expr(matrix::distribution_set(e)),
                "dimension" => {
                    let (n, m) = matrix::dimension(e);
                    match (n.as_int(), m.as_int()) {
                        // the ints of an explicit matrix's shape
                        (Some(n), Some(m)) if matrix::is_dimension_explicit(e) => {
                            Obj::tuple(vec![Obj::Int(n.clone()), Obj::Int(m.clone())])
                        }
                        _ => pair(n, m),
                    }
                }
                _ => expr(rv::named_arg(e, name)?),
            });
        }
        _ => return None,
    };
    Some(expr(e.arg(i).clone()))
}

fn call_object(obj: &Obj, mut args: Args) -> Result<Obj, Args> {
    let Some(e) = obj
        .as_expr()
        .filter(|e| is_dist(e) || e.is_a(Tag::RandomMatrixEnsembleModel))
    else {
        return Err(args);
    };
    let [x] = args.bind(["expr"], 1);
    let x = matrix::matrix_parameter(&x.expect("required"));
    if e.is_cls(C::MatrixDistribution) {
        no_pdf();
    }
    Ok(expr(rv::call_distribution(e, &[x])))
}
