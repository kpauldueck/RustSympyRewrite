//! The methods and attributes of an explicit matrix that need its
//! characteristic polynomial or a `DomainMatrix` (`matrices::eigen`,
//! `matrices::domains`, `matrices::functions`), and the functions of
//! `sympy.matrices.normalforms`.

use std::cell::RefCell;
use std::rc::Rc;

use super::eval::{Args, sympify_expr, type_error};
use super::matobj::{matrix, wrap};
use super::pyobj::Obj;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::matrices::Mat;
use crate::matrices::domains;
use crate::matrices::eigen::{EigenOptions, Eigenvects};
use crate::polys::options::Options;
use rsympy_num::Rational;
use rsympy_poly::Dom as K;

/// The methods.
const METHODS: [&str; 27] = [
    "analytic_func",
    "bidiagonal_decomposition",
    "bidiagonalize",
    "charpoly",
    "condition_number",
    "diagonalize",
    "eigenvals",
    "eigenvects",
    "exp",
    "is_diagonalizable",
    "is_nilpotent",
    "jordan_form",
    "left_eigenvects",
    "log",
    "singular_values",
    "to_DM",
    "_eval_matrix_exp_jblock",
    "_eval_pow_by_cayley",
    "_eval_pow_by_recursion",
    "_matrix_pow_by_jordan_blocks",
    "inv_mod",
    "jordan_cells",
    "lll",
    "lll_transform",
    "berkowitz_charpoly",
    "berkowitz_eigenvals",
    "singular_value_decomposition",
];

pub(super) fn is_method(name: &str) -> bool {
    METHODS.contains(&name) || name == "_eval_matrix_log_jblock"
}

fn given(o: Option<Obj>) -> Option<Obj> {
    o.filter(|o| !matches!(o, Obj::None))
}

fn required(o: Option<Obj>) -> Obj {
    o.expect("required")
}

fn flag(o: Option<Obj>, default: bool) -> bool {
    o.map_or(default, |o| o.truthy())
}

fn fuzzy(b: Option<bool>) -> Obj {
    b.map_or(Obj::None, Obj::Bool)
}

fn pair(a: Mat, b: Mat) -> Obj {
    Obj::tuple(vec![wrap(a), wrap(b)])
}

fn is_function(o: &Obj) -> bool {
    matches!(o, Obj::Entry(_) | Obj::Lambda(_) | Obj::Method(_))
}

/// A Python function of one expression.
fn function(f: Obj) -> impl Fn(&Expr) -> Expr {
    move |e| sympify_expr(&super::eval::call(&f, vec![Obj::Expr(e.clone())], vec![]))
}

/// `_simplify`, which SymPy compares by identity.
fn is_sympy_simplify(o: &Obj) -> bool {
    matches!(o, Obj::Entry(e) if e.target == "sympy.simplify.simplify.simplify")
}

/// Takes the options of `eigenvals` out of the keyword arguments and hands
/// them on.
fn with_options<T>(args: &mut Args, f: impl FnOnce(&mut Args, &mut EigenOptions) -> T) -> T {
    let simplify = args.take("simplify");
    let simpfunc = match &simplify {
        Some(o) if is_function(o) => Some(function(o.clone())),
        _ => None,
    };
    let mut o = EigenOptions {
        simplify: simplify.filter(|_| simpfunc.is_none()).map(|o| o.truthy()),
        simpfunc: simpfunc.as_ref().map(|f| f as &dyn Fn(&Expr) -> Expr),
        rational: flag(args.take("rational"), false),
        ..EigenOptions::default()
    };
    let r = &mut o.roots;
    r.auto = flag(args.take("auto"), r.auto);
    r.cubics = flag(args.take("cubics"), r.cubics);
    r.trig = flag(args.take("trig"), r.trig);
    r.quartics = flag(args.take("quartics"), r.quartics);
    r.quintics = flag(args.take("quintics"), r.quintics);
    r.strict = flag(args.take("strict"), r.strict);
    if given(args.take("filter")).is_some() || given(args.take("predicate")).is_some() {
        not_ported("eigenvals with a filter");
    }
    f(args, &mut o)
}

fn triples(v: Eigenvects) -> Obj {
    Obj::list(
        v.into_iter()
            .map(|(value, n, vects)| {
                Obj::tuple(vec![
                    Obj::Expr(value),
                    Obj::Int(n.into()),
                    Obj::list(vects.into_iter().map(wrap).collect()),
                ])
            })
            .collect(),
    )
}

/// `M.name(*args)`.
pub(super) fn method(m: &Mat, name: &str, mut args: Args) -> Obj {
    fn none(args: &mut Args) {
        args.bind::<0>([], 0);
    }
    // iszerofunc=
    let plain = |v: Option<Obj>| match given(v) {
        None | Some(Obj::Bool(_)) => {}
        Some(_) => not_ported(format!("{name} with an iszerofunc")),
    };
    match name {
        "berkowitz_charpoly" => {
            // (without `x`: a Dummy made when SymPy was imported)
            let [x, _] = args.bind(["x", "simplify"], 0);
            let Some(x) = x else {
                not_ported("the Dummy of berkowitz_charpoly");
            };
            Obj::Expr(m.charpoly(&sympify_expr(&x), None).expr())
        }
        "singular_value_decomposition" => {
            none(&mut args);
            let (u, d, v) = m.singular_value_decomposition();
            Obj::tuple(vec![wrap(u), wrap(d), wrap(v)])
        }
        "charpoly" => {
            let [x, simplify] = args.bind(["x", "simplify"], 0);
            let x = match x {
                None => crate::symbol::symbol("lambda"),
                Some(Obj::Str(t)) => crate::symbol::symbol(&t),
                Some(o) => sympify_expr(&o),
            };
            let f = simplify.filter(|o| !is_sympy_simplify(o)).map(function);
            let f = f.as_ref().map(|f| f as &dyn Fn(&Expr) -> Expr);
            Obj::Expr(m.charpoly(&x, f).expr())
        }
        "eigenvals" | "berkowitz_eigenvals" => {
            let multiple = flag(args.take("multiple"), false);
            with_options(&mut args, |args, o| {
                let [complete] = args.bind(["error_when_incomplete"], 0);
                o.error_when_incomplete = flag(complete, true);
                if multiple {
                    return Obj::list(m.eigenvals_list(o).into_iter().map(Obj::Expr).collect());
                }
                let v = m.eigenvals(o);
                let items = v
                    .iter()
                    .map(|(k, n)| (Obj::Expr(k.clone()), Obj::Int((*n).into())));
                Obj::Dict(Rc::new(RefCell::new(items.collect())))
            })
        }
        "eigenvects" | "left_eigenvects" => {
            if flag(args.take("chop"), false) {
                not_ported("eigenvects with chop");
            }
            args.take("multiple");
            with_options(&mut args, |args, o| {
                let [complete, z] = args.bind(["error_when_incomplete", "iszerofunc"], 0);
                plain(z);
                o.error_when_incomplete = flag(complete, true);
                triples(if name == "eigenvects" {
                    m.eigenvects(o)
                } else {
                    m.left_eigenvects(o)
                })
            })
        }
        "is_diagonalizable" => {
            args.take("clear_cache");
            args.take("clear_subproducts");
            let [reals_only] = args.bind(["reals_only"], 0);
            Obj::Bool(m.is_diagonalizable(flag(reals_only, false)))
        }
        "diagonalize" => {
            let [reals_only, sort, normalize] = args.bind(["reals_only", "sort", "normalize"], 0);
            let (p, d) = m.diagonalize(
                flag(reals_only, false),
                flag(sort, false),
                flag(normalize, false),
            );
            pair(p, d)
        }
        "jordan_form" => {
            if flag(args.take("chop"), false) {
                not_ported("jordan_form with chop");
            }
            let [transform] = args.bind(["calc_transform"], 0);
            if flag(transform, true) {
                let (p, j) = m.jordan_form();
                pair(p, j)
            } else {
                wrap(m.jordan_matrix())
            }
        }
        "jordan_cells" => {
            args.bind(["calc_transformation"], 0);
            let (p, j) = m.jordan_form();
            let cells = j.get_diag_blocks().into_iter().map(wrap);
            Obj::tuple(vec![wrap(p), Obj::list(cells.collect())])
        }
        "_matrix_pow_by_jordan_blocks" => {
            let [num] = args.bind(["num"], 1);
            wrap(m.pow_by_jordan_blocks(&sympify_expr(&required(num))))
        }
        "_eval_pow_by_cayley" | "_eval_pow_by_recursion" => {
            let [num] = args.bind(["exp"], 1);
            let num = crate::numbers::number_int(&sympify_expr(&required(num)))
                .unwrap_or_else(|| not_ported(format!("{name} with this exponent")));
            if name == "_eval_pow_by_cayley" {
                return wrap(m.pow_by_cayley(&num));
            }
            let num = num.as_u64().filter(|n| *n > 0);
            let num = num.unwrap_or_else(|| not_ported("a power that is not positive"));
            wrap(m.pow_by_recursion(num))
        }
        "lll" | "lll_transform" => {
            let [delta] = args.bind(["delta"], 0);
            let delta = match delta {
                None => rsympy_poly::El::Rat(Rational::new(3.into(), 4.into()).expect("not zero")),
                Some(o) => crate::polys::domains::from_sympy(&K::QQ, &sympify_expr(&o)),
            };
            let rsympy_poly::El::Rat(delta) = delta else {
                unreachable!("an element of QQ")
            };
            let dm = m.rep.to_dm().convert_to(&K::ZZ);
            let own = |dm| Mat::of_dm(&dm).convert(m.cls);
            if name == "lll" {
                return wrap(own(dm.lll(&delta)));
            }
            let (basis, transform) = dm.lll_transform(&delta);
            pair(own(basis), own(transform))
        }
        "inv_mod" => {
            let [modulus] = args.bind(["m"], 1);
            if !m.is_square() {
                raise(ErrorKind::NonSquareMatrixError, "");
            }
            let n = crate::error::catch_kind(ErrorKind::ValueError, || {
                super::routes::as_int(&required(modulus))
            });
            let Some(n) = n else {
                type_error("inv_mod: modulus m must be an integer");
            };
            wrap(domains::inv_mod(m, &n))
        }
        "bidiagonal_decomposition" | "bidiagonalize" => {
            let [upper] = args.bind(["upper"], 0);
            let upper = match upper {
                None => true,
                Some(Obj::Bool(b)) => b,
                Some(_) => raise(ErrorKind::ValueError, "upper must be a boolean"),
            };
            if name == "bidiagonalize" {
                wrap(m.bidiagonalize(upper))
            } else {
                Obj::tuple(m.bidiagonal_decomposition(upper).map(wrap).to_vec())
            }
        }
        "singular_values" => {
            none(&mut args);
            Obj::list(m.singular_values().into_iter().map(Obj::Expr).collect())
        }
        "condition_number" => {
            none(&mut args);
            Obj::Expr(m.condition_number())
        }
        "exp" => {
            none(&mut args);
            wrap(m.exp())
        }
        "_eval_matrix_exp_jblock" => {
            none(&mut args);
            wrap(m.exp_jblock())
        }
        "_eval_matrix_log_jblock" => {
            none(&mut args);
            wrap(m.log_jblock())
        }
        "log" => {
            let [simplify] = args.bind(["simplify"], 0);
            let Some(f) = simplify else {
                return wrap(m.log(Some(&Mat::cancel)));
            };
            if !f.truthy() {
                return wrap(m.log(None));
            }
            let g = |m: &Mat| {
                let v = super::eval::call(&f, vec![wrap(m.clone())], vec![]);
                matrix(&v).unwrap_or_else(|| not_ported("log simplified to no matrix"))
            };
            wrap(m.log(Some(&g)))
        }
        "analytic_func" => {
            let [f, x] = args.bind(["f", "x"], 2);
            let [f, x] = [f, x].map(|o| sympify_expr(&required(o)));
            wrap(m.analytic_func(&f, &x))
        }
        "is_nilpotent" => {
            none(&mut args);
            Obj::Bool(m.is_nilpotent())
        }
        "to_DM" => {
            let domain = match args.pos.as_slice() {
                [] => args.take("domain"),
                [_] => args.pos.pop(),
                _ => type_error("to_DM() takes from 1 to 2 positional arguments"),
            };
            let dm = match given(domain) {
                Some(Obj::Domain(k)) => {
                    if !args.kw.is_empty() {
                        type_error("Options cannot be used with domain parameter");
                    }
                    m.rep.to_dm().convert_to(&k)
                }
                Some(_) => not_ported("to_DM with this domain"),
                None if args.kw.is_empty() => m.to_dm(None),
                None => m.to_dm(Some(&Options::build(&[], &args.kw))),
            };
            super::wrap_dommat(super::DomObj::Matrix(dm))
        }
        _ => unreachable!("a method of this module"),
    }
}

/// `M.name`, for the questions about definiteness.
pub(super) fn attribute(m: &Mat, name: &str) -> Option<Obj> {
    Some(match name {
        "is_positive_definite" => fuzzy(m.is_positive_definite()),
        "is_positive_semidefinite" => fuzzy(m.is_positive_semidefinite()),
        "is_negative_definite" => fuzzy(m.neg().is_positive_definite()),
        "is_negative_semidefinite" => fuzzy(m.neg().is_positive_semidefinite()),
        "is_indefinite" => fuzzy(m.is_indefinite()),
        _ => return None,
    })
}

/// `_det_bareiss`, ... of `sympy.matrices.determinant` and
/// `_is_positive_semidefinite_cholesky` of `sympy.matrices.eigen`, by what
/// follows `_det_` or `_is_`.
pub(super) fn private(name: &str, mut args: Args) -> Result<Obj, Args> {
    let det: Option<fn(&Mat) -> Expr> = match name {
        "bareiss" => Some(|m| m.det_bareiss(&crate::matrices::simp::is_zero_after_expand_mul)),
        "berkowitz" => Some(Mat::det_berkowitz),
        "bird" => Some(Mat::det_bird),
        "laplace" => Some(Mat::det_laplace),
        "LU" => Some(|m| m.det_lu(&crate::matrices::simp::iszero)),
        "positive_semidefinite_cholesky" => None,
        _ => return Err(args),
    };
    if args.pos.len() != 1 || !args.kw.is_empty() {
        return Err(args);
    }
    let [m] = args.bind(["M"], 1);
    let m = matrix(&required(m)).unwrap_or_else(|| not_ported(format!("{name} of this object")));
    Ok(match det {
        Some(det) => Obj::Expr(det(&m)),
        None => fuzzy(m.is_positive_semidefinite_cholesky()),
    })
}

/// The functions of `sympy.matrices.normalforms`.
pub(super) fn normal_forms(name: &str, mut args: Args) -> Obj {
    let mat = |o: Option<Obj>| {
        matrix(&required(o)).unwrap_or_else(|| not_ported(format!("{name} of this object")))
    };
    if name == "hermite_normal_form" {
        let (d, check) = (args.take("D"), flag(args.take("check_rank"), false));
        let [a] = args.bind(["A"], 1);
        let d = given(d).map(|d| match d {
            Obj::Int(n) => n,
            Obj::Expr(e) if e.is_Integer() => e.p(),
            Obj::Elem(e) => match &e.1 {
                rsympy_poly::El::Int(n) => n.clone(),
                _ => not_ported("hermite_normal_form with this D"),
            },
            _ => not_ported("hermite_normal_form with this D"),
        });
        return wrap(domains::hermite_normal_form(&mat(a), d.as_ref(), check));
    }
    let [m, domain] = args.bind(["m", "domain"], 1);
    let m = mat(m);
    let domain = given(domain).map(|o| match o {
        Obj::Domain(k) => k,
        _ => not_ported(format!("{name} with this domain")),
    });
    let k = domain.as_ref();
    match name {
        "smith_normal_form" => wrap(domains::smith_normal_form(&m, k)),
        "is_smith_normal_form" => Obj::Bool(domains::is_smith_normal_form(&m, k)),
        "smith_normal_decomp" => Obj::tuple(domains::smith_normal_decomp(&m, k).map(wrap).to_vec()),
        "invariant_factors" => Obj::tuple(
            domains::invariant_factors(&m, k)
                .into_iter()
                .map(Obj::Expr)
                .collect(),
        ),
        _ => not_ported(format!("sympy.matrices.normalforms.{name}")),
    }
}
