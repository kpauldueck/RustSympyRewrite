//! Python's operators, constructors and attributes for the classes that
//! are no ordinary expressions and have their own: `SetExpr`, `Ordinal`
//! and `OmegaPower`, the complex regions, `DisjointUnion`, and instances of
//! the base classes (`Basic()`).

use std::cmp::Ordering;

use crate::construct::raw;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::relational::CmpOp;
use crate::sets::{self, arith, ordinals};

use super::ast::Kind;
use super::eval::{Args, sympify_expr, sympify_strict, type_error};
use super::pyobj::Obj;
use super::routes_gaps::{expr, exprs, flag};

/// Whether `e` has operators of its own, which [`operator`] performs.
pub(super) fn has_operators(e: &Expr) -> bool {
    e.is_cls(C::SetExpr) || ordinals::is_ordinal(e) || e.is_cls(C::OmegaPower)
}

/// `a op b` where one of them has operators of its own.
pub(super) fn operator(op: Kind, a: &Expr, b: &Expr) -> Expr {
    let unsupported = || -> ! {
        type_error(format!(
            "unsupported operand type(s): '{}' and '{}'",
            a.class_name(),
            b.class_name()
        ))
    };
    if a.is_cls(C::SetExpr) || b.is_cls(C::SetExpr) {
        // _setexpr_apply_operation(op, x, y)
        let set = |e: &Expr| {
            if e.is_cls(C::SetExpr) {
                e.arg(0).clone()
            } else {
                e.clone()
            }
        };
        let f = match op {
            Kind::Add => arith::set_add,
            Kind::Sub => arith::set_sub,
            Kind::Mult => arith::set_mul,
            Kind::Div => arith::set_div,
            Kind::Pow => arith::set_pow,
            _ => crate::error::not_ported("this operator on a SetExpr"),
        };
        return raw(C::SetExpr, vec![f(&set(a), &set(b))]);
    }
    let (Some(x), Some(y)) = (ordinals::convert(a), ordinals::convert(b)) else {
        unsupported()
    };
    match op {
        Kind::Add => ordinals::add(&x, &y),
        Kind::Mult => ordinals::mul(&x, &y),
        Kind::Pow if ordinals::is_ordinal(a) => {
            ordinals::pow(a, b).unwrap_or_else(|| unsupported())
        }
        _ => unsupported(),
    }
}

/// `a == b` where one of them is an Ordinal or an OmegaPower.
pub(super) fn equals(a: &Expr, b: &Expr) -> Option<bool> {
    let own = |e: &Expr| ordinals::is_ordinal(e) || e.is_cls(C::OmegaPower);
    if own(a) {
        Some(ordinals::eq(a, b))
    } else if own(b) {
        Some(ordinals::eq(b, a))
    } else {
        None
    }
}

/// `a < b` and the others for Ordinals and OmegaPowers.
pub(super) fn order(op: CmpOp, a: &Expr, b: &Expr) -> Option<Obj> {
    let fail = || -> ! { type_error("'<' not supported between these instances") };
    if let Some(v) = crate::tensor::tensor::less(a, b) {
        // (they have only __lt__)
        return Some(Obj::Bool(match op {
            CmpOp::Lt => v.0,
            CmpOp::Gt => v.1,
            _ => fail(),
        }));
    }
    let (x, y) = if a.is_cls(C::OmegaPower) || b.is_cls(C::OmegaPower) {
        let of = |e: &Expr| {
            if e.is_cls(C::OmegaPower) {
                Some(e.clone())
            } else if e.is_Integer() && e.p().is_positive() {
                Some(ordinals::omega_power(&s::zero(), e))
            } else {
                None
            }
        };
        let (Some(x), Some(y)) = (of(a), of(b)) else {
            fail()
        };
        // (it has only __lt__)
        if !matches!(op, CmpOp::Lt | CmpOp::Gt) {
            fail();
        }
        (raw(C::Ordinal, vec![x]), raw(C::Ordinal, vec![y]))
    } else if ordinals::is_ordinal(a) || ordinals::is_ordinal(b) {
        let (Some(x), Some(y)) = (ordinals::convert(a), ordinals::convert(b)) else {
            fail()
        };
        (x, y)
    } else {
        return None;
    };
    let o = ordinals::compare(&x, &y);
    let v = match op {
        CmpOp::Lt => o == Ordering::Less,
        CmpOp::Le => o != Ordering::Greater,
        CmpOp::Gt => o == Ordering::Greater,
        CmpOp::Ge => o != Ordering::Less,
    };
    // `a > b` is `not a <= b`, always a Python bool; so is what the reflected
    // method answers, which goes first when the right side's class (omega's,
    // ord0's) derives from the left's
    let reflected = a.is_cls(C::Ordinal) && matches!(b.cls(), C::OrdinalOmega | C::OrdinalZero);
    let symbolic = !reflected
        && matches!(op, CmpOp::Lt | CmpOp::Le)
        && ordinals::decided_by_multiplicity(&x, &y);
    Some(if symbolic {
        expr(if v { s::true_() } else { s::false_() })
    } else {
        Obj::Bool(v)
    })
}

/// `cls(*args, **kwargs)`.
pub(super) fn construct(cls: C, mut args: Args) -> Result<Expr, Args> {
    Ok(match cls {
        C::Basic | C::AtomBase | C::ExprBase | C::BooleanBase | C::SetBase => {
            // Basic.__new__ keeps its args as they are
            if !args.pos.iter().all(|a| matches!(a, Obj::Expr(_))) {
                return Err(args);
            }
            args.no_more_keywords();
            raw(cls, args.sympify())
        }
        C::SetExpr => {
            let [e] = args.bind(["setarg"], 1);
            match e {
                Some(Obj::Expr(e)) => raw(C::SetExpr, vec![e]),
                _ => crate::error::not_ported("SetExpr of a Python object"),
            }
        }
        C::UnevaluatedExpr => {
            let [e] = args.bind(["arg"], 1);
            raw(
                C::UnevaluatedExpr,
                vec![sympify_strict(&e.expect("required"))],
            )
        }
        C::OrdinalZero => ordinals::ord0(),
        C::OrdinalOmega => ordinals::omega(),
        C::OmegaPower => {
            let [a, b] = args.bind(["a", "b"], 2).map(|a| a.expect("required"));
            ordinals::omega_power(&sympify_expr(&a), &sympify_expr(&b))
        }
        C::Ordinal => {
            args.no_more_keywords();
            ordinals::ordinal(args.sympify())
        }
        C::PolarComplexRegion => {
            let [e] = args.bind(["sets"], 1);
            sets::regions::polar_complex_region(&sympify_expr(&e.expect("required")))
        }
        C::DisjointUnion => {
            args.no_more_keywords();
            sets::regions::disjoint_union(args.sympify())
        }
        C::Exp | C::Log | C::Sin | C::Cos => {
            // arg._eval_func(cls)
            match args.pos.as_slice() {
                [Obj::Expr(e)] if e.is_cls(C::SetExpr) && args.kw.is_empty() => {
                    raw(C::SetExpr, vec![set_function(cls, e.arg(0))])
                }
                _ => return Err(args),
            }
        }
        _ => return Err(args),
    })
}

/// `set_function(f, x)` for a class `f`, or its `ImageSet`.
fn set_function(f: C, x: &Expr) -> Expr {
    let at = |e: &Expr| functions::call(f, vec![e.clone()]);
    match x.cls() {
        C::Interval if matches!(f, C::Exp | C::Log) => {
            let (l, r) = (x.arg(2), x.arg(3));
            sets::interval(&at(x.arg(0)), &at(x.arg(1)), l, r)
        }
        C::Interval => {
            let v = crate::symbol::symbol("x");
            let l = functions::lambda::lambda(&v, &at(&v));
            sets::image_set(&l, vec![x.clone()])
        }
        C::FiniteSet | C::EmptySet => sets::finite_set(x.args().iter().map(at).collect()),
        C::Intersection => {
            let v = crate::symbol::symbol("x");
            let l = functions::lambda::lambda(&v, &at(&v));
            match f {
                C::Log => crate::error::raise(
                    crate::error::ErrorKind::NotImplementedError,
                    "This function can take more than 1 arg",
                ),
                // (is_function_invertible_in_set knows the class exp)
                C::Exp => {
                    let images = x
                        .args()
                        .iter()
                        .map(|a| sets::arith::imageset(&l, vec![a.clone()]));
                    return sets::intersection(images.collect());
                }
                _ => {}
            }
            sets::arith::set_function(&l, x).unwrap_or_else(|| sets::image_set(&l, vec![x.clone()]))
        }
        _ => crate::error::not_ported("a function of this SetExpr"),
    }
}

/// `sympy.sets.fancysets.ComplexRegion(sets, polar=False)` and the other
/// functions of these modules.
pub(super) fn function(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some(name) = target.strip_prefix("sympy.sets.sets.") {
        let op = match name {
            "set_add" => sets::arith::set_add,
            "set_sub" => sets::arith::set_sub,
            "set_mul" => sets::arith::set_mul,
            "set_div" => sets::arith::set_div,
            "set_pow" => sets::arith::set_pow,
            "simplify_union" | "simplify_intersection" => {
                let [v] = args.bind(["args"], 1);
                let v = super::dispatch::iterate(&v.expect("required"));
                let v: Vec<Expr> = v.iter().map(sympify_strict).collect();
                if !v.iter().all(|e| e.is_a(Tag::Set)) {
                    raise(ErrorKind::TypeError, "Input args must be Sets");
                }
                return Ok(expr(match name {
                    "simplify_union" => sets::handlers::simplify_union(v),
                    _ => sets::handlers::simplify_intersection(v),
                }));
            }
            _ => return Err(args),
        };
        let [x, y] = args.bind(["x", "y"], 2).map(|a| a.expect("required"));
        return Ok(expr(op(&sympify_expr(&x), &sympify_expr(&y))));
    }
    Ok(expr(match target {
        "sympy.sets.fancysets.ComplexRegion" => {
            let [e, polar] = args.bind(["sets", "polar"], 1);
            if !matches!(polar, None | Some(Obj::Bool(_))) {
                raise(
                    ErrorKind::ValueError,
                    "polar should be either True or False",
                );
            }
            let e = sympify_expr(&e.expect("required"));
            sets::regions::complex_region(&e, flag(polar, false))
        }
        "sympy.sets.ordinals.Ordinal.convert" => {
            let [n] = args.bind(["integer_value"], 1);
            let n = match n.expect("required") {
                // (it is compared with 0 and becomes an Integer)
                Obj::Bool(b) => Expr::integer(i64::from(b)),
                n => sympify_expr(&n),
            };
            if n.is_zero() == Some(true) {
                return Ok(expr(ordinals::ord0()));
            }
            // Ordinal(OmegaPower(0, integer_value))
            ordinals::ordinal(vec![ordinals::omega_power(&s::zero(), &n)])
        }
        "sympy.sets.fancysets.normalize_theta_set" => {
            let [e] = args.bind(["theta"], 1);
            sets::regions::normalize_theta_set(&sympify_expr(&e.expect("required")))
        }
        _ => return Err(args),
    }))
}

/// `variables`, the same two Dummies for all of a class.
fn region_variables(polar: bool) -> (Expr, Expr) {
    thread_local! {
        static VARIABLES: [(Expr, Expr); 2] = [("x", "y"), ("r", "theta")].map(|(a, b)| {
            let dummy = |name| crate::symbol::dummy(Some(name), &[]);
            (dummy(a), dummy(b))
        });
    }
    VARIABLES.with(|v| v[usize::from(polar)].clone())
}

/// `e.name`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    let of = |f: fn(&Expr) -> Expr| Some(expr(f(e)));
    if e.is_cls(C::SetExpr) && name == "set" {
        return Some(expr(e.arg(0).clone()));
    }
    if e.is_cls(C::DisjointUnion) && name == "sets" {
        return Some(Obj::tuple(exprs(e.args().to_vec())));
    }
    if e.is_cls(C::OmegaPower) {
        return match name {
            "exp" => Some(expr(e.arg(0).clone())),
            "mult" => Some(expr(e.arg(1).clone())),
            _ => None,
        };
    }
    if ordinals::is_ordinal(e) {
        return match name {
            "terms" => Some(Obj::tuple(exprs(ordinals::terms(e)))),
            "leading_term" => of(ordinals::leading_term),
            "trailing_term" => of(ordinals::trailing_term),
            "degree" => Some(expr(ordinals::leading_term(e).arg(0).clone())),
            "is_successor_ordinal" => Some(Obj::Bool(ordinals::is_successor(e))),
            "is_limit_ordinal" => Some(Obj::Bool(ordinals::is_limit(e))),
            _ => None,
        };
    }
    if sets::is_complex_region(e) {
        let psets = || sets::region_psets(e);
        return match name {
            "sets" => Some(expr(sets::region_sets(e))),
            "psets" => Some(Obj::tuple(exprs(psets()))),
            "a_interval" => Some(expr(sets::regions::axis_interval(e, 0))),
            "b_interval" => Some(expr(sets::regions::axis_interval(e, 1))),
            "polar" => Some(Obj::Bool(sets::regions::is_polar(e))),
            "variables" => {
                let (a, b) = region_variables(sets::regions::is_polar(e));
                Some(Obj::tuple(vec![expr(a), expr(b)]))
            }
            "expr" => {
                let i = s::imaginary_unit();
                Some(expr(match region_variables(sets::regions::is_polar(e)) {
                    (r, theta) if sets::regions::is_polar(e) => {
                        &r * &(functions::cos(&theta) + i * functions::sin(&theta))
                    }
                    (x, y) => x + i * y,
                }))
            }
            _ => None,
        };
    }
    None
}
