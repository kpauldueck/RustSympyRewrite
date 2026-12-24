//! The classes of which SymPy's own code makes few or no objects
//! (`AtomicExpr()`, `Application(1, 2, 3)`, `MultiFactorial(x)`, ...), and
//! `args` and `func` of the objects of [`crate::parsing::instance`].

use crate::concrete;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::{Data, Expr};
use crate::facts::Fact;
use crate::functions;
use crate::generated::{CLASSES as INFO, ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::stats::stochastic;
use crate::symbol;

use super::super::eval::{Args, sympify_expr, sympify_strict};
use super::super::instance::{Instance, ObjClass, is_basic};
use super::super::objects;
use super::super::pyobj::Obj;
use super::{dict, expr, int, is_none};

/// `WildDot`, `WildPlus` and `WildStar`: `min_length` and `fixed_size`.
const WILDS: [(&str, i64, bool); 3] = [
    ("sympy.utilities.matchpy_connector.WildDot", 1, true),
    ("sympy.utilities.matchpy_connector.WildPlus", 1, false),
    ("sympy.utilities.matchpy_connector.WildStar", 0, false),
];

pub(in super::super) const CLASSES: &[&str] = &[WILDS[0].0, WILDS[1].0, WILDS[2].0];

/// The classes that are made of their arguments, whatever these are.
const BARE: [C; 5] = [
    C::Application,
    C::BooleanFunction,
    C::DefinedFunction,
    C::MultiFactorial,
    C::Carmichael,
];

fn node(cls: C, args: Vec<Expr>) -> Expr {
    Expr::make(cls, Data::None, args)
}

/// `multigamma(x, p)`.
fn multigamma(x: &Expr, p: &Expr) -> Expr {
    if p.is_positive() == Some(false) || p.is_integer() == Some(false) {
        raise(
            ErrorKind::ValueError,
            "Order parameter p must be positive integer.",
        );
    }
    let k = symbol::dummy(Some("k"), &[]);
    let one = s::one();
    // pi**(p*(p - 1)/4)*Product(gamma(x + (1 - k)/2), (k, 1, p))
    let power = ops::pow(&s::pi(), &(p * &(p - &one) * Expr::rational(1, 4)));
    let term = functions::call(C::Gamma, vec![x + &((&one - &k) * Expr::rational(1, 2))]);
    let limits = crate::containers::tuple(vec![k, one, p.clone()]);
    let product = concrete::with_limits(C::Product, &term, &[limits]);
    match super::dispatch::method(&expr(power * product), "doit", vec![], vec![]) {
        Obj::Expr(e) => e,
        _ => not_ported("doit of a Product"),
    }
}

/// The classes whose constructor only looks at its arguments.
fn checked(target: &str, args: &mut Args) -> Option<Expr> {
    let cls = crate::testing::class_by_path(target)?;
    let sympified = |o: Option<Obj>| sympify_strict(&o.expect("required"));
    Some(match cls {
        C::RandomDomain => {
            args.no_more_keywords();
            let mut v = std::mem::take(&mut args.pos).into_iter();
            let Some(symbols) = v.next() else {
                raise(
                    ErrorKind::TypeError,
                    "missing 1 required argument: 'symbols'",
                )
            };
            let symbols = super::dispatch::iterate(&symbols);
            let symbols = crate::sets::finite_set(symbols.iter().map(sympify_strict).collect());
            let rest = v.map(|o| node_arg(&o));
            node(cls, std::iter::once(symbols).chain(rest).collect())
        }
        // (RandomDomain.__new__)
        C::ContinuousDomain | C::FiniteDomain => {
            let [symbols, set] = args.bind(["symbols", "set"], 1);
            let symbols = super::dispatch::iterate(&symbols.expect("required"));
            let symbols = crate::sets::finite_set(symbols.iter().map(sympify_strict).collect());
            let rest = set.map(|o| node_arg(&o));
            node(cls, std::iter::once(symbols).chain(rest).collect())
        }
        C::SingleDomain => {
            let [symbol, set] = args.bind(["symbol", "set"], 2);
            let [symbol, set] = [symbol, set].map(|o| node_arg(&o.expect("required")));
            if !symbol.is_Symbol() {
                raise(ErrorKind::AssertionError, "");
            }
            node(cls, vec![symbol, set])
        }
        C::ConditionalDomain => {
            let [domain, condition] = args.bind(["fulldomain", "condition"], 2);
            let [domain, condition] = [domain, condition].map(|o| node_arg(&o.expect("required")));
            crate::stats::rv::conditional_domain(cls, &domain, &condition)
        }
        C::StochasticProcess
        | C::DiscreteTimeStochasticProcess
        | C::ContinuousTimeStochasticProcess
        | C::MarkovProcess
        | C::CountingProcess => {
            let [sym, states] = args.bind(["sym", "state_space"], 1);
            let sym = stochastic::symbol_converter(&sym.expect("required"));
            let states = states.map_or_else(crate::sets::reals, |s| stochastic::set_converter(&s));
            node(cls, vec![sym, states])
        }
        C::RandomMatrixEnsembleModel => {
            let [sym, dim] = args.bind(["sym", "dim"], 2);
            let sym = stochastic::symbol_converter(&sym.expect("required"));
            let dim = sympified(dim);
            if dim.is_integer() == Some(false) {
                raise(
                    ErrorKind::ValueError,
                    format!(
                        "Dimension of the random matrices must be integers, received {dim} instead."
                    ),
                );
            }
            node(cls, vec![sym, dim])
        }
        C::MatrixDistribution => {
            args.no_more_keywords();
            let arg = |o: &Obj| match o {
                Obj::List(_) => not_ported("a MatrixDistribution of a list"),
                o => sympify_strict(o),
            };
            node(cls, args.pos.iter().map(arg).collect())
        }
        C::MatrixDomain => {
            let [symbol, set] = args.bind(["symbol", "set"], 2);
            let symbol = match symbol {
                Some(Obj::Str(_)) => not_ported("a MatrixDomain of a name"),
                s => sympified(s),
            };
            node(cls, vec![symbol, sympified(set)])
        }
        C::SingleFiniteDomain if matches!(args.pos.get(1), Some(Obj::Set(_) | Obj::List(_))) => {
            let [symbol, set] = args.bind(["symbol", "set"], 2);
            let items = super::dispatch::iterate(&set.expect("required"));
            let set = crate::sets::finite_set(items.iter().map(sympify_strict).collect());
            node(cls, vec![sympified(symbol), set])
        }
        C::MediumPP => {
            let v = args.bind(["name", "permittivity", "permeability"], 3);
            node(cls, v.map(|o| node_arg(&o.expect("required"))).to_vec())
        }
        C::MediumN => {
            let v = args.bind(["name", "n"], 2);
            node(cls, v.map(|o| node_arg(&o.expect("required"))).to_vec())
        }
        C::CompanionMatrix => {
            let [poly] = args.bind(["poly"], 1);
            let e = sympified(poly);
            let bad = |what: &str| -> ! {
                raise(ErrorKind::ValueError, format!("{e} must {what}"));
            };
            let Some(p) = crate::polys::Poly::of(&e) else {
                bad("be a Poly instance.")
            };
            if !p.rep.is_monic() {
                bad("be a monic polynomial.");
            }
            if !p.is_univariate() {
                bad("be a univariate polynomial.");
            }
            if p.rep.is_ground() {
                bad("have degree not less than 1.");
            }
            node(cls, vec![e])
        }
        C::PermutationMatrix => {
            let [perm] = args.bind(["perm"], 1);
            let e = sympified(perm);
            if e.permutation().is_none() {
                raise(
                    ErrorKind::ValueError,
                    format!("{e} must be a SymPy Permutation instance."),
                );
            }
            node(cls, vec![e])
        }
        C::MatrixPermute => {
            let [mat, perm, axis] = args.bind(["mat", "perm", "axis"], 2);
            let axis = axis.map_or_else(s::zero, |a| sympify_strict(&a));
            crate::matrices::expressions::permutation::permute(
                &sympified(mat),
                &sympified(perm),
                &axis,
            )
        }
        C::TensorSymbol => {
            args.no_more_keywords();
            node(cls, args.pos.iter().map(node_arg).collect())
        }
        _ => return None,
    })
}

/// An argument that the class takes as it is.
fn node_arg(o: &Obj) -> Expr {
    match o {
        Obj::Expr(e) => e.clone(),
        _ => not_ported("a SymPy object of Python objects"),
    }
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    if let Some((path, min_length, fixed_size)) = WILDS.iter().find(|w| w.0 == target) {
        let [name, optional] = args.bind(["variable_name", "optional"], 0);
        let Some(name @ Obj::Str(_)) = name else {
            raise(ErrorKind::TypeError, "name should be a string")
        };
        let optional = match optional {
            None | Some(Obj::None) => Obj::None,
            Some(o) => expr(sympify_strict(&o)),
        };
        let commutative = Obj::tuple(vec![Obj::str("commutative"), Obj::Bool(true)]);
        return Ok(Obj::Inst(Instance::new(
            path,
            Obj::tuple(vec![]),
            vec![
                ("name", name.clone()),
                ("_assumptions_orig", dict(vec![])),
                ("_assumptions0", Obj::tuple(vec![commutative])),
                ("min_count", int(*min_length)),
                ("fixed_size", Obj::Bool(*fixed_size)),
                ("variable_name", name),
                ("optional", optional),
            ],
        )));
    }
    let path = |c: C| INFO[c as usize].path;
    if target == path(C::Multigamma) {
        let evaluate = args.take("evaluate").is_none_or(|v| v.truthy());
        args.no_more_keywords();
        let v = args.sympify_strict();
        let [x, p] = v.as_slice() else {
            raise(ErrorKind::TypeError, "multigamma takes exactly 2 arguments")
        };
        return Ok(expr(if evaluate {
            multigamma(x, p)
        } else {
            node(C::Multigamma, v)
        }));
    }
    if target == path(C::AtomicExpr) || target == path(C::NumberSymbol) {
        args.bind::<0>([], 0);
        let cls = if target == path(C::AtomicExpr) {
            C::AtomicExpr
        } else {
            C::NumberSymbol
        };
        return Ok(expr(node(cls, vec![])));
    }
    if let Some(e) = checked(target, &mut args) {
        return Ok(expr(e));
    }
    let Some(cls) = BARE.into_iter().find(|c| path(*c) == target) else {
        return Err(args);
    };
    if args.kw.iter().any(|(k, _)| k != "evaluate") {
        not_ported(format!("{target} with options"));
    }
    // Application.__new__ sympifies its arguments, a Function strictly
    let v = match cls {
        C::Application | C::BooleanFunction => args.pos.iter().map(sympify_expr).collect(),
        _ => args.sympify_strict(),
    };
    if v.iter().any(|a: &Expr| a.has_cls(C::Float)) {
        // (Function.__new__ evaluates it)
        not_ported(format!("{target} of a Float"));
    }
    if matches!(cls, C::MultiFactorial | C::Carmichael) && v.len() != 1 {
        not_ported(format!("{target} of {} arguments", v.len()));
    }
    Ok(expr(node(cls, v)))
}

pub(super) fn attribute(o: &Obj, name: &str) -> Option<Obj> {
    if let Obj::Expr(e) = o
        && e.info().area
    {
        let own = BARE.contains(&e.cls())
            || matches!(
                e.cls(),
                C::AtomicExpr | C::NumberSymbol | C::Multigamma | C::GFunction
            );
        let of_basic = |name| {
            super::super::members::owner(e.info().path, name) == Some("sympy.core.basic.Basic")
        };
        // (`Application.func` is `self.__class__` too)
        let of_application = super::super::members::owner(e.info().path, name)
            == Some("sympy.core.function.Application");
        return match name {
            "func" if !e.is_a(Tag::AppliedUndef) && (of_basic(name) || of_application) => {
                Some(super::dispatch::object(e.info().path, true))
            }
            "args" if own => Some(Obj::tuple(e.args().iter().cloned().map(expr).collect())),
            "func" if own => Some(super::dispatch::object(e.info().path, true)),
            // multigamma._eval_is_real
            "is_real" if e.is_cls(C::Multigamma) => {
                let y = Expr::integer(2) * e.arg(0);
                let top = e.arg(1) - &s::one();
                Some(
                    if crate::evalf::as_int_nonstrict(&y) && crate::exprtools::py_le(&y, &top) {
                        Obj::Bool(false)
                    } else if crate::exprtools::py_gt(&y, &top)
                        || y.is(Fact::Noninteger) == Some(true)
                    {
                        Obj::Bool(true)
                    } else {
                        Obj::None
                    },
                )
            }
            _ => None,
        };
    }
    let Obj::Inst(i) = o else { return None };
    // (a class of Python code may define both)
    if !is_basic(i) || matches!(i.class, ObjClass::Python(_)) {
        return None;
    }
    match name {
        // (its data and its shape, as Tuples)
        "args" if i.is(objects::NDARRAY) => match i.base() {
            Obj::Tuple(v) => {
                let part = |o: &Obj| match o {
                    Obj::Tuple(t) => expr(crate::containers::tuple(
                        t.iter().map(sympify_expr).collect(),
                    )),
                    o => o.clone(),
                };
                Some(Obj::tuple(v.iter().map(part).collect()))
            }
            _ => None,
        },
        "args" => match i.base() {
            v @ Obj::Tuple(_) => Some(v),
            v if is_none(&v) => Some(Obj::tuple(vec![])),
            _ => None,
        },
        "func" => Some(i.class()),
        _ => None,
    }
}

/// `Basic.__eq__` of arrays.
pub(super) fn eq(a: &Obj, b: &Obj) -> Option<bool> {
    match (a, b) {
        (Obj::Inst(x), Obj::Inst(y)) if x.is(objects::NDARRAY) && y.is(objects::NDARRAY) => {
            Some(super::super::eval::py_eq(&x.base(), &y.base()))
        }
        // (G_Function._hashable_content: its lists of parameters)
        (Obj::Expr(x), Obj::Expr(y)) if x.is_cls(C::GFunction) && y.is_cls(C::GFunction) => {
            Some(x == y)
        }
        _ => None,
    }
}
