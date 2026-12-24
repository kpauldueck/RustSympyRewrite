//! `sympy.physics.secondquant`: second quantization.
//!
//! - `operators`: `Dagger`, `AntiSymmetricTensor` and the creation and
//!   annihilation operators;
//! - `states`: the Fock states, `InnerProduct` and the bosonic bases;
//! - `wick`: `Commutator`, `NO`, `contraction`, `wicks`, `evaluate_deltas`;
//! - `dummies`: `substitute_dummies` and `PermutationOperator`.
//!
//! Where SymPy orders two indices of the same name by `hash()`, its answer
//! differs from run to run. Here they keep one fixed order (see
//! [`operators::tie`]).

pub(crate) mod dummies;
pub(crate) mod operators;
pub(crate) mod states;
pub(crate) mod wick;

use std::rc::Rc;

use rsympy_num::Int;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::ClassId as C;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::areas::{self, Area};
use crate::parsing::ast::Kind;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_expr};
use crate::parsing::instance::{Inst, int};
use crate::parsing::protocol::ObjectArea;
use crate::printing::latex::LatexPrinter;

pub(crate) use states::set_class_attribute;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    binop,
    subscript,
    len,
    iterate,
    text,
    latex,
    ..Area::NONE
};

/// The classes that are not `Basic`: the bosonic bases.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.secondquant.",
    method: object_method,
    ..ObjectArea::NONE
};

/// Forgets what SymPy keeps between calls.
pub(crate) fn reset() {
    states::reset();
    wick::reset();
}

fn is_mine(e: &Expr) -> bool {
    e.info().path.starts_with("sympy.physics.secondquant.")
}

/// `str(e)`, with the class's own `__str__`.
pub(crate) fn py_str(e: &Expr) -> String {
    areas::text(e, "__str__").unwrap_or_else(|| e.to_string())
}

/// `repr(e)`, with the class's own `__repr__`.
pub(crate) fn py_repr(e: &Expr) -> String {
    areas::text(e, "__repr__").unwrap_or_else(|| e.to_string())
}

/// `bool(e)`: the states and `NO` have a `__len__`.
pub(crate) fn truthy(e: &Expr) -> bool {
    len_of(e).map_or_else(|| e.truthy(), |n| n > 0)
}

/// `'...' object has no attribute`
pub(crate) fn no_attribute(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    // ReprPrinter.emptyPrinter: str(basis)
    if target.ends_with("srepr")
        && let [Obj::Inst(i)] = args.pos.as_slice()
        && i.path().starts_with(OBJECTS.prefix)
    {
        return Ok(Obj::Inst(i.clone()).call_method("__repr__", vec![]));
    }
    let Some(name) = target.strip_prefix("sympy.physics.secondquant.") else {
        return Err(args);
    };
    let class = crate::testing::class_by_path(target);
    let required = |v: Option<Obj>| v.expect("required");
    let expr = |v: Option<Obj>| sympify_expr(&v.expect("required"));
    Ok(Obj::Expr(match name {
        "Dagger" => {
            let [arg] = args.bind(["arg"], 1);
            operators::dagger(&expr(arg))
        }
        "AntiSymmetricTensor" => {
            let [symbol, upper, lower] = args.bind(["symbol", "upper", "lower"], 3);
            let items = |v: Option<Obj>| dispatch::iterate(&required(v));
            operators::antisymmetric_tensor(&required(symbol), &items(upper), &items(lower))
        }
        // Expr.__new__
        "TensorSymbol" => {
            args.no_more_keywords();
            let items = args.pos.iter().map(|o| match o {
                Obj::Expr(e) => e.clone(),
                _ => not_ported("TensorSymbol of what is no expression"),
            });
            crate::construct::raw(C::TensorSymbol, items.collect())
        }
        "InnerProduct" => {
            let [bra, ket] = args.bind(["bra", "ket"], 2);
            states::inner_product(&required(bra), &required(ket))
        }
        "NO" => {
            let [arg] = args.bind(["arg"], 1);
            wick::no(&expr(arg))
        }
        "PermutationOperator" => {
            let [i, j] = args.bind(["i", "j"], 2);
            dummies::permutation_operator(expr(i), expr(j))
        }
        "contraction" => {
            let [a, b] = args.bind(["a", "b"], 2);
            wick::contraction(&expr(a), &expr(b))
        }
        "evaluate_deltas" => {
            let [e] = args.bind(["e"], 1);
            wick::evaluate_deltas(&expr(e))
        }
        "wicks" => {
            let on = |args: &mut Args, name| args.take(name).is_some_and(|v| v.truthy());
            let options = wick::Options {
                simplify_kronecker_deltas: on(&mut args, "simplify_kronecker_deltas"),
                expand: args.take("expand").is_none_or(|v| v.truthy()),
                simplify_dummies: on(&mut args, "simplify_dummies"),
                keep_only_fully_contracted: on(&mut args, "keep_only_fully_contracted"),
            };
            args.kw.clear(); // the others are not looked at
            let [e] = args.bind(["e"], 1);
            wick::wicks(&expr(e), options)
        }
        "substitute_dummies" => {
            let [e, new_indices, pretty] = args.bind(["expr", "new_indices", "pretty_indices"], 1);
            let new_indices = new_indices.is_some_and(|v| v.truthy());
            dummies::substitute_dummies_with(&expr(e), new_indices, pretty.as_ref())
        }
        "_get_ordered_dummies" => {
            let [mul, _verbose] = args.bind(["mul", "verbose"], 1);
            let found = dummies::get_ordered_dummies(&expr(mul), 0);
            return Ok(Obj::list(found.into_iter().map(Obj::Expr).collect()));
        }
        "simplify_index_permutations" => {
            let [e, operators] = args.bind(["expr", "permutation_operators"], 2);
            let operators = dispatch::iterate(&required(operators));
            let operators: Vec<Expr> = operators.iter().map(sympify_expr).collect();
            dummies::simplify_index_permutations(&expr(e), &operators)
        }
        "apply_operators" => {
            let [e] = args.bind(["e"], 1);
            states::apply_operators(&expr(e))
        }
        "matrix_rep" => {
            let [op, basis] = args.bind(["op", "basis"], 2);
            let (op, basis) = (expr(op), required(basis));
            let states: Vec<Expr> = match &basis {
                Obj::Inst(i) if i.path().starts_with(OBJECTS.prefix) => {
                    let states = dispatch::iterate(&i.attr("basis"));
                    states.iter().map(sympify_expr).collect()
                }
                _ => crate::error::not_ported("matrix_rep on something other than a basis"),
            };
            let entry = |a: &Expr, b: &Expr| {
                Obj::Expr(states::apply_operators(&(operators::dagger(a) * &op * b)))
            };
            let row = |a: &Expr| states.iter().map(|b| entry(a, b)).collect();
            return Ok(super::single::matrix(states.iter().map(row).collect()));
        }
        "_sort_anticommuting_fermions" if args.kw.is_empty() => {
            let [string1] = args.bind(["string1"], 1);
            let ops = dispatch::iterate(&required(string1));
            let ops: Vec<Expr> = ops.iter().map(sympify_expr).collect();
            let Some((ops, sign)) = operators::sort_fermions(&ops, wick::sort_key) else {
                raise(ErrorKind::ViolationOfPauliPrinciple, "")
            };
            let ops = ops.into_iter().map(Obj::Expr).collect();
            return Ok(Obj::tuple(vec![Obj::list(ops), int(sign)]));
        }
        _ => match class {
            Some(c) if operators::is_operator_class(c) => {
                let [k] = args.bind(["k"], 1);
                crate::construct::raw(c, vec![expr(k)])
            }
            Some(c) if states::is_fermion_class(c) => {
                let [occupations, level] = args.bind(["occupations", "fermi_level"], 1);
                states::fermion_state(c, items(&required(occupations)), level.unwrap_or(int(0)))
            }
            Some(c) if states::is_state_class(c) => {
                let [occupations] = args.bind(["occupations"], 1);
                states::fock_state(c, items(&required(occupations)))
            }
            _ => return Err(args),
        },
    }))
}

/// `list(map(sympify, occupations))`
fn items(occupations: &Obj) -> Vec<Expr> {
    dispatch::iterate(occupations)
        .iter()
        .map(sympify_expr)
        .collect()
}

fn hints_of(args: &mut Args) -> Hints {
    let value = |v: Obj| match v {
        Obj::Bool(b) => HintValue::Bool(b),
        Obj::None => HintValue::None,
        Obj::Int(i) => HintValue::Int(i),
        o => HintValue::Expr(sympify_expr(&o)),
    };
    let kw = std::mem::take(&mut args.kw);
    Hints(kw.into_iter().map(|(k, v)| (k, value(v))).collect())
}

/// `hints.get(name, default)` as a condition.
pub(crate) fn hint(hints: &Hints, name: &str, default: bool) -> bool {
    hints.get(name).map_or(default, |v| v.to_obj().truthy())
}

fn method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if let Obj::Entry(class) = obj
        && class.target == "sympy.physics.secondquant.Commutator"
        && name == "eval"
    {
        let [a, b] = args.bind(["a", "b"], 2);
        let [a, b] = [a, b].map(|v| sympify_expr(&v.expect("required")));
        return Ok(wick::commutator_eval(&a, &b).map_or(Obj::None, Obj::Expr));
    }
    if let Obj::Entry(class) = obj
        && name == "eval"
    {
        match &*class.target {
            "sympy.physics.secondquant.Dagger" => {
                let [arg] = args.bind(["arg"], 1);
                let arg = sympify_expr(&arg.expect("required"));
                return Ok(operators::dagger_eval(&arg).map_or(Obj::None, Obj::Expr));
            }
            "sympy.physics.secondquant.InnerProduct" => {
                let [bra, ket] = args.bind(["bra", "ket"], 2);
                let [bra, ket] = [bra, ket].map(|v| sympify_expr(&v.expect("required")));
                return Ok(Obj::Expr(states::inner_product_eval(&bra, &ket)));
            }
            _ => {}
        }
    }
    let Obj::Expr(e) = obj else { return Err(args) };
    if !is_mine(e) {
        return Err(args);
    }
    let one = |args: &mut Args, name| {
        let [v] = args.bind([name], 1);
        sympify_expr(&v.expect("required"))
    };
    let indices = |v: Vec<usize>| Obj::list(v.into_iter().map(|i| int(i as i64)).collect());
    Ok(Obj::Expr(match name {
        "_dagger_" => match operators::dagger_method(e) {
            Some(v) => v,
            None => return Err(args),
        },
        "apply_operator" => states::apply_operator(e, &one(&mut args, "state")),
        // (`_only_above_fermi` asks `i` itself)
        "up" | "down"
            if states::is_fermion_class(e.cls()) && matches!(args.pos[..], [Obj::Int(_)]) =>
        {
            raise(
                ErrorKind::AttributeError,
                "'int' object has no attribute 'is_number'",
            )
        }
        "up" if states::is_state_class(e.cls()) => states::up(e, &one(&mut args, "i")),
        "down" if states::is_state_class(e.cls()) => states::down(e, &one(&mut args, "i")),
        "doit" => {
            let hints = hints_of(&mut args);
            args.no_more_keywords();
            match e.cls() {
                C::SqCommutator => wick::commutator_doit(e, &hints),
                C::NO => wick::no_doit(e, &hints),
                _ => return Ok(Obj::Expr(e.doit(&hints))),
            }
        }
        "_remove_brackets" if e.is_cls(C::NO) => match wick::remove_brackets(e) {
            Some(v) => v,
            None => return Ok(Obj::None),
        },
        "iter_q_creators" if e.is_cls(C::NO) => return Ok(indices(wick::iter_q_creators(e))),
        "iter_q_annihilators" if e.is_cls(C::NO) => {
            return Ok(indices(wick::iter_q_annihilators(e)));
        }
        "get_subNO" if e.is_cls(C::NO) => {
            let i = to_int(&one(&mut args, "i")).as_i64();
            wick::get_sub_no(e, i.unwrap_or(i64::MAX - 1))
        }
        "get_permuted" if e.is_cls(C::PermutationOperator) => {
            dummies::get_permuted(e, &one(&mut args, "expr"))
        }
        _ => return Err(args),
    }))
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let Obj::Expr(e) = obj else { return None };
    if !is_mine(e) {
        return None;
    }
    let arg = |i: usize| Obj::Expr(e.arg(i).clone());
    Some(match (e.cls(), name) {
        (C::AntiSymmetricTensor, "symbol") => arg(0),
        (C::AntiSymmetricTensor, "upper") => arg(1),
        (C::AntiSymmetricTensor, "lower") => arg(2),
        (C::NO, "has_q_creators") => int(operators::q_creator(e.arg(0).arg(0))),
        (C::NO, "has_q_annihilators") => {
            let ops = e.arg(0).args();
            int(operators::q_annihilator(ops.last().expect("a Mul's args")))
        }
        (c, "state") if operators::is_operator_class(c) => arg(0),
        (c, "is_symbolic") if operators::is_operator_class(c) => {
            Obj::Bool(operators::is_symbolic(e))
        }
        (c, _) if operators::is_fermionic_class(c) => match name {
            "is_restricted" => int(operators::is_restricted(e)),
            "is_above_fermi" => Obj::Bool(operators::is_above_fermi(e)),
            "is_below_fermi" => Obj::Bool(operators::is_below_fermi(e)),
            "is_only_below_fermi" => Obj::Bool(operators::is_only_below_fermi(e)),
            "is_only_above_fermi" => Obj::Bool(operators::is_only_above_fermi(e)),
            _ if !matches!(c, C::AnnihilateFermion | C::CreateFermion) => return None,
            "is_q_creator" => int(operators::q_creator(e)),
            "is_q_annihilator" => int(operators::q_annihilator(e)),
            "is_only_q_creator" => Obj::Bool(operators::is_only_q_creator(e)),
            "is_only_q_annihilator" => Obj::Bool(operators::is_only_q_annihilator(e)),
            _ => return None,
        },
        _ => return None,
    })
}

/// `FockStateBra.__mul__`.
fn binop(op: Kind, a: &Obj, b: &Obj) -> Option<Obj> {
    let Obj::Expr(bra) = a else { return None };
    if op != Kind::Mult || !states::is_bra(bra) {
        return None;
    }
    match b {
        Obj::Expr(_) | Obj::Int(_) | Obj::Bool(_) | Obj::Float(_) => {
            Some(Obj::Expr(mul(bra, &sympify_expr(b))))
        }
        _ => None,
    }
}

/// `a*b`, where a bra times a ket is their inner product.
pub(crate) fn mul(a: &Expr, b: &Expr) -> Expr {
    if states::is_bra(a) && states::is_ket(b) {
        return states::inner_product_eval(a, b);
    }
    ops::mul(a, b)
}

fn len_of(e: &Expr) -> Option<usize> {
    match e.cls() {
        C::NO => Some(e.arg(0).args().len()),
        c if states::is_state_class(c) => Some(e.arg(0).args().len()),
        _ => None,
    }
}

fn len(obj: &Obj) -> Option<usize> {
    len_of(obj.as_expr()?)
}

/// `FockState.__getitem__` and `NO.__getitem__`.
fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    let e = obj.as_expr()?;
    len_of(e)?;
    if e.is_cls(C::NO) {
        let ops = e.arg(0).args().iter().cloned().map(Obj::Expr).collect();
        let ops = match index {
            Obj::Slice(_) => Obj::list(ops),
            _ => Obj::tuple(ops),
        };
        return Some(dispatch::subscript(&ops, index));
    }
    Some(Obj::Expr(states::occupation(e, &sympify_expr(index))))
}

/// `iter(obj)` through `__getitem__`.
fn iterate(obj: &Obj) -> Option<Vec<Obj>> {
    let e = obj.as_expr()?;
    len_of(e)?;
    Some(e.arg(0).args().iter().cloned().map(Obj::Expr).collect())
}

fn text(e: &Expr, name: &str) -> Option<String> {
    if !is_mine(e) {
        return None;
    }
    let is_repr = name == "__repr__";
    match e.cls() {
        c if operators::is_operator_class(c) => operators::text(e, is_repr),
        c if states::is_state_class(c) => Some(states::text(e, is_repr)),
        C::AntiSymmetricTensor if !is_repr => {
            let args: Vec<String> = e.args().iter().map(py_str).collect();
            Some(format!("{}({},{})", args[0], args[1], args[2]))
        }
        C::SqCommutator => {
            let (a, b) = (py_str(e.arg(0)), py_str(e.arg(1)));
            Some(if is_repr {
                format!("Commutator({a},{b})")
            } else {
                format!("[{a},{b}]")
            })
        }
        C::NO if is_repr => Some(format!("NO({})", py_str(e.arg(0)))),
        C::NO => Some(format!(":{}:", py_str(e.arg(0)))),
        _ => None,
    }
}

/// `e._latex(printer)`. None of them takes the exponent.
fn latex(p: &LatexPrinter, e: &Expr, exp: Option<&str>) -> Option<String> {
    if !is_mine(e) {
        return None;
    }
    let all = |v: &[Expr]| -> String { v.iter().map(|i| p.print(i)).collect() };
    let text = match e.cls() {
        C::AntiSymmetricTensor => format!(
            "{{{}^{{{}}}_{{{}}}}}",
            py_str(e.arg(0)),
            all(e.arg(1).args()),
            all(e.arg(2).args())
        ),
        C::SqCommutator => format!(r"\left[{},{}\right]", p.print(e.arg(0)), p.print(e.arg(1))),
        C::NO => format!(r"\left\{{{}\right\}}", p.print(e.arg(0))),
        C::PermutationOperator => format!("P({})", all(e.args())),
        c if operators::is_operator_class(c) => operators::latex(p, e)?,
        c if states::is_state_class(c) => states::latex(p, e),
        _ => return None,
    };
    if exp.is_some() {
        raise(
            ErrorKind::TypeError,
            "_latex() got an unexpected keyword argument 'exp'",
        );
    }
    Some(text)
}

/// The members of `VarBosonicBasis` and `FixedBosonicBasis`.
fn object_method(owner: &str, name: &str, obj: &Rc<Inst>, args: &mut Args) -> Option<Obj> {
    states::basis_method(owner.rsplit('.').next()?, name, obj, args)
}

/// `int(e)`.
pub(crate) fn to_int(e: &Expr) -> Int {
    let i = crate::parsing::eval::new_integer(&Obj::Expr(e.clone()));
    i.as_int().expect("an Integer").clone()
}
