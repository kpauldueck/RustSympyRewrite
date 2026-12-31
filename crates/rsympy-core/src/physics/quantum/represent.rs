//! `sympy.physics.quantum.represent`: states and operators as matrices or
//! functions in a basis.

use super::innerproduct::inner;
use super::operatorset::{operators_to_state, state_to_operators};
use super::qapply::qapply;
use super::state::dual;
use super::{
    Module, Options, args, call, class_id, construct_with, expr, is, is_bra, is_ket, is_matrix,
    is_operator, is_qexpr, is_subclass, items, not_implemented, option, or_not_implemented,
    pop_option, qexpr, set_option,
};
use crate::error::{ErrorKind, catch, not_ported, reraise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::ast::Kind as Op;
use crate::parsing::eval::{Args, binop, getattr, index, type_error};

pub(super) static MODULE: Module = Module {
    name: "represent",
    function,
    ..Module::NONE
};

fn function(name: &str, a: &Args) -> Option<Obj> {
    let first = || match a.pos.first() {
        Some(o) => o.clone(),
        None => type_error(format!("{name}() missing 1 required positional argument")),
    };
    Some(match name {
        "represent" => represent(&first(), &a.kw),
        "rep_innerproduct" => rep_innerproduct(&first(), &a.kw),
        "rep_expectation" => rep_expectation(&first(), &a.kw),
        "integrate_result" => integrate_result(&expr(first()), a.pos[1].clone(), &a.kw),
        "get_basis" => get_basis(&first(), &a.kw),
        "enumerate_states" => {
            let state = first();
            match &a.pos[1..] {
                [list] => enumerate_states(&state, list, None, &a.kw),
                [start, num] => enumerate_states(&state, start, Some(num), &a.kw),
                _ => not_implemented("Wrong number of arguments!"),
            }
        }
        _ => return None,
    })
}

fn is_state(o: &Obj) -> bool {
    matches!(o, Obj::Expr(e) if is(e, "state.StateBase"))
}

fn count(options: &Options, name: &str) -> i64 {
    option(options, name)
        .and_then(index)
        .and_then(|i| i.as_i64())
        .unwrap_or_else(|| not_ported(format!("the option {name}")))
}

/// `represent(expr, **options)`.
pub(crate) fn represent(o: &Obj, options: &Options) -> Obj {
    let format = super::format_of(options);
    if format != "sympy" {
        let a = args(vec![o.clone()], options);
        return super::packages("represent", "represent", &a)
            .unwrap_or_else(|| not_ported(format!("the format {format}")));
    }
    let mut options = options.clone();
    let Obj::Expr(e) = o else {
        return o.clone();
    };
    let again = |e: &Expr, options: &Options| represent(&Obj::Expr(e.clone()), options);
    let outer = is(e, "operator.OuterProduct");
    if is_qexpr(e) && !outer {
        set_option(&mut options, "replace_none", Obj::Bool(false));
        let basis = get_basis(o, &options);
        if !matches!(basis, Obj::None) {
            set_option(&mut options, "basis", basis);
        }
        return match catch(|| call(e, "_represent", vec![], &options)) {
            Ok(v) => v,
            Err(error) if error.kind.is_subclass_of(ErrorKind::NotImplementedError) => {
                // If no _represent_FOO method exists, map to the appropriate
                // basis state and try the other methods of representation
                set_option(&mut options, "replace_none", Obj::Bool(true));
                let v = if is_ket(e) || is_bra(e) {
                    or_not_implemented(|| rep_innerproduct(o, &options))
                } else if is_operator(e) {
                    or_not_implemented(|| rep_expectation(o, &options))
                } else {
                    None
                };
                v.unwrap_or_else(|| reraise(error))
            }
            Err(error) => reraise(error),
        };
    }
    if e.is_Add() {
        return e
            .args()
            .iter()
            .map(|x| again(x, &options))
            .reduce(|x, y| binop(Op::Add, &x, &y))
            .expect("an Add has args");
    }
    if e.is_Pow() {
        let (base, exp) = e.as_base_exp();
        return binop(Op::Pow, &again(&base, &options), &Obj::Expr(exp));
    }
    if is(e, "tensorproduct.TensorProduct") {
        let v = e.args().iter().map(|x| again(x, &options)).collect();
        return construct_with(C::QuantumTensorProduct, &args(v, &vec![]));
    }
    if e.is_cls(C::Dagger) {
        return super::dagger::dagger_obj(&again(e.arg(0), &options));
    }
    if let C::Commutator | C::AntiCommutator = e.cls() {
        let (a, b) = (e.arg(0).clone(), e.arg(1).clone());
        let (ab, ba) = (mul(vec![a.clone(), b.clone()]), mul(vec![b, a]));
        return again(
            &if e.is_cls(C::Commutator) {
                ops::sub(&ab, &ba)
            } else {
                ops::add(&ab, &ba)
            },
            &options,
        );
    }
    if !(e.is_Mul() || outer || e.is_cls(C::InnerProduct)) {
        return o.clone();
    }

    let index = option(&options, "index").map_or(0, |_| count(&options, "index")) + 1;
    let set_index =
        |options: &mut Options, i: i64| set_option(options, "index", Obj::Int(i.into()));
    set_index(&mut options, index);
    if option(&options, "unities").is_none() {
        // (one list, that the calls below append to as well)
        set_option(&mut options, "unities", Obj::list(vec![]));
    }
    let unity = |options: &Options| match option(options, "unities") {
        Some(Obj::List(v)) => v
            .borrow_mut()
            .push(Obj::Int(count(options, "index").into())),
        _ => not_ported("unities that are no list"),
    };
    let (last, rest) = e.args().split_last().expect("not empty");
    let mut result = again(last, &options);
    let mut last_arg = last;
    for arg in rest.iter().rev() {
        let next_index = count(&options, "index") + 1;
        if is_operator(last_arg) {
            set_index(&mut options, next_index);
            unity(&options);
        } else if is_bra(last_arg) && is_ket(arg) {
            set_index(&mut options, next_index);
        } else if is_ket(last_arg) && (is_operator(arg) || is_bra(arg)) {
            unity(&options);
        }
        let next = again(arg, &options);
        result = super::obj_mul(&next, &result);
        last_arg = arg;
    }
    // All three matrix formats create 1 by 1 matrices when inner products of
    // vectors are taken. In these cases, we simply return a scalar.
    integrate_result(e, flatten_scalar(result), &options)
}

/// `flatten_scalar(e)` of `matrixutils`.
fn flatten_scalar(o: Obj) -> Obj {
    if is_matrix(&o) {
        let one = Obj::Int(1.into());
        let shape = Obj::tuple(vec![one.clone(), one]);
        if crate::parsing::eval::py_eq(&getattr(&o, "shape"), &shape) {
            return crate::parsing::eval::subscript(&o, &Obj::Int(0.into()));
        }
    }
    o
}

/// `rep_innerproduct(expr, **options)`.
fn rep_innerproduct(o: &Obj, options: &Options) -> Obj {
    let e = match o {
        Obj::Expr(e) if is_ket(e) || is_bra(e) => e,
        _ => type_error("expr passed is not a Bra or Ket"),
    };
    let basis = get_basis(o, options);
    if !is_state(&basis) {
        not_implemented("Can't form this representation!");
    }
    let kets = basis_kets(&basis, options);
    // Once we have the basis kets, we take the one that is not expr
    let (bra, ket) = if is_bra(e) {
        let k = if dual(&kets(0)) == *e {
            kets(1)
        } else {
            kets(0)
        };
        (e.clone(), k)
    } else {
        let k = if kets(0) == *e { kets(1) } else { kets(0) };
        (dual(&k), e.clone())
    };
    let result = super::doit(&inner(&bra, &ket), &vec![]);
    let format = Obj::str(&super::format_of(options));
    call(
        e,
        "_format_represent",
        vec![Obj::Expr(result), format],
        &vec![],
    )
}

/// `enumerate_states(basis, options['index'], 2)`, by index: an
/// `IndexError` if there are none.
fn basis_kets(basis: &Obj, options: &Options) -> impl Fn(usize) -> Expr + use<> {
    let start = option(options, "index")
        .cloned()
        .unwrap_or(Obj::Int(1.into()));
    let kets = items(&enumerate_states(
        basis,
        &start,
        Some(&Obj::Int(2.into())),
        &vec![],
    ));
    move |i| match kets.get(i) {
        Some(k) => expr(k.clone()),
        None => crate::error::raise(ErrorKind::IndexError, "list index out of range"),
    }
}

/// `rep_expectation(expr, **options)`.
fn rep_expectation(o: &Obj, options: &Options) -> Obj {
    let e = match o {
        Obj::Expr(e) if is_operator(e) => e,
        _ => type_error("The passed expression is not an operator"),
    };
    let basis = get_basis(o, options);
    if !is_state(&basis) {
        not_implemented("Could not get basis kets for this operator");
    }
    let kets = basis_kets(&basis, options);
    let bra = dual(&kets(1));
    let of = ops::mul(&ops::mul(&bra, e), &kets(0));
    Obj::Expr(qapply(&of, &vec![]))
}

/// `integrate_result(orig_expr, result, **options)`.
fn integrate_result(orig: &Expr, result: Obj, options: &Options) -> Obj {
    let Obj::Expr(value) = &result else {
        return result;
    };
    if !value.is_a(Tag::Expr) || is_matrix(&result) {
        return result;
    }
    let mut options = options.clone();
    set_option(&mut options, "replace_none", Obj::Bool(true));
    let of = match option(&options, "basis") {
        None => Some(orig.args().last().expect("not empty")),
        Some(b) if !is_state(b) => Some(orig),
        _ => None,
    };
    if let Some(of) = of {
        let basis = get_basis(&Obj::Expr(of.clone()), &options);
        set_option(&mut options, "basis", basis);
    }
    let basis = pop_option(&mut options, "basis").unwrap_or(Obj::None);
    if matches!(basis, Obj::None) {
        return result;
    }
    let unities = pop_option(&mut options, "unities").unwrap_or_else(|| Obj::list(vec![]));
    if items(&unities).is_empty() {
        return result;
    }
    let kets = items(&enumerate_states(&basis, &unities, None, &vec![]));
    let mut value = value.clone();
    for k in kets {
        let coord = qexpr::label(&expr(k))[0].clone();
        if value.free_symbols().contains(&coord) {
            let basis_op = expr(state_to_operators(&basis, &vec![]));
            let space = Obj::Expr(qexpr::hilbert_space(&basis_op));
            let interval = getattr(&space, "interval");
            let end = |name: &str| expr(getattr(&interval, name));
            let limit = vec![coord, end("start"), end("end")];
            value = super::operator::integrate(&value, &crate::construct::raw(C::Tuple, limit));
        }
    }
    Obj::Expr(value)
}

/// `get_basis(expr, basis=None, replace_none=True, **options)`.
fn get_basis(o: &Obj, options: &Options) -> Obj {
    let basis = option(options, "basis").cloned().unwrap_or(Obj::None);
    if matches!(basis, Obj::None) {
        if option(options, "replace_none").is_some_and(|v| !v.truthy()) {
            return Obj::None;
        }
        return match o {
            Obj::Expr(e) if is_ket(e) => make_default(super::class_of(e)),
            Obj::Expr(e) if is_bra(e) => make_default(super::state::dual_class(e)),
            Obj::Expr(e) if is_operator(e) => operators_to_state(o, &vec![]),
            _ => Obj::None,
        };
    }
    let operator = match &basis {
        Obj::Expr(e) if is_operator(e) => true,
        b if is_state(b) => return basis,
        b => match class_id(b) {
            Some(c) => is_subclass(c, "sympy.physics.quantum.operator.Operator"),
            None if b.is_type() => false,
            None => type_error("issubclass() arg 1 must be a class"),
        },
    };
    if operator {
        let state = operators_to_state(&basis, &vec![]);
        return match class_id(&state) {
            Some(_) => make_default(state),
            None => state,
        };
    }
    match class_id(&basis) {
        Some(c) if is_subclass(c, "sympy.physics.quantum.state.StateBase") => make_default(basis),
        _ => Obj::None,
    }
}

/// `_make_default(cls)`.
fn make_default(cls: Obj) -> Obj {
    match catch(|| crate::parsing::eval::call(&cls, vec![], vec![])) {
        Ok(v) => v,
        Err(e) if e.kind.is_subclass_of(ErrorKind::TypeError) => cls,
        Err(e) => reraise(e),
    }
}

/// `enumerate_states(state, index_list)` or `(state, start_index, num)`.
fn enumerate_states(state: &Obj, at: &Obj, num: Option<&Obj>, options: &Options) -> Obj {
    let e = match state {
        Obj::Expr(e) if is_state(state) => e,
        _ => type_error("First argument is not a state!"),
    };
    let mut options = options.clone();
    let num = match num {
        Some(n) => {
            set_option(&mut options, "start_index", at.clone());
            n.clone()
        }
        None => {
            set_option(&mut options, "index_list", at.clone());
            Obj::Int((items(at).len() as i64).into())
        }
    };
    or_not_implemented(|| call(e, "_enumerate_state", vec![num], &options))
        .unwrap_or_else(|| Obj::list(vec![]))
}
