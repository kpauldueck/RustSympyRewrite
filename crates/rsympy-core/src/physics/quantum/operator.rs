//! `sympy.physics.quantum.operator`: operators.

use super::{
    Module, Printer, args_cnc, call, construct, dispatch_method, expr, is, is_bra,
    is_ket, not_implemented, option, print, qexpr,
};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{HintValue, Hints};
use crate::generated::ClassId as C;
use crate::kind::Kind;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, type_error};
use crate::physics::quantum::dagger::dagger;

pub(super) static MODULE: Module = Module {
    name: "operator",
    method,
    class_method,
    print: printing,
    ..Module::NONE
};

/// `integrate(f, limit)`.
pub(crate) fn integrate(f: &Expr, limit: &Expr) -> Expr {
    expr(super::call_path(
        "sympy.integrals.integrals.integrate",
        false,
        vec![Obj::Expr(f.clone()), Obj::Expr(limit.clone())],
    ))
}

fn is_unitary(e: &Expr) -> bool {
    is(e, "operator.UnitaryOperator")
}

fn is_infinite_n(e: &Expr) -> bool {
    e.arg(0).is_cls(C::Infinity) || e.arg(0).is_cls(C::Zero)
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let me = || Obj::Expr(e.clone());
    let args = e.args();
    Some(match (class, name) {
        ("Operator", "kind") => Kind::Operator.to_obj(),
        ("Operator", "_eval_commutator" | "_eval_anticommutator" | "_apply_operator") => {
            dispatch_method(e, name, &a.pos[0], &a.kw)
        }
        ("Operator", "_apply_from_right_to") => Obj::None,
        ("Operator", "matrix_element") => not_implemented("matrix_elements is not defined"),
        ("Operator", "inverse" | "inv") => call(e, "_eval_inverse", vec![], &vec![]),
        ("Operator", "_eval_inverse") => Obj::Expr(inverse(e)),
        ("HermitianOperator", "_eval_inverse") => {
            Obj::Expr(if is_unitary(e) { e.clone() } else { inverse(e) })
        }
        ("HermitianOperator", "_eval_power") => {
            let exp = expr(a.pos[0].clone());
            if is_unitary(e) {
                if exp.is_even() == Some(true) {
                    return Some(Obj::Expr(s::one()));
                } else if exp.is_odd() == Some(true) {
                    return Some(me());
                }
            }
            Obj::None // Expr._eval_power
        }
        ("UnitaryOperator", "_eval_adjoint") => call(e, "_eval_inverse", vec![], &vec![]),

        // N, the argument as it was given, is only on the object that
        // __init__ ran for; a number may be an int or an Integer
        ("IdentityOperator", "dimension") => {
            if is_infinite_n(e) {
                Obj::Expr(s::infinity())
            } else if args[0].is_Number() {
                not_ported("IdentityOperator.N: the number as it was given")
            } else {
                Obj::Expr(args[0].clone())
            }
        }
        ("IdentityOperator", "_eval_commutator") => Obj::Expr(s::zero()),
        ("IdentityOperator", "_eval_anticommutator") => {
            Obj::Expr(ops::mul(&Expr::integer(2), &expr(a.pos[0].clone())))
        }
        ("IdentityOperator", "_eval_inverse" | "_eval_adjoint" | "_eval_power") => me(),
        ("IdentityOperator", "_apply_operator" | "_apply_from_right_to") => a.pos[0].clone(),
        ("IdentityOperator", "_represent_default_basis") => {
            if is_infinite_n(e) {
                not_implemented(
                    "Cannot represent infinite dimensional identity operator as a matrix",
                );
            }
            let format = super::format_of(&a.kw);
            if format != "sympy" {
                not_implemented(format!(
                    "Representation in format {format} not implemented."
                ));
            }
            super::call_path(
                "sympy.matrices.dense.eye",
                false,
                vec![Obj::Expr(args[0].clone())],
            )
        }

        ("OuterProduct", "ket") => Obj::Expr(args[0].clone()),
        ("OuterProduct", "bra") => Obj::Expr(args[1].clone()),
        ("OuterProduct", "_eval_adjoint") => Obj::Expr(construct(
            C::OuterProduct,
            &[dagger(&args[1]), dagger(&args[0])],
        )),
        ("OuterProduct", "_represent") => {
            let k = call(&args[0], "_represent", vec![], &a.kw);
            let b = call(&args[1], "_represent", vec![], &a.kw);
            super::obj_mul(&k, &b)
        }
        ("OuterProduct", "_eval_trace") => call(
            &args[0],
            "_eval_trace",
            vec![Obj::Expr(args[1].clone())],
            &a.kw,
        ),

        ("DifferentialOperator", "variables") => {
            Obj::tuple(super::objs(args[args.len() - 1].args()))
        }
        ("DifferentialOperator", "function") => Obj::Expr(args[args.len() - 1].clone()),
        ("DifferentialOperator", "expr") => Obj::Expr(args[0].clone()),
        ("DifferentialOperator", "free_symbols") => {
            crate::parsing::eval::getattr(&Obj::Expr(args[0].clone()), "free_symbols")
        }
        ("DifferentialOperator", "_apply_operator_Wavefunction") => {
            let func = expr(a.pos[0].clone());
            let f = &args[args.len() - 1];
            let value = expr(call(&func, "__call__", super::objs(f.args()), &vec![]));
            let new = args[0].subs(f, &value).doit(&Hints::default());
            Obj::Expr(super::state::wavefunction(new, &func.args()[1..]))
        }
        ("DifferentialOperator", "_eval_derivative") => {
            let symbol = expr(a.pos[0].clone());
            let new = crate::derivative::derivative(&args[0], &[symbol]);
            Obj::Expr(construct(
                C::DifferentialOperator,
                &[new, args[args.len() - 1].clone()],
            ))
        }
        _ => return None,
    })
}

/// `Operator._eval_inverse(e)`.
pub(crate) fn inverse(e: &Expr) -> Expr {
    ops::pow(e, &s::negative_one())
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    Some(match (class, name) {
        ("Operator", "default_args") => Obj::tuple(vec![Obj::str("O")]),
        ("IdentityOperator", "default_args") => Obj::tuple(vec![Obj::Expr(s::infinity())]),
        ("OuterProduct", "__new__") => Obj::Expr(outer(&a.pos)),
        _ => {
            let _ = cls;
            return None;
        }
    })
}

/// What `IdentityOperator.__init__` does besides setting `N`.
pub(super) fn init_identity(a: &Args) {
    crate::ctx::warn_deprecated();
    if a.pos.len() > 1 {
        raise(ErrorKind::ValueError, "0 or 1 parameters expected");
    }
}

/// `OuterProduct(*args)`.
fn outer(pos: &[Obj]) -> Expr {
    if pos.len() != 2 {
        raise(
            ErrorKind::ValueError,
            format!("2 parameters expected, got {}", pos.len()),
        );
    }
    let expand = |o: &Obj| crate::parsing::eval::sympify_expr(o).expand(true, &Hints::default());
    outer_product(&expand(&pos[0]), &expand(&pos[1]))
}

/// `OuterProduct` of expanded args.
fn outer_product(ket: &Expr, bra: &Expr) -> Expr {
    if (is_ket(ket) || ket.is_Mul()) && (is_bra(bra) || bra.is_Mul()) {
        let (ket_c, kets) = args_cnc(ket);
        let (bra_c, bras) = args_cnc(bra);
        let [k] = kets.as_slice() else {
            type_error("KetBase subclass expected")
        };
        if !is_ket(k) {
            type_error(format!("KetBase subclass expected, got: {k}"));
        }
        let [b] = bras.as_slice() else {
            type_error("BraBase subclass expected")
        };
        if !is_bra(b) {
            type_error(format!("BraBase subclass expected, got: {b}"));
        }
        let of_ket = super::state::dual_class(k);
        if !crate::parsing::eval::py_eq(&of_ket, &super::class_of(b)) {
            type_error(format!(
                "ket and bra are not dual classes: {:?}, {:?}",
                super::class_of(k),
                super::class_of(b)
            ));
        }
        let v = vec![k.clone(), b.clone()];
        let obj = qexpr::new_rawargs(C::OuterProduct, &qexpr::hilbert_space(k), v);
        let c = ket_c.into_iter().chain(bra_c).collect();
        return ops::mul(&crate::mul::mul(c), &obj);
    }
    // (the terms are expanded: `OuterProduct` expands them again)
    let again = |k: &Expr, b: &Expr| construct(C::OuterProduct, &[k.clone(), b.clone()]);
    let terms = match (ket.is_Add(), bra.is_Add()) {
        (true, true) => ket
            .args()
            .iter()
            .flat_map(|k| bra.args().iter().map(move |b| (k, b)))
            .map(|(k, b)| again(k, b))
            .collect(),
        (true, false) => ket.args().iter().map(|k| again(k, bra)).collect(),
        (false, true) => bra.args().iter().map(|b| again(ket, b)).collect(),
        _ => type_error(format!(
            "Expected ket and bra expression, got: {ket}, {bra}"
        )),
    };
    crate::add::add(terms)
}

fn printing(class: &str, name: &str, e: &Expr, p: &Printer) -> Option<String> {
    let one = || qexpr::label(e).len() == 1;
    Some(match (class, name) {
        ("Operator", "_print_operator_name" | "_print_operator_name_latex") => {
            e.class_name().to_string()
        }
        ("Operator", "_print_contents") => {
            let label = print(e, "_print_label", p);
            if one() {
                label
            } else {
                format!("{}({label})", print(e, "_print_operator_name", p))
            }
        }
        ("Operator", "_print_contents_latex") => {
            let label = print(e, "_print_label_latex", p);
            if one() {
                label
            } else {
                let name = print(e, "_print_operator_name_latex", p);
                format!(r"{name}\left({label}\right)")
            }
        }
        ("IdentityOperator", "_print_contents") => "I".into(),
        ("IdentityOperator", "_print_contents_latex") => r"{\mathcal{I}}".into(),
        ("OuterProduct", "_sympystr" | "_latex") => p.print(e.arg(0)) + &p.print(e.arg(1)),
        ("OuterProduct", "_sympyrepr") => format!(
            "{}({},{})",
            e.class_name(),
            p.print(e.arg(0)),
            p.print(e.arg(1))
        ),
        ("DifferentialOperator", "_print") => format!(
            "{}({})",
            print(e, "_print_operator_name", p),
            print(e, "_print_label", p)
        ),
        _ => return None,
    })
}

/// `e.expand(<hint>=True)`.
pub(crate) fn expand_with(e: &Expr, hint: &str) -> Expr {
    e.expand(true, &Hints(vec![(hint.into(), HintValue::Bool(true))]))
}

/// `options.get(name)` as a flag.
pub(crate) fn flag(options: &super::Options, name: &str) -> bool {
    option(options, name).is_some_and(Obj::truthy)
}
