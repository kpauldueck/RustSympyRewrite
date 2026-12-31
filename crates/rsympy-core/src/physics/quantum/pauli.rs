//! `sympy.physics.quantum.pauli`: the Pauli operators and their states.

use super::boson::kronecker;
use super::fermion::zero_or_one;
use super::{
    Module, args_cnc, class_obj, construct, expr, format_of, is, is_operator, matrix,
    not_implemented, qexpr,
};
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::{Args, sympify_expr, type_error};
use crate::printing::str::sstr;

pub(super) static MODULE: Module = Module {
    name: "pauli",
    method,
    class_method,
    print: printing,
    function: |name, a| match name {
        "qsimplify_pauli" => Some(Obj::Expr(simplify(&sympify_expr(&a.pos[0])))),
        "_qsimplify_pauli_product" => Some(Obj::Expr(product(
            &expr(a.pos[0].clone()),
            &expr(a.pos[1].clone()),
        ))),
        _ => None,
    },
};

fn i() -> Expr {
    s::imaginary_unit()
}

/// `cls(name)`.
fn sigma(cls: C, name: &Expr) -> Expr {
    construct(cls, std::slice::from_ref(name))
}

fn is_sigma(e: &Expr) -> bool {
    is(e, "pauli.SigmaOpBase")
}

fn times(n: i64, e: &Expr) -> Expr {
    ops::mul(&Expr::integer(n), e)
}

/// `n*I*e`
fn times_i(n: i64, e: &Expr) -> Expr {
    ops::mul(&times(n, &i()), e)
}

fn class_method(class: &str, name: &str, cls: C, a: &Args) -> Option<Obj> {
    Some(match (class, name) {
        ("SigmaOpBase", "default_args") => Obj::tuple(vec![Obj::Bool(false)]),
        ("SigmaZKet" | "SigmaZBra", "__new__") => {
            Obj::Expr(qexpr::new(cls, vec![zero_or_one(class, a)]))
        }
        (_, "__new__") => {
            if class == "SigmaX" || class == "SigmaOpBase" {
                a.no_more_keywords();
            }
            Obj::Expr(qexpr::new(cls, a.pos.clone()))
        }
        ("SigmaZKet", "dual_class") => class_obj(C::SigmaZBra),
        ("SigmaZBra", "dual_class") => class_obj(C::SigmaZKet),
        ("SigmaZKet", "_eval_hilbert_space") => {
            Obj::Expr(construct(C::ComplexSpace, &[Expr::integer(2)]))
        }
        _ => return None,
    })
}

/// The commutators that are 0 for different names: `[a, b]`.
fn commutator(class: &str, other: &str, name: &Expr, e: &Expr) -> Option<Expr> {
    let z = || sigma(C::SigmaZ, name);
    Some(match (class, other) {
        ("SigmaX", "SigmaY") => times_i(2, &z()),
        ("SigmaX", "SigmaZ") => times_i(-2, &sigma(C::SigmaY, name)),
        ("SigmaY", "SigmaZ") => times_i(2, &sigma(C::SigmaX, name)),
        ("SigmaY", "SigmaX") => times_i(-2, &z()),
        ("SigmaZ", "SigmaX") => times_i(2, &sigma(C::SigmaY, name)),
        ("SigmaZ", "SigmaY") => times_i(-2, &sigma(C::SigmaX, name)),
        ("SigmaMinus", "SigmaX") => ops::neg(&z()),
        ("SigmaMinus" | "SigmaPlus", "SigmaY") => ops::mul(&i(), &z()),
        ("SigmaPlus", "SigmaX") => z(),
        ("SigmaPlus", "SigmaZ") => times(-2, e),
        _ => return None,
    })
}

fn anticommutator(class: &str, other: &str) -> Option<Expr> {
    Some(match (class, other) {
        ("SigmaMinus" | "SigmaPlus", "SigmaX") => s::one(),
        ("SigmaMinus", "SigmaY") => ops::mul(&i(), &s::negative_one()),
        ("SigmaPlus", "SigmaY") => i(),
        ("SigmaMinus", "SigmaPlus") | ("SigmaPlus", "SigmaMinus") => s::one(),
        _ => s::zero(),
    })
}

/// `raise NotImplementedError` for a format other than `sympy`.
fn only_sympy(a: &Args) {
    let format = format_of(&a.kw);
    if format != "sympy" {
        not_implemented(format!(
            "Representation in format {format} not implemented."
        ));
    }
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let first = e.args().first()?;
    let arg = || expr(a.pos[0].clone());
    let (zero, one) = (s::zero, s::one);
    if class == "SigmaZKet" || class == "SigmaZBra" {
        return state_method(class, name, e, a);
    }
    if let Some(other) = name.strip_prefix("_eval_commutator_") {
        return Some(Obj::Expr(match (class, other) {
            (_, "BosonOp") => zero(),
            ("SigmaMinus", "SigmaZ") => times(2, e),
            ("SigmaMinus" | "SigmaPlus", "SigmaMinus") => sigma(C::SigmaZ, first),
            _ if first != arg().arg(0) => zero(),
            _ => commutator(class, other, first, e)?,
        }));
    }
    if let Some(other) = name.strip_prefix("_eval_anticommutator_") {
        return anticommutator(class, other).map(Obj::Expr);
    }
    Some(match name {
        "name" => Obj::Expr(first.clone()),
        "use_name" => Obj::Bool(use_name(e)),
        "_eval_adjoint" => Obj::Expr(match class {
            "SigmaMinus" => sigma(C::SigmaPlus, first),
            "SigmaPlus" => sigma(C::SigmaMinus, first),
            _ => e.clone(),
        }),
        "_eval_mul" => Obj::Expr(ops::mul(e, &arg())),
        "_eval_power" => {
            let exp = arg();
            if !(exp.is_Integer() && exp.is_positive() == Some(true)) {
                return Some(Obj::None);
            }
            Obj::Expr(match class {
                "SigmaMinus" | "SigmaPlus" => zero(),
                _ => {
                    let me = sigma(e.cls(), first);
                    if exp.is_even() == Some(true) {
                        ops::pow(&me, &zero())
                    } else {
                        ops::pow(&me, &one())
                    }
                }
            })
        }
        "_represent_default_basis" => {
            only_sympy(a);
            let minus = s::negative_one;
            match class {
                "SigmaX" => matrix(&[&[zero(), one()], &[one(), zero()]]),
                "SigmaY" => matrix(&[&[zero(), ops::neg(&i())], &[i(), zero()]]),
                "SigmaZ" => matrix(&[&[one(), zero()], &[zero(), minus()]]),
                "SigmaMinus" => matrix(&[&[zero(), zero()], &[one(), zero()]]),
                "SigmaPlus" => matrix(&[&[zero(), one()], &[zero(), zero()]]),
                _ => return None,
            }
        }
        _ => return None,
    })
}

fn state_method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let n = e.arg(0);
    let zero = n.is_cls(C::Zero);
    let ket = |n: i64| construct(C::SigmaZKet, &[Expr::integer(n)]);
    Some(Obj::Expr(match (class, name) {
        (_, "n") => n.clone(),
        (_, "_eval_innerproduct_SigmaZBra") => kronecker(n, expr(a.pos[0].clone()).arg(0)),
        (_, "_apply_from_right_to_SigmaZ") if zero => e.clone(),
        (_, "_apply_from_right_to_SigmaZ") => ops::mul(&s::negative_one(), e),
        (_, "_apply_from_right_to_SigmaX") => ket(zero as i64),
        (_, "_apply_from_right_to_SigmaY") if zero => ops::mul(&i(), &ket(1)),
        (_, "_apply_from_right_to_SigmaY") => ops::mul(&ops::neg(&i()), &ket(0)),
        (_, "_apply_from_right_to_SigmaMinus") if zero => ket(1),
        (_, "_apply_from_right_to_SigmaPlus") if !zero => ket(0),
        (_, "_apply_from_right_to_SigmaMinus" | "_apply_from_right_to_SigmaPlus") => s::zero(),
        (_, "_represent_default_basis") => {
            only_sympy(a);
            let (up, down) = (Expr::integer(zero as i64), Expr::integer(!zero as i64));
            return Some(matrix(&[&[up], &[down]]));
        }
        _ => return None,
    }))
}

/// `e.use_name`.
fn use_name(e: &Expr) -> bool {
    e.arg(0).truthy()
}

fn printing(class: &str, name: &str, e: &Expr, _: &super::Printer) -> Option<String> {
    let index = match class {
        "SigmaX" => "x",
        "SigmaY" => "y",
        "SigmaZ" => "z",
        "SigmaMinus" => "-",
        "SigmaPlus" => "+",
        _ => return None,
    };
    Some(match name {
        "_print_contents" => format!("{class}()"),
        "_print_contents_latex" if use_name(e) => {
            format!(r"{{\sigma_{index}^{{({})}}}}", sstr(e.arg(0)))
        }
        "_print_contents_latex" => format!(r"{{\sigma_{index}}}"),
        _ => return None,
    })
}

/// `_qsimplify_pauli_product(a, b)`.
fn product(a: &Expr, b: &Expr) -> Expr {
    let plain = |a: &Expr, b: &Expr| mul(vec![a.clone(), b.clone()]);
    if !(is_sigma(a) && is_sigma(b)) {
        return plain(a, b);
    }
    let name = a.arg(0);
    if name != b.arg(0) {
        // Pauli matrices with different labels commute; sort by name
        return match ops::lt(name, b.arg(0)).cls() {
            C::BooleanTrue => plain(a, b),
            C::BooleanFalse => plain(b, a),
            _ => type_error("cannot determine truth value of Relational"),
        };
    }
    let (x, y, z) = (C::SigmaX, C::SigmaY, C::SigmaZ);
    let (minus, plus) = (C::SigmaMinus, C::SigmaPlus);
    let of = |c: C| sigma(c, name);
    let two = Expr::integer(2);
    let minus_i = || ops::neg(&i());
    let half_z = |sign: i64| ops::mul(&Expr::integer(sign), &ops::div(&of(z), &two));
    let half_plus = |sign: i64| ops::add(&s::half(), &half_z(sign));
    // S.One + sign*SigmaZ
    let one_z = |sign: i64| {
        if sign > 0 {
            ops::add(&s::one(), &of(z))
        } else {
            ops::sub(&s::one(), &of(z))
        }
    };
    match (a.cls(), b.cls()) {
        (p, q) if p == q && [x, y, z].contains(&p) => s::one(),
        (p, q) if p == q && [minus, plus].contains(&p) => s::zero(),
        (p, q) if p == x && q == y => ops::mul(&i(), &of(z)),
        (p, q) if p == x && q == z => ops::mul(&minus_i(), &of(y)),
        (p, q) if p == x && q == minus => half_plus(1),
        (p, q) if p == x && q == plus => half_plus(-1),
        (p, q) if p == y && q == x => ops::mul(&minus_i(), &of(z)),
        (p, q) if p == y && q == z => ops::mul(&i(), &of(x)),
        (p, q) if p == y && q == minus => ops::div(&ops::mul(&minus_i(), &one_z(1)), &two),
        (p, q) if p == y && q == plus => ops::div(&ops::mul(&i(), &one_z(-1)), &two),
        (p, q) if p == z && q == x => ops::mul(&i(), &of(y)),
        (p, q) if p == z && q == y => ops::mul(&minus_i(), &of(x)),
        (p, q) if p == z && q == minus => ops::neg(&of(minus)),
        (p, q) if p == z && q == plus => of(plus),
        (p, q) if p == minus && q == x => ops::div(&one_z(-1), &two),
        (p, q) if p == minus && q == y => ops::div(&ops::mul(&minus_i(), &one_z(-1)), &two),
        (p, q) if p == minus && q == z => of(minus),
        (p, q) if p == minus && q == plus => half_plus(-1),
        (p, q) if p == plus && q == x => ops::div(&one_z(1), &two),
        (p, q) if p == plus && q == y => ops::div(&ops::mul(&i(), &one_z(1)), &two),
        (p, q) if p == plus && q == z => ops::neg(&of(plus)),
        (p, q) if p == plus && q == minus => ops::div(&one_z(1), &two),
        _ => not_ported("_qsimplify_pauli_product of a SigmaOpBase"),
    }
}

/// `qsimplify_pauli(e)`.
fn simplify(e: &Expr) -> Expr {
    if is_operator(e) {
        return e.clone();
    }
    if e.is_Add() || e.is_Pow() || e.is_cls(C::Exp) {
        return e.func(e.args().iter().map(simplify).collect());
    }
    if !e.is_Mul() {
        return e.clone();
    }
    let (mut c, nc) = args_cnc(e);
    let mut nc = std::collections::VecDeque::from(nc);
    let mut out = vec![];
    while let Some(mut curr) = nc.pop_front() {
        while let Some(next) = nc.front()
            && is_sigma(&curr)
            && is_sigma(next)
            && curr.arg(0) == next.arg(0)
        {
            let x = nc.pop_front().expect("not empty");
            let (c1, nc1) = args_cnc(&product(&curr, &x));
            curr = mul(nc1);
            c.extend(c1);
        }
        out.push(curr);
    }
    ops::mul(&mul(c), &mul(out))
}
