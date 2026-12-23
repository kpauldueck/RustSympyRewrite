//! `sympy.physics.quantum.sho1d`: the simple harmonic oscillator.

use super::boson::kronecker;
use super::cartesian::op;
use super::constants::hbar;
use super::{
    Module, call, class_obj, construct, expr, format_of, items, matrix_zeros, not_implemented,
    objs, option, qexpr, set_item,
};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::misc::sqrt;
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::Args;
use crate::symbol::symbol;

pub(super) static MODULE: Module = Module {
    name: "sho1d",
    method,
    class_method: |class, name, _, a| {
        Some(match (class, name) {
            ("SHOOp", "_eval_args") => {
                let v = qexpr::qsympify_sequence(&items(&a.pos[0]));
                if v.len() != 1 {
                    raise(ErrorKind::ValueError, "Too many arguments");
                }
                Obj::tuple(objs(&v))
            }
            ("SHOOp" | "SHOState", "_eval_hilbert_space") => {
                Obj::Expr(construct(C::ComplexSpace, &[s::infinity()]))
            }
            ("SHOKet", "dual_class") => class_obj(C::SHOBra),
            ("SHOBra", "dual_class") => class_obj(C::SHOKet),
            _ => return None,
        })
    },
    print: |class, name, e, p| match (class, name) {
        ("RaisingOp", "_print_contents") => {
            Some(format!("{}({})", e.class_name(), p.print(e.arg(0))))
        }
        ("RaisingOp", "_print_contents_latex") => {
            Some(format!(r"{}^{{\dagger}}", p.print(e.arg(0))))
        }
        _ => None,
    },
    ..Module::NONE
};

fn omega() -> Expr {
    symbol("omega")
}

/// `m*omega*X`
fn m_omega_x() -> Expr {
    ops::mul(&ops::mul(&symbol("m"), &omega()), &op(C::XOp, "X"))
}

fn int(n: i64) -> Expr {
    Expr::integer(n)
}

/// `Px**2 + (m*omega*X)**2`
fn energy() -> Expr {
    let two = int(2);
    ops::add(
        &ops::pow(&op(C::PxOp, "Px"), &two),
        &ops::pow(&m_omega_x(), &two),
    )
}

/// `ad*a`
fn number() -> Expr {
    ops::mul(&op(C::RaisingOp, "a"), &op(C::LoweringOp, "a"))
}

/// `hbar*omega`
fn quantum() -> Expr {
    ops::mul(&hbar(), &omega())
}

/// The `_eval_rewrite_as_*` methods.
fn rewrite(class: &str, target: &str) -> Option<Expr> {
    let (one, half) = (s::one(), s::half());
    let m = symbol("m");
    let two_m = || ops::mul(&int(2), &m);
    Some(match (class, target) {
        ("RaisingOp" | "LoweringOp", "xp") => {
            let under = ops::mul(&ops::mul(&ops::mul(&int(2), &hbar()), &m), &omega());
            let i = if class == "RaisingOp" {
                ops::mul(&s::negative_one(), &s::imaginary_unit())
            } else {
                s::imaginary_unit()
            };
            let sum = ops::add(&ops::mul(&i, &op(C::PxOp, "Px")), &m_omega_x());
            ops::mul(&ops::div(&one, &sqrt(&under, None)), &sum)
        }
        ("NumberOp", "a") => number(),
        ("NumberOp", "xp") => {
            let under = ops::mul(&ops::mul(&two_m(), &hbar()), &omega());
            ops::sub(&ops::mul(&ops::div(&one, &under), &energy()), &half)
        }
        ("NumberOp", "H") => ops::sub(&ops::div(&op(C::Hamiltonian, "H"), &quantum()), &half),
        ("Hamiltonian", "a") => ops::mul(&quantum(), &ops::add(&number(), &half)),
        ("Hamiltonian", "xp") => ops::mul(&ops::div(&one, &two_m()), &energy()),
        ("Hamiltonian", "N") => {
            ops::mul(&quantum(), &ops::add(&op(C::NumberOp, "N"), &half))
        }
        _ => return None,
    })
}

fn method(class: &str, name: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let arg = || expr(a.pos[0].clone());
    let one = s::one();
    if let Some(target) = name.strip_prefix("_eval_rewrite_as_") {
        return rewrite(class, target).map(Obj::Expr);
    }
    if name.starts_with("_eval_commutator_") {
        a.no_more_keywords();
        return Some(Obj::Expr(match (class, name) {
            ("RaisingOp", "_eval_commutator_LoweringOp") => s::negative_one(),
            ("RaisingOp", "_eval_commutator_NumberOp") => ops::mul(&s::negative_one(), e),
            ("LoweringOp", "_eval_commutator_RaisingOp") => one,
            ("LoweringOp", "_eval_commutator_NumberOp") => e.clone(),
            ("NumberOp", "_eval_commutator_Hamiltonian") => s::zero(),
            ("NumberOp", "_eval_commutator_RaisingOp") => arg(),
            ("NumberOp", "_eval_commutator_LoweringOp") => ops::mul(&s::negative_one(), &arg()),
            ("Hamiltonian", "_eval_commutator_NumberOp") => s::zero(),
            _ => return None,
        }));
    }
    let ket = |n: Expr| construct(C::SHOKet, &[n]);
    Some(match (class, name) {
        ("RaisingOp", "_eval_adjoint") => Obj::Expr(construct(C::LoweringOp, e.args())),
        ("LoweringOp", "_eval_adjoint") => Obj::Expr(construct(C::RaisingOp, e.args())),
        (_, "_apply_operator_SHOKet") => {
            let k = arg();
            let n = k.arg(0);
            Obj::Expr(match class {
                "RaisingOp" => {
                    let up = ops::add(n, &one);
                    ops::mul(&sqrt(&up, None), &ket(up.clone()))
                }
                "LoweringOp" if n.is_cls(C::Zero) => s::zero(),
                "LoweringOp" => ops::mul(&sqrt(n, None), &ket(ops::sub(n, &one))),
                "NumberOp" => ops::mul(n, &k),
                "Hamiltonian" => {
                    let level = ops::add(n, &s::half());
                    ops::mul(&ops::mul(&quantum(), &level), &k)
                }
                _ => return None,
            })
        }
        ("SHOState", "n") => Obj::Expr(e.arg(0).clone()),
        ("SHOKet", "_eval_innerproduct_SHOBra") => {
            Obj::Expr(kronecker(e.arg(0), arg().arg(0)))
        }
        (_, "_represent_default_basis") => {
            call(e, "_represent_NumberOp", vec![Obj::None], &a.kw)
        }
        (_, "_represent_XOp") => not_implemented("Position representation is not implemented"),
        (_, "_represent_NumberOp") => represent(class, e, a)?,
        _ => return None,
    })
}

/// The `_represent_NumberOp` methods.
fn represent(class: &str, e: &Expr, a: &Args) -> Option<Obj> {
    let ndim = match option(&a.kw, "ndim") {
        None => 4,
        Some(o) => crate::parsing::eval::index(o)
            .and_then(|i| i.as_i64())
            .unwrap_or_else(|| not_ported("this ndim")),
    };
    let format = format_of(&a.kw);
    if format != "sympy" {
        not_ported(format!("the format {format}"));
    }
    if class == "SHOKet" || class == "SHOBra" {
        let n = match e.arg(0).as_int().and_then(|n| n.as_i64()) {
            Some(n) if n < ndim => n,
            // return ValueError(...)
            _ => not_ported("a method that returns an exception"),
        };
        let column = class == "SHOKet";
        let (rows, columns) = if column { (ndim, 1) } else { (1, ndim) };
        let v = matrix_zeros(rows, columns, &a.kw);
        let (i, j) = if column { (n, 0) } else { (0, n) };
        set_item(&v, i, j, s::one());
        return Some(v);
    }
    let m = matrix_zeros(ndim, ndim, &a.kw);
    for i in 0..ndim {
        match class {
            "RaisingOp" if i + 1 < ndim => set_item(&m, i + 1, i, sqrt(&int(i + 1), None)),
            "LoweringOp" if i + 1 < ndim => set_item(&m, i, i + 1, sqrt(&int(i + 1), None)),
            "RaisingOp" | "LoweringOp" => {}
            "NumberOp" => set_item(&m, i, i, int(i)),
            "Hamiltonian" => set_item(&m, i, i, ops::add(&int(i), &s::half())),
            _ => return None,
        }
    }
    Some(if class == "Hamiltonian" {
        super::obj_mul(&Obj::Expr(quantum()), &m)
    } else {
        m
    })
}
