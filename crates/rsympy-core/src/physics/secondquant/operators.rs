//! `Dagger`, `AntiSymmetricTensor` and the operators.

use std::hash::{DefaultHasher, Hash, Hasher};

use crate::construct::raw;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions;
use crate::functions::tensor::{above, below};
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::sympify_expr;
use crate::printing::latex::LatexPrinter;

use super::{no_attribute, py_repr, py_str, states};

/// `issubclass(c, SqOperator)`
pub(crate) fn is_operator_class(c: C) -> bool {
    is_fermionic_class(c)
        || is_bosonic_class(c)
        || matches!(c, C::SqOperator | C::Annihilator | C::Creator)
}

/// `issubclass(c, FermionicOperator)`
pub(crate) fn is_fermionic_class(c: C) -> bool {
    matches!(
        c,
        C::FermionicOperator | C::AnnihilateFermion | C::CreateFermion
    )
}

/// `issubclass(c, BosonicOperator)`
pub(crate) fn is_bosonic_class(c: C) -> bool {
    matches!(c, C::BosonicOperator | C::AnnihilateBoson | C::CreateBoson)
}

/// `isinstance(e, Annihilator)`
pub(crate) fn is_annihilator(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::Annihilator | C::AnnihilateBoson | C::AnnihilateFermion
    )
}

/// `isinstance(e, Creator)`
pub(crate) fn is_creator(e: &Expr) -> bool {
    matches!(e.cls(), C::Creator | C::CreateBoson | C::CreateFermion)
}

// ---------------------------------------------------------------------------
// Dagger

/// `Dagger(arg)`
pub(crate) fn dagger(arg: &Expr) -> Expr {
    dagger_eval(arg).unwrap_or_else(|| raw(C::SqDagger, vec![arg.clone()]))
}

/// `Dagger.eval(arg)`
pub(crate) fn dagger_eval(arg: &Expr) -> Option<Expr> {
    if let Some(v) = dagger_method(arg) {
        return Some(v);
    }
    if arg.is_a(Tag::Symbol) && arg.is_commutative() == Some(true) {
        return Some(functions::conjugate(arg));
    }
    let all = |args: &[Expr]| args.iter().map(dagger).collect::<Vec<_>>();
    if arg.is_Add() {
        return Some(crate::add::add(all(arg.args())));
    }
    if arg.is_Mul() {
        return Some(crate::mul::mul(
            arg.args().iter().rev().map(dagger).collect(),
        ));
    }
    if arg.is_Number() {
        return Some(arg.clone());
    }
    if arg.is_Pow() {
        return Some(crate::power::pow(&dagger(arg.arg(0)), arg.arg(1)));
    }
    if arg.is_cls(C::ImaginaryUnit) {
        return Some(ops::neg(arg));
    }
    if arg.is_a(Tag::Function) && arg.args().iter().all(|a| a.is_commutative() == Some(true)) {
        return Some(arg.func(all(arg.args())));
    }
    None
}

/// `e._dagger_()`; `None` if its class has none.
pub(crate) fn dagger_method(e: &Expr) -> Option<Expr> {
    let to = match e.cls() {
        C::SqDagger => return Some(e.arg(0).clone()),
        C::AnnihilateBoson => C::CreateBoson,
        C::CreateBoson => C::AnnihilateBoson,
        C::AnnihilateFermion => C::CreateFermion,
        C::CreateFermion => C::AnnihilateFermion,
        C::FockStateBosonKet => C::FockStateBosonBra,
        C::FockStateBosonBra => C::FockStateBosonKet,
        C::FockStateFermionKet => C::FockStateFermionBra,
        C::FockStateFermionBra => C::FockStateFermionKet,
        _ => return None,
    };
    // (*self.args, with the constructor's other arguments left out)
    let args = e.arg(0).args().to_vec();
    Some(match e.cls() {
        c if states::is_fermion_class(c) => {
            states::fermion_state(to, args, crate::parsing::instance::int(0))
        }
        c if states::is_state_class(c) => states::fock_state(to, args),
        _ => raw(to, e.args().to_vec()),
    })
}

// ---------------------------------------------------------------------------
// the canonical order of indices and operators

/// What `_sqkey_index` and `_sortkey` give: a group, the text, and `hash()`.
pub(crate) type FermionKey = (u8, String, u64);

/// Stands for `hash(e)`, which only orders two different objects of the same
/// text. SymPy's order of those changes with Python's hash seed.
pub(crate) fn tie(e: &Expr) -> u64 {
    let mut h = DefaultHasher::new();
    e.hash(&mut h);
    h.finish()
}

/// `_sqkey_index(index)`
pub(crate) fn index_key(index: &Expr) -> FermionKey {
    let group = match (above(index), below(index)) {
        (true, _) => 0,
        (false, true) => 1,
        _ => 2,
    };
    let first = if index.is_cls(C::Dummy) { 20 } else { 10 };
    (first + group, py_str(index), tie(index))
}

/// `_sort_anticommuting_fermions(string1, key)`: a cocktail sort that counts
/// its swaps; `None` for `ViolationOfPauliPrinciple`, two equal keys.
pub(crate) fn sort_fermions(
    string1: &[Expr],
    key: fn(&Expr) -> FermionKey,
) -> Option<(Vec<Expr>, i64)> {
    let mut keyed: Vec<(FermionKey, &Expr)> = string1.iter().map(|e| (key(e), e)).collect();
    let mut sign = 0;
    let up = 0..keyed.len().saturating_sub(1);
    let down = (0..keyed.len().saturating_sub(2)).rev();
    // One pass over the pairs starting at `range`: whether nothing moved.
    let mut pass = |range: &mut dyn Iterator<Item = usize>| -> Option<bool> {
        let mut verified = true;
        for i in range {
            match keyed[i].0.cmp(&keyed[i + 1].0) {
                std::cmp::Ordering::Equal => return None,
                std::cmp::Ordering::Greater => {
                    verified = false;
                    keyed.swap(i, i + 1);
                    sign += 1;
                }
                std::cmp::Ordering::Less => {}
            }
        }
        Some(verified)
    };
    while !pass(&mut up.clone())? {
        if pass(&mut down.clone())? {
            break;
        }
    }
    Some((keyed.into_iter().map(|(_, e)| e.clone()).collect(), sign))
}

/// `AntiSymmetricTensor(symbol, upper, lower)`
pub(crate) fn antisymmetric_tensor(symbol: &Obj, upper: &[Obj], lower: &[Obj]) -> Expr {
    let sort = |items: &[Obj]| {
        let items: Vec<Expr> = items
            .iter()
            .map(|i| match i {
                Obj::Expr(e) => e.clone(),
                _ => raise(
                    ErrorKind::AttributeError,
                    "object has no attribute 'assumptions0'",
                ),
            })
            .collect();
        sort_fermions(&items, index_key)
    };
    let Some((upper, signu)) = sort(upper) else {
        return s::zero();
    };
    let Some((lower, signl)) = sort(lower) else {
        return s::zero();
    };
    let args = vec![
        sympify_expr(symbol),
        raw(C::Tuple, upper),
        raw(C::Tuple, lower),
    ];
    let tensor = raw(C::AntiSymmetricTensor, args);
    if (signu + signl) % 2 != 0 {
        ops::neg(&tensor)
    } else {
        tensor
    }
}

// ---------------------------------------------------------------------------
// SqOperator

/// `SqOperator.is_symbolic`
pub(crate) fn is_symbolic(e: &Expr) -> bool {
    !e.arg(0).is_Integer()
}

/// `str(e)` and `repr(e)`
pub(crate) fn text(e: &Expr, is_repr: bool) -> Option<String> {
    if is_repr {
        return match e.cls() {
            C::AnnihilateBoson | C::CreateBoson | C::AnnihilateFermion | C::CreateFermion => {
                Some(format!("{}({})", e.class_name(), py_str(e.arg(0))))
            }
            // SqOperator.__repr__ returns NotImplemented
            _ => raise(
                ErrorKind::TypeError,
                "__repr__ returned non-string (type NotImplementedType)",
            ),
        };
    }
    let op_symbol = match e.cls() {
        C::AnnihilateBoson => "b",
        C::CreateBoson => "b+",
        C::AnnihilateFermion => "f",
        C::CreateFermion => "f+",
        _ => "sq",
    };
    Some(format!("{op_symbol}({})", py_repr(e.arg(0))))
}

pub(crate) fn latex(p: &LatexPrinter, e: &Expr) -> Option<String> {
    let state = || {
        if e.arg(0).is_cls(C::Zero) {
            "0".to_string()
        } else {
            p.print(e.arg(0))
        }
    };
    Some(match e.cls() {
        C::AnnihilateBoson => format!("b_{{{}}}", state()),
        C::CreateBoson => format!(r"{{b^\dagger_{{{}}}}}", state()),
        C::AnnihilateFermion => format!("a_{{{}}}", state()),
        C::CreateFermion => format!(r"{{a^\dagger_{{{}}}}}", state()),
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// FermionicOperator

/// `is_restricted`
pub(crate) fn is_restricted(e: &Expr) -> i64 {
    if below(e.arg(0)) {
        -1
    } else {
        i64::from(above(e.arg(0)))
    }
}

pub(crate) fn is_above_fermi(e: &Expr) -> bool {
    !below(e.arg(0))
}

pub(crate) fn is_below_fermi(e: &Expr) -> bool {
    !above(e.arg(0))
}

pub(crate) fn is_only_below_fermi(e: &Expr) -> bool {
    is_below_fermi(e) && !is_above_fermi(e)
}

pub(crate) fn is_only_above_fermi(e: &Expr) -> bool {
    is_above_fermi(e) && !is_below_fermi(e)
}

/// `is_q_creator`: 1 above the Fermi level, -1 below, 0 if it is none.
pub(crate) fn q_creator(e: &Expr) -> i64 {
    match e.cls() {
        C::AnnihilateFermion => -i64::from(is_below_fermi(e)),
        C::CreateFermion => i64::from(is_above_fermi(e)),
        _ => no_attribute(e, "is_q_creator"),
    }
}

/// `is_q_annihilator`
pub(crate) fn q_annihilator(e: &Expr) -> i64 {
    match e.cls() {
        C::AnnihilateFermion => i64::from(is_above_fermi(e)),
        C::CreateFermion => -i64::from(is_below_fermi(e)),
        _ => no_attribute(e, "is_q_annihilator"),
    }
}

pub(crate) fn is_only_q_creator(e: &Expr) -> bool {
    match e.cls() {
        C::AnnihilateFermion => is_only_below_fermi(e),
        C::CreateFermion => is_only_above_fermi(e),
        _ => no_attribute(e, "is_only_q_creator"),
    }
}

pub(crate) fn is_only_q_annihilator(e: &Expr) -> bool {
    match e.cls() {
        C::AnnihilateFermion => is_only_above_fermi(e),
        C::CreateFermion => is_only_below_fermi(e),
        _ => no_attribute(e, "is_only_q_annihilator"),
    }
}
