//! The Fock states, what operators do to them, and the bosonic bases.

use std::cell::RefCell;
use std::rc::Rc;

use crate::basic::{Pattern, SubsArgs, atoms, subs};
use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::tensor::{above, below};
use crate::functions::{self, Hints};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::dispatch;
use crate::parsing::eval::Args;
use crate::parsing::instance::{Inst, int};
use crate::printing::latex::LatexPrinter;
use crate::printing::obj_from_py;
use crate::symbol::dummy_keys;

use super::operators::{index_key, is_operator_class, is_symbolic, sort_fermions};
use super::{py_repr, to_int};

/// `issubclass(c, FockState)`
pub(crate) fn is_state_class(c: C) -> bool {
    is_fermion_class(c)
        || is_boson_class(c)
        || matches!(c, C::FockState | C::FockStateKet | C::FockStateBra)
}

/// `issubclass(c, FermionState)`
pub(crate) fn is_fermion_class(c: C) -> bool {
    matches!(
        c,
        C::FermionState | C::FockStateFermionKet | C::FockStateFermionBra
    )
}

fn is_boson_class(c: C) -> bool {
    matches!(
        c,
        C::BosonState | C::FockStateBosonKet | C::FockStateBosonBra
    )
}

/// `isinstance(e, FockStateKet)`
pub(crate) fn is_ket(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::FockStateKet | C::FockStateBosonKet | C::FockStateFermionKet
    )
}

/// `isinstance(e, FockStateBra)`
pub(crate) fn is_bra(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::FockStateBra | C::FockStateBosonBra | C::FockStateFermionBra
    )
}

/// `FockState.__new__(cls, occupations)`
pub(crate) fn fock_state(cls: C, occupations: Vec<Expr>) -> Expr {
    raw(cls, vec![raw(C::Tuple, occupations)])
}

// ---------------------------------------------------------------------------
// the Fermi level

thread_local! {
    /// `cls.fermi_level`, which every new state sets on its class: the last
    /// state made decides it for all that exist.
    static FERMI_LEVELS: RefCell<Vec<(C, i64)>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn reset() {
    FERMI_LEVELS.with(|l| l.borrow_mut().clear());
}

/// `cls.fermi_level = level`
fn set_fermi_level(cls: C, level: i64) {
    FERMI_LEVELS.with(|l| {
        let mut l = l.borrow_mut();
        l.retain(|(c, _)| *c != cls);
        l.push((cls, level));
    });
}

/// `cls.fermi_level`
fn fermi_level(cls: C) -> i64 {
    FERMI_LEVELS.with(|l| {
        let l = l.borrow();
        let of = |cls| l.iter().find(|(c, _)| *c == cls).map(|(_, v)| *v);
        of(cls).or_else(|| of(C::FermionState)).unwrap_or(0)
    })
}

/// `<class>.fermi_level = value`, by name; whether it is that attribute.
pub(crate) fn set_class_attribute(name: &str, value: &str) -> bool {
    let cls = match name {
        "FermionState.fermi_level" => C::FermionState,
        "FockStateFermionKet.fermi_level" => C::FockStateFermionKet,
        "FockStateFermionBra.fermi_level" => C::FockStateFermionBra,
        _ => return false,
    };
    let Ok(level) = value.parse() else {
        return false;
    };
    set_fermi_level(cls, level);
    true
}

/// `FermionState.__new__(cls, occupations, fermi_level)`
pub(crate) fn fermion_state(cls: C, mut occupations: Vec<Expr>, level: Obj) -> Expr {
    let mut sign = 0;
    if occupations.len() > 1 {
        let Some(sorted) = sort_fermions(&occupations, index_key) else {
            return s::zero();
        };
        (occupations, sign) = sorted;
    }
    let level = match level {
        Obj::Int(i) => i.as_i64(),
        _ => None,
    };
    let level = level.unwrap_or_else(|| not_ported("FermionState with a symbolic fermi_level"));
    set_fermi_level(cls, level);
    let holes = occupations
        .iter()
        .filter(|i| only_below_fermi(cls, i))
        .count();
    if holes as i64 > level {
        return s::zero();
    }
    let state = fock_state(cls, occupations);
    if sign % 2 != 0 {
        ops::mul(&s::negative_one(), &state)
    } else {
        state
    }
}

/// `FermionState._only_below_fermi(i)`
fn only_below_fermi(cls: C, i: &Expr) -> bool {
    if i.is_number() {
        return ops::le(i, &Expr::integer(fermi_level(cls))).truthy();
    }
    below(i)
}

/// `FermionState._only_above_fermi(i)`
fn only_above_fermi(cls: C, i: &Expr) -> bool {
    if i.is_number() {
        return ops::gt(i, &Expr::integer(fermi_level(cls))).truthy();
    }
    above(i) || fermi_level(cls) == 0
}

/// `self._remove_orbit(i)`
fn remove_orbit(e: &Expr, i: &Expr) -> Expr {
    let mut new_occs = e.arg(0).args().to_vec();
    let Some(pos) = new_occs.iter().position(|o| o == i) else {
        raise(ErrorKind::ValueError, format!("{i} is not in list"));
    };
    new_occs.remove(pos);
    let state = fermion_state(e.cls(), new_occs, int(fermi_level(e.cls())));
    if pos % 2 != 0 {
        ops::mul(&s::negative_one(), &state)
    } else {
        state
    }
}

/// `self._add_orbit(i)`
fn add_orbit(e: &Expr, i: &Expr) -> Expr {
    let mut occupations = vec![i.clone()];
    occupations.extend_from_slice(e.arg(0).args());
    fermion_state(e.cls(), occupations, int(fermi_level(e.cls())))
}

pub(crate) fn kronecker_delta(i: &Expr, j: &Expr) -> Expr {
    functions::call(C::KroneckerDelta, vec![i.clone(), j.clone()])
}

/// `Dummy(name, <side>_fermi=True)`
pub(crate) fn fermi_dummy(name: &str, side: &str) -> Expr {
    let key = crate::expr::AssumptionKey::new(side);
    dummy_keys(Some(name), None, &[(key, true)])
}

/// `up(i)` (`create`) or `down(i)` of a fermion state: a creator fills
/// an orbit above the Fermi level and removes a hole below it, an
/// annihilator the other way round. In a general orbit SymPy decides by
/// whether it is occupied.
fn fermion_step(e: &Expr, i: &Expr, create: bool) -> Expr {
    let cls = e.cls();
    let present = e.arg(0).args().contains(i);
    // (what a particle does above the level, a hole does below it)
    let step = |adds: bool| {
        if adds == present {
            return s::zero();
        }
        if adds {
            add_orbit(e, i)
        } else {
            remove_orbit(e, i)
        }
    };
    if only_above_fermi(cls, i) {
        step(create)
    } else if only_below_fermi(cls, i) {
        step(!create)
    } else {
        let other = if present {
            fermi_dummy("i", "below_fermi")
        } else {
            fermi_dummy("a", "above_fermi")
        };
        let delta = kronecker_delta(i, &other);
        // up: a hole is removed, a particle added; down: the reverse
        let state = if present == create {
            remove_orbit(e, i)
        } else {
            add_orbit(e, i)
        };
        ops::mul(&delta, &state)
    }
}

/// `new_occs[int(i)]` as an index of the occupation list.
fn position(e: &Expr, i: &Expr) -> usize {
    let n = e.arg(0).args().len() as i64;
    match to_int(i).as_i64().map(|i| if i < 0 { i + n } else { i }) {
        Some(i) if (0..n).contains(&i) => i as usize,
        _ => raise(ErrorKind::IndexError, "tuple index out of range"),
    }
}

/// `FockState.__getitem__(i)`
pub(crate) fn occupation(e: &Expr, i: &Expr) -> Expr {
    e.arg(0).arg(position(e, i)).clone()
}

/// `state.up(i)`
pub(crate) fn up(e: &Expr, i: &Expr) -> Expr {
    if is_fermion_class(e.cls()) {
        return fermion_step(e, i, true);
    }
    if !is_boson_class(e.cls()) {
        super::no_attribute(e, "up");
    }
    let i = position(e, i);
    let mut new_occs = e.arg(0).args().to_vec();
    new_occs[i] = ops::add(&new_occs[i], &s::one());
    fock_state(e.cls(), new_occs)
}

/// `state.down(i)`
pub(crate) fn down(e: &Expr, i: &Expr) -> Expr {
    if is_fermion_class(e.cls()) {
        return fermion_step(e, i, false);
    }
    if !is_boson_class(e.cls()) {
        super::no_attribute(e, "down");
    }
    let i = position(e, i);
    let mut new_occs = e.arg(0).args().to_vec();
    if new_occs[i].is_cls(C::Zero) {
        return s::zero();
    }
    new_occs[i] = ops::sub(&new_occs[i], &s::one());
    fock_state(e.cls(), new_occs)
}

/// `self._labels()`: for fermions, the states below the Fermi level with a
/// minus sign (a Python tuple, not a `Tuple`).
fn labels(e: &Expr) -> Obj {
    if !is_fermion_class(e.cls()) {
        return Obj::Expr(e.arg(0).clone());
    }
    let label = |i: &Expr| {
        if only_below_fermi(e.cls(), i) && i.is_number() {
            ops::neg(i)
        } else {
            i.clone()
        }
    };
    let labels = e.arg(0).args().iter().map(label).map(Obj::Expr);
    Obj::tuple(labels.collect())
}

/// `str(e)` and `repr(e)`
pub(crate) fn text(e: &Expr, is_repr: bool) -> String {
    if is_repr {
        let args = py_repr(e.arg(0));
        return match fermi_level(e.cls()) {
            _ if !is_fermion_class(e.cls()) => format!("FockState({args})"),
            0 => format!("FockStateKet({args})"),
            level => format!("FockStateKet({args}, fermi_level={level})"),
        };
    }
    let labels = match labels(e) {
        Obj::Expr(t) => py_repr(&t),
        labels => {
            let items: Vec<String> = dispatch::iterate(&labels)
                .iter()
                .map(|i| py_repr(i.as_expr().expect("a label")))
                .collect();
            let comma = if items.len() == 1 { "," } else { "" };
            format!("({}{comma})", items.join(", "))
        }
    };
    if is_ket(e) {
        format!("|{labels}>")
    } else if is_bra(e) {
        format!("<{labels}|")
    } else {
        labels
    }
}

pub(crate) fn latex(p: &LatexPrinter, e: &Expr) -> String {
    let labels = p.print_obj(&obj_from_py(&labels(e)));
    if is_ket(e) {
        format!(r"\left|{labels}\right\rangle")
    } else if is_bra(e) {
        format!(r"\left\langle{labels}\right|")
    } else {
        labels
    }
}

/// `InnerProduct(bra, ket)`
pub(crate) fn inner_product(bra: &Obj, ket: &Obj) -> Expr {
    match (bra, ket) {
        (Obj::Expr(b), Obj::Expr(k)) if is_bra(b) && is_ket(k) => inner_product_eval(b, k),
        (Obj::Expr(b), _) if is_bra(b) => raise(ErrorKind::TypeError, "must be a ket"),
        _ => raise(ErrorKind::TypeError, "must be a bra"),
    }
}

/// `InnerProduct.eval(bra, ket)`
pub(crate) fn inner_product_eval(bra: &Expr, ket: &Expr) -> Expr {
    let mut result = s::one();
    for (i, j) in bra.arg(0).args().iter().zip(ket.arg(0).args()) {
        result = ops::mul(&result, &kronecker_delta(i, j));
        if result.is_cls(C::Zero) {
            break;
        }
    }
    result
}

// ---------------------------------------------------------------------------
// applying operators

/// `op.apply_operator(state)`
pub(crate) fn apply_operator(op: &Expr, state: &Expr) -> Expr {
    let unchanged = || mul(vec![op.clone(), state.clone()]);
    let element = op.arg(0);
    match op.cls() {
        C::AnnihilateBoson | C::CreateBoson => {
            if is_symbolic(op) || !is_ket(state) {
                return unchanged();
            }
            let n = occupation(state, element);
            if op.is_cls(C::AnnihilateBoson) {
                ops::mul(&functions::misc::sqrt(&n, None), &down(state, element))
            } else {
                let amp = functions::misc::sqrt(&ops::add(&n, &s::one()), None);
                ops::mul(&amp, &up(state, element))
            }
        }
        C::AnnihilateFermion | C::CreateFermion => {
            let step = if op.is_cls(C::AnnihilateFermion) {
                down
            } else {
                up
            };
            if state.is_cls(C::FockStateFermionKet) {
                return step(state, element);
            }
            if state.is_Mul() {
                let (mut args, nc_part) = state.args_cnc(true);
                let Some((first, rest)) = nc_part.split_first() else {
                    raise(ErrorKind::IndexError, "list index out of range");
                };
                if first.is_cls(C::FockStateFermionKet) {
                    args.push(step(first, element));
                    args.extend_from_slice(rest);
                    return mul(args);
                }
            }
            unchanged()
        }
        _ => raise(
            ErrorKind::NotImplementedError,
            "implement apply_operator in a subclass",
        ),
    }
}

/// `_apply_Mul(m)`
fn apply_mul(m: &Expr) -> Expr {
    if !m.is_Mul() {
        return m.clone();
    }
    let (c_part, nc_part) = m.args_cnc(true);
    let [front @ .., next_to_last, last] = nc_part.as_slice() else {
        return m.clone();
    };
    if !is_ket(last) {
        return m.clone();
    }
    let result = if is_operator_class(next_to_last.cls()) {
        if is_symbolic(next_to_last) {
            return m.clone();
        }
        apply_operator(next_to_last, last)
    } else if next_to_last.is_Pow() {
        let (base, exp) = (next_to_last.arg(0), next_to_last.arg(1));
        if !(is_operator_class(base.cls()) && exp.is_Integer()) || is_symbolic(base) {
            return m.clone();
        }
        let mut result = last.clone();
        let mut left = to_int(exp).as_i64().unwrap_or(i64::MAX);
        while left > 0 && !result.is_cls(C::Zero) {
            result = apply_operator(base, &result);
            left -= 1;
        }
        result
    } else if is_bra(next_to_last) {
        inner_product_eval(next_to_last, last)
    } else {
        return m.clone();
    };
    if result.is_cls(C::Zero) {
        return s::zero();
    }
    let mut args = c_part;
    args.extend_from_slice(front);
    args.push(result);
    apply_mul(&mul(args))
}

/// `apply_operators(e)`
pub(crate) fn apply_operators(e: &Expr) -> Expr {
    let e = e.expand(true, &Hints::default());
    let muls = atoms(&e, &[Pattern::Class(C::Mul)]);
    let subs_list = muls.into_iter().map(|m| (m.clone(), apply_mul(&m)));
    subs(&e, SubsArgs::Sequence(subs_list.collect()), false)
}

// ---------------------------------------------------------------------------
// the bases

/// A method of `VarBosonicBasis` or `FixedBosonicBasis`.
pub(crate) fn basis_method(
    class: &str,
    name: &str,
    obj: &Rc<Inst>,
    args: &mut Args,
) -> Option<Obj> {
    let count = |v: Option<Obj>| match v.expect("required") {
        Obj::Int(i) => i.as_i64().expect("a small number"),
        _ => not_ported(format!("{class} of a size that is no int")),
    };
    let basis = || obj.attr("basis");
    Some(match name {
        "__init__" if class == "VarBosonicBasis" => {
            let [n_max] = args.bind(["n_max"], 1).map(count);
            obj.set("n_max", int(n_max));
            let states = (0..n_max).map(|i| vec![i]);
            set_basis(obj, states.collect());
            Obj::None
        }
        "__init__" => {
            let [n, levels] = args.bind(["n_particles", "n_levels"], 2).map(count);
            obj.set("n_particles", int(n));
            obj.set("n_levels", int(levels));
            let locations = particle_locations(n, levels);
            let tuple = |l: &Vec<i64>| Obj::tuple(l.iter().map(|&i| int(i)).collect());
            obj.set(
                "particle_locations",
                Obj::list(locations.iter().map(tuple).collect()),
            );
            let numbers = |l: Vec<i64>| {
                let mut occ_numbers = vec![0; levels.max(0) as usize];
                for level in l {
                    occ_numbers[level as usize] += 1;
                }
                occ_numbers
            };
            set_basis(obj, locations.into_iter().map(numbers).collect());
            Obj::None
        }
        "index" => {
            let [state] = args.bind(["state"], 1);
            let state = state.expect("required");
            let states = dispatch::iterate(&basis());
            let found = states
                .iter()
                .position(|s| crate::parsing::eval::py_eq(s, &state));
            match found {
                Some(i) => int(i as i64),
                None => raise(ErrorKind::ValueError, "the state is not in list"),
            }
        }
        "state" | "__getitem__" => {
            let [i] = args.bind(["i"], 1);
            dispatch::subscript(&basis(), &i.expect("required"))
        }
        "__len__" => int(dispatch::iterate(&basis()).len() as i64),
        "__repr__" => {
            let states: Vec<String> = dispatch::iterate(&basis())
                .iter()
                .map(|s| py_repr(s.as_expr().expect("a state")))
                .collect();
            Obj::str(&format!("[{}]", states.join(", ")))
        }
        _ => return None,
    })
}

/// `self._build_states()`
fn set_basis(obj: &Rc<Inst>, states: Vec<Vec<i64>>) {
    let state = |numbers: Vec<i64>| {
        let numbers = numbers.into_iter().map(Expr::integer).collect();
        Obj::Expr(fock_state(C::FockStateBosonKet, numbers))
    };
    let n = states.len();
    obj.set("basis", Obj::list(states.into_iter().map(state).collect()));
    obj.set("n_basis", int(n as i64));
}

/// `_build_particle_locations()`: the levels of the particles, each no
/// higher than the one before.
fn particle_locations(n_particles: i64, n_levels: i64) -> Vec<Vec<i64>> {
    if n_particles < 1 {
        // (the loop over the levels is there all the same)
        return (0..n_levels).map(|_| vec![]).collect();
    }
    let mut out: Vec<Vec<i64>> = (0..n_levels).map(|i| vec![i]).collect();
    for _ in 1..n_particles {
        let longer = |l: Vec<i64>| {
            let last = l[l.len() - 1];
            (0..=last).map(move |i| [l.clone(), vec![i]].concat())
        };
        out = out.into_iter().flat_map(longer).collect();
    }
    out
}
