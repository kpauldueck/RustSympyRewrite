//! `Commutator`, `NO`, contractions and Wick's theorem.

use std::cell::RefCell;

use crate::add::add;
use crate::basic::SubsArgs;
use crate::compare::{default_sort_key, key_lt};
use crate::construct::raw;
use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expr::{AssumptionKey, Expr};
use crate::functions::tensor::{above, below, delta};
use crate::functions::{Head, HintValue, Hints, call};
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::symbol::dummy_keys;

use super::dummies::substitute_dummies;
use super::operators::{
    FermionKey, is_annihilator, is_bosonic_class, is_creator, is_fermionic_class,
    is_only_q_annihilator, is_only_q_creator, q_annihilator, q_creator, sort_fermions, tie,
};
use super::states::{fermi_dummy, kronecker_delta};
use super::{hint, no_attribute, py_str, truthy};

fn expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

fn is_fermionic(e: &Expr) -> bool {
    is_fermionic_class(e.cls())
}

fn is_bosonic(e: &Expr) -> bool {
    is_bosonic_class(e.cls())
}

/// `FermionicOperator._sortkey()`: quasi-particle creators first.
pub(crate) fn sort_key(e: &Expr) -> FermionKey {
    if !is_fermionic(e) {
        no_attribute(e, "_sortkey");
    }
    let group = if is_only_q_creator(e) {
        1
    } else if is_only_q_annihilator(e) {
        4
    } else if is_annihilator(e) {
        3
    } else {
        2
    };
    (group, py_str(e.arg(0)), tie(e))
}

// ---------------------------------------------------------------------------
// Commutator

/// The head of `Commutator`.
pub struct CommutatorHead;

impl Head for CommutatorHead {
    fn class_id(&self) -> C {
        C::SqCommutator
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        commutator_eval(&args[0], &args[1])
    }
}

fn commutator(a: &Expr, b: &Expr) -> Expr {
    call(C::SqCommutator, vec![a.clone(), b.clone()])
}

/// `Commutator.eval(a, b)`
pub(crate) fn commutator_eval(a: &Expr, b: &Expr) -> Option<Expr> {
    if !(truthy(a) && truthy(b)) || a == b {
        return Some(s::zero());
    }
    if a.is_commutative() == Some(true) || b.is_commutative() == Some(true) {
        return Some(s::zero());
    }

    // [A+B,C]  ->  [A,C] + [B,C]
    let a = expand(a);
    if a.is_Add() {
        return Some(add(a.args().iter().map(|t| commutator(t, b)).collect()));
    }
    let b = expand(b);
    if b.is_Add() {
        return Some(add(b.args().iter().map(|t| commutator(&a, t)).collect()));
    }

    // [xA,yB]  ->  xy*[A,B]
    let (mut c_part, nca) = a.args_cnc(true);
    let (cb, ncb) = b.args_cnc(true);
    c_part.extend(cb);
    if !c_part.is_empty() {
        let from_args = |v| crate::mul::from_args(v, None);
        let inner = commutator(&from_args(nca), &from_args(ncb));
        return Some(mul(vec![mul(c_part), inner]));
    }

    // single second quantization operators
    if is_bosonic(&a) && is_bosonic(&b) {
        return Some(match (a.cls(), b.cls()) {
            (C::AnnihilateBoson, C::CreateBoson) => kronecker_delta(a.arg(0), b.arg(0)),
            (C::CreateBoson, C::AnnihilateBoson) => {
                ops::mul(&s::negative_one(), &kronecker_delta(a.arg(0), b.arg(0)))
            }
            _ => s::zero(),
        });
    }
    if is_fermionic(&a) && is_fermionic(&b) {
        return Some(wicks_commutator(&a, &b));
    }

    // Canonical ordering of arguments
    if key_lt(&default_sort_key(&b, None), &default_sort_key(&a, None)) {
        return Some(ops::mul(&s::negative_one(), &commutator(&b, &a)));
    }
    None
}

/// `wicks(a*b) - wicks(b*a)`
fn wicks_commutator(a: &Expr, b: &Expr) -> Expr {
    let [ab, ba] = [ops::mul(a, b), ops::mul(b, a)].map(|e| wicks(&e, Options::DEFAULT));
    ops::sub(&ab, &ba)
}

/// `Commutator.doit(**hints)`
pub(crate) fn commutator_doit(e: &Expr, hints: &Hints) -> Expr {
    let (mut a, mut b) = (e.arg(0).clone(), e.arg(1).clone());
    if hint(hints, "wicks", false) {
        a = a.doit(hints);
        b = b.doit(hints);
        match catch(|| wicks_commutator(&a, &b)) {
            Ok(v) => return v,
            Err(e) if e.kind == ErrorKind::ContractionAppliesOnlyToFermions => {}
            Err(e) => reraise(e),
        }
    }
    ops::sub(&ops::mul(&a, &b), &ops::mul(&b, &a)).doit(hints)
}

// ---------------------------------------------------------------------------
// NO

/// `NO(arg)`
pub(crate) fn no(arg: &Expr) -> Expr {
    // {ab + cd} = {ab} + {cd}
    let arg = expand(arg);
    if arg.is_Add() {
        return add(arg.args().iter().map(no).collect());
    }
    // if object was not Mul or Add, normal ordering does not apply
    if !arg.is_Mul() {
        return arg;
    }

    // take coefficient outside of normal ordering brackets
    let (c_part, seq) = arg.args_cnc(true);
    let coeff = if c_part.is_empty() {
        s::one()
    } else {
        mul(c_part)
    };
    if seq.is_empty() {
        return coeff;
    }

    // {ab{cd}} = {abcd}
    if seq.iter().any(|fac| fac.is_cls(C::NO)) {
        let factors = |fac: &Expr| match fac.cls() {
            C::NO => fac.args().to_vec(),
            _ => vec![fac.clone()],
        };
        return ops::mul(&coeff, &no(&mul(seq.iter().flat_map(factors).collect())));
    }

    // We assume that the user don't mix B and F operators
    if is_bosonic(&seq[0]) {
        raise(ErrorKind::NotImplementedError, "");
    }

    let Some((newseq, sign)) = sort_fermions(&seq, sort_key) else {
        return s::zero();
    };
    if sign % 2 != 0 {
        return ops::mul(&ops::mul(&s::negative_one(), &coeff), &no(&mul(newseq)));
    }
    // since sign==0, no permutations was necessary; if we couldn't do
    // anything with Mul object, we just mark it as normal ordered
    if sign != 0 || !coeff.is_cls(C::One) {
        return ops::mul(&coeff, &no(&mul(newseq)));
    }
    raw(C::NO, vec![mul(newseq)])
}

/// `list(no.iter_q_creators())`
pub(crate) fn iter_q_creators(e: &Expr) -> Vec<usize> {
    let ops = e.arg(0).args();
    (0..ops.len())
        .take_while(|&i| q_creator(&ops[i]) != 0)
        .collect()
}

/// `list(no.iter_q_annihilators())`
pub(crate) fn iter_q_annihilators(e: &Expr) -> Vec<usize> {
    let ops = e.arg(0).args();
    (0..ops.len())
        .rev()
        .take_while(|&i| q_annihilator(&ops[i]) != 0)
        .collect()
}

/// `NO.doit(**hints)`
pub(crate) fn no_doit(e: &Expr, hints: &Hints) -> Expr {
    if hint(hints, "remove_brackets", true) {
        remove_brackets(e).unwrap_or_else(|| {
            crate::error::not_ported("NO.doit where NO._remove_brackets returns None")
        })
    } else {
        no(&e.arg(0).doit(hints))
    }
}

/// `NO._remove_brackets()`; `None` where SymPy falls off the end.
pub(crate) fn remove_brackets(e: &Expr) -> Option<Expr> {
    // check if any creator is also an annihilator
    let mut subslist = vec![];
    for i in iter_q_creators(e) {
        let op = e.arg(0).arg(i);
        if q_annihilator(op) == 0 {
            continue;
        }
        // only operators with a dummy index can be split in two terms
        let state = op.arg(0);
        if !state.is_cls(C::Dummy) {
            raise(ErrorKind::SubstitutionOfAmbigousOperatorFailed, py_str(op));
        }
        // create indices with fermi restriction
        let mut assume = state.symbol_data().expect("a Dummy").assumptions0_items();
        let mut index = |name, off: &str, on: &'static str| {
            assume.retain(|(k, _)| *k != off);
            match assume.iter_mut().find(|(k, _)| *k == on) {
                Some(item) => item.1 = true,
                None => assume.push((on, true)),
            }
            let keys = assume.iter().map(|&(k, v)| (AssumptionKey::new(k), v));
            dummy_keys(Some(name), None, &keys.collect::<Vec<_>>())
        };
        let below = index("i", "above_fermi", "below_fermi");
        let above = index("a", "below_fermi", "above_fermi");
        let part = |j: &Expr| {
            let op = raw(op.cls(), vec![j.clone()]);
            ops::mul(&op, &kronecker_delta(j, state))
        };
        subslist.push((op.clone(), ops::add(&part(&below), &part(&above))));
    }
    if subslist.is_empty() {
        return Some(e.arg(0).clone());
    }
    let result = no(&crate::basic::subs(e, SubsArgs::Sequence(subslist), false));
    result.is_Add().then(|| {
        let doit = |t: &Expr| t.doit(&Hints::default());
        add(result.args().iter().map(doit).collect())
    })
}

/// `NO.get_subNO(i)`
pub(crate) fn get_sub_no(e: &Expr, i: i64) -> Expr {
    let arg0 = e.arg(0);
    let args = arg0.args();
    // args[:i] + args[i + 1:]
    let n = args.len() as i64;
    let bound = |i: i64| (if i < 0 { i + n } else { i }).clamp(0, n) as usize;
    let rest = [&args[..bound(i)], &args[bound(i + 1)..]].concat();
    no(&crate::mul::new_rawargs(arg0, rest))
}

// ---------------------------------------------------------------------------
// contractions

/// `contraction(a, b)`
pub(crate) fn contraction(a: &Expr, b: &Expr) -> Expr {
    if !(is_fermionic(a) && is_fermionic(b)) {
        raise(ErrorKind::ContractionAppliesOnlyToFermions, "");
    }
    // (off, on, name, side): on the side `off` the contraction vanishes
    type Side = fn(&Expr) -> bool;
    let (off, on, name, side): (Side, Side, _, _) = match (a.cls(), b.cls()) {
        (C::AnnihilateFermion, C::CreateFermion) => (below, above, "a", "above_fermi"),
        (C::CreateFermion, C::AnnihilateFermion) => (above, below, "i", "below_fermi"),
        // vanish if 2xAnnihilator or 2xCreator
        _ => return s::zero(),
    };
    let (i, j) = (a.arg(0), b.arg(0));
    if off(j) || off(i) {
        return s::zero();
    }
    if on(j) || on(i) {
        return kronecker_delta(i, j);
    }
    let first = kronecker_delta(i, j);
    ops::mul(&first, &kronecker_delta(j, &fermi_dummy(name, side)))
}

/// `evaluate_deltas(e)`
pub(crate) fn evaluate_deltas(e: &Expr) -> Expr {
    if e.is_Add() {
        return e.func(e.args().iter().map(evaluate_deltas).collect());
    }
    if !e.is_Mul() {
        return e.clone();
    }
    // find all occurrences of delta function and count each index present in
    // expression.
    let mut deltas = vec![];
    let mut indices: PyDict<Expr, i64> = PyDict::new();
    for i in e.args() {
        for s in i.free_symbols() {
            // (geek counting simplifies logic below)
            *indices.setdefault_with(s, || -1) += 1;
        }
        if i.is_cls(C::KroneckerDelta) {
            deltas.push(i.clone());
        }
    }
    let repeats = |i: &Expr| i.is_Symbol() && indices.get(i).is_some_and(|n| *n != 0);
    let mut e = e.clone();
    for d in &deltas {
        let (killable, preferred) = (delta::killable_index(d), delta::preferred_index(d));
        // If we do something, and there are more deltas, we should recurse
        // to treat the resulting expression properly
        if repeats(killable) {
            e = e.subs(killable, preferred);
        } else if repeats(preferred) && delta::indices_contain_equal_information(d) {
            e = e.subs(preferred, killable);
        } else {
            continue;
        }
        if deltas.len() > 1 {
            return evaluate_deltas(&e);
        }
    }
    e
}

// ---------------------------------------------------------------------------
// wicks

type Contractions = PyDict<(Vec<Expr>, bool), Expr>;

thread_local! {
    /// `@cacheit` of `_get_contractions`. A second call gives the same
    /// Dummies, so the cache can be seen in the result.
    static CONTRACTIONS: RefCell<Contractions> = RefCell::new(PyDict::new());
}

pub(crate) fn reset() {
    CONTRACTIONS.with(|c| *c.borrow_mut() = PyDict::new());
}

/// `_get_contractions(string1, keep_only_fully_contracted)`
fn get_contractions(string1: &[Expr], fully: bool) -> Expr {
    let key = (string1.to_vec(), fully);
    if let Some(v) = CONTRACTIONS.with(|c| c.borrow().get(&key).cloned()) {
        return v;
    }
    let no_of = |v: &[Expr]| no(&mul(v.to_vec()));
    // Should we store current level of contraction?
    let mut result = vec![];
    if !fully || string1.is_empty() {
        result.push(no_of(string1));
    }
    for i in 0..string1.len().saturating_sub(1) {
        for j in i + 1..string1.len() {
            let c = contraction(&string1[i], &string1[j]);
            if c.is_cls(C::Zero) {
                continue;
            }
            let coeff = if (j - i + 1) % 2 != 0 {
                ops::mul(&s::negative_one(), &c)
            } else {
                c
            };
            //  Call next level of contraction
            let oplist = [&string1[i + 1..j], &string1[j + 1..]].concat();
            let rest = if oplist.is_empty() {
                no_of(&string1[..i])
            } else {
                let front = mul(string1[..i].to_vec());
                no(&ops::mul(&front, &get_contractions(&oplist, fully)))
            };
            result.push(ops::mul(&coeff, &rest));
        }
        if fully {
            break; // next iteration over i leaves leftmost operator uncontracted
        }
    }
    let result = add(result);
    CONTRACTIONS.with(|c| c.borrow_mut().insert(key, result.clone()));
    result
}

/// The keywords of `wicks`.
#[derive(Clone, Copy)]
pub(crate) struct Options {
    pub simplify_kronecker_deltas: bool,
    pub expand: bool,
    pub simplify_dummies: bool,
    pub keep_only_fully_contracted: bool,
}

impl Options {
    pub(crate) const DEFAULT: Options = Options {
        simplify_kronecker_deltas: false,
        expand: true,
        simplify_dummies: false,
        keep_only_fully_contracted: false,
    };
}

/// `wicks(e, **options)`
pub(crate) fn wicks(e: &Expr, opts: Options) -> Expr {
    if !truthy(e) {
        return s::zero();
    }
    // check if we are already normally ordered
    if e.is_cls(C::NO) || is_fermionic(e) {
        return if opts.keep_only_fully_contracted {
            s::zero()
        } else {
            e.clone()
        };
    }

    // break up any NO-objects, and evaluate commutators
    let hints = Hints(vec![("wicks".to_string(), HintValue::Bool(true))]);
    let e = expand(&e.doit(&hints));
    if e.is_Add() {
        let sum = add(e.args().iter().map(|t| wicks(t, opts)).collect());
        return if opts.simplify_dummies {
            substitute_dummies(&sum)
        } else {
            sum
        };
    }
    if !e.is_Mul() {
        // there was nothing to do
        return e;
    }

    // For Mul-objects we can actually do something: we don't want to mess
    // around with commuting part of Mul so we factorize it out before
    // starting recursion
    let (c_part, string1): (Vec<Expr>, Vec<Expr>) = e
        .args()
        .iter()
        .cloned()
        .partition(|f| f.is_commutative() == Some(true));
    let mut result = match string1.len() {
        // catch trivial cases
        0 => e.clone(),
        1 if opts.keep_only_fully_contracted => return s::zero(),
        1 => e.clone(),
        _ => {
            // non-trivial
            if is_bosonic(&string1[0]) {
                raise(ErrorKind::NotImplementedError, "");
            }
            let result = get_contractions(&string1, opts.keep_only_fully_contracted);
            ops::mul(&mul(c_part), &result)
        }
    };
    if opts.expand {
        result = expand(&result);
    }
    if opts.simplify_kronecker_deltas {
        result = evaluate_deltas(&result);
    }
    result
}

/// `isinstance(op, Creator)`, for an operator inside a `NO`.
pub(crate) fn creates(op: &Expr) -> bool {
    op.is_a(Tag::Expr) && is_creator(op)
}
