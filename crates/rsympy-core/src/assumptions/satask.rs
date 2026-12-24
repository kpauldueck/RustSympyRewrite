//! `sympy.assumptions.satask`: `ask` with the SAT solver, and the facts
//! about sums, products, powers, ... it adds (`sathandlers.py`).

use std::collections::HashSet;
use std::sync::LazyLock;

use crate::basic::Pattern;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::generated_assumptions::{CLASS_FACTS, KNOWN_MATRIX_FACTS, KNOWN_NUMBER_FACTS};
use crate::kind::{Kind, kind};
use crate::logic::boolalg::{and, equivalent, implies, or};
use crate::logic::dpll2;
use crate::numbers::s;

use super::cnf::{Cnf, EncodedCnf};
use super::{arguments, inv, is_applied, q};

/// `satask(proposition, assumptions)` in the `global_assumptions`.
pub fn satask(proposition: &Expr, assumptions: &Expr) -> Option<bool> {
    satask_in(
        proposition,
        assumptions,
        &super::global_assumptions(),
        true,
        None,
    )
}

/// `satask(proposition, assumptions, context, use_known_facts, iterations)`
/// (`None` for no limit).
pub fn satask_in(
    proposition: &Expr,
    assumptions: &Expr,
    context: &[Expr],
    use_known_facts: bool,
    iterations: Option<i64>,
) -> Option<bool> {
    let props = Cnf::from_prop(proposition);
    let not_props = Cnf::from_prop(&inv(proposition));
    let assumptions = Cnf::from_prop(assumptions);
    let mut context_cnf = Cnf::default();
    context_cnf.extend(context);
    let mut sat = all_relevant_facts(
        &props,
        &assumptions,
        &context_cnf,
        use_known_facts,
        iterations,
    );
    sat.add_from_cnf(&assumptions);
    sat.add_from_cnf(&context_cnf);
    check_satisfiability(&props, &not_props, sat)
}

/// `check_satisfiability(prop, _prop, factbase)`.
pub fn check_satisfiability(prop: &Cnf, not_prop: &Cnf, factbase: EncodedCnf) -> Option<bool> {
    let mut sat_true = factbase.clone();
    let mut sat_false = factbase;
    sat_true.add_from_cnf(prop);
    sat_false.add_from_cnf(not_prop);
    decide(
        dpll2::is_satisfiable(&sat_true),
        dpll2::is_satisfiable(&sat_false),
    )
}

/// The answer when a proposition can be true and can be false.
pub(super) fn decide(can_be_true: bool, can_be_false: bool) -> Option<bool> {
    match (can_be_true, can_be_false) {
        (true, true) => None,
        (true, false) => Some(true),
        (false, true) => Some(false),
        // TODO: Run additional checks to see which combination of the
        // assumptions, global_assumptions, and relevant_facts are
        // inconsistent.
        (false, false) => raise(ErrorKind::ValueError, "Inconsistent assumptions"),
    }
}

/// `find_symbols(pred)`.
pub fn find_symbols(e: &Expr) -> Vec<Expr> {
    crate::basic::atoms(e, &[Pattern::Tag(Tag::Symbol)])
}

/// `extract_predargs(proposition, assumptions, context)`.
pub fn extract_predargs(proposition: &Cnf, assumptions: &Cnf, context: &Cnf) -> Vec<Expr> {
    let mut keys = proposition.all_predicates();
    let mut req_keys: HashSet<Expr> = keys.iter().flat_map(find_symbols).collect();
    let lkeys: Vec<(Expr, Vec<Expr>)> = assumptions
        .all_predicates()
        .into_iter()
        .chain(context.all_predicates())
        .filter(|l| !matches!(l.cls(), C::BooleanTrue | C::BooleanFalse))
        .map(|l| {
            let syms = find_symbols(&l);
            (l, syms)
        })
        .collect();
    loop {
        let before = req_keys.len();
        for (_, syms) in &lkeys {
            if syms.iter().any(|x| req_keys.contains(x)) {
                req_keys.extend(syms.iter().cloned());
            }
        }
        if req_keys.len() == before {
            break;
        }
    }
    keys.extend(
        lkeys
            .into_iter()
            .filter(|(_, syms)| syms.iter().any(|x| req_keys.contains(x)))
            .map(|(l, _)| l),
    );
    let mut exprs = Vec::new();
    for key in keys {
        if is_applied(&key) {
            exprs.extend(arguments(&key).iter().cloned());
        } else {
            exprs.push(key);
        }
    }
    unique(exprs)
}

fn unique(v: Vec<Expr>) -> Vec<Expr> {
    let mut seen = HashSet::new();
    v.into_iter().filter(|e| seen.insert(e.clone())).collect()
}

/// `get_relevant_clsfacts(exprs, relevant_facts)`: adds the facts, and
/// gives the new expressions they are about.
pub fn relevant_clsfacts(exprs: &[Expr], relevant_facts: &mut Cnf) -> Vec<Expr> {
    let mut new = Vec::new();
    for e in exprs {
        for fact in class_facts(e) {
            let newfact = Cnf::to_cnf(&fact);
            relevant_facts.add_clauses(&newfact);
            for key in newfact.all_predicates() {
                if is_applied(&key) {
                    new.extend(arguments(&key).iter().cloned());
                }
            }
        }
    }
    let mut new = unique(new);
    new.retain(|e| !exprs.contains(e));
    new
}

/// `get_all_known_number_facts()`, encoded.
static NUMBER_FACTS: LazyLock<EncodedCnf> =
    LazyLock::new(|| EncodedCnf::of_table(&KNOWN_NUMBER_FACTS));

/// `get_all_known_matrix_facts()`, encoded.
static MATRIX_FACTS: LazyLock<EncodedCnf> =
    LazyLock::new(|| EncodedCnf::of_table(&KNOWN_MATRIX_FACTS));

/// Both.
static ALL_FACTS: LazyLock<EncodedCnf> = LazyLock::new(|| {
    let both: Vec<_> = [&KNOWN_MATRIX_FACTS[..], &KNOWN_NUMBER_FACTS[..]].concat();
    EncodedCnf::of_table(&both)
});

/// `get_all_relevant_facts(proposition, assumptions, context, ...)`.
pub fn all_relevant_facts(
    proposition: &Cnf,
    assumptions: &Cnf,
    context: &Cnf,
    use_known_facts: bool,
    iterations: Option<i64>,
) -> EncodedCnf {
    let mut i = 0;
    let mut relevant_facts = Cnf::default();
    let mut all_exprs = Vec::new();
    let mut exprs = extract_predargs(proposition, assumptions, context);
    loop {
        all_exprs.extend(exprs.iter().cloned());
        exprs = relevant_clsfacts(&exprs, &mut relevant_facts);
        i += 1;
        if iterations.is_some_and(|n| i >= n) || exprs.is_empty() {
            break;
        }
    }
    let all_exprs = unique(all_exprs);
    let mut ctx = EncodedCnf::default();
    let kinds: Vec<Kind> = match use_known_facts {
        true => all_exprs.iter().map(kind).collect(),
        false => Vec::new(),
    };
    // check for undefinedKind since kind system isn't fully implemented
    let numbers = kinds
        .iter()
        .any(|k| matches!(k, Kind::Number | Kind::Undefined));
    let known = match (kinds.contains(&Kind::Matrix(Kind::Number.into())), numbers) {
        (true, true) => Some(&*ALL_FACTS),
        (true, false) => Some(&*MATRIX_FACTS),
        (false, true) => Some(&*NUMBER_FACTS),
        (false, false) => None,
    };
    if let Some(kf) = known {
        let n_lit = kf.symbols.len();
        let mut symbols = Vec::with_capacity(n_lit * all_exprs.len());
        let mut data = Vec::with_capacity(kf.data.len() * all_exprs.len());
        for (i, e) in all_exprs.iter().enumerate() {
            symbols.extend(kf.symbols.iter().map(|p| q(p.cls(), e)));
            let delta = (i * n_lit) as i32;
            data.extend(kf.data.iter().map(|clause| {
                clause
                    .iter()
                    .map(|l| l + l.signum() * delta)
                    .collect::<Vec<i32>>()
            }));
        }
        ctx = EncodedCnf::new(data, symbols);
    }
    ctx.add_from_cnf(&relevant_facts);
    ctx
}

// ===========================================================================
// sathandlers
// ===========================================================================

/// `allargs(x, fact(x), expr)`.
pub fn allargs(fact: &dyn Fn(&Expr) -> Expr, e: &Expr) -> Expr {
    and(e.args().iter().map(fact).collect())
}

/// `anyarg(x, fact(x), expr)`.
pub fn anyarg(fact: &dyn Fn(&Expr) -> Expr, e: &Expr) -> Expr {
    or(e.args().iter().map(fact).collect())
}

/// `exactlyonearg(x, fact(x), expr)`.
pub fn exactlyonearg(fact: &dyn Fn(&Expr) -> Expr, e: &Expr) -> Expr {
    let pred_args: Vec<Expr> = e.args().iter().map(fact).collect();
    or((0..pred_args.len())
        .map(|i| {
            let mut v = vec![pred_args[i].clone()];
            v.extend(
                pred_args
                    .iter()
                    .enumerate()
                    .filter(|(j, _)| *j != i)
                    .map(|(_, p)| inv(p)),
            );
            and(v)
        })
        .collect())
}

/// `class_fact_registry(expr)`.
pub fn class_facts(e: &Expr) -> Vec<Expr> {
    use C::{
        CommutativePredicate as Commutative, CompositePredicate as Composite,
        EvenPredicate as Even, ImaginaryPredicate as Imaginary, IntegerPredicate as Integer,
        IrrationalPredicate as Irrational, NegativePredicate as Negative,
        NonNegativePredicate as Nonnegative, NonPositivePredicate as Nonpositive,
        OddPredicate as Odd, PositivePredicate as Positive, PrimePredicate as Prime,
        RationalPredicate as Rational, RealPredicate as Real, ZeroPredicate as Zero,
    };
    let imp = |a: Expr, b: Expr| implies(vec![a, b]);
    let equiv = |a: Expr, b: Expr| equivalent(vec![a, b]);
    let p = |c: C| q(c, e);
    let all = |c: C| allargs(&|x| q(c, x), e);
    let any = |c: C| anyarg(&|x| q(c, x), e);
    let one = |c: C| exactlyonearg(&|x| q(c, x), e);
    let one_not = |c: C| exactlyonearg(&|x| inv(&q(c, x)), e);
    let mut ret = Vec::new();
    for cls in CLASS_FACTS[e.cls() as usize] {
        match *cls {
            "Abs" => {
                let arg = e.arg(0);
                ret.extend([
                    p(Nonnegative),
                    equiv(inv(&q(Zero, arg)), inv(&p(Zero))),
                    imp(q(Even, arg), p(Even)),
                    imp(q(Odd, arg), p(Odd)),
                    imp(q(Integer, arg), p(Integer)),
                ]);
            }
            "Add" => ret.extend([
                imp(all(Positive), p(Positive)),
                imp(all(Negative), p(Negative)),
                imp(all(Real), p(Real)),
                imp(all(Rational), p(Rational)),
                imp(all(Integer), p(Integer)),
                imp(one_not(Integer), inv(&p(Integer))),
                imp(all(Real), imp(one(Irrational), p(Irrational))),
            ]),
            "Mul" => ret.extend([
                equiv(p(Zero), any(Zero)),
                imp(all(Positive), p(Positive)),
                imp(all(Real), p(Real)),
                imp(all(Rational), p(Rational)),
                imp(all(Integer), p(Integer)),
                imp(one_not(Rational), inv(&p(Integer))),
                imp(all(Commutative), p(Commutative)),
                // Implicitly assumes Mul has more than one arg.
                // Would be allargs(x, Q.prime(x) | Q.composite(x)) except 1
                // is composite.
                imp(all(Prime), inv(&p(Prime))),
                // General Case: Odd number of imaginary args implies mul is
                // imaginary(To be implemented)
                imp(
                    allargs(&|x| or(vec![q(Imaginary, x), q(Real, x)]), e),
                    imp(one(Imaginary), p(Imaginary)),
                ),
                imp(all(Real), imp(one(Irrational), p(Irrational))),
                imp(all(Integer), equiv(any(Even), p(Even))),
            ]),
            "MatMul" => ret.push(imp(
                all(C::SquarePredicate),
                equiv(p(C::InvertiblePredicate), all(C::InvertiblePredicate)),
            )),
            "Pow" => {
                let (b, x) = (e.arg(0), e.arg(1));
                ret.extend([
                    imp(
                        and(vec![q(Real, b), q(Even, x), q(Nonnegative, x)]),
                        p(Nonnegative),
                    ),
                    imp(
                        and(vec![q(Nonnegative, b), q(Odd, x), q(Nonnegative, x)]),
                        p(Nonnegative),
                    ),
                    imp(
                        and(vec![q(Nonpositive, b), q(Odd, x), q(Nonnegative, x)]),
                        p(Nonpositive),
                    ),
                    equiv(p(Zero), and(vec![q(Zero, b), q(Positive, x)])),
                ]);
            }
            // Number, NumberSymbol, ImaginaryUnit
            _ => {
                for (c, known) in [
                    (Positive, e.is_positive()),
                    (Zero, e.is_zero()),
                    (Negative, e.is_negative()),
                    (Rational, e.is_rational()),
                    (Irrational, e.is_irrational()),
                    (Even, e.is_even()),
                    (Odd, e.is_odd()),
                    (Imaginary, e.is_imaginary()),
                    (Prime, e.is_prime()),
                    (Composite, e.is_composite()),
                ] {
                    if let Some(b) = known {
                        let b = if b { s::true_() } else { s::false_() };
                        ret.push(equiv(p(c), b));
                    }
                }
            }
        }
    }
    unique(ret)
}
