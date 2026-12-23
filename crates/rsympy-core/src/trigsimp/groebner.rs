//! `trigsimp_groebner`: a trigonometric or hyperbolic fraction simplified
//! modulo the prime ideal of the relations between its functions. SymPy's
//! comments in `trigsimp_groebner` explain the theory.

use rsympy_num::Int;

use crate::add::add;
use crate::basic::{SubsArgs, subs};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::{Hints as ExpandHints, call, cos, cosh, sin, sinh};
use crate::generated::{ClassId as C, Tag};
use crate::mul::mul;
use crate::numbers::s;
use crate::polyhooks::{
    cancel, groebner_zz, parallel_poly_gens, poly_eject_terms, poly_occurring_gens,
    ratsimpmodprime_zz,
};
use crate::py::PyDict;
use crate::symbol::dummy;

/// An entry of the `hints` of [`trigsimp_groebner`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Hint {
    /// A natural number: also try the multiples up to it of each angle.
    Multiples(i64),
    /// A function that is likely to occur in the result.
    Function(C),
    /// `(func, var1, var2, ...)`: `func(var1 + var2 + ...)` is likely to
    /// occur in the result.
    Sum(C, Vec<Expr>),
    /// Anything else: a generator that is likely to occur in the result.
    Generator(Expr),
}

/// The keyword arguments of [`trigsimp_groebner`]; `None` is one that was
/// not given.
#[derive(Clone, Debug, Default)]
pub struct GroebnerOptions {
    /// `hints=[]`.
    pub hints: Option<Vec<Hint>>,
    /// `quick=False`: leave out a slow step, at the expense of potentially
    /// more complicated results.
    pub quick: Option<bool>,
    /// `order="grlex"`: the monomial order.
    pub order: Option<String>,
    /// `polynomial=False`: bring numerator and denominator into a canonical
    /// form instead of simplifying them together.
    pub polynomial: Option<bool>,
}

impl GroebnerOptions {
    /// The small default parameters of `method='combined'`.
    pub(super) fn combined() -> GroebnerOptions {
        GroebnerOptions {
            hints: Some(vec![Hint::Multiples(2), Hint::Function(C::Tan)]),
            polynomial: Some(true),
            ..GroebnerOptions::default()
        }
    }

    /// Python's `TypeError` for these options when `function`, which has
    /// none of them, gets one.
    pub(super) fn reject_all(&self, function: &str) {
        super::reject(function, "hints", self.hints.is_some());
        super::reject(function, "quick", self.quick.is_some());
        super::reject(function, "order", self.order.is_some());
        super::reject(function, "polynomial", self.polynomial.is_some());
    }
}

/// `groebnersimp(ex, **opts)` in `trigsimp`: [`trigsimp_groebner`] on the
/// arguments of functions and powers, from the leaves up, then on the whole.
pub(super) fn groebnersimp(ex: &Expr, options: &GroebnerOptions) -> Expr {
    let new = traverse(ex, options);
    if !new.is_a(Tag::Expr) {
        return new;
    }
    trigsimp_groebner(&new, options)
}

/// `traverse(e)` in `groebnersimp`.
pub(super) fn traverse(e: &Expr, options: &GroebnerOptions) -> Expr {
    if e.is_Atom() {
        return e.clone();
    }
    let mut args: Vec<Expr> = e.args().iter().map(|x| traverse(x, options)).collect();
    if e.is_Function() || e.is_Pow() {
        args = args.iter().map(|x| trigsimp_groebner(x, options)).collect();
    }
    e.func(args)
}

/// The parsed `hints`: `(n, funcs, iterables, gens)`.
struct Hints {
    n: i64,
    funcs: Vec<C>,
    sums: Vec<(C, Vec<Expr>)>,
    gens: Vec<Expr>,
}

fn call1(f: C, x: &Expr) -> Expr {
    call(f, vec![x.clone()])
}

/// `e.expand(trig=True)`.
fn expand_trig(e: &Expr) -> Expr {
    e.expand(true, &ExpandHints::flags(&[("trig", true)]))
}

/// `parse_hints(hints)`.
fn parse_hints(hints: &[Hint]) -> Hints {
    let mut out = Hints {
        n: 1,
        funcs: vec![],
        sums: vec![],
        gens: vec![],
    };
    for e in hints {
        match e {
            Hint::Multiples(n) => out.n = *n,
            Hint::Function(f) => out.funcs.push(*f),
            Hint::Sum(f, args) => {
                // Note: we go through polys so e.g.
                // sin(-x) -> -sin(x) -> sin(x)
                let mut exprs: Vec<Expr> = args.iter().map(|x| call1(*f, x)).collect();
                exprs.push(call1(*f, &add(args.clone())));
                let Some(gens) = parallel_poly_gens(&exprs) else {
                    raise(ErrorKind::PolificationFailed, "a hint without generators");
                };
                out.gens.extend(gens);
                out.sums.push((*f, args.clone()));
            }
            Hint::Generator(g) => out.gens.push(g.clone()),
        }
    }
    out
}

/// `list(set(items))`, in the order of insertion.
fn unique<T: PartialEq>(items: Vec<T>) -> Vec<T> {
    let mut out: Vec<T> = Vec::with_capacity(items.len());
    for i in items {
        if !out.contains(&i) {
            out.push(i);
        }
    }
    out
}

/// A generator `fn(coeff*x)` of the base symbol `x`.
type Multiple = (C, Expr);

/// `[cos, sin, tan], [cosh, sinh, tanh]`.
const FAMILIES: [[C; 3]; 2] = [[C::Cos, C::Sin, C::Tan], [C::Cosh, C::Sinh, C::Tanh]];

/// `build_ideal(x, terms)`: generators of the ideal of the relations between
/// the functions in `terms`.
fn build_ideal(x: &Expr, terms: &[Multiple]) -> Vec<Expr> {
    let relations = [
        cos(x).powi(2) + sin(x).powi(2) - 1,
        cosh(x).powi(2) - sinh(x).powi(2) - 1,
    ];
    let mut ideal = Vec::new();
    let y = dummy(Some("y"), &[]);
    for (f, coeff) in terms {
        for ([c, s, t], rel) in FAMILIES.iter().zip(&relations) {
            let sine_or_cosine = f == c || f == s;
            let cx = coeff * x;
            if coeff.is_cls(C::One) && sine_or_cosine {
                ideal.push(rel.clone());
            } else if f == t {
                ideal.push(call1(*t, &cx) * call1(*c, &cx) - call1(*s, &cx));
            } else if sine_or_cosine {
                let cn = expand_trig(&call1(*f, &(coeff * &y))).subs(&y, x);
                ideal.push(call1(*f, &cx) - cn);
            }
        }
    }
    unique(ideal)
}

/// `reduce(igcd, coeffs)`: the only coefficient as it is, `ValueError` for
/// several that are not all integers.
fn gcd_of(coeffs: &[Expr]) -> Expr {
    let [first, rest @ ..] = coeffs else {
        unreachable!("a group of generators is never empty")
    };
    if rest.is_empty() {
        return first.clone();
    }
    let as_int = |e: &Expr| match e.as_int() {
        Some(i) => i.clone(),
        None => raise(ErrorKind::ValueError, format!("{e} is not an integer")),
    };
    // (igcd reads both its arguments before anything else)
    let gcd = rest
        .iter()
        .fold(as_int(first), |g, c| Int::gcd(&g, &as_int(c)));
    Expr::integer(gcd)
}

/// `terms` of one group of generators, extended with all that their ideal
/// and the hints need.
fn extend_terms(mut terms: Vec<Multiple>, hinted: &[C], n: i64) -> Vec<Multiple> {
    let own = terms.iter().map(|(f, _)| *f);
    let mut fs = unique(hinted.iter().copied().chain(own).collect());
    for [c, s, t] in FAMILIES {
        if [c, s, t].iter().any(|f| fs.contains(f)) {
            fs = unique(fs.into_iter().chain([c, s]).collect());
        }
    }
    for f in &fs {
        terms.extend((1..=n).map(|k| (*f, Expr::integer(k))));
    }
    let mut extra = Vec::new();
    for (f, v) in &terms {
        for [c, s, t] in FAMILIES {
            if *f == t {
                extra.push((s, v.clone()));
                extra.push((c, v.clone()));
            }
            if (*f == s || *f == c) && fs.contains(&t) {
                extra.push((t, v.clone()));
            }
        }
    }
    terms.extend(extra);
    terms
}

/// What `analyse_gens` returns.
struct Analysis {
    ideal: Vec<Expr>,
    /// The generators that are no trigonometric terms.
    freegens: Vec<Expr>,
    gens: Vec<Expr>,
}

/// `analyse_gens(gens, hints)`, with `my_i` the Dummy that stands for `I`.
fn analyse_gens(gens: Vec<Expr>, hints: &[Hint], my_i: &Expr) -> Analysis {
    // First parse the hints
    let hints = parse_hints(hints);
    let (n, funcs) = (hints.n, unique(hints.funcs));
    let mut sums = unique(hints.sums);
    // We just add the extragens to gens and analyse them as before
    let gens = unique(gens.into_iter().chain(hints.gens).collect());

    // Our list of new generators - start with anything that we cannot
    // work with (i.e. is not a trigonometric term)
    let all_functions = FAMILIES.concat();
    let (trig, mut freegens): (Vec<Expr>, Vec<Expr>) = gens
        .iter()
        .cloned()
        .partition(|g| all_functions.contains(&g.cls()));
    // sin(3*x) -> {(x,): [(3, sin)]}
    let mut groups: PyDict<Vec<Expr>, Vec<Multiple>> = PyDict::new();
    for g in &trig {
        let (coeff, var) = g.arg(0).as_coeff_mul();
        groups.setdefault_with(var, Vec::new).push((g.cls(), coeff));
    }
    let mut newgens = Vec::new();
    let mut ideal = Vec::new();
    for (var, terms) in groups {
        // The keys are common arguments in trigonometric expressions. We
        // take the gcd of the coefficients and use x = gcd*key as "base
        // symbol"; all other arguments are integral multiples thereof.
        let coeffs: Vec<Expr> = terms.iter().map(|(_, v)| v.clone()).collect();
        let gcd = gcd_of(&coeffs);
        let terms = terms.into_iter().map(|(f, v)| (f, v / &gcd)).collect();
        let terms = extend_terms(terms, &funcs, n);
        let x = gcd * mul(var);
        ideal.extend(build_ideal(&x, &terms));
        newgens.extend(unique(
            terms.iter().map(|(f, v)| call1(*f, &(v * &x))).collect(),
        ));
    }

    // Add generators for compound expressions from iterables
    let mut i = 0;
    while let Some((f, args)) = sums.get(i).cloned() {
        i += 1;
        match f {
            // Tan expressions are recovered from sin and cos.
            C::Tan => sums.extend([(C::Sin, args.clone()), (C::Cos, args)]),
            // Tanh expressions are recovered from sinh and cosh.
            C::Tanh => sums.extend([(C::Sinh, args.clone()), (C::Cosh, args)]),
            _ => {
                let dummies: Vec<Expr> = (0..args.len())
                    .map(|i| dummy(Some(&format!("d{i}")), &[]))
                    .collect();
                let expr = expand_trig(&call1(f, &add(dummies.clone())));
                let pairs = dummies.into_iter().zip(args.iter().cloned()).collect();
                let expr = subs(&expr, SubsArgs::Sequence(pairs), false);
                ideal.push(call1(f, &add(args)) - expr);
            }
        }
    }

    if gens.contains(my_i) {
        ideal.push(my_i.powi(2) + 1);
        freegens.retain(|g| g != my_i);
        newgens.push(my_i.clone());
    }
    Analysis {
        ideal,
        freegens,
        gens: newgens,
    }
}

/// `trigsimp_groebner(expr, hints, quick, order, polynomial)`: simplifies
/// `expr` using a groebner basis algorithm.
pub fn trigsimp_groebner(expr: &Expr, options: &GroebnerOptions) -> Expr {
    let hints = options.hints.as_deref().unwrap_or(&[]);
    let quick = options.quick.unwrap_or(false);
    let order = options.order.as_deref().unwrap_or("grlex");
    let polynomial = options.polynomial.unwrap_or(false);

    let my_i = dummy(Some("I"), &[]);
    let expr = expr.subs(&s::imaginary_unit(), &my_i);
    let restore_i = |e: Expr| e.subs(&my_i, &s::imaginary_unit());

    let (num, denom) = cancel(&expr).as_numer_denom();
    let Some(initial_gens) = parallel_poly_gens(&[num.clone(), denom.clone()]) else {
        return expr;
    };
    let Analysis {
        ideal,
        freegens,
        gens,
    } = analyse_gens(initial_gens.clone(), hints, &my_i);
    // NOTE we force the domain to be ZZ to stop polys from injecting generators
    //      (which is usually a sign of a bug in the way we build the ideal)
    if gens.is_empty() {
        return expr;
    }
    let basis = groebner_zz(&ideal, &gens, order);

    // If our fraction is a polynomial in the free generators, simplify all
    // coefficients separately:
    let subset = |a: &[Expr], b: &[Expr]| a.iter().all(|g| b.contains(g));
    if freegens.is_empty() || !subset(&poly_occurring_gens(&denom, &initial_gens), &gens) {
        let all: Vec<Expr> = freegens.iter().chain(&gens).cloned().collect();
        return restore_i(ratsimpmodprime_zz(
            &expr, &basis, &all, order, quick, polynomial,
        ));
    }

    // the generators of each relation, and those that occur in it
    let own_gens = |p: &Expr| {
        let gens = parallel_poly_gens(std::slice::from_ref(p))
            .unwrap_or_else(|| raise(ErrorKind::PolificationFailed, "a constant relation"));
        poly_occurring_gens(p, &gens)
    };
    let mut res = Vec::new();
    for (monom, coeff) in poly_eject_terms(&num, &gens, &freegens) {
        let Some(mut ourgens) = parallel_poly_gens(&[coeff.clone(), denom.clone()]) else {
            raise(
                ErrorKind::PolificationFailed,
                "a coefficient without generators",
            );
        };
        // We compute the transitive closure of all generators that can
        // be reached from our generators through relations in the ideal.
        let mut changed = true;
        while changed {
            changed = false;
            for p in &ideal {
                let theirs = own_gens(p);
                if !subset(&theirs, &ourgens) && theirs.iter().any(|g| ourgens.contains(g)) {
                    changed = true;
                    ourgens = unique(ourgens.into_iter().chain(theirs).collect());
                }
            }
        }
        // NOTE preserve order!
        let realgens: Vec<Expr> = gens
            .iter()
            .filter(|x| ourgens.contains(x))
            .cloned()
            .collect();
        // The generators of the ideal have now been (implicitly) split
        // into two groups: those involving ourgens and those that don't,
        // and so has the groebner basis.
        let ours: Vec<Expr> = basis
            .iter()
            .filter(|g| subset(&poly_occurring_gens(g, &gens), &ourgens))
            .cloned()
            .collect();
        let powers = freegens.iter().zip(&monom).map(|(a, b)| a.powi(*b));
        let simplified = ratsimpmodprime_zz(
            &(coeff / &denom),
            &ours,
            &realgens,
            order,
            quick,
            polynomial,
        );
        res.push(mul(powers.collect()) * restore_i(simplified));
    }
    add(res)
}
