//! `sympy.polys.polyutils`: from expressions to dicts of coefficients, and
//! the order of generators.

use rsympy_num::HashMap;
use rsympy_num::InOrder;

use rsympy_num::Int;
use rsympy_poly::Monom;

use crate::error::{ErrorKind, not_ported, raise};
use crate::expand::{expand_mul, expand_multinomial};
use crate::expr::Expr;
use crate::exprtools::{decompose_power, decompose_power_rat};
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;

use super::domains::{add_args, contains_expr, mul_args};
use super::options::{Extension, Options};

/// `{monomial: coefficient}` with SymPy coefficients.
pub type Rep = PyDict<Monom, Expr>;

pub fn polynomial_error(what: impl Into<String>) -> ! {
    raise(ErrorKind::PolynomialError, what)
}

/// `_gens_order[name]`, or `_max_order`.
fn gens_order(name: &str) -> i64 {
    let mut c = name.bytes();
    match (c.next(), c.next()) {
        (Some(b @ b'a'..=b'o'), None) => 301 + i64::from(b - b'a'),
        (Some(b @ b'p'..=b'w'), None) => 216 + i64::from(b - b'p'),
        (Some(b @ b'x'..=b'z'), None) => 124 + i64::from(b - b'x'),
        _ => 1000,
    }
}

/// `_sort_gens(gens, opt=opt)`.
pub fn sort_gens(gens: &[Expr], opt: &Options) -> Vec<Expr> {
    let key = |g: &Expr| -> (i64, String, Int) {
        let g = g.to_string();
        if let Some(wrt) = &opt.wrt
            && let Some(i) = wrt.iter().position(|w| *w == g)
        {
            return (i as i64 - wrt.len() as i64, g, Int::ZERO);
        }
        let digits = g.bytes().rev().take_while(u8::is_ascii_digit).count();
        let (name, index) = g.split_at(g.len() - digits);
        let index = if index.is_empty() {
            Int::ZERO
        } else {
            index.parse().expect("digits")
        };
        // (the last of equal names in sort counts)
        let given = opt
            .sort
            .as_ref()
            .and_then(|v| v.iter().rposition(|n| n == name));
        let order = given.map_or_else(|| gens_order(name), |i| i as i64 + 1);
        (order, name.to_string(), index)
    };
    let mut v: Vec<_> = gens.iter().map(|g| (key(g), g.clone())).collect();
    v.in_order_by(|a, b| a.0.cmp(&b.0));
    v.into_iter().map(|(_, g)| g).collect()
}

/// `_not_a_coeff(expr)`: one of `_illegal` (nan, oo, -oo, zoo).
pub fn not_a_coeff(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::NaN | C::Infinity | C::NegativeInfinity | C::ComplexInfinity
    ) || e
        .as_float()
        .is_some_and(|(m, _)| *m == rsympy_mpf::FINF || *m == rsympy_mpf::FNINF)
}

/// `expr.lhs - expr.rhs` of an equation, else `expr`.
fn sides(e: &Expr) -> Expr {
    if e.is_cls(C::Equality) {
        ops::sub(e.arg(0), e.arg(1))
    } else {
        e.clone()
    }
}

/// `decompose_power(factor)` with a negative exponent moved to the base.
fn base_exp(factor: &Expr) -> (Expr, i64) {
    let (base, exp) = decompose_power(factor);
    if exp < 0 {
        (crate::power::pow(&base, &s::negative_one()), -exp)
    } else {
        (base, exp)
    }
}

/// `poly[monom] = Mul(*coeff)`, added to what is there.
fn add_term(poly: &mut Rep, monom: Monom, coeff: Vec<Expr>) {
    let c = crate::mul::mul(coeff);
    let c = match poly.get(&monom) {
        Some(old) => ops::add(old, &c),
        None => c,
    };
    poly.insert(monom, c);
}

/// The base and the exponent of a factor; with `series=True` they are those of
/// `decompose_power_rat` (`None`: an exponent that is no integer).
fn series_base_exp(factor: &Expr, opt: &Options) -> (Expr, Option<i64>) {
    if opt.series == Some(true) {
        let (base, exp) = decompose_power_rat(factor);
        let exp = exp.as_int().and_then(Int::as_i64);
        (base, exp)
    } else {
        let (base, exp) = base_exp(factor);
        (base, Some(exp))
    }
}

/// The exponents of a ring's elements are integers here.
fn integral(exp: Option<i64>) -> i64 {
    exp.unwrap_or_else(|| not_ported("a series with rational exponents"))
}

/// `_parallel_dict_from_expr_if_gens(exprs, opt)`.
fn dicts_if_gens(exprs: &[Expr], opt: &Options) -> Vec<Rep> {
    exprs
        .iter()
        .map(|e| {
            let mut poly = Rep::new();
            for term in add_args(&sides(e)) {
                let mut coeff = Vec::new();
                let mut monom = vec![0; opt.gens.len()];
                for factor in mul_args(&term) {
                    if !not_a_coeff(&factor) && factor.is_Number() {
                        coeff.push(factor);
                        continue;
                    }
                    let (base, exp) = series_base_exp(&factor, opt);
                    if let Some(i) = opt.gens.iter().position(|g| *g == base) {
                        monom[i] = integral(exp);
                    } else {
                        let gens: Vec<_> = opt
                            .gens
                            .iter()
                            .map(|g| crate::basic::Pattern::Expr(g.clone()))
                            .collect();
                        if crate::basic::has_free(&factor, &gens) {
                            polynomial_error(format!(
                                "{factor} contains an element of the set of generators."
                            ));
                        }
                        coeff.push(factor);
                    }
                }
                add_term(&mut poly, monom, coeff);
            }
            poly
        })
        .collect()
}

/// `_parallel_dict_from_expr_no_gens(exprs, opt)`.
fn dicts_no_gens(exprs: &[Expr], opt: &Options) -> (Vec<Rep>, Vec<Expr>) {
    let is_coeff = |f: &Expr| {
        if let Some(d) = &opt.domain {
            contains_expr(d, f)
        } else if opt.extension == Some(Extension::True) {
            f.is_algebraic() == Some(true)
        } else if opt.greedy != Some(false) {
            f.is_cls(C::ImaginaryUnit)
        } else {
            f.is_number()
        }
    };
    type Term = (Vec<Expr>, PyDict<Expr, i64>);
    let mut gens: PyDict<Expr, ()> = PyDict::new();
    let mut reprs: Vec<Vec<Term>> = Vec::new();
    for e in exprs {
        let mut terms = Vec::new();
        for term in add_args(&sides(e)) {
            let mut coeff = Vec::new();
            let mut elements: PyDict<Expr, i64> = PyDict::new();
            for factor in mul_args(&term) {
                if !not_a_coeff(&factor) && (factor.is_Number() || is_coeff(&factor)) {
                    coeff.push(factor);
                } else {
                    let (base, exp) = series_base_exp(&factor, opt);
                    let old = elements.get(&base).copied().unwrap_or(0);
                    elements.insert(base.clone(), old + integral(exp));
                    gens.insert(base, ());
                }
            }
            terms.push((coeff, elements));
        }
        reprs.push(terms);
    }
    let gens: Vec<Expr> = gens.keys().cloned().collect();
    let gens = sort_gens(&gens, opt);
    let mut index = PyDict::new();
    for (i, g) in gens.iter().enumerate() {
        index.insert(g.clone(), i);
    }
    let polys = reprs
        .into_iter()
        .map(|terms| {
            let mut poly = Rep::new();
            for (coeff, term) in terms {
                let mut monom = vec![0; gens.len()];
                for (base, exp) in term.iter() {
                    monom[*index.get(base).expect("a generator")] = *exp;
                }
                add_term(&mut poly, monom, coeff);
            }
            poly
        })
        .collect();
    (polys, gens)
}

fn noncommutative() -> ! {
    polynomial_error("non-commutative expressions are not supported")
}

/// `expr.expand()`.
pub fn expand(e: &Expr) -> Expr {
    if e.is_a(Tag::Expr) {
        e.expand(true, &Hints::default())
    } else if e.is_a(Tag::Relational) {
        e.func(e.args().iter().map(expand).collect())
    } else if matches!(e.cls(), C::BooleanTrue | C::BooleanFalse) {
        e.clone()
    } else {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'expand'", e.class_name()),
        )
    }
}

/// `_parallel_dict_from_expr(exprs, opt)`.
pub fn parallel_dict_from_expr(exprs: &[Expr], opt: &Options) -> (Vec<Rep>, Options) {
    let exprs: Vec<Expr> = if opt.expand() {
        exprs.iter().map(expand).collect()
    } else {
        exprs.to_vec()
    };
    if exprs.iter().any(|e| e.is_commutative() == Some(false)) {
        noncommutative();
    }
    if opt.gens.is_empty() {
        let (reps, gens) = dicts_no_gens(&exprs, opt);
        (reps, opt.clone_with_gens(gens))
    } else {
        (dicts_if_gens(&exprs, opt), opt.clone())
    }
}

/// `_dict_from_expr(expr, opt)`.
pub fn dict_from_expr(e: &Expr, opt: &Options) -> (Rep, Options) {
    if e.is_commutative() == Some(false) {
        noncommutative();
    }
    let mut e = e.clone();
    if opt.expand() {
        if !e.is_a(Tag::Expr) && !e.is_cls(C::Equality) {
            polynomial_error("expression must be of type Expr");
        }
        let expandable = |p: &Expr| {
            p.is_Pow()
                && p.arg(1).is_positive() == Some(true)
                && p.arg(1).is_Integer()
                && p.arg(0).is_Add()
        };
        e = expand(&e);
        while add_args(&e)
            .iter()
            .any(|i| expandable(i) || i.is_Mul() && i.args().iter().any(expandable))
        {
            e = expand_multinomial(&e, true);
        }
        while add_args(&e)
            .iter()
            .any(|i| i.is_Mul() && i.args().iter().any(Expr::is_Add))
        {
            e = expand_mul(&e, true);
        }
    }
    let one = [e];
    let (mut reps, opt) = if opt.gens.is_empty() {
        let (reps, gens) = dicts_no_gens(&one, opt);
        (reps, opt.clone_with_gens(gens))
    } else {
        (dicts_if_gens(&one, opt), opt.clone())
    };
    (reps.pop().expect("one"), opt)
}

/// `expr_from_dict(rep, *gens)`.
pub fn expr_from_dict(rep: impl Iterator<Item = (Monom, Expr)>, gens: &[Expr]) -> Expr {
    let rep: Vec<(Monom, Expr)> = rep.collect();
    sum_of_terms(&rep, gens).unwrap_or_else(|| sum_by_flatten(&rep, gens))
}

fn sum_by_flatten(rep: &[(Monom, Expr)], gens: &[Expr]) -> Expr {
    let terms = rep
        .iter()
        .map(|(m, c)| {
            let mut term = vec![c.clone()];
            for (g, e) in gens.iter().zip(m) {
                if *e != 0 {
                    term.push(crate::power::pow(g, &Expr::integer(*e)));
                }
            }
            crate::mul::mul(term)
        })
        .collect();
    crate::add::add(terms)
}

/// The same for rational coefficients and different commutative symbols:
/// Mul and Add have nothing to collect there and only sort. Equal powers of
/// a symbol are one object.
fn sum_of_terms(rep: &[(Monom, Expr)], gens: &[Expr]) -> Option<Expr> {
    let plain = |(i, g): (usize, &Expr)| {
        matches!(g.cls(), C::Symbol | C::Dummy)
            && g.is_commutative() == Some(true)
            && !gens[..i].contains(g)
    };
    let number = |c: &Expr| c.is_Rational() && !c.is_cls(C::Zero);
    if !crate::ctx::evaluate()
        || !gens.iter().enumerate().all(plain)
        || !rep.iter().all(|(_, c)| number(c))
    {
        return None;
    }
    let mut powers: Vec<HashMap<i64, Expr>> = vec![HashMap::default(); gens.len()];
    let node = |cls, args| Expr::make_with_commutative_slot(cls, args, Some(true));
    let (mut constant, mut terms) = (None, Vec::with_capacity(rep.len()));
    for (m, c) in rep {
        let mut factors = Vec::new();
        for ((g, e), powers) in gens.iter().zip(m).zip(&mut powers) {
            match e {
                0 => {}
                1 => factors.push(g.clone()),
                e => factors.push(
                    powers
                        .entry(*e)
                        .or_insert_with(|| node(C::Pow, vec![g.clone(), Expr::integer(*e)]))
                        .clone(),
                ),
            }
        }
        if factors.is_empty() {
            constant = Some(c.clone());
            continue;
        }
        crate::compare::sort_args(&mut factors);
        if !c.is_cls(C::One) {
            factors.insert(0, c.clone());
        }
        terms.push(if factors.len() == 1 {
            factors.remove(0)
        } else {
            node(C::Mul, factors)
        });
    }
    crate::compare::sort_args(&mut terms);
    if let Some(c) = constant {
        terms.insert(0, c);
    }
    Some(match terms.len() {
        0 => crate::numbers::s::zero(),
        1 => terms.remove(0),
        _ => node(C::Add, terms),
    })
}

/// `_dict_reorder(rep, gens, new_gens)`: the new monomials.
pub fn dict_reorder(monoms: &[&Monom], gens: &[Expr], new_gens: &[Expr]) -> Vec<Monom> {
    rsympy_poly::rings::reorder(monoms, gens, new_gens)
}

/// `_unify_gens(f_gens, g_gens)`.
pub fn unify_gens(f: &[Expr], g: &[Expr]) -> Vec<Expr> {
    if f == g {
        return f.to_vec();
    }
    super::domains::unwrap_all(&rsympy_poly::domain::unify_gens(
        &super::domains::wrap_all(f),
        &super::domains::wrap_all(g),
    ))
}

#[cfg(debug_assertions)]
pub(crate) mod tests {
    use super::*;

    /// The sum put together directly has the args of the evaluated one, in
    /// their order.
    pub(crate) fn sums_of_terms() {
        let mut s = 0x1234_5678_9abc_def1u64;
        let mut dice = |n: u64| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            s % n
        };
        let names = ["x", "a", "x1", "Z", "b_2"];
        for round in 0..2000 {
            let n = 1 + round % 4;
            let first = dice(5) as usize;
            let gens: Vec<Expr> = (0..n)
                .map(|i| crate::symbol::symbol(names[(first + i) % 5]))
                .collect();
            let mut rep: Vec<(Monom, Expr)> = vec![];
            for _ in 0..dice(12) {
                let m: Monom = (0..n)
                    .map(|_| dice(5) as i64 - i64::from(round % 9 == 0))
                    .collect();
                let p = Expr::integer(dice(7) as i64 - 3);
                let c = crate::ops::mul(
                    &p,
                    &crate::power::pow(&Expr::integer(1 + dice(3) as i64), &Expr::integer(-1)),
                );
                if !c.is_cls(C::Zero) && rep.iter().all(|t| t.0 != m) {
                    rep.push((m, c));
                }
            }
            let fast = sum_of_terms(&rep, &gens).expect("plain symbols");
            let slow = sum_by_flatten(&rep, &gens);
            fn same(a: &Expr, b: &Expr) -> bool {
                a.cls() == b.cls()
                    && a.is_commutative() == b.is_commutative()
                    && a.args().len() == b.args().len()
                    && (a == b)
                    && a.args().iter().zip(b.args()).all(|(a, b)| same(a, b))
            }
            assert!(same(&fast, &slow), "{fast:?} {slow:?}");
        }
    }
}
