//! `linear_coeffs`, `linear_eq_to_matrix` and `linsolve`.

use rsympy_core::basic::{SubsArgs, subs};
use rsympy_core::error::{ErrorKind, catch_any, needs_set_order, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::linear::lin_eq2dict;
use rsympy_core::numbers::s;
use rsympy_core::ops;
use rsympy_core::py::PyDict;
use rsympy_core::sets::finite_set;
use rsympy_core::symbol::{dummy, symbol};
use rsympy_core::{ClassId as C, Tag, add};

use super::invert::tuple;
use crate::need_solveset as need;

pub(super) fn has_dups(symbols: &[Expr]) -> bool {
    (1..symbols.len()).any(|i| symbols[..i].contains(&symbols[i]))
}

/// One equation of `_linear_eq_to_dict(eqs, syms)`: the coefficients and
/// what is left. Raises `NonlinearError`, as the callers of that function
/// do for its `PolyNonlinearError`.
fn linear_eq_to_dict(e: &Expr, syms: &[Expr]) -> (PyDict<Expr, Expr>, Expr) {
    let split = |e: &Expr| {
        lin_eq2dict(e, syms)
            .unwrap_or_else(|| raise(ErrorKind::NonlinearError, format!("nonlinear term: {e}")))
    };
    if !e.is_cls(C::Equality) {
        let (c, d) = split(e);
        return (d, c);
    }
    let (coeff, mut terms) = split(e.arg(0));
    let (c_r, t_r) = split(e.arg(1));
    // there were no nonlinear errors so now
    // cancellation is allowed
    let coeff = ops::sub(&coeff, &c_r);
    for (k, v) in t_r {
        let new = match terms.get(&k) {
            Some(old) => ops::sub(old, &v),
            None => ops::neg(&v),
        };
        terms.insert(k, new);
    }
    // don't store coefficients of 0, however
    let terms = terms.into_iter().filter(|(_, v)| v.truthy()).collect();
    (terms, coeff)
}

/// `linear_coeffs(eq, *syms, dict=True)`: `{symbol: coefficient}`, and the
/// constant with the key 1 unless it is 0.
pub fn linear_coeffs_dict(eq: &Expr, syms: &[Expr]) -> PyDict<Expr, Expr> {
    if has_dups(syms) {
        raise(ErrorKind::ValueError, "duplicate symbols given");
    }
    let (mut d, c) = linear_eq_to_dict(eq, syms);
    if c.truthy() {
        d.insert(s::one(), c);
    }
    d
}

/// `linear_coeffs(eq, *syms)`: the coefficient of each symbol, then the
/// constant.
pub fn linear_coeffs(eq: &Expr, syms: &[Expr]) -> Vec<Expr> {
    if has_dups(syms) {
        raise(ErrorKind::ValueError, "duplicate symbols given");
    }
    let (d, c) = linear_eq_to_dict(eq, syms);
    let coeff = |k: &Expr| d.get(k).cloned().unwrap_or_else(s::zero);
    let mut rv: Vec<Expr> = syms.iter().map(coeff).collect();
    rv.push(c);
    rv
}

/// `linear_eq_to_matrix(equations, symbols)`: the rows of `A`, and `b`, of
/// `A*symbols = b`.
pub fn linear_eq_to_rows(equations: &[Expr], symbols: &[Expr]) -> (Vec<Vec<Expr>>, Vec<Expr>) {
    if has_dups(symbols) {
        raise(ErrorKind::ValueError, "Symbols must be unique");
    }
    equations
        .iter()
        .map(|e| {
            let (d, c) = linear_eq_to_dict(e, symbols);
            let coeff = |k: &Expr| d.get(k).cloned().unwrap_or_else(s::zero);
            (symbols.iter().map(coeff).collect::<Vec<_>>(), ops::neg(&c))
        })
        .unzip()
}

/// `FiniteSet(Tuple(*(sol.get(sym, sym) for sym in symbols)))`.
fn solution(sol: &PyDict<Expr, Expr>, symbols: &[Expr]) -> Expr {
    let value = |sym: &Expr| sol.get(sym).unwrap_or(sym).clone();
    finite_set(vec![tuple(symbols.iter().map(value).collect())])
}

/// `linsolve(system, *symbols)` for a system of equations.
pub fn linsolve_eqs(eqs: &[Expr], symbols: &[Expr]) -> Expr {
    if symbols.is_empty() {
        raise(
            ErrorKind::ValueError,
            "When passing a system of equations, the explicit symbols for which a solution \
             is being sought must be given as a sequence, too.",
        );
    }
    if has_dups(symbols) {
        raise(ErrorKind::ValueError, "duplicate symbols given");
    }
    let eqs: Vec<_> = eqs.iter().map(|e| linear_eq_to_dict(e, symbols)).collect();
    match need::linsolve_sparse(&eqs, symbols) {
        None => s::empty_set(),
        Some(sol) => solution(&sol, symbols),
    }
}

/// The `symbols` of `linsolve` for a matrix.
pub enum Symbols<'a> {
    /// None given: `tau0`, `tau1`, ... are used.
    Default,
    /// A sequence.
    Given(Vec<Expr>),
    /// A generator.
    Generator(&'a mut dyn Iterator<Item = Expr>),
}

/// `linsolve((A, b), *symbols)`, with `A` as its rows (of `cols` items).
pub(crate) fn linsolve_matrix(
    a: &[Vec<Expr>],
    cols: usize,
    b: &[Expr],
    symbols: Symbols<'_>,
) -> Expr {
    let cells = || a.iter().flatten().chain(b);
    let mut default_names = None;
    let symbols: Vec<Expr> = match symbols {
        Symbols::Given(v) if !v.is_empty() => v,
        Symbols::Generator(gen_) => {
            let v: Vec<Expr> = gen_.take(cols).collect();
            if v.len() < cols {
                not_ported("linsolve: a generator with too few symbols (StopIteration)");
            }
            if cells().any(|e| e.free_symbols().iter().any(|x| v.contains(x))) {
                raise(
                    ErrorKind::ValueError,
                    "At least one of the symbols provided already appears in the system to be \
                     solved.",
                );
            } else if has_dups(&v) {
                raise(ErrorKind::ValueError, "duplicate symbols given");
            }
            v
        }
        _ => {
            // _uniquely_named_symbol('tau', (A, b), compare=...).name
            let taken = cells().any(|e| {
                e.atoms_where(|x| x.is_a(Tag::Symbol) || x.is_a(Tag::AppliedUndef))
                    .iter()
                    .any(|x| {
                        let name = x.name().unwrap_or(x.class_name());
                        name.trim_end_matches(|c: char| c.is_ascii_digit()) == "tau"
                    })
            });
            default_names = Some(if taken { "tau0" } else { "tau" });
            (0..cols).map(|_| dummy(None, &[])).collect()
        }
    };

    // This is just a wrapper for solve_lin_sys
    let eqs: Vec<Expr> = a
        .iter()
        .zip(b)
        .map(|(row, bi)| {
            let mut terms: Vec<Expr> = row
                .iter()
                .zip(&symbols)
                .filter(|(elem, _)| elem.truthy())
                .map(|(elem, sym)| ops::mul(elem, sym))
                .collect();
            terms.push(ops::neg(bi));
            add::add(terms)
        })
        .collect();
    let Some(sol) = need::solve_lin_sys(&eqs, &symbols) else {
        return s::empty_set();
    };
    let sol = solution(&sol, &symbols);
    let Some(name) = default_names else {
        return sol;
    };
    let solsym = sol.free_symbols();
    let rep = symbols
        .into_iter()
        .filter(|sym| solsym.contains(sym))
        .enumerate()
        .map(|(i, sym)| (sym, symbol(&format!("{name}{i}"))))
        .collect();
    subs(&sol, SubsArgs::Unordered(rep), false)
}

/// `sympy.polys.matrices.linsolve._linsolve(eqs, syms)`.
pub fn linsolve_dict(eqs: &[Expr], syms: &[Expr]) -> Option<PyDict<Expr, Expr>> {
    let split = |e: &Expr| {
        catch_any(&[ErrorKind::NonlinearError], || linear_eq_to_dict(e, syms)).unwrap_or_else(
            |_| {
                raise(
                    ErrorKind::PolyNonlinearError,
                    format!("nonlinear term: {e}"),
                )
            },
        )
    };
    let sol = need::linsolve_sparse(&eqs.iter().map(split).collect::<Vec<_>>(), syms)?;
    if sol.values().filter(|v| **v == s::zero()).count() > 1 {
        // (it adds the symbols that are 0 as a set gives them)
        needs_set_order("_linsolve: the order of a set of symbols");
    }
    Some(sol)
}
