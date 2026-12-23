//! `separatevars` and `posify`.

use crate::add::add;
use crate::basic::{SubsArgs, subs};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::ops;
use crate::py::PyDict;

use super::stages;

/// A mapping back to the original symbols: `(new, old)` pairs.
pub type Restore = Vec<(Expr, Expr)>;

/// `posify(eq)`: `eq` with every symbol that may be positive or not replaced
/// by a positive Dummy of the same name, and the mapping that restores it.
pub fn posify(eq: &Expr) -> (Expr, Restore) {
    let reps: Vec<(Expr, Expr)> = eq
        .free_symbols()
        .into_iter()
        .filter(|s| s.is_positive().is_none())
        .map(|s| {
            let Some(data) = s.symbol_data() else {
                not_ported(format!("posify with a free {}", s.class_name()));
            };
            let known = data.assumptions0.items(false);
            let mut assumptions = vec![(Fact::Positive, true)];
            assumptions.extend(known.into_iter().filter_map(|(f, v)| Some((f, v?))));
            let dummy = crate::symbol::dummy(Some(&data.name), &assumptions);
            (s, dummy)
        })
        .collect();
    let restore = reps.iter().map(|(s, r)| (r.clone(), s.clone())).collect();
    (subs(eq, SubsArgs::Unordered(reps), false), restore)
}

/// `posify([...])`: every expression with the same Dummies.
pub fn posify_all(eqs: &[Expr]) -> (Vec<Expr>, Restore) {
    let mut syms: Vec<Expr> = Vec::new();
    for e in eqs {
        for s in e.atoms_where(Expr::is_Symbol) {
            if !syms.contains(&s) {
                syms.push(s);
            }
        }
    }
    let restore: Restore = syms.iter().flat_map(|s| posify(s).1).collect();
    let reps: Vec<(Expr, Expr)> = restore
        .iter()
        .map(|(r, s)| (s.clone(), r.clone()))
        .collect();
    let new = eqs
        .iter()
        .map(|e| subs(e, SubsArgs::Unordered(reps.clone()), false))
        .collect();
    (new, restore)
}

/// A key of the dict that `separatevars(dict=True)` returns.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum VarKey {
    Symbol(Expr),
    /// The string `'coeff'`.
    Coeff,
}

/// The `symbols` argument of `separatevars`.
#[derive(Clone, Debug)]
pub enum SeparateBy {
    /// `[]`: all symbols of the expression.
    All,
    /// `None`: the whole expression is the coefficient.
    Nothing,
    Symbols(Vec<Expr>),
}

/// `separatevars(expr, force=force)`: separates the variables of `expr`, if
/// possible.
pub fn separatevars(expr: &Expr, force: bool) -> Expr {
    if expr.is_cls(C::Abs) {
        let arg = expr.arg(0);
        if arg.is_Mul() && !arg.is_number() {
            return match separatevars_dict(arg, &SeparateBy::All, force) {
                Some(d) => mul(d.values().map(|v| expr.func(vec![v.clone()])).collect()),
                None => expr.clone(),
            };
        }
    }

    if expr.free_symbols().len() < 2 {
        return expr.clone();
    }

    // don't destroy a Mul since much of the work may already be done
    if expr.is_Mul() {
        // (SymPy passes `force` as the second argument, `symbols`: the
        // factors are separated without it)
        let args: Vec<Expr> = expr.args().iter().map(|a| separatevars(a, false)).collect();
        if args.as_slice() == expr.args() {
            return expr.clone();
        }
        return expr.func(args);
    }

    // get a Pow ready for expansion
    let mut expr = expr.clone();
    if expr.is_Pow() && !expr.arg(0).is_cls(C::Exp1) {
        expr = crate::power::pow(&separatevars(expr.arg(0), force), expr.arg(1));
    }

    // First try other expansion methods
    let hints = Hints::flags(&[("mul", false), ("multinomial", false), ("force", force)]);
    expr = factor_posified(&expr.expand(true, &hints), force);
    if !expr.is_Add() {
        return expr;
    }

    // Find any common coefficients to pull out
    let mut args = expr.args().to_vec();
    let commutative = |e: &Expr| e.args_cnc(true).0;
    let mut commonc = commutative(&args[0]);
    for i in &args[1..] {
        let c = commutative(i);
        commonc.retain(|x| c.contains(x));
    }
    let commonc = mul(unique(commonc)).as_coeff_Mul(false).1; // ignore constants
    let commonc_set = commutative(&commonc);

    // remove them
    for a in &mut args {
        let (c, nc) = a.args_cnc(true);
        let c = unique(c)
            .into_iter()
            .filter(|x| !commonc_set.contains(x))
            .collect();
        *a = ops::mul(&mul(c), &mul(nc));
    }
    let mut nonsepar = add(args);

    if nonsepar.free_symbols().len() > 1 {
        let e = factor_posified(&nonsepar, force);
        if !e.is_Add() {
            nonsepar = e;
        }
    }
    ops::mul(&commonc, &nonsepar)
}

/// `set(items)`, in the order of first appearance.
fn unique(items: Vec<Expr>) -> Vec<Expr> {
    crate::sets::unique(items)
}

/// `factor(expr)`, with positive symbols when `force` is on.
fn factor_posified(expr: &Expr, force: bool) -> Expr {
    let (e, reps) = if force {
        posify(expr)
    } else {
        (expr.clone(), vec![])
    };
    subs(&stages::factor(&e), SubsArgs::Unordered(reps), false)
}

/// `separatevars(expr, symbols, dict=True, force=force)`: the factor of each
/// symbol; `None` when `expr` cannot be separated.
pub fn separatevars_dict(
    expr: &Expr,
    symbols: &SeparateBy,
    force: bool,
) -> Option<PyDict<VarKey, Expr>> {
    let expr = separatevars(expr, force);
    let symbols = match symbols {
        SeparateBy::Nothing => {
            let mut d = PyDict::new();
            d.insert(VarKey::Coeff, expr);
            return Some(d);
        }
        SeparateBy::Symbols(v) => {
            if !v.iter().all(Expr::is_Atom) {
                raise(ErrorKind::ValueError, "symbols must be Atoms.");
            }
            v.clone()
        }
        SeparateBy::All => {
            let free = expr.free_symbols();
            if free.is_empty() {
                return None;
            }
            free
        }
    };

    let mut ret: PyDict<VarKey, Vec<Expr>> = PyDict::new();
    for s in &symbols {
        ret.insert(VarKey::Symbol(s.clone()), vec![]);
    }
    ret.insert(VarKey::Coeff, vec![]);
    for i in expr.mul_args() {
        let expsym = i.free_symbols();
        let mut found = expsym.into_iter().filter(|s| symbols.contains(s));
        // There are no symbols, so it is part of the coefficient
        let key = found.next().map_or(VarKey::Coeff, VarKey::Symbol);
        if found.next().is_some() {
            return None;
        }
        ret.get_mut(&key).expect("a key").push(i);
    }
    // rebuild
    Some(ret.into_iter().map(|(k, v)| (k, mul(v))).collect())
}
