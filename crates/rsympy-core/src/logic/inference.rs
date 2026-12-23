//! `sympy.logic.inference`.

use crate::assumptions::cnf::EncodedCnf;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;

use super::boolalg::{and, not};
use super::{dpll, dpll2};

/// A model: what each symbol is.
pub type Model = Vec<(Expr, bool)>;

/// `literal_symbol(literal)`.
pub fn literal_symbol(literal: &Expr) -> Expr {
    if literal.is_a(Tag::BooleanAtom) || literal.is_Symbol() {
        // (true and false are not the Python objects, and not symbols)
        if literal.is_a(Tag::BooleanAtom) {
            raise(ErrorKind::ValueError, "Argument must be a boolean literal.");
        }
        literal.clone()
    } else if literal.is_cls(C::Not) {
        literal_symbol(literal.arg(0))
    } else {
        raise(ErrorKind::ValueError, "Argument must be a boolean literal.")
    }
}

fn encoded(expr: &Expr) -> EncodedCnf {
    let mut e = EncodedCnf::default();
    e.add_prop(expr);
    e
}

/// The models `satisfiable(expr, algorithm='dpll2', all_models=True)`
/// gives, one after the other; none when there is none.
pub fn models(expr: &Expr, use_lra_theory: bool) -> impl Iterator<Item = Model> + 'static {
    models_of(encoded(expr), use_lra_theory)
}

/// The same for an `EncodedCNF`.
pub fn models_of(
    e: crate::assumptions::cnf::EncodedCnf,
    use_lra_theory: bool,
) -> impl Iterator<Item = Model> + 'static {
    let mut solver = dpll2::solver(&e, use_lra_theory);
    std::iter::from_fn(move || {
        let model = solver.as_mut()?.next_model()?;
        Some(
            model
                .iter()
                .map(|l| {
                    // symbols[abs(lit) - 1]
                    let i = (l.unsigned_abs() as usize)
                        .checked_sub(1)
                        .unwrap_or(e.symbols.len() - 1);
                    (e.symbols[i].clone(), *l > 0)
                })
                .collect(),
        )
    })
}

/// `satisfiable(expr)`: a model, or `None` for `False`.
pub fn satisfiable(expr: &Expr) -> Option<Model> {
    models(expr, false).next()
}

/// `satisfiable(expr, algorithm='dpll')`.
pub fn satisfiable_dpll(expr: &Expr) -> Option<Model> {
    dpll::dpll_satisfiable(expr)
}

/// `valid(expr)`.
pub fn valid(expr: &Expr) -> bool {
    satisfiable(&not(expr)).is_none()
}

/// `entails(expr, formula_set)`.
pub fn entails(expr: &Expr, formula_set: &[Expr]) -> bool {
    let mut all = formula_set.to_vec();
    all.push(not(expr));
    satisfiable(&and(all)).is_none()
}

/// `pl_true(expr, model, deep)`.
pub fn pl_true(expr: &Expr, model: &[(Expr, bool)], deep: bool) -> Option<bool> {
    fn validate(e: &Expr) -> bool {
        if e.is_a(Tag::Symbol) || in_boolean(e) {
            return true;
        }
        e.is_a(Tag::BooleanFunction) && e.args().iter().all(validate)
    }
    if let Some(b) = truth(expr) {
        return Some(b);
    }
    if !validate(expr) {
        raise(
            ErrorKind::ValueError,
            format!("{expr} is not a valid boolean expression"),
        );
    }
    let model: Vec<(Expr, Expr)> = model
        .iter()
        .map(|(k, v)| (k.clone(), if *v { s::true_() } else { s::false_() }))
        .collect();
    let result = crate::basic::subs(expr, crate::basic::SubsArgs::Unordered(model), false);
    if let Some(b) = truth(&result) {
        return Some(b);
    }
    if deep {
        let model: Model = crate::basic::atoms(&result, &[])
            .into_iter()
            .map(|a| (a, true))
            .collect();
        if pl_true(&result, &model, false) == Some(true) {
            if valid(&result) {
                return Some(true);
            }
        } else if satisfiable(&result).is_none() {
            return Some(false);
        }
    }
    None
}

/// `e in (True, False)`: the numbers 1 and 0 as well.
fn in_boolean(e: &Expr) -> bool {
    truth(e).is_some()
}

fn truth(e: &Expr) -> Option<bool> {
    super::boolalg::in_true_false(e).then(|| e.truthy())
}
