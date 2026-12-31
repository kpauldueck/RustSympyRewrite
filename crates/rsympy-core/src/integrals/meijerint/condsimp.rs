//! `_condsimp` and the conditions it works on.

use std::sync::LazyLock;

use crate::basic::SubsArgs;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::Hints;
use crate::functions::complexes::unpolarify;
use crate::generated::{ClassId as C, Tag};
use crate::generated_meijerint::{RULES, TOUCHUP};
use crate::logic::boolalg::{and, eq_py_bool};
use crate::matching::{Repl, replace_where};
use crate::numbers::s;
use crate::ops;
use crate::relational::{canonical_coeff, rel_op};
use crate::testing::parse;

/// A condition: SymPy passes Python's `True` and `False` around beside its
/// own objects, and returns them as they are.
#[derive(Clone, Debug, PartialEq)]
pub enum Cond {
    Py(bool),
    Expr(Expr),
}

impl Cond {
    /// `sympify(cond)`.
    pub fn to_expr(&self) -> Expr {
        match self {
            Cond::Py(b) => boolean(*b),
            Cond::Expr(e) => e.clone(),
        }
    }

    /// `cond == False`.
    pub fn is_false(&self) -> bool {
        match self {
            Cond::Py(b) => !b,
            Cond::Expr(e) => is_false(e),
        }
    }

    /// `And(self, other)`.
    pub fn and(&self, other: &Cond) -> Cond {
        Cond::Expr(and(vec![self.to_expr(), other.to_expr()]))
    }

    /// `_eval_cond(cond)`: re-evaluates the condition.
    pub fn eval(&self) -> Cond {
        match self {
            Cond::Py(_) => self.clone(),
            Cond::Expr(e) => Cond::Expr(eval_cond(e)),
        }
    }

    /// `_my_unpolarify(cond)`.
    pub fn my_unpolarify(&self) -> Cond {
        match self {
            Cond::Py(_) => self.clone(),
            Cond::Expr(e) => Cond::Expr(my_unpolarify(e)),
        }
    }
}

/// `S.true` or `S.false`.
pub(super) fn boolean(b: bool) -> Expr {
    if b { s::true_() } else { s::false_() }
}

/// `e == False` for an expression.
pub(super) fn is_false(e: &Expr) -> bool {
    eq_py_bool(e, false)
}

/// `_eval_cond(e)` for an expression.
pub fn eval_cond(e: &Expr) -> Expr {
    condsimp(&e.doit(&Hints::default()))
}

/// `_my_unpolarify(e)` for an expression.
pub fn my_unpolarify(e: &Expr) -> Expr {
    eval_cond(&unpolarify(e, false))
}

/// The rules (from, to).
static PARSED: LazyLock<Vec<(Expr, Expr)>> = LazyLock::new(|| {
    RULES
        .iter()
        .map(|(fro, to)| (parse(fro), parse(to)))
        .collect()
});

static R: LazyLock<Expr> = LazyLock::new(|| parse("Wild('r')"));
static P: LazyLock<Expr> = LazyLock::new(|| parse("Wild('p')"));

fn subs(e: &Expr, m: &Repl) -> Expr {
    let pairs = m.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    crate::basic::subs(e, SubsArgs::Unordered(pairs), false)
}

/// `_condsimp(cond)`: naive simplifications on `cond`.
///
/// Note that this routine is completely ad-hoc, simplification rules being
/// added as need arises rather than following any logical pattern.
pub fn condsimp(cond: &Expr) -> Expr {
    let cond = replace_where(cond, &Expr::is_Relational, &canonical_coeff);
    condsimp_node(&cond)
}

/// `_condsimp(cond, first=False)`.
pub fn condsimp_node(cond: &Expr) -> Expr {
    if !cond.is_a(Tag::BooleanFunction) {
        return cond.clone();
    }
    let mut cond = cond.func(cond.args().iter().map(condsimp_node).collect());
    let mut change = true;
    while change {
        change = false;
        for (fro, to) in PARSED.iter() {
            if fro.cls() != cond.cls() {
                continue;
            }
            if let Some(new) = apply_rule(&cond, fro, to) {
                cond = new;
                change = true;
            }
        }
    }

    // final tweak
    replace_where(&cond, &Expr::is_Relational, &rel_touchup)
}

/// The body of the loop over the rules: the new condition, if the rule
/// applies.
fn apply_rule(cond: &Expr, fro: &Expr, to: &Expr) -> Option<Expr> {
    let is_and = |e: &Expr| e.is_cls(C::And);
    let args = cond.args();
    let num = usize::from(fro.arg(0).free_symbols().contains(&*R));
    for (n, arg1) in args.iter().enumerate() {
        let Some(m) = arg1.match_(fro.arg(num)).filter(|m| !m.is_empty()) else {
            continue;
        };
        let otherargs: Vec<Expr> = fro
            .args()
            .iter()
            .enumerate()
            .filter(|(i, _)| *i != num)
            .map(|(_, x)| subs(x, &m))
            .collect();
        let mut otherlist = vec![n];
        for arg2 in &otherargs {
            // `arg2.args[i]`
            let item = |i: usize| {
                arg2.args()
                    .get(i)
                    .unwrap_or_else(|| raise(ErrorKind::IndexError, "tuple index out of range"))
            };
            for (k, arg3) in args.iter().enumerate() {
                if otherlist.contains(&k) {
                    continue;
                }
                if arg2 == arg3
                    || is_and(arg3)
                        && *item(1) == *R
                        && is_and(arg2)
                        && arg3.args().contains(item(0))
                    || is_and(arg3)
                        && *item(0) == *R
                        && is_and(arg2)
                        && arg3.args().contains(item(1))
                {
                    otherlist.push(k);
                    break;
                }
            }
        }
        if otherlist.len() != otherargs.len() + 1 {
            continue;
        }
        let mut newargs: Vec<Expr> = args
            .iter()
            .enumerate()
            .filter(|(k, _)| !otherlist.contains(k))
            .map(|(_, a)| a.clone())
            .collect();
        newargs.push(subs(to, &m));
        return Some(cond.func(newargs));
    }
    None
}

/// `rel_touchup(rel)`.
fn rel_touchup(rel: &Expr) -> Expr {
    static PATTERNS: LazyLock<[Expr; 2]> = LazyLock::new(|| TOUCHUP.map(parse));
    if rel_op(rel) != "==" || *rel.arg(1) != s::zero() {
        return rel.clone();
    }

    // handle Eq(*, 0)
    let lhs = rel.arg(0);
    let found = |p: &Expr| lhs.match_(p).filter(|m| !m.is_empty());
    let m = found(&PATTERNS[0]).or_else(|| found(&PATTERNS[1]));
    let Some(m) = m else {
        if lhs.is_cls(C::PeriodicArgument)
            && lhs.arg(0).is(crate::facts::Fact::Polar) != Some(true)
            && lhs.arg(1).is_cls(C::Infinity)
        {
            return ops::gt(lhs.arg(0), &s::zero());
        }
        return rel.clone();
    };
    ops::gt(m.get(&*P).expect("matched"), &s::zero())
}
