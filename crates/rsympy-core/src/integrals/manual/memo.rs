//! Answers of `integral_steps` kept for the rest of one `manualintegrate`.
//!
//! The search comes to the same integral by many ways (SymPy does all the
//! work again each time). An answer depends on the integral, and on the two
//! global variables of the module: the integrals being worked on, and the
//! number of uses of each "u" by parts. So an answer is kept together with
//! what the search for it asked of them, and used where they say the same.
//!
//! Only `manualintegrate` does this, where nobody sees the rules: in the
//! steps that `integral_steps` gives, each rule and dummy is its own object.

use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::py::PyDict;

use super::State;
use super::rule::{Field, Rule, RuleRef};

/// How often a "u" may be used.
pub(super) const MOST_USES: u32 = 3;

/// What the search for one answer asked of the module's variables.
#[derive(Clone, Default)]
struct Asked {
    /// The integrals that were worked on.
    entered: HashSet<Expr>,
    /// Those that were not, since they were being worked on already.
    refused: HashSet<Expr>,
    /// For each "u" by parts, the number of uses, and whether there was a
    /// use too many.
    uses: HashMap<Expr, (u32, bool)>,
    /// Whether something happened that this does not describe.
    unknown: bool,
}

impl Asked {
    fn add(&mut self, other: &Asked) {
        self.entered.extend(other.entered.iter().cloned());
        self.refused.extend(other.refused.iter().cloned());
        for (u, (n, too_many)) in &other.uses {
            let uses = self.uses.entry(u.clone()).or_default();
            *uses = (uses.0 + n, uses.1 || *too_many);
        }
        self.unknown |= other.unknown;
    }

    /// Whether the variables answer the same now.
    fn same_in(&self, state: &State) -> bool {
        let working = &state.integral_cache;
        !self.entered.iter().any(|k| working.contains(k))
            && self.refused.iter().all(|k| working.contains(k))
            && self.uses.iter().all(|(u, (n, too_many))| {
                let left = MOST_USES - state.parts_u_cache.get(u).copied().unwrap_or(0);
                if *too_many { left == *n } else { left >= *n }
            })
    }
}

struct Answer {
    integrand: Expr,
    symbol: Expr,
    rule: RuleRef,
    asked: Asked,
}

#[derive(Default)]
struct Memo {
    /// Whether answers are kept.
    on: bool,
    /// One for each integral being worked on, the innermost last.
    open: Vec<Asked>,
    answers: HashMap<Expr, Vec<Rc<Answer>>>,
}

thread_local! {
    static MEMO: RefCell<Memo> = RefCell::default();
}

fn with_innermost(f: impl FnOnce(&mut Asked)) {
    MEMO.with(|m| {
        if let Some(asked) = m.borrow_mut().open.last_mut() {
            f(asked);
        }
    });
}

/// Runs `f` with the answers kept.
pub(super) fn keeping<T>(f: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            MEMO.with(|m| m.borrow_mut().on = self.0);
        }
    }
    let _restore = Restore(MEMO.with(|m| std::mem::replace(&mut m.borrow_mut().on, true)));
    f()
}

/// `key` is being worked on already.
pub(super) fn refused(key: &Expr) {
    with_innermost(|a| {
        a.refused.insert(key.clone());
    });
}

/// A "u" by parts was asked for.
pub(super) fn used(u: &Expr, too_many: bool) {
    with_innermost(|a| {
        let uses = a.uses.entry(u.clone()).or_default();
        *uses = (uses.0 + u32::from(!too_many), uses.1 || too_many);
    });
}

/// The variables were set in some other way: no open search is kept.
pub(super) fn disturbed() {
    MEMO.with(|m| {
        m.borrow_mut()
            .open
            .iter_mut()
            .for_each(|a| a.unknown = true)
    });
}

/// The search for the answer to one integral. If it ends by an error, the
/// searches around it are not kept.
pub(super) struct Search {
    key: Expr,
    done: bool,
}

impl Search {
    pub(super) fn start(key: &Expr) -> Search {
        MEMO.with(|m| m.borrow_mut().open.push(Asked::default()));
        Search {
            key: key.clone(),
            done: false,
        }
    }

    pub(super) fn finish(mut self, integrand: &Expr, symbol: &Expr, rule: &RuleRef) {
        self.done = true;
        MEMO.with(|m| {
            let mut m = m.borrow_mut();
            let mut asked = m.open.pop().expect("pushed at the start");
            asked.refused.remove(&self.key);
            asked.entered.insert(self.key.clone());
            let Some(outer) = m.open.last_mut() else {
                m.answers.clear();
                return;
            };
            outer.add(&asked);
            if m.on && !asked.unknown {
                let answer = Answer {
                    integrand: integrand.clone(),
                    symbol: symbol.clone(),
                    rule: rule.clone(),
                    asked,
                };
                let kept = m.answers.entry(self.key.clone()).or_default();
                kept.push(Rc::new(answer));
            }
        });
    }
}

impl Drop for Search {
    fn drop(&mut self) {
        if self.done {
            return;
        }
        MEMO.with(|m| {
            let mut m = m.borrow_mut();
            m.open.pop();
            match m.open.last_mut() {
                Some(outer) => outer.unknown = true,
                None => m.answers.clear(),
            }
        });
    }
}

/// The kept answer for an integral which is not being worked on.
pub(super) fn answer(key: &Expr, integrand: &Expr, symbol: &Expr) -> Option<RuleRef> {
    let kept = MEMO.with(|m| {
        let m = m.borrow();
        m.on.then(|| m.answers.get(key).cloned()).flatten()
    })?;
    let same = |a: &&Rc<Answer>| super::with_state(|s| a.asked.same_in(s));
    let found = kept.iter().find(same)?;
    let rule = if found.symbol == *symbol {
        (found.integrand == *integrand).then(|| found.rule.clone())
    } else {
        Renaming::new(&found.symbol, symbol).and_then(|r| {
            let same = r.expr(&found.integrand)? == *integrand;
            if same { r.rule(&found.rule) } else { None }
        })
    }?;
    super::with_state(|s| {
        for (u, (n, _)) in &found.asked.uses {
            *s.parts_u_cache.entry(u.clone()).or_insert(0) += n;
        }
    });
    with_innermost(|a| a.add(&found.asked));
    Some(rule)
}

/// One dummy variable in place of another of the same name.
struct Renaming {
    there: PyDict<Expr, Expr>,
    back: PyDict<Expr, Expr>,
}

impl Renaming {
    fn new(old: &Expr, new: &Expr) -> Option<Renaming> {
        let about = |e: &Expr| {
            let items = e.symbol_data()?.assumptions0_items();
            Some(format!("{} {items:?}", e.symbol_data()?.name))
        };
        let alike = old.is_cls(C::Dummy) && new.is_cls(C::Dummy) && about(old) == about(new);
        alike.then(|| Renaming {
            there: [(old.clone(), new.clone())].into_iter().collect(),
            back: [(new.clone(), old.clone())].into_iter().collect(),
        })
    }

    /// None if an expression that was left unevaluated would change.
    fn expr(&self, e: &Expr) -> Option<Expr> {
        let renamed = e.xreplace(&self.there);
        (renamed.xreplace(&self.back) == *e).then_some(renamed)
    }

    fn field(&self, f: &Field) -> Option<Field> {
        Some(match f {
            Field::None | Field::Int(_) | Field::Bool(_) => f.clone(),
            Field::Expr(e) => Field::Expr(self.expr(e)?),
            Field::Exprs(v) => Field::Exprs(v.iter().map(|e| self.expr(e)).collect::<Option<_>>()?),
            Field::Rule(r) => Field::Rule(self.rule(r)?),
            Field::Rules(v) => Field::Rules(v.iter().map(|r| self.rule(r)).collect::<Option<_>>()?),
            Field::Cases(v) => Field::Cases(
                v.iter()
                    .map(|(r, c)| Some((self.rule(r)?, self.field(c)?)))
                    .collect::<Option<_>>()?,
            ),
        })
    }

    fn rule(&self, r: &Rule) -> Option<RuleRef> {
        let fields = r.fields.iter().map(|f| self.field(f));
        Some(Rule::new(
            r.class,
            self.field(&r.integrand)?,
            self.field(&r.variable)?,
            fields.collect::<Option<_>>()?,
        ))
    }
}
