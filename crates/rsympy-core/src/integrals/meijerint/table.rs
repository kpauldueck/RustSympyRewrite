//! The lookup table of `_create_lookup_table`: function -> meijerg.
//!
//! The formulas are in `generated_meijerint.rs`, encoded; each is parsed
//! when a function of its type is looked up.

use std::collections::HashMap;
use std::sync::{Arc, LazyLock};

use super::gfun::meijerg;
use crate::basic::Pattern;
use crate::error::not_ported;
use crate::expr::{Expr, WildProperty};
use crate::functions::complexes::unpolarify;
use crate::functions::factorials::factorial;
use crate::generated::CLASSES;
use crate::generated_meijerint::{TABLE, Z_INDEX};
use crate::matching::Repl;
use crate::numbers::s;
use crate::symbol::{dummy_with_index, wild_with};
use crate::testing::parse;

/// One formula as generated: `(formula, terms, cond, hint)`.
pub(crate) struct Formula {
    pub formula: &'static str,
    pub terms: Terms,
    /// `None`: Python's `True`.
    pub cond: Option<&'static str>,
    pub hint: Hint,
}

/// The terms: factors and G-functions, or a function making them from what
/// the wilds matched.
#[derive(Clone, Copy)]
pub(crate) enum Terms {
    List(&'static [(&'static str, &'static str)]),
    /// `make_log1`, for `log(t)**n*Heaviside(1 - t)`
    Log1,
    /// `make_log2`, for `log(t)**n*Heaviside(t - 1)`
    Log2,
    /// `make_log3`, for `log(t)**n`
    Log3,
}

#[derive(Clone, Copy, PartialEq)]
pub(crate) enum Hint {
    True,
    /// `Not(IsNonPositiveInteger(a))`
    NotNonPositiveInteger,
}

impl Hint {
    /// `hint.subs(subs) == False`.
    pub fn is_false(self, subs: &Repl) -> bool {
        if self == Hint::True {
            return false;
        }
        let Some(a) = subs.get(&*A) else {
            return false;
        };
        // IsNonPositiveInteger.eval(arg)
        let arg = unpolarify(a, false);
        arg.is_Integer() && !arg.p().is_positive()
    }
}

/// `z`, the module's dummy.
pub(super) static Z: LazyLock<Expr> = LazyLock::new(|| dummy_with_index("z", Z_INDEX, &[]));

/// `wild(n)`: `Wild(n, exclude=[z])`.
fn wild(n: &str) -> Expr {
    wild_with(n, vec![Pattern::Expr(Z.clone())], vec![], &[])
}

static A: LazyLock<Expr> = LazyLock::new(|| wild("a"));

/// `Wild('n', properties=[lambda x: x.is_Integer and x > 0])`.
static N: LazyLock<Expr> = LazyLock::new(|| {
    let property = WildProperty::new("positive Integer", |x| {
        x.is_Integer() && x.p().is_positive()
    });
    wild_with("n", vec![], vec![property], &[])
});

/// `t = p*z**q`.
static T: LazyLock<Expr> = LazyLock::new(|| wild("p") * Z.pow(&wild("q")));

/// A parsed formula. The terms wait until they are needed.
pub(super) struct Row {
    pub formula: Expr,
    terms: Terms,
    pub cond: Option<Expr>,
    pub hint: Hint,
}

impl Row {
    /// `terms`, or `terms(subs)`.
    pub fn terms(&self, subs: &Repl) -> Vec<(Expr, Expr)> {
        let n = || {
            let n = subs.get(&*N).expect("n matched").p();
            match n.as_i64() {
                Some(i) if i < 1 << 12 => i,
                _ => not_ported("meijerint: log to a huge power"),
            }
        };
        let repeat = |e: Expr, k: i64| vec![e; k as usize];
        let (zero, one) = (s::zero(), s::one());
        let log1 = |n: i64| {
            let sign = s::negative_one().pow(&Expr::integer(n));
            let g = meijerg(
                vec![],
                repeat(one.clone(), n + 1),
                repeat(zero.clone(), n + 1),
                vec![],
                T.clone(),
            );
            (sign * factorial(&Expr::integer(n)), g)
        };
        let log2 = |n: i64| {
            let g = meijerg(
                repeat(one.clone(), n + 1),
                vec![],
                vec![],
                repeat(zero.clone(), n + 1),
                T.clone(),
            );
            (factorial(&Expr::integer(n)), g)
        };
        match self.terms {
            Terms::List(l) => l.iter().map(|(fac, g)| (parse(fac), parse(g))).collect(),
            Terms::Log1 => vec![log1(n())],
            Terms::Log2 => vec![log2(n())],
            Terms::Log3 => vec![log1(n()), log2(n())],
        }
    }
}

/// `_lookup_table.get(key)` for a `_mytype(f, z)`.
pub(super) fn lookup(key: &[Pattern]) -> Option<Arc<Vec<Row>>> {
    type Rows = HashMap<Vec<&'static str>, Arc<Vec<Row>>>;
    static PARSED: LazyLock<std::sync::Mutex<Rows>> = LazyLock::new(Default::default);

    let names: Option<Vec<&'static str>> = key
        .iter()
        .map(|t| match t {
            Pattern::Class(c) => Some(CLASSES[*c as usize].name),
            _ => None,
        })
        .collect();
    let names = names?;
    let (_, formulas) = TABLE.iter().find(|(k, _)| *k == names.as_slice())?;
    if let Some(rows) = PARSED.lock().expect("no panic while held").get(&names) {
        return Some(rows.clone());
    }
    let rows = formulas.iter().map(|f| Row {
        formula: match f.terms {
            Terms::List(_) => parse(f.formula),
            // the property of the wild n
            _ => {
                let plain = crate::symbol::wild("n", &[]);
                parse(f.formula).xreplace(&[(plain, N.clone())].into_iter().collect())
            }
        },
        terms: f.terms,
        cond: f.cond.map(parse),
        hint: f.hint,
    });
    let rows = Arc::new(rows.collect());
    let mut parsed = PARSED.lock().expect("no panic while held");
    parsed.insert(names, Arc::clone(&rows));
    Some(rows)
}

