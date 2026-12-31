//! The classes of `sympy.logic.boolalg` as function heads (their
//! construction, derivative and rewrites), and the functions of the module
//! that compare whole Boolean expressions: `truth_table`, `bool_map`.

use super::boolalg::{
    and, convert_to_vars_pos, convert_to_vars_sop, ibin, is_literal, nand, new_boolfunc, nor, not,
    or, product01, simplify_logic,
};
use crate::compare::ordered;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::Head;
use crate::functions::piecewise::piecewise;
use crate::generated::{ClassId, Tag};
use crate::numbers::s;
use crate::py::PyDict;
use rsympy_num::InOrder;
use rsympy_num::Int;

// ===========================================================================
// The heads
// ===========================================================================

/// The head of a `BooleanFunction` class.
pub struct BoolHead(ClassId);

static HEADS: [BoolHead; 11] = [
    BoolHead(ClassId::And),
    BoolHead(ClassId::Or),
    BoolHead(ClassId::Not),
    BoolHead(ClassId::Xor),
    BoolHead(ClassId::Nand),
    BoolHead(ClassId::Nor),
    BoolHead(ClassId::Xnor),
    BoolHead(ClassId::Implies),
    BoolHead(ClassId::Equivalent),
    BoolHead(ClassId::ITE),
    BoolHead(ClassId::Exclusive),
];

/// The head of `cls`, when `cls` is a `BooleanFunction`.
pub fn head(cls: ClassId) -> Option<&'static dyn Head> {
    HEADS
        .iter()
        .find(|h| h.0 == cls)
        .map(|h| h as &'static dyn Head)
}

impl Head for BoolHead {
    fn class_id(&self) -> ClassId {
        self.0
    }

    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        new_boolfunc(self.0, args, evaluate)
    }

    /// `BooleanFunction._eval_derivative(x)`.
    fn eval_derivative(&self, e: &Expr, x: &Expr) -> Option<Expr> {
        if crate::relational::binary_symbols(e).contains(x) {
            let at = |v: Expr| e.subs(x, &v);
            let cond = crate::relational::equality(&at(s::zero()), &at(s::one()));
            Some(piecewise(vec![(s::zero(), cond), (s::one(), s::true_())]))
        } else if e.free_symbols().contains(x) {
            // not implemented
            None
        } else {
            Some(s::zero())
        }
    }
}

// ===========================================================================
// Rewrites
// ===========================================================================

type Hints = crate::functions::Hints;

/// `And._eval_rewrite_as_Nor`.
pub(crate) fn and_rewrite_nor(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(nor(e.args().iter().map(not).collect()))
}

/// `Or._eval_rewrite_as_Nand`.
pub(crate) fn or_rewrite_nand(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(nand(e.args().iter().map(not).collect()))
}

/// `_get_odd_parity_terms(n)` and `_get_even_parity_terms(n)`: the terms
/// of `n` zeros and ones whose sum is `parity` modulo 2.
fn parity_terms(n: usize, parity: i64) -> impl Iterator<Item = Vec<i64>> {
    (0..1i64 << n)
        .map(move |i| ibin(&Int::from(i), n))
        .filter(move |e| e.iter().sum::<i64>() % 2 == parity)
}

/// `Xor._eval_rewrite_as_Or`.
pub(crate) fn xor_rewrite_or(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a = e.args();
    let terms = parity_terms(a.len(), 1);
    Some(or(terms.map(|x| convert_to_vars_sop(&x, a)).collect()))
}

/// `Xor._eval_rewrite_as_And`.
pub(crate) fn xor_rewrite_and(e: &Expr, _args: &[Expr], _h: &Hints) -> Option<Expr> {
    let a = e.args();
    let terms = parity_terms(a.len(), 0);
    Some(and(terms.map(|x| convert_to_vars_pos(&x, a)).collect()))
}

/// `ITE._eval_rewrite_as_Piecewise`.
pub(crate) fn ite_rewrite_piecewise(_e: &Expr, args: &[Expr], _h: &Hints) -> Option<Expr> {
    Some(piecewise(vec![
        (args[1].clone(), args[0].clone()),
        (args[2].clone(), s::true_()),
    ]))
}

// ===========================================================================
// truth_table, bool_map
// ===========================================================================

/// `list(truth_table(expr, variables))`: the values of `variables` (in the
/// order of their binary numbers) and what `expr` is there. Empty when
/// `expr` is neither a BooleanFunction nor a literal.
pub fn truth_table(expr: &Expr, variables: &[Expr]) -> Vec<(Vec<i64>, Expr)> {
    if !expr.is_a(Tag::BooleanFunction) && !is_literal(expr) {
        return Vec::new();
    }
    product01(variables.len())
        .into_iter()
        .map(|term| {
            let values: PyDict<Expr, Expr> = variables
                .iter()
                .cloned()
                .zip(term.iter().map(|&b| Expr::integer(b)))
                .collect();
            let value = expr.xreplace(&values);
            (term, value)
        })
        .collect()
}

/// A fingerprint of `_finger`: how often the symbol is an argument, a
/// negated one, an argument of an inner function, a negated one there, and
/// `(size, number of Nots, count)` of the inner functions with it.
pub type Finger = ([i64; 4], Vec<(usize, usize, i64)>);

/// The counts of a symbol, and those of inner functions by (size, Nots).
type Counts = ([i64; 4], PyDict<(usize, usize), i64>);

/// `d[x]`, which raises for the argument of a Not that is no symbol.
fn count<'a>(d: &'a mut PyDict<Expr, Counts>, x: &Expr) -> &'a mut Counts {
    d.get_mut(x)
        .unwrap_or_else(|| raise(ErrorKind::KeyError, x.to_string()))
}

/// `_finger(eq)`: the symbols of `eq` by fingerprint.
pub fn finger(eq: &Expr) -> PyDict<Finger, Vec<Expr>> {
    let mut d: PyDict<Expr, Counts> = eq
        .free_symbols()
        .into_iter()
        .map(|f| (f, ([0; 4], PyDict::new())))
        .collect();
    for a in eq.args() {
        if a.is_Symbol() {
            count(&mut d, a).0[0] += 1;
        } else if a.cls() == ClassId::Not {
            count(&mut d, a.arg(0)).0[1] += 1;
        } else {
            let nots = a
                .args()
                .iter()
                .filter(|ai| ai.cls() == ClassId::Not)
                .count();
            let o = (a.args().len(), nots);
            for ai in a.args() {
                if ai.is_Symbol() {
                    let v = count(&mut d, ai);
                    v.0[2] += 1;
                    let n = v.1.get(&o).copied().unwrap_or(0);
                    v.1.insert(o, n + 1);
                } else if ai.cls() == ClassId::Not {
                    count(&mut d, ai.arg(0)).0[3] += 1;
                } else {
                    raise(
                        ErrorKind::NotImplementedError,
                        "unexpected level of nesting",
                    );
                }
            }
        }
    }
    // ordered(d.items()): by the number of nodes, which the inner sizes
    // decide, then by symbol
    let mut keys = ordered(d.keys().cloned().collect());
    keys.in_order_by_key(|k| d.get(k).map_or(0, |v| v.1.len()));
    let mut inv: PyDict<Finger, Vec<Expr>> = PyDict::new();
    for k in keys {
        let (counts, inner) = d.get(&k).expect("a key of d");
        let mut inner: Vec<_> = inner.iter().map(|(&(n, m), &j)| (n, m, j)).collect();
        inner.sort_unstable();
        inv.setdefault_with((*counts, inner), Vec::new).push(k);
    }
    inv
}

/// What `bool_map` returns.
#[derive(Debug, Clone)]
pub enum BoolMap {
    /// `None`: different classes or numbers of arguments.
    None,
    /// `False`: no mapping.
    False,
    /// `{}`: nothing to map (both are constants).
    Empty,
    /// The simplified first expression, and the mapping of its symbols.
    Map(Expr, PyDict<Expr, Expr>),
}

/// `bool_map(bool1, bool2)`: `bool1` simplified, and the mapping of its
/// variables that makes it `bool2`.
pub fn bool_map(bool1: &Expr, bool2: &Expr) -> BoolMap {
    let a = simplify_logic(bool1, None, true, false);
    let b = simplify_logic(bool2, None, true, false);
    // match(a, b)
    if a.cls() != b.cls() || a.args().len() != b.args().len() {
        return BoolMap::None;
    }
    let mut matchdict = PyDict::new();
    if a.is_Symbol() {
        matchdict.insert(a.clone(), b);
        return BoolMap::Map(a, matchdict);
    }
    let (f1, f2) = (finger(&a), finger(&b));
    if f1.len() != f2.len() {
        return BoolMap::False;
    }
    for (k, xs) in f1.iter() {
        match f2.get(k) {
            Some(ys) if ys.len() == xs.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    matchdict.insert(x.clone(), y.clone());
                }
            }
            _ => return BoolMap::False,
        }
    }
    if matchdict.is_empty() {
        BoolMap::Empty
    } else {
        BoolMap::Map(a, matchdict)
    }
}
