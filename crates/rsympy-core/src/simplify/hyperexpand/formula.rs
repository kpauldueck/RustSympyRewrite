//! `Formula` and `MeijerFormula`, their collections, and how a formula is
//! found for a function.

use crate::basic::Pattern;
use crate::compare::py_sort_by;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{Hints, ceiling, floor};
use crate::generated_hyperexpand::{FORMULAE, FormulaRow, MEIJER_FORMULAE, MeijerRow};
use crate::linear::linear_coeffs;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::py::PyDict;
use crate::solver_calls;
use crate::symbol::dummy;
use crate::testing::parse;

use super::deps::{poly_of, simplify_to_number, subs_dict};
use super::functions::{
    GFunction, HyperFunction, bucket, is_positive_number, is_zero, mod1, sift, sift_mod1,
};
use super::matrix::Mat;
use super::operators::x;

/// `Formula`: a hypergeometric function in closed form. With the functions
/// `B`, `func(z) = C*B` and `z*dB/dz = M*B`.
#[derive(Clone, Debug)]
pub struct Formula {
    pub func: HyperFunction,
    pub z: Expr,
    pub symbols: Vec<Expr>,
    pub b: Mat,
    pub c: Mat,
    pub m: Mat,
}

impl Formula {
    /// `Formula(func, z, None, [], B, C, M)`.
    pub fn with_basis(func: HyperFunction, z: Expr, b: Mat, c: Mat, m: Mat) -> Formula {
        Formula {
            func,
            z,
            symbols: vec![],
            b,
            c,
            m,
        }
    }

    /// `Formula(func, z, res, symbols)`: `_compute_basis(res)`.
    pub fn from_closed_form(
        func: HyperFunction,
        z: &Expr,
        res: &Expr,
        symbols: &[Expr],
    ) -> Formula {
        let x = &x();
        let afactors = mul(func.ap.iter().map(|a| x + a).collect());
        let bfactors = mul(func.bq.iter().map(|b| x + b - 1).collect());
        let poly = poly_of(&(x * bfactors - z * afactors), x);

        let n = poly.degree(0).map_or(0, |d| d as usize) - 1;
        let mut b = vec![res.clone()];
        for _ in 0..n {
            b.push(z * b[b.len() - 1].diff(z));
        }

        let mut m = Mat::new(n + 1, n + 1, vec![s::zero(); (n + 1) * (n + 1)]);
        for i in 0..n {
            m.set(i, i + 1, s::one());
        }
        let mut l = poly.all_coeffs();
        let lead = l.remove(0);
        l.reverse();
        // -Matrix([l])/lead
        let inverse = s::one() / &lead;
        for (j, c) in l.iter().enumerate() {
            let negated = ops::mul(c, &s::negative_one());
            m.set(n, j, ops::mul(&negated, &inverse));
        }
        let symbols = symbols.iter().filter(|x| func.has(x)).cloned().collect();
        Formula {
            func,
            z: z.clone(),
            symbols,
            b: Mat::column(b),
            c: Mat::first_unit_row(n + 1),
            m,
        }
    }

    /// `self.closed_form`.
    pub fn closed_form(&self) -> Expr {
        self.c.dot(&self.b)
    }
}

/// Puts a collection's own Dummies in the place of `@a`, ... in a table text.
struct Names(Vec<(&'static str, Expr)>);

impl Names {
    /// New Dummies, in this order.
    fn new(names: &[&'static str]) -> Names {
        Names(names.iter().map(|n| (*n, dummy(Some(n), &[]))).collect())
    }

    fn get(&self, name: &str) -> Expr {
        let found = self.0.iter().find(|(n, _)| *n == name);
        found.expect("a Dummy of the tables").1.clone()
    }

    fn expr(&self, text: &str) -> Expr {
        if !text.contains('@') {
            return parse(text);
        }
        if let Some(name) = text.strip_prefix('@')
            && name.bytes().all(|c| c.is_ascii_alphabetic())
        {
            return self.get(name);
        }
        let mut out = String::with_capacity(4 * text.len());
        let mut rest = text;
        while let Some(i) = rest.find('@') {
            out.push_str(&rest[..i]);
            rest = &rest[i + 1..];
            let end = rest
                .find(|c: char| !c.is_ascii_alphabetic())
                .unwrap_or(rest.len());
            out.push_str(&crate::testing::encode(&self.get(&rest[..end])));
            rest = &rest[end..];
        }
        out.push_str(rest);
        parse(&out)
    }

    fn exprs(&self, texts: &[&str]) -> Vec<Expr> {
        texts.iter().map(|t| self.expr(t)).collect()
    }
}

/// A formula of the knowledge base. Its matrices are read when they are
/// needed.
pub struct Entry {
    row: &'static FormulaRow,
    pub func: HyperFunction,
    pub symbols: Vec<Expr>,
}

/// `FormulaCollection`: the formulae to use as origins.
pub struct FormulaCollection {
    names: Names,
    pub formulae: Vec<Entry>,
}

impl Default for FormulaCollection {
    fn default() -> Self {
        FormulaCollection::new()
    }
}

impl FormulaCollection {
    /// `FormulaCollection()`.
    pub fn new() -> FormulaCollection {
        let names = Names::new(&["a", "b", "c", "z"]);
        let formulae = FORMULAE
            .iter()
            .map(|row| Entry {
                row,
                func: HyperFunction {
                    ap: names.exprs(row.ap),
                    bq: names.exprs(row.bq),
                },
                symbols: row.symbols.iter().map(|n| names.get(n)).collect(),
            })
            .collect();
        FormulaCollection { names, formulae }
    }

    /// The `Formula` of an entry.
    pub fn formula(&self, e: &Entry) -> Formula {
        let n = e.row.b.len();
        Formula {
            func: e.func.clone(),
            z: self.names.get("z"),
            symbols: e.symbols.clone(),
            b: Mat::column(self.names.exprs(e.row.b)),
            c: Mat::row(self.names.exprs(e.row.c)),
            m: Mat::new(n, n, self.names.exprs(e.row.m)),
        }
    }

    /// The origins for `func`, best first: a formula of the collection and
    /// the values of its symbols (none for a concrete formula).
    pub fn candidates(&self, func: &HyperFunction) -> Vec<Candidate<'_>> {
        let sizes = func.sizes();
        let inv = func.build_invariants();
        let same_size = |e: &&Entry| e.func.sizes() == sizes;
        // concrete_formulae[sizes][inv]: a later formula takes the place of
        // an earlier one
        let concrete = self
            .formulae
            .iter()
            .rfind(|e| same_size(e) && e.symbols.is_empty() && e.func.build_invariants() == inv);
        if let Some(entry) = concrete {
            return vec![Candidate {
                entry,
                repl: PyDict::new(),
                func: entry.func.clone(),
            }];
        }

        // We don't have a concrete formula. Try to instantiate.
        let mut possible = Vec::new();
        for entry in self.formulae.iter().filter(same_size) {
            if entry.symbols.is_empty() {
                continue;
            }
            for repl in entry.find_instantiations(func) {
                let func2 = entry.func.xreplace(&repl);
                if !func2.is_suitable_origin() {
                    continue;
                }
                let Some(diff) = func2.difficulty(func) else {
                    continue;
                };
                let candidate = Candidate {
                    entry,
                    repl,
                    func: func2,
                };
                possible.push((diff, candidate));
            }
        }

        // find the nearest origin
        py_sort_by(&mut possible, |a, b| ops::lt(&a.0, &b.0).truthy());
        possible.into_iter().map(|(_, c)| c).collect()
    }

    /// `self.lookup_origin(func)`: an origin for the suitable target `func`.
    pub fn lookup_origin(&self, func: &HyperFunction) -> Option<Formula> {
        for c in self.candidates(func) {
            let f = self.formula(c.entry);
            if c.entry.symbols.is_empty() {
                return Some(f);
            }
            let repl: Vec<(Expr, Expr)> = c.repl.into_iter().collect();
            let subs = |m: &Mat| m.applyfunc(|e| subs_dict(e, &repl));
            let f2 = Formula::with_basis(c.func, f.z, subs(&f.b), subs(&f.c), subs(&f.m));
            let bad = |m: &Mat| m.entries.iter().any(has_infinity);
            if !(bad(&f2.b) || bad(&f2.m) || bad(&f2.c)) {
                return Some(f2);
            }
        }
        None
    }
}

/// `e.has(S.NaN, oo, -oo, zoo)`.
pub(super) fn has_infinity(e: &Expr) -> bool {
    crate::basic::has(
        e,
        &[
            Pattern::Expr(s::nan()),
            Pattern::Expr(s::infinity()),
            Pattern::Expr(s::negative_infinity()),
            Pattern::Expr(s::complex_infinity()),
        ],
    )
}

/// One of the origins [`FormulaCollection::candidates`] finds.
pub struct Candidate<'a> {
    pub entry: &'a Entry,
    pub repl: PyDict<Expr, Expr>,
    /// The entry's function with `repl` put in.
    pub func: HyperFunction,
}

/// `itertools.product(*lists)`.
fn cartesian(lists: &[Vec<Expr>]) -> Vec<Vec<Expr>> {
    lists.iter().fold(vec![vec![]], |acc, l| {
        acc.iter()
            .flat_map(|head| {
                l.iter().map(move |x| {
                    let mut v = head.clone();
                    v.push(x.clone());
                    v
                })
            })
            .collect()
    })
}

impl Entry {
    /// `self.find_instantiations(func)`: values of the free symbols that may
    /// make the formula's function match `func`.
    ///
    /// SymPy goes over the residue classes of a trial as a `set`, so when a
    /// trial does not match, how many of its shifts are looked at before the
    /// loop stops depends on the hash seed. Those shifts only widen the
    /// range of trials, by ones that are further away than the best.
    pub fn find_instantiations(&self, func: &HyperFunction) -> Vec<PyDict<Expr, Expr>> {
        let (ap, bq) = (&func.ap, &func.bq);
        if func.sizes() != self.func.sizes() {
            raise(
                ErrorKind::TypeError,
                "Cannot instantiate other number of parameters",
            );
        }
        let symbol_values: Vec<Vec<Expr>> = self
            .symbols
            .iter()
            .map(|a| {
                if self.func.ap.contains(a) {
                    ap.clone()
                } else if self.func.bq.contains(a) {
                    bq.clone()
                } else {
                    raise(
                        ErrorKind::ValueError,
                        format!(
                            "At least one of the parameters of the formula must be equal to {a}"
                        ),
                    )
                }
            })
            .collect();
        let (abuckets, bbuckets) = (sift_mod1(ap), sift_mod1(bq));
        let mut critical_values: Vec<Vec<Expr>> = vec![vec![s::zero()]; self.symbols.len()];
        let mut result = Vec::new();
        let n = dummy(None, &[]);
        for values in cartesian(&symbol_values) {
            let repl: PyDict<Expr, Expr> = self.symbols.iter().cloned().zip(values).collect();
            let symb_a = sift(&self.func.ap, |x| mod1(&x.xreplace(&repl)));
            let symb_b = sift(&self.func.bq, |x| mod1(&x.xreplace(&repl)));
            for (known, obucket) in [(&abuckets, &symb_a), (&bbuckets, &symb_b)] {
                let more = obucket.keys().filter(|k| !known.contains_key(*k));
                for m in known.keys().chain(more) {
                    let (targets, exprs) = (bucket(known, m), bucket(obucket, m));
                    if targets.len() != exprs.len() {
                        break;
                    }
                    for (a, vals) in self.symbols.iter().zip(&mut critical_values) {
                        let value = repl.get(a).expect("a value for each symbol");
                        if !value.free_symbols().is_empty() {
                            continue;
                        }
                        let mut repl0 = repl.clone();
                        repl0.insert(a.clone(), value + &n);
                        for e in exprs.iter().filter(|e| e.has(a)) {
                            for target in targets {
                                vals.push(solve_shift(&(e.xreplace(&repl0) - target), &n));
                            }
                        }
                    }
                }
            }
            let ranges: Vec<Vec<Expr>> = self
                .symbols
                .iter()
                .zip(&critical_values)
                .map(|(a, vals)| {
                    let a0 = repl.get(a).expect("a value for each symbol");
                    let (min, max) = (floor(&extreme(vals, false)), ceiling(&extreme(vals, true)));
                    let (Some(min), Some(max)) = (int(&min), int(&max)) else {
                        not_ported("find_instantiations: a range of this size")
                    };
                    (min..=max).map(|n| a0 + n).collect()
                })
                .collect();
            for l in cartesian(&ranges) {
                result.push(self.symbols.iter().cloned().zip(l).collect());
            }
        }
        result
    }
}

fn int(e: &Expr) -> Option<i64> {
    e.as_int()?.as_i64().filter(|i| i.abs() < 1 << 20)
}

/// `max(vals)` or `min(vals)`.
fn extreme(vals: &[Expr], max: bool) -> Expr {
    let better = |a: &Expr, b: &Expr| {
        if max {
            ops::gt(a, b).truthy()
        } else {
            ops::lt(a, b).truthy()
        }
    };
    let first = vals[0].clone();
    vals[1..]
        .iter()
        .fold(first, |m, v| if better(v, &m) { v.clone() } else { m })
}

/// `n0, = solve(eq, n)`
fn solve_shift(eq: &Expr, n: &Expr) -> Expr {
    let expanded = eq.expand(true, &Hints::default());
    if let Some([c, d]) = linear_coeffs(&expanded, std::slice::from_ref(n)).as_deref()
        && c.is_Rational()
        && !is_zero(c)
        && d.is_Rational()
    {
        return -(d / c);
    }
    match solver_calls::solve_one(eq, n).as_slice() {
        [n0] if n0.free_symbols().is_empty() => n0.clone(),
        [_] => raise(ErrorKind::ValueError, "Value should not be true"),
        v => raise(
            ErrorKind::ValueError,
            format!("expected 1 value to unpack, got {}", v.len()),
        ),
    }
}

// ---------------------------------------------------------------------------
// Meijer G-functions

/// `MeijerFormula`: a Meijer G-function in closed form (B, C and M as in
/// [`Formula`]).
#[derive(Clone, Debug)]
pub struct MeijerFormula {
    pub func: GFunction,
    pub z: Expr,
    pub symbols: Vec<Expr>,
    pub b: Mat,
    pub c: Mat,
    pub m: Mat,
}

impl MeijerFormula {
    /// `self.closed_form`.
    pub fn closed_form(&self) -> Expr {
        self.c.dot(&self.b)
    }
}

/// `MeijerFormulaCollection`.
pub struct MeijerFormulaCollection {
    names: Names,
}

impl Default for MeijerFormulaCollection {
    fn default() -> Self {
        MeijerFormulaCollection::new()
    }
}

impl MeijerFormulaCollection {
    /// `MeijerFormulaCollection()`.
    pub fn new() -> MeijerFormulaCollection {
        MeijerFormulaCollection {
            names: Names::new(&["a", "b", "c", "z", "rho"]),
        }
    }

    fn func(&self, row: &MeijerRow) -> GFunction {
        GFunction {
            an: self.names.exprs(row.an),
            ap: self.names.exprs(row.ap),
            bm: self.names.exprs(row.bm),
            bq: self.names.exprs(row.bq),
        }
    }

    /// The formulae, in the order `add_meijerg_formulae` makes them.
    pub fn formulae(&self) -> Vec<MeijerFormula> {
        MEIJER_FORMULAE.iter().map(|r| self.formula(r)).collect()
    }

    /// The names of the matchers of the formulae, and the symbols that they
    /// use.
    pub(crate) fn matchers(&self) -> Vec<(&'static str, Vec<(&'static str, Expr)>)> {
        let of = |r: &MeijerRow| {
            let names: &[&str] = match r.matcher {
                "detect_uppergamma" => &["a", "rho"],
                _ => &["a"],
            };
            let symbols = names.iter().map(|n| (*n, self.names.get(n)));
            (r.matcher, symbols.collect())
        };
        MEIJER_FORMULAE.iter().map(of).collect()
    }

    fn formula(&self, row: &MeijerRow) -> MeijerFormula {
        let n = row.b.len();
        MeijerFormula {
            func: self.func(row),
            z: self.names.get("z"),
            symbols: row.symbols.iter().map(|n| self.names.get(n)).collect(),
            b: Mat::column(self.names.exprs(row.b)),
            c: Mat::row(self.names.exprs(row.c)),
            m: Mat::new(n, n, self.names.exprs(row.m)),
        }
    }

    /// The first formula whose matcher takes `func`: its row, the values of
    /// its symbols by name, and the function it then is of.
    fn matching(&self, func: &GFunction) -> Option<(&'static MeijerRow, Match)> {
        MEIJER_FORMULAE.iter().find_map(|row| {
            let signature = (row.an.len(), row.ap.len(), row.bm.len(), row.bq.len());
            if func.signature() != signature {
                return None;
            }
            let found = match row.matcher {
                "detect_uppergamma" => detect_uppergamma(func),
                "detect_3113" => detect_3113(func),
                m => not_ported(format!("the matcher {m} of a MeijerFormula")),
            };
            Some((row, found?))
        })
    }

    /// `self.lookup_origin(func)`: a formula that (almost) matches `func`.
    pub fn lookup_origin(&self, func: &GFunction) -> Option<MeijerFormula> {
        let (row, (values, newfunc)) = self.matching(func)?;
        let f = self.formula(row);
        let values: Vec<(Expr, Expr)> = values
            .into_iter()
            .map(|(n, v)| (self.names.get(n), v))
            .collect();
        let subs = |m: &Mat| m.applyfunc(|e| subs_dict(e, &values));
        Some(MeijerFormula {
            func: newfunc,
            z: f.z,
            symbols: vec![],
            b: subs(&f.b),
            c: subs(&f.c),
            m: subs(&f.m),
        })
    }
}

/// What a matcher returns: the values of the symbols, and the function.
pub type Match = (Vec<(&'static str, Expr)>, GFunction);

/// `_mod1(x.simplify())`.
fn mod1_simplified(x: &Expr) -> Expr {
    mod1(&simplify_to_number(x))
}

/// `detect_uppergamma(func)`.
pub fn detect_uppergamma(func: &GFunction) -> Option<Match> {
    let x = &func.an[0];
    let (mut y, mut z) = (&func.bm[0], &func.bm[1]);
    let mut swapped = false;
    if !mod1_simplified(&(x - y)).truthy() {
        swapped = true;
        (y, z) = (z, y);
    }
    if mod1_simplified(&(x - z)).truthy() || is_positive_number(&(x - z)) {
        return None;
    }
    let l = if swapped {
        [x.clone(), y.clone()]
    } else {
        [y.clone(), x.clone()]
    };
    Some((
        vec![("rho", y.clone()), ("a", x - y)],
        GFunction::new(std::slice::from_ref(x), &[], &l, &[]),
    ))
}

/// `detect_3113(func)`: https://functions.wolfram.com/07.34.03.0984.01
pub fn detect_3113(func: &GFunction) -> Option<Match> {
    let x = &func.an[0];
    let [u, v, w] = &func.bm[..] else {
        unreachable!("the signature is checked")
    };
    let (half, zero) = (s::half(), s::zero());
    let whole = |a: &Expr, b: &Expr| is_zero(&mod1_simplified(&(a - b)));
    let (sig, x1, x2, y) = if whole(u, v) {
        if whole(v, w) {
            return None;
        }
        ([&half, &half, &zero], u, v, w)
    } else if whole(x, u) {
        ([&half, &zero, &half], u, w, v)
    } else {
        ([&zero, &half, &half], v, w, u)
    };

    if !whole(x, x1)
        || !whole(x, x2)
        || mod1_simplified(&(x - y)) != half
        || is_positive_number(&(x - x1))
        || is_positive_number(&(x - x2))
    {
        return None;
    }

    let bm = sig.map(|t| x - &half + t);
    Some((
        vec![("a", x.clone())],
        GFunction::new(std::slice::from_ref(x), &[], &bm, &[]),
    ))
}
