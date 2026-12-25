//! `sympy.solvers.solvers`: `solve` and its helpers.
//!
//! | file | functions |
//! |---|---|
//! | `mod.rs` | the types, `recast_to_symbols`, `denoms`, `checksol`, `solve` |
//! | `single.rs` | `_solve`, `_vsolve`, `_tsolve`: one equation |
//! | `system.rs` | `_solve_system`, `solve_linear*`, `minsolve_linear_system`, `solve_undetermined_coeffs`, `det_*`, `inv_quick` |
//! | `invert.rs` | `_invert` |
//! | `unrad.rs` | `unrad` |
//! | `nsolve.rs` | `nsolve`, with `lambdify` and `mpmath.findroot` as it uses them |
//! | `routes.rs` | the Python arguments of all of these |
//!
//! SymPy keeps some collections of expressions in `set`s. Here they are
//! lists in first-seen order; where SymPy iterates such a set its result
//! depends on the hash seed, unless it is sorted later (`solve` sorts).

use rsympy_core::assume::fuzzy_and;
use rsympy_core::basic::{Pattern, SubsArgs, atoms, has, has_free, subs};
use rsympy_core::compare::{key_lt, ordered, py_sort_by};
use rsympy_core::error::{not_ported, raise};
use rsympy_core::evalf::{Chop, EvalfOptions, evalf_with, n_with};
use rsympy_core::exprtools::denom;
use rsympy_core::functions::piecewise::piecewise_fold;
use rsympy_core::functions::{abs, exponential, im, re};
use rsympy_core::logic::boolalg::in_true_false;
use rsympy_core::matching::{self, ReplaceOptions, ReplaceQuery, ReplaceValue};
use rsympy_core::numbers::{float_from_f64, s};
use rsympy_core::ops;
use rsympy_core::parsing::eval::sympify_expr;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::polys::poly::Poly;
use rsympy_core::py::PyDict;
use rsympy_core::relational;
use rsympy_core::symbol::dummy;
use rsympy_core::traversal::{Keys, PreorderTraversal, preorder_traversal};
use rsympy_core::{ClassId as C, ErrorKind, Expr, Tag};

use crate::exprs::{check_assumptions_of, is_constant, mexpand, nfloat, sort_key_dict};
use crate::need_solve as need;
use crate::need_solve::solvers as polys;

mod invert;
mod nsolve;
mod routes;
mod single;
mod system;
mod unrad;

pub use invert::invert;
pub(crate) use invert::with_diffx;
pub use nsolve::{Fs, NsolveArgs, NsolveResult, X0, nsolve};
pub(crate) use routes::route;
pub(crate) use single::poly;
pub use single::{solve_one, tsolve, vsolve};
pub use system::{
    det_minor, det_perm, det_quick, inv_quick, minsolve_linear_system, solve_linear,
    solve_linear_system, solve_linear_system_lu, solve_system, solve_undetermined_coeffs,
};
pub use unrad::{UnradFlags, unrad};

/// `{symbol: value}`: one solution.
pub type Sol = PyDict<Expr, Expr>;

/// The `**flags` of `solve`, `checksol` and the functions between them;
/// None is a flag that was not given (`flags.get(name, default)`).
#[derive(Clone, Default)]
pub struct Flags {
    pub dict: Option<bool>,
    pub set: Option<bool>,
    /// `exclude=[...]`: the expressions whose free symbols not to solve for.
    pub exclude: Vec<Expr>,
    /// Default true.
    pub check: Option<bool>,
    /// Default true.
    pub numerical: Option<bool>,
    pub minimal: Option<bool>,
    pub warn: Option<bool>,
    /// Default true.
    pub simplify: Option<bool>,
    /// Default true.
    pub force: Option<bool>,
    /// `Some(false)` leaves Floats alone and `Some(true)` returns
    /// rationals; None returns Floats.
    pub rational: Option<bool>,
    pub manual: Option<bool>,
    pub implicit: Option<bool>,
    pub particular: Option<bool>,
    pub quick: Option<bool>,
    pub cubics: Option<bool>,
    pub quartics: Option<bool>,
    pub quintics: Option<bool>,
    /// Default true.
    pub incomplete: Option<bool>,
    /// `_denominators`.
    pub(crate) denominators: Option<Vec<Expr>>,
    pub(crate) tsolve: bool,
    /// `_unrad`, default true.
    pub(crate) unrad: Option<bool>,
    /// `_split`, default true.
    pub(crate) split: Option<bool>,
    /// Default true.
    pub(crate) bivariate: Option<bool>,
    /// `tsolve_saw`: one list, shared by the nested calls.
    pub(crate) tsolve_saw: Option<std::rc::Rc<std::cell::RefCell<Vec<Expr>>>>,
}

impl Flags {
    /// `flags.get('simplify', True)`, as a bool.
    pub(crate) fn simplify(&self) -> bool {
        self.simplify.unwrap_or(true)
    }
}

/// The first argument of `solve`.
#[derive(Clone, Debug)]
pub enum Eqs {
    /// `f`, no iterable.
    Bare(Expr),
    /// `[f1, f2, ...]`.
    Many(Vec<Expr>),
}

impl From<Expr> for Eqs {
    fn from(e: Expr) -> Eqs {
        match iterable_items(&e) {
            Some(items) => Eqs::Many(items),
            None => Eqs::Bare(e),
        }
    }
}

impl From<Vec<Expr>> for Eqs {
    fn from(v: Vec<Expr>) -> Eqs {
        Eqs::Many(v)
    }
}

/// The symbols given to `solve`.
#[derive(Clone, Debug)]
pub enum Syms {
    /// None: `solve(f)`.
    Free,
    /// `solve(f, x, y)` or `solve(f, [x, y])`.
    Seq(Vec<Expr>),
    /// `solve(f, {x, y})`.
    Set(Vec<Expr>),
}

/// The different things `solve` returns.
#[derive(Clone, Debug)]
pub enum Solution {
    /// An expression: relations, or a Boolean symbol.
    Expr(Expr),
    /// `[value, ...]` for a single symbol. Also the empty list.
    List(Vec<Expr>),
    /// `{symbol: value, ...}`.
    Dict(Sol),
    /// `[{symbol: value, ...}, ...]`.
    Dicts(Vec<Sol>),
    /// `(value, ...)` (from `solve_undetermined_coeffs`).
    Tuple(Vec<Expr>),
    /// `[(value, ...), ...]`.
    Tuples(Vec<Vec<Expr>>),
    /// `([symbol, ...], {(value, ...), ...})`.
    Set(Vec<Expr>, Vec<Vec<Expr>>),
}

impl Solution {
    /// Whether this is an empty list, dict or tuple.
    pub fn is_empty(&self) -> bool {
        match self {
            Solution::Expr(_) => false,
            Solution::List(v) | Solution::Tuple(v) => v.is_empty(),
            Solution::Dict(d) => d.is_empty(),
            Solution::Dicts(v) => v.is_empty(),
            Solution::Tuples(v) => v.is_empty(),
            Solution::Set(..) => false,
        }
    }

    /// The solutions of a call with `dict=True`.
    pub fn into_dicts(self) -> Vec<Sol> {
        match self {
            Solution::Dicts(v) => v,
            Solution::List(v) if v.is_empty() => vec![],
            _ => raise(ErrorKind::TypeError, "solve did not return a list of dicts"),
        }
    }

    /// The solutions of a call with one expression and one symbol.
    pub fn into_list(self) -> Vec<Expr> {
        match self {
            Solution::List(v) => v,
            _ => raise(
                ErrorKind::TypeError,
                "solve did not return a list of values",
            ),
        }
    }
}

// ---------------------------------------------------------------------------
// small things

/// `S.NaN`, `S.Infinity`, `S.NegativeInfinity`, `S.ComplexInfinity`:
/// `numbers._illegal`.
fn is_illegal(e: &Expr) -> bool {
    matches!(
        e.cls(),
        C::NaN | C::Infinity | C::NegativeInfinity | C::ComplexInfinity
    )
}

/// Symbols (or other expressions) as arguments of `has` and the like.
pub(crate) fn patterns(symbols: &[Expr]) -> Vec<Pattern> {
    symbols.iter().cloned().map(Pattern::Expr).collect()
}

/// `set(a) & set(b)`, whether it has anything.
pub(crate) fn intersects(a: &[Expr], b: &[Expr]) -> bool {
    a.iter().any(|x| b.contains(x))
}

/// `s.add(e)` for a set kept as a list.
pub(crate) fn add_unique(set: &mut Vec<Expr>, e: Expr) {
    if !set.contains(&e) {
        set.push(e);
    }
}

/// `set(items)`.
pub(crate) fn unique(items: impl IntoIterator<Item = Expr>) -> Vec<Expr> {
    let mut out = Vec::new();
    for e in items {
        add_unique(&mut out, e);
    }
    out
}

/// `e.subs(d)` for a dict.
pub(crate) fn subs_dict(e: &Expr, d: &Sol) -> Expr {
    let pairs = d.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    subs(e, SubsArgs::Unordered(pairs), false)
}

/// `e.subs([(old, new), ...])`.
pub(crate) fn subs_list(e: &Expr, pairs: Vec<(Expr, Expr)>) -> Expr {
    subs(e, SubsArgs::Sequence(pairs), false)
}

/// The items of a SymPy object that is `iterable`.
pub(crate) fn iterable_items(e: &Expr) -> Option<Vec<Expr>> {
    match e.cls() {
        C::Tuple => Some(e.args().to_vec()),
        C::EmptySet => Some(vec![]),
        C::FiniteSet => Some(rsympy_core::sets::iter::list(e)),
        C::Dict => Some(rsympy_core::containers::dict_keys(e)),
        C::GroebnerBasis => {
            let items = dispatch::iterate(&Obj::Expr(e.clone()));
            Some(items.iter().map(sympify_expr).collect())
        }
        _ if let Some(m) = e.as_mat() => Some(m.flat()),
        _ if e.is_a(Tag::Set) && !matches!(e.cls(), C::Interval | C::Reals) => {
            not_ported(format!("solve with a {}", e.class_name()))
        }
        _ => None,
    }
}

/// `preorder_traversal(e)`.
fn walk(e: &Expr) -> PreorderTraversal<'static> {
    preorder_traversal(e, Keys::None)
}

/// `e.replace(filter, value)`.
pub(crate) fn replace_where(
    e: &Expr,
    filter: &dyn Fn(&Expr) -> bool,
    value: &dyn Fn(&Expr) -> Expr,
) -> Expr {
    matching::replace_where(e, filter, value)
}

/// `e.replace(cls, value)` with a function of one argument.
fn replace_cls(e: &Expr, cls: C, value: &dyn Fn(&Expr) -> Expr) -> Expr {
    let f = |args: &[Expr]| match args {
        [a] => Some(value(a)),
        _ => raise(ErrorKind::TypeError, "takes 1 positional argument"),
    };
    matching::replace(
        e,
        &ReplaceQuery::Type(Pattern::Class(cls)),
        &ReplaceValue::Args(&f),
        ReplaceOptions::default(),
    )
    .0
}

/// `warnings.warn("\n\tWarning: " + text)`. (SymPy breaks the lines of some
/// of these texts at 70 characters.)
fn warn(text: &str) {
    let text = format!("\n\tWarning: {text}");
    rsympy_core::warnings::warn(ErrorKind::UserWarning, text);
}

/// `recast_to_symbols(eqs, symbols)`: the equations and symbols with a
/// Dummy for each of `symbols` that is no Symbol, and `{dummy: original}`.
pub fn recast_to_symbols(eqs: &[Expr], symbols: &[Expr]) -> (Vec<Expr>, Vec<Expr>, Sol) {
    let mut swap_sym = Sol::new();
    let mut i = 0;
    for s in ordered(symbols.to_vec()) {
        if !s.is_a(Tag::Symbol) && !swap_sym.contains_key(&s) {
            swap_sym.insert(s, dummy(Some(&format!("X{i}")), &[]));
            i += 1;
        }
    }
    let new_f = eqs.iter().map(|e| subs_dict(e, &swap_sym)).collect();
    let syms = symbols
        .iter()
        .map(|s| swap_sym.get(s).unwrap_or(s).clone())
        .collect();
    let restore = swap_sym.into_iter().map(|(k, v)| (v, k)).collect();
    (new_f, syms, restore)
}

/// `_ispow(e)`: whether `e` is a Pow or is exp.
pub(crate) fn ispow(e: &Expr) -> bool {
    e.is_a(Tag::Expr) && (e.is_Pow() || exponential::is_exp(e))
}

/// `_simple_dens(f, symbols)`.
pub(crate) fn simple_dens(f: &Expr, symbols: &[Expr]) -> Vec<Expr> {
    // when checking if a denominator is zero, we can just check the
    // base of powers with nonzero exponents since if the base is zero
    // the power will be zero, too. To keep it simple and fast, we
    // limit simplification to exponents that are Numbers
    let mut dens = Vec::new();
    for mut d in denoms(f, Some(symbols)) {
        if d.is_Pow() && d.arg(1).is_Number() {
            if d.arg(1).is_zero() == Some(true) {
                continue; // foo**0 is never 0
            }
            d = d.arg(0).clone();
        }
        add_unique(&mut dens, d);
    }
    dens
}

/// `denoms(eq, *symbols)`: the set of all denominators in `eq` (that
/// contain any of `symbols`, if given), in the order they are found.
pub fn denoms(eq: &Expr, symbols: Option<&[Expr]>) -> Vec<Expr> {
    let mut dens = Vec::new();
    for p in walk(eq) {
        // Here p might be Tuple or Relational
        // Expr subtrees (e.g. lhs and rhs) will be traversed after by pot
        if !p.is_a(Tag::Expr) {
            continue;
        }
        let den = denom(&p);
        if den.is_cls(C::One) {
            continue;
        }
        for d in den.mul_args() {
            add_unique(&mut dens, d);
        }
    }
    if let Some(symbols) = symbols {
        dens.retain(|d| intersects(symbols, &d.free_symbols()));
    }
    dens
}

// ---------------------------------------------------------------------------
// checksol

/// `checksol(f, symbol, sol, **flags)`: whether `symbol = sol` solves
/// `f == 0`; None if that is not known.
pub fn checksol(f: &Expr, symbol: &Expr, sol: &Expr, flags: &Flags) -> Option<bool> {
    let mut d = Sol::new();
    d.insert(symbol.clone(), sol.clone());
    checksol_dict(f, &mut d, flags)
}

/// `checksol([f, ...], sol, **flags)`.
pub fn checksol_many(f: &[Expr], sol: &mut Sol, flags: &Flags) -> Option<bool> {
    if f.is_empty() {
        raise(ErrorKind::ValueError, "no functions to check");
    }
    fuzzy_and(f.iter().map(|fi| checksol_dict(fi, sol, flags)))
}

/// `checksol(f, {symbol: value, ...}, **flags)`. Like SymPy's, it may
/// simplify the values of `sol` in place.
pub fn checksol_dict(f: &Expr, sol: &mut Sol, flags: &Flags) -> Option<bool> {
    let minimal = flags.minimal.unwrap_or(false);
    if let Some(items) = iterable_items(f) {
        return checksol_many(&items, sol, flags);
    }
    if f.is_number() {
        return f.is_zero();
    }
    let mut f = f.clone();
    if let Some(p) = Poly::of(&f) {
        f = p.as_expr();
    } else if matches!(f.cls(), C::Equality | C::Unequality) {
        if in_true_false(f.arg(1)) {
            f = relational::reversed(&f);
        }
        if f.arg(0).is_a(Tag::BooleanAtom) {
            f = subs_dict(&f, sol);
            if !f.is_Boolean() {
                return None;
            }
        } else if f.is_cls(C::Equality) {
            let args = vec![f.arg(0).clone(), -f.arg(1)];
            f = rsympy_core::add::add_with(args, false);
        }
    }

    if f.is_a(Tag::BooleanAtom) {
        return Some(f.truthy());
    } else if !f.is_Relational() && !f.truthy() {
        return Some(true);
    }

    let has_illegal = |e: &Expr| atoms(e, &[]).iter().any(is_illegal);
    if sol.values().any(has_illegal) {
        return Some(false);
    }

    let numerical = flags.numerical.unwrap_or(true);
    let force = flags.force.unwrap_or(true);
    // the value under test, once `f.subs(sol)` was tried
    let mut val = subs_dict(&f, sol);
    if val.is_cls(C::Mul) {
        // (Mul as without the Units: rsympy has none, so everything is
        // independent of them)
        val = val.as_independent(&[], None).0;
    }
    if has_illegal(&val) {
        return Some(false);
    }
    let mut reps = Sol::new();
    let mut attempt = 0;
    loop {
        match attempt {
            0 => {}
            1 => {
                if !val.is_number() {
                    let keys: Vec<Expr> = sol.keys().cloned().collect();
                    if is_constant(&val, &keys, !minimal) != Some(true) {
                        return Some(false);
                    }
                    // there are free symbols -- simple expansion might work
                    val = val.as_content_primitive(false, true).1;
                    val = mexpand(&val.as_numer_denom().0, true);
                }
            }
            2 => {
                if minimal {
                    return None;
                }
                if flags.simplify() {
                    for (_, v) in sol.iter_mut() {
                        *v = need::simplify(v);
                    }
                }
                // start over without the failed expanded form, possibly
                // with a simplified solution
                val = need::simplify(&subs_dict(&f, sol));
                if force {
                    (val, reps) = need::posify(&val);
                    // expansion may work now, so try again and check
                    let exval = mexpand(&val, true);
                    if exval.is_number() {
                        // we can decide now
                        val = exval;
                    }
                }
            }
            _ => {
                // if there are no radicals and no functions then this can't be
                // zero anymore -- can it?
                let saw_pow_func = walk(&rsympy_core::expand::expand_mul(&val, true))
                    .any(|p| p.is_Pow() && !p.arg(1).is_Integer() || p.is_Function());
                if !saw_pow_func {
                    return Some(false);
                }
                if force {
                    // don't do a zero check with the positive assumptions in place
                    val = subs_dict(&val, &reps);
                }
                if let Some(z) = val.is_zero() {
                    // issue 5673: nz may be True even when False
                    // so these are just hacks to keep a false positive
                    // from being returned

                    // HACK 1: LambertW (issue 5673)
                    if val.is_number() && val.has_cls(C::LambertW) {
                        // don't eval this to verify solution since if we got here,
                        // numerical must be False
                        return None;
                    }
                    return Some(z);
                }
                break;
            }
        }
        if val.is_Rational() {
            return Some(!val.truthy());
        }
        if numerical && val.is_number() {
            return Some(is_small(&val));
        }
        attempt += 1;
    }

    if flags.warn.unwrap_or(false) {
        let pairs = sol.iter().map(|(k, v)| format!("{k}: {v}"));
        let sol = pairs.collect::<Vec<_>>().join(", ");
        warn(&format!("could not verify solution {{{sol}}}."));
    }
    None
}

/// `(abs(val.n(18).n(12, chop=True)) < 1e-9) is S.true`.
fn is_small(val: &Expr) -> bool {
    let v = n_with(val, 18, &EvalfOptions::default());
    let v = evalf_with(
        &v,
        12,
        &EvalfOptions {
            chop: Chop::Yes,
            ..EvalfOptions::default()
        },
    );
    ops::lt(&ops::abs(&v), &float_from_f64(1e-9)).is_cls(C::BooleanTrue)
}

// ---------------------------------------------------------------------------
// solve

/// `solve(f, x, **flags)` for one expression and one symbol: the values.
pub fn solve_for(f: &Expr, x: &Expr, flags: Flags) -> Vec<Expr> {
    solve(Eqs::Bare(f.clone()), Syms::Seq(vec![x.clone()]), flags).into_list()
}

/// `solve(f, *symbols, **flags)`.
pub fn solve(eqs: Eqs, symbols: Syms, mut flags: Flags) -> Solution {
    // set solver types explicitly; as soon as one is False
    // all the rest will be False
    flags.cubics = Some(flags.cubics.unwrap_or(true));
    flags.quartics = Some(flags.quartics.or(flags.cubics).unwrap_or(true));
    flags.quintics = Some(flags.quintics.or(flags.quartics).unwrap_or(true));

    // allow solution to contain symbol if True:
    let implicit = flags.implicit.unwrap_or(false);
    // record desire to see warnings
    let warns = flags.warn.unwrap_or(false);
    // this flag will be needed for quick exits below, so record
    // now -- but don't record `dict` yet since it might change
    let as_set = flags.set.unwrap_or(false);

    // keeping track of how f was passed
    let (mut bare_f, mut f) = match eqs {
        Eqs::Bare(f) => (true, vec![f]),
        Eqs::Many(f) => (false, f),
    };

    // check flag usage for particular/quick which should only be used
    // with systems of equations
    if flags.quick.is_some() && !flags.particular.unwrap_or(false) {
        raise(
            ErrorKind::ValueError,
            "when using `quick`, `particular` should be True",
        );
    }
    if flags.particular.unwrap_or(false) && bare_f {
        raise(
            ErrorKind::ValueError,
            "The 'particular/quick' flag is usually used with systems of equations.",
        );
    }

    // preprocess symbol(s)
    // were the symbols in a well defined order?
    let (mut symbols, ordered_symbols) = match symbols {
        Syms::Free => {
            // get symbols from equations
            let mut symbols = unique(f.iter().flat_map(|fi| fi.free_symbols()));
            if symbols.len() < f.len() {
                for fi in &f {
                    let mut pot = walk(fi);
                    while let Some(p) = pot.next() {
                        if p.is_a(Tag::AppliedUndef) {
                            if !as_set {
                                flags.dict = Some(true); // better show symbols
                            }
                            add_unique(&mut symbols, p);
                            PreorderTraversal::skip(&mut pot); // don't go any deeper
                        }
                    }
                }
            }
            (ordered(symbols), false) // to make it canonical
        }
        Syms::Seq(given) | Syms::Set(given) if given.is_empty() => (given, false),
        Syms::Seq(given) => {
            if unique(given.iter().cloned()).len() != given.len() {
                raise(ErrorKind::ValueError, "duplicate symbols given");
            }
            (given, true)
        }
        // (sympify makes it a FiniteSet, which has an order)
        Syms::Set(given) => (
            iterable_items(&rsympy_core::sets::finite_set(given)).expect("a FiniteSet"),
            false,
        ),
    };

    // remove those not of interest
    let exclude = std::mem::take(&mut flags.exclude);
    if !exclude.is_empty() {
        let exclude = unique(exclude.iter().flat_map(|e| e.free_symbols()));
        symbols.retain(|s| !exclude.contains(s));
    }

    // preprocess equation(s)

    // automatically ignore True values
    f.retain(|fi| !fi.is_cls(C::BooleanTrue));

    // handle canonicalization of equation types
    let mut i = 0;
    while i < f.len() {
        let mut fi = f[i].clone();
        if matches!(fi.cls(), C::Equality | C::Unequality) {
            let (mut l, mut r) = (fi.arg(0).clone(), fi.arg(1).clone());
            if r.is_a(Tag::BooleanAtom) {
                std::mem::swap(&mut l, &mut r);
            }
            if l.is_a(Tag::BooleanAtom) {
                if fi.is_cls(C::Unequality) {
                    l = !&l;
                }
                if r.is_Relational() {
                    fi = if l.is_cls(C::BooleanFalse) { !&r } else { r };
                } else if r.is_Symbol() {
                    return Solution::Expr(l);
                } else if r.is_Boolean() && (!&r).is_Symbol() {
                    return Solution::Expr(!&l);
                } else {
                    raise(
                        ErrorKind::NotImplementedError,
                        "Unanticipated argument of Eq when other arg is True or False.",
                    );
                }
            } else if fi.is_cls(C::Equality) {
                fi = rsympy_core::add::add_with(vec![l, -&r], false);
            }
            f[i] = fi.clone();
        }

        // *** dispatch and handle as a system of relationals
        if fi.is_Relational() {
            if symbols.len() != 1 {
                raise(
                    ErrorKind::ValueError,
                    "can only solve for one symbol at a time",
                );
            }
            if warns {
                warn(&format!(
                    "assumptions about variable '{}' are not handled currently.",
                    symbols[0]
                ));
            }
            return Solution::Expr(polys::reduce_inequalities(&f, &symbols));
        }

        // convert Poly to expression
        if let Some(p) = Poly::of(&fi) {
            f[i] = p.as_expr();
        }

        // rewrite hyperbolics in terms of exp if they have symbols of
        // interest
        let pats = patterns(&symbols);
        f[i] = replace_where(
            &f[i],
            &|w| w.is_a(Tag::HyperbolicFunction) && has_free(w, &pats),
            &|w| w.rewrite("exp"),
        );

        // if we have a Matrix, we need to iterate over its elements again
        if f[i].is_Matrix() {
            let elements = polys::matrix_elements(&f[i]);
            bare_f = false;
            f.extend(elements);
            f[i] = s::zero();
        }

        // if we can split it into real and imaginary parts then do so
        let freei = f[i].free_symbols();
        if !freei.is_empty()
            && freei
                .iter()
                .all(|s| s.is_extended_real() == Some(true) || s.is_imaginary() == Some(true))
        {
            let (fr, fim) = f[i].as_real_imag();
            // accept as long as new re, im, arg or atan2 are not introduced
            let parts = [C::Re, C::Im, C::Arg, C::Atan2].map(Pattern::Class);
            let had = atoms(&f[i], &parts);
            if fr.truthy()
                && fim.truthy()
                && fr != fim
                && ![&fr, &fim]
                    .iter()
                    .any(|p| atoms(p, &parts).iter().any(|a| !had.contains(a)))
            {
                bare_f = false;
                f.splice(i..i + 1, [fr, fim]);
            }
        }
        i += 1;
    }

    // real/imag handling -----------------------------
    if f.iter().any(|fi| fi.is_a(Tag::BooleanAtom)) {
        if as_set {
            return Solution::Set(vec![], vec![]);
        }
        return Solution::List(vec![]);
    }

    let has_symbols = |e: &Expr, symbols: &[Expr]| has(e, &patterns(symbols));
    for fi in f.iter_mut() {
        // Abs
        loop {
            let was = fi.clone();
            *fi = replace_cls(fi, C::Abs, &|arg| {
                let a = abs(arg);
                if has_symbols(arg, &symbols) {
                    need::separatevars_expr(&a, false).rewrite("Piecewise")
                } else {
                    a
                }
            });
            if was == *fi {
                break;
            }
        }
        for e in matching::find(fi, &ReplaceQuery::Type(Pattern::Class(C::Abs))) {
            if has_symbols(&e, &symbols) {
                raise(
                    ErrorKind::NotImplementedError,
                    format!("solving {e} when the argument is not real or imaginary."),
                );
            }
        }

        // arg
        *fi = replace_cls(fi, C::Arg, &|a| {
            rsympy_core::functions::arg(a)
                .rewrite("atan2")
                .rewrite("atan")
        });
    }

    // see if re(s) or im(s) appear
    let re_im = [Pattern::Class(C::Re), Pattern::Class(C::Im)];
    let freim: Vec<Expr> = f.iter().filter(|fi| has(fi, &re_im)).cloned().collect();
    if !freim.is_empty() {
        let mut irf = Vec::new();
        for s in &symbols {
            if s.is_real() == Some(true) || s.is_imaginary() == Some(true) {
                continue; // neither re(x) nor im(x) will appear
            }
            // if re(s) or im(s) appear, the auxiliary equation must be present
            let (r, m) = (re(s), im(s));
            let both = patterns(&[r.clone(), m.clone()]);
            if freim.iter().any(|fi| has(fi, &both)) {
                irf.push((s.clone(), r, m));
            }
        }
        if !irf.is_empty() {
            for (s, r, m) in irf {
                let rhs = &r + s::imaginary_unit() * &m;
                let rule: Sol = [(s.clone(), rhs.clone())].into_iter().collect();
                f = f.iter().map(|fi| fi.xreplace(&rule)).collect();
                f.push(&s - &rhs);
                symbols.extend([r, m]);
            }
            bare_f = false;
            flags.dict = Some(true);
        }
    }
    // end of real/imag handling  -----------------------------

    // we can solve for non-symbol entities by replacing them with Dummy symbols
    let (mut f, mut symbols, swap_sym) = {
        let (f, symbols, swap_sym) = recast_to_symbols(&f, &symbols);
        // get rid of equations that have no symbols of interest; we don't
        // try to solve them because the user didn't ask and they might be
        // hard to solve; this means that solutions may be given in terms
        // of the eliminated equations e.g. solve((x-y, y-3), x) -> {x: y}
        let mut newf = Vec::new();
        for fi in f {
            let ok = if intersects(&fi.free_symbols(), &symbols) {
                true
            } else if fi.is_number() {
                if fi.is_Number() {
                    if fi.is_zero() == Some(true) {
                        continue;
                    }
                    return Solution::List(vec![]);
                }
                true
            } else {
                is_constant(&fi, &[], true) == Some(true)
            };
            if ok {
                newf.push(fi);
            }
        }
        (newf, symbols, swap_sym)
    };
    if f.is_empty() {
        if as_set {
            return Solution::Set(symbols, vec![]);
        }
        return Solution::List(vec![]);
    }

    // mask off any Object that we aren't going to invert: Derivative,
    // Integral, etc... so that solving for anything that they contain will
    // give an implicit solution
    let mut seen = Vec::new();
    let mut non_inverts = Sol::new();
    for fi in &f {
        let mut pot = walk(fi);
        while let Some(p) = pot.next() {
            let goes_deeper = |p: &Expr| {
                (p.args().is_empty()
                    || symbols.contains(p)
                    || p.is_Add()
                    || p.is_Mul()
                    || p.is_Pow() && !implicit
                    || p.is_Function() && !implicit)
                    && !matches!(p.cls(), C::Re | C::Im)
            };
            if !p.is_a(Tag::Expr) || p.is_cls(C::Piecewise) {
                // skip it
            } else if goes_deeper(&p) {
                continue;
            } else if !seen.contains(&p) {
                seen.push(p.clone());
                if intersects(&p.free_symbols(), &symbols) {
                    non_inverts.insert(p, dummy(None, &[]));
                } else {
                    continue;
                }
            }
            PreorderTraversal::skip(&mut pot);
        }
    }
    f = f.iter().map(|fi| subs_dict(fi, &non_inverts)).collect();

    // Both xreplace and subs are needed below: xreplace to force substitution
    // inside Derivative, subs to handle non-straightforward substitutions
    let non_inverts: Vec<(Expr, Expr)> = non_inverts
        .into_iter()
        .map(|(k, v)| (v, subs_dict(&k.xreplace(&swap_sym), &swap_sym)))
        .collect();

    // rationalize Floats
    let mut floats = false;
    if flags.rational != Some(false) {
        for fi in f.iter_mut() {
            if fi.has_cls(C::Float) {
                floats = true;
                *fi = polys::nsimplify_rational(fi);
            }
        }
    }

    // capture any denominators before rewriting since
    // they may disappear after the rewrite, e.g. issue 14779
    flags.denominators = Some(simple_dens(&f[0], &symbols));

    // Any embedded piecewise functions need to be brought out to the
    // top level so that the appropriate strategy gets selected.
    // However, this is necessary only if one of the piecewise
    // functions depends on one of the symbols we are solving for.
    fn has_piecewise(e: &Expr, symbols: &[Pattern]) -> bool {
        if e.is_Piecewise() {
            return has(e, symbols);
        }
        e.args().iter().any(|a| has_piecewise(a, symbols))
    }
    let pats = patterns(&symbols);
    for fi in f.iter_mut() {
        if has_piecewise(fi, &pats) {
            *fi = piecewise_fold(fi, Some(true));
        }
    }

    expand_angles(&mut f, &symbols);

    // try to get a solution
    let (linear, mut solution) = if bare_f {
        let mut solution = None;
        if symbols.len() != 1 {
            solution = solve_undetermined(&f[0], &symbols, &flags);
        }
        match solution {
            Some(v) if !v.is_empty() => (false, v),
            _ => (false, solve_one(&f[0], &symbols, flags.clone())),
        }
    } else {
        solve_system(&f, &symbols, flags.clone())
    };

    // postprocessing
    // capture as_dict flag now (as_set already captured)
    let as_dict = flags.dict.unwrap_or(false);

    // define how solution will get unpacked
    enum Unpack {
        First,
        Values,
        Tuples,
        AsIs,
    }
    let unpack = if bare_f {
        if symbols.len() == 1 {
            Unpack::Values
        } else if solution.len() == 1 && solution[0].len() == symbols.len() {
            // undetermined linear coeffs solution
            Unpack::First
        } else if ordered_symbols {
            Unpack::Tuples
        } else {
            Unpack::AsIs
        }
    } else if linear && solution.len() == 1 {
        // if you want the tuple solution for the linear
        // case, use `set=True`
        Unpack::First
    } else if ordered_symbols {
        Unpack::Tuples
    } else {
        Unpack::AsIs
    };
    let unpack_symbols = symbols.clone();

    // Restore masked-off objects
    if !non_inverts.is_empty() {
        for sol in solution.iter_mut() {
            for (_, v) in sol.iter_mut() {
                *v = subs_list(v, non_inverts.clone());
            }
        }
    }

    // Restore original "symbols" if a dictionary is returned.
    let mut swapped = false;
    if !swap_sym.is_empty() {
        swapped = true;
        let original = |k: &Expr| swap_sym.get(k).unwrap_or(k).clone();
        symbols = symbols.iter().map(original).collect();
        for sol in solution.iter_mut() {
            *sol = sol
                .iter()
                .map(|(k, v)| (original(k), subs_dict(v, &swap_sym)))
                .collect();
        }
    }
    // (the unpacking functions read `symbols` when they are called)
    let unpack_symbols = if swapped {
        symbols.clone()
    } else {
        unpack_symbols
    };

    // Get assumptions about symbols, to filter solutions.
    // Note that if assumptions about a solution can't be verified, it is still
    // returned.
    let check = flags.check.unwrap_or(true);

    // restore floats
    if floats && !solution.is_empty() && flags.rational.is_none() {
        for sol in solution.iter_mut() {
            for (_, v) in sol.iter_mut() {
                *v = nfloat(v, 15, false);
            }
        }
        // nfloat might reveal more duplicates
        solution = remove_duplicate_solutions(solution);
    }

    if check && !solution.is_empty() {
        // assumption checking
        let mut got_none = Vec::new(); // solutions for which one or more symbols gave None
        solution.retain(|sol| {
            let v = fuzzy_and(
                sol.iter()
                    .map(|(symb, val)| check_assumptions_of(val, symb)),
            );
            if v.is_none() && warns {
                let pairs = sol.iter().map(|(k, v)| format!("{k}: {v}"));
                got_none.push(format!("{{{}}}", pairs.collect::<Vec<_>>().join(", ")));
            }
            v != Some(false)
        });
        if !got_none.is_empty() {
            warn(&format!(
                "assumptions concerning following solution(s) cannot be checked:\n\t{}",
                got_none.join(", ")
            ));
        }
    }

    // done
    if solution.is_empty() {
        if as_set {
            return Solution::Set(symbols, vec![]);
        }
        return Solution::List(vec![]);
    }

    // make orderings canonical for list of dictionaries
    if !as_set {
        // for set, no point in ordering
        let mut keyed: Vec<_> = solution
            .into_iter()
            .map(|sol| {
                let keys = ordered(sol.keys().cloned().collect());
                let sol: Sol = keys
                    .into_iter()
                    .map(|k| (k.clone(), value_of(&sol, &k)))
                    .collect();
                (sort_key_dict(&sol), sol)
            })
            .collect();
        py_sort_by(&mut keyed, |a, b| key_lt(&a.0, &b.0));
        solution = keyed.into_iter().map(|(_, sol)| sol).collect();
    }

    let tuple = |sol: &Sol, k: &[Expr]| -> Vec<Expr> {
        k.iter().map(|x| sol.get(x).unwrap_or(x).clone()).collect()
    };
    if !(as_set || as_dict) {
        return match unpack {
            Unpack::First => Solution::Dict(solution.swap_remove(0)),
            Unpack::Values => Solution::List(
                solution
                    .iter()
                    .map(|sol| value_of(sol, &unpack_symbols[0]))
                    .collect(),
            ),
            Unpack::Tuples => Solution::Tuples(
                solution
                    .iter()
                    .map(|sol| tuple(sol, &unpack_symbols))
                    .collect(),
            ),
            Unpack::AsIs => Solution::Dicts(solution),
        };
    }
    if as_dict {
        return Solution::Dicts(solution);
    }

    // set output: (symbols, {t1, t2, ...}) from list of dictionaries;
    // include all symbols for those that like a verbose solution
    // and to resolve any differences in dictionary keys.
    let k = if ordered_symbols {
        symbols // keep preferred order
    } else {
        // just unify the symbols for which solutions were found
        ordered(unique(solution.iter().flat_map(|sol| sol.keys().cloned())))
    };
    let mut tuples: Vec<Vec<Expr>> = Vec::new();
    for sol in &solution {
        let t = tuple(sol, &k);
        if !tuples.contains(&t) {
            tuples.push(t);
        }
    }
    Solution::Set(k, tuples)
}

/// `sol[k]`.
pub(crate) fn value_of(sol: &Sol, k: &Expr) -> Expr {
    match sol.get(k) {
        Some(v) => v.clone(),
        None => raise(ErrorKind::KeyError, format!("{k}")),
    }
}

/// The part of `solve` that expands angles of sums; in general, expand_trig
/// will allow more roots to be found but this is not a great solution to not
/// returning a parametric solution, otherwise many values can be returned
/// that have a simple relationship between values.
fn expand_angles(f: &mut [Expr], symbols: &[Expr]) {
    let targs = unique(
        f.iter()
            .flat_map(|fi| atoms(fi, &[Pattern::Tag(Tag::TrigonometricFunction)])),
    );
    if targs.len() <= 1 {
        return;
    }
    let pats = patterns(symbols);
    let (add, other): (Vec<Expr>, Vec<Expr>) = targs
        .into_iter()
        .filter(|i| has_free(i, &pats))
        .partition(|t| t.arg(0).is_Add());
    let mut trep = Sol::new();
    for t in add {
        let (ind, dep) = t.arg(0).as_independent(&pats, None);
        if symbols.contains(&dep) || symbols.contains(&-&dep) {
            // don't let expansion expand wrt anything in ind
            let n = if ind.is_Number() {
                ind.clone()
            } else {
                dummy(None, &[])
            };
            let back: Sol = [(n.clone(), ind)].into_iter().collect();
            let new = need::tr10(&t.func(vec![&dep + &n])).xreplace(&back);
            trep.insert(t, new);
        }
    }
    if !other.is_empty() && other.len() <= 2 {
        let base = if other.len() > 1 {
            need::gcd(other[0].arg(0), other[1].arg(0))
        } else {
            other[0].arg(0).clone()
        };
        for i in other {
            let new = polys::tr11_base(&i, &base);
            trep.insert(i, new);
        }
    }
    for fi in f.iter_mut() {
        *fi = fi.xreplace(&trep);
    }
}

/// `_solve_undetermined(g, symbols, flags)`: a list with one solution, else
/// None.
fn solve_undetermined(g: &Expr, symbols: &[Expr], flags: &Flags) -> Option<Vec<Sol>> {
    if g.free_symbols().iter().all(|s| symbols.contains(s)) {
        return None;
    }
    let flags = Flags {
        dict: Some(true),
        set: None,
        ..flags.clone()
    };
    let Some(sol) = solve_undetermined_coeffs(g, symbols, None, flags) else {
        raise(
            ErrorKind::TypeError,
            "object of type 'NoneType' has no len()",
        );
    };
    let sol = sol.into_dicts();
    (sol.len() == 1).then_some(sol)
}

/// `set(a.items()) == set(b.items())`.
pub(crate) fn same_solution(a: &Sol, b: &Sol) -> bool {
    a.len() == b.len() && a.iter().all(|(k, v)| b.get(k) == Some(v))
}

/// `_remove_duplicate_solutions(solutions)`.
pub(crate) fn remove_duplicate_solutions(solutions: Vec<Sol>) -> Vec<Sol> {
    let mut new: Vec<Sol> = Vec::new();
    for sol in solutions {
        if !new.iter().any(|n| same_solution(n, &sol)) {
            new.push(sol);
        }
    }
    new
}
