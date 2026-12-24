//! `sympy.solvers.deutils`: what the ordinary and the partial differential
//! equation solvers share.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::basic::{self, Pattern, SubsArgs};
use rsympy_core::error::{ErrorKind, not_ported, raise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::Hints as DoitHints;
use rsympy_core::ops;
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::eval::{Args, sympify_expr, type_name};
use rsympy_core::py::PyDict;
use rsympy_core::symbol;
use rsympy_core::{ClassId as C, Tag};
use rsympy_num::Int;

use crate::ode::single::SingleODESolver;

/// `expr.atoms(Derivative)`.
pub(crate) fn derivatives(expr: &Expr) -> Vec<Expr> {
    basic::atoms(expr, &[Pattern::Class(C::Derivative)])
}

/// `expr.atoms(AppliedUndef)`.
pub(crate) fn applied_undefs(expr: &Expr) -> Vec<Expr> {
    basic::atoms(expr, &[Pattern::Tag(Tag::AppliedUndef)])
}

/// `set().union(*[e.atoms(AppliedUndef) for e in exprs])`.
pub(crate) fn applied_undefs_of<'a>(exprs: impl IntoIterator<Item = &'a Expr>) -> Vec<Expr> {
    let mut funcs: Vec<Expr> = Vec::new();
    for e in exprs {
        for f in applied_undefs(e) {
            if !funcs.contains(&f) {
                funcs.push(f);
            }
        }
    }
    funcs
}

/// `e.doit()`.
pub(crate) fn doit(e: &Expr) -> Expr {
    #[cfg(test)]
    if crate::recorded::active() && e.has_cls(C::Integral) {
        return crate::recorded::expr("doit", &[e]);
    }
    e.doit(&DoitHints::default())
}

/// `_preprocess(expr, func=None, hint='_Integral')`.
pub fn _preprocess(expr: &Expr, func: Option<&Expr>, hint: Option<&str>) -> (Expr, Expr) {
    let mut expr = expr.clone();
    if expr.is_Pow() {
        // if f(x)**p=0 then f(x)=0 (p>0)
        if expr.arg(1).is_positive() == Some(true) {
            expr = expr.arg(0).clone();
        }
    }
    let derivs = derivatives(&expr);
    let func = match func {
        Some(f) => f.clone(),
        None => {
            let mut funcs = applied_undefs_of(&derivs);
            if funcs.len() != 1 {
                raise(
                    ErrorKind::ValueError,
                    format!("The function cannot be automatically detected for {expr}."),
                );
            }
            funcs.pop().expect("one")
        }
    };
    let fvars = func.args();
    let Some(hint) = hint else {
        return (expr, func);
    };
    let reps = derivs
        .iter()
        .filter(|d| {
            !hint.ends_with("_Integral")
                || d.has(&func)
                || rsympy_core::derivative::variables(d)
                    .iter()
                    .any(|v| fvars.contains(v))
        })
        .map(|d| (d.clone(), doit(d)))
        .collect();
    let eq = basic::subs(&expr, SubsArgs::Sequence(reps), false);
    (eq, func)
}

/// `ode_order(expr, func)`.
pub fn ode_order(expr: &Expr, func: &Expr) -> i64 {
    let a = symbol::wild_with("a", vec![Pattern::Expr(func.clone())], vec![], &[]);
    if expr.match_(&a).is_some() {
        return 0;
    }
    let most = |args: &[Expr]| args.iter().map(|e| ode_order(e, func)).max();
    if expr.is_cls(C::Derivative) {
        let n = rsympy_core::derivative::variables(expr).len() as i64;
        if expr.arg(0) == func {
            n
        } else {
            n + most(expr.arg(0).args()).unwrap_or(0)
        }
    } else {
        most(expr.args()).unwrap_or(0)
    }
}

/// A key of a dict of matches: a name, or the Wild itself.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Key {
    Str(&'static str),
    Expr(Expr),
}

impl From<&'static str> for Key {
    fn from(s: &'static str) -> Key {
        Key::Str(s)
    }
}

impl From<&Expr> for Key {
    fn from(e: &Expr) -> Key {
        Key::Expr(e.clone())
    }
}

/// What a classifier found for one hint, as a dict. (Python ints are
/// Integers here.)
pub type MatchDict = PyDict<Key, Expr>;

/// The dict that a caller gives as `match`.
pub(crate) fn match_arg(o: Option<Obj>, what: &str) -> MatchDict {
    const NAMES: [&str; 14] = [
        "a3", "b", "b3", "c", "c3", "d", "e", "f0", "f0val", "p", "q", "terms", "x0", "y",
    ];
    let Some(Obj::Dict(d)) = o else {
        not_ported(format!("{what} with a match that is no dict"));
    };
    let mut m = MatchDict::new();
    for (k, v) in d.borrow().iter() {
        let key = match k {
            Obj::Str(k) => match NAMES.iter().find(|n| ***n == **k) {
                Some(n) => Key::Str(n),
                None => continue, // (nothing reads it)
            },
            k => Key::Expr(sympify_expr(k)),
        };
        m.insert(key, sympify_expr(v));
    }
    m
}

/// `match[key]`.
pub(crate) fn item(m: &MatchDict, key: impl Into<Key>) -> Expr {
    let key = key.into();
    match m.get(&key) {
        Some(e) => e.clone(),
        None => raise(ErrorKind::KeyError, format!("{key:?}")),
    }
}

/// A value of the dict of `classify_ode(dict=True)`.
#[derive(Clone)]
pub enum HintMatch {
    /// A solver of `ode/single.py`, shared by `hint` and `hint_Integral`.
    Solver(Rc<RefCell<dyn SingleODESolver>>),
    /// What a power series or PDE hint needs.
    Dict(MatchDict),
}

/// The dict that `classify_ode(dict=True)` and `classify_pde(dict=True)`
/// return.
#[derive(Clone)]
pub struct Hints {
    /// `hints['order']`
    pub order: i64,
    /// The matching hints, in the order they were found.
    pub matches: PyDict<String, HintMatch>,
    /// `hints['default']`
    pub default: Option<String>,
    /// `hints['ordered_hints']`; empty when the classifier stopped at the
    /// first match (the key is missing then).
    pub ordered_hints: Vec<String>,
}

/// The keyword arguments of `dsolve` that travel through `_desolve`.
#[derive(Clone, Debug)]
pub struct DesolveOptions {
    /// `ics`, as the items of the dict.
    pub ics: Option<Vec<(Expr, Expr)>>,
    pub xi: Option<Expr>,
    pub eta: Option<Expr>,
    pub x0: Expr,
    pub n: Option<i64>,
}

impl Default for DesolveOptions {
    fn default() -> Self {
        DesolveOptions {
            ics: None,
            xi: None,
            eta: None,
            x0: rsympy_core::s::zero(),
            n: None,
        }
    }
}

/// `classify_ode` or `classify_pde`, called with `dict=True`: `(eq, func,
/// hint, prep, options)`.
pub type Classifier = fn(&Expr, &Expr, &str, bool, &DesolveOptions) -> Hints;

/// What `type='ode'` or `type='pde'` selects in `_desolve`.
pub struct Kind {
    pub classifier: Classifier,
    pub allhints: &'static [&'static str],
    /// `'ODE '` or `'PDE '`
    pub string: &'static str,
    /// `''` or `'p'`
    pub dummy: &'static str,
}

/// What `_desolve` returns for one hint.
#[derive(Clone)]
pub struct Desolved {
    pub hint: String,
    pub func: Expr,
    pub order: i64,
    pub eq: Expr,
    /// The value under the key `hint`.
    pub matched: HintMatch,
}

/// The result of [`_desolve`].
pub enum DesolveResult {
    One(Desolved),
    /// For the hints `all`, `all_Integral` and `best`: one for each hint
    /// tried, and `eq`.
    All {
        eq: Expr,
        hints: Vec<Desolved>,
    },
}

/// `_desolve(eq, func=None, hint="default", ics=None, simplify=True, *,
/// prep=True, **kwargs)`. The pass-through calls with `classify=False` are
/// inlined.
pub fn _desolve(
    eq: &Expr,
    func: Option<&Expr>,
    hint: &str,
    prep: bool,
    kind: &Kind,
    options: &DesolveOptions,
) -> DesolveResult {
    let mut eq = eq.clone();
    if eq.is_cls(C::Equality) {
        eq = ops::sub(eq.arg(0), eq.arg(1));
    }
    // preprocess the equation and find func if not given
    let mut prep = prep;
    let func = match func {
        Some(f) if !prep => f.clone(),
        f => {
            let (e, f) = _preprocess(&eq, f, Some("_Integral"));
            eq = e;
            prep = false;
            f
        }
    };
    let known = |h: &str| kind.allhints.contains(&h);
    let not_recognized = || -> ! {
        raise(
            ErrorKind::ValueError,
            format!("Hint not recognized: {hint}"),
        )
    };
    let no_match = || -> ! {
        raise(
            ErrorKind::ValueError,
            format!("{}{eq} does not match hint {hint}", kind.string),
        )
    };
    let hints = (kind.classifier)(&eq, &func, hint, prep, options);
    let Some(default) = &hints.default else {
        // classify_ode will set hints['default'] to None if no hints match.
        if !known(hint) && hint != "default" {
            not_recognized();
        } else if hints.order == 0 && kind.dummy == "p" {
            // classify_pde returns before it sets the key, which SymPy reads
            // for hint="default" too; classify_ode always sets it.
            raise(ErrorKind::KeyError, "ordered_hints");
        } else if hint != "default" && !hints.ordered_hints.iter().any(|h| h == hint) {
            no_match();
        } else if hints.order == 0 {
            // If dsolve can't solve the purely algebraic equation then
            // dsolve will raise ValueError
            raise(
                ErrorKind::ValueError,
                format!("{eq} is not a solvable differential equation in {func}"),
            );
        } else {
            raise(
                ErrorKind::NotImplementedError,
                format!("{}solve: Cannot solve {eq}", kind.dummy),
            );
        }
    };
    let one = |h: &str| Desolved {
        hint: h.to_string(),
        func: func.clone(),
        order: hints.order,
        eq: eq.clone(),
        matched: match hints.matches.get(h) {
            Some(m) => m.clone(),
            None => raise(ErrorKind::KeyError, h),
        },
    };
    if hint == "default" {
        return DesolveResult::One(one(default));
    }
    if matches!(hint, "all" | "all_Integral" | "best") {
        // (a set in SymPy)
        let mut gethints: Vec<&String> = hints.matches.keys().collect();
        if hint == "all_Integral" {
            for i in hints.matches.keys() {
                if let Some(base) = i.strip_suffix("_Integral") {
                    match gethints.iter().position(|h| *h == base) {
                        Some(at) => gethints.remove(at),
                        None => raise(ErrorKind::KeyError, base),
                    };
                }
            }
            // special cases
            const SPECIAL: [&str; 5] = [
                "1st_homogeneous_coeff_best",
                "1st_power_series",
                "lie_group",
                "2nd_power_series_ordinary",
                "2nd_power_series_regular",
            ];
            gethints.retain(|h| !SPECIAL.contains(&h.as_str()));
        }
        return DesolveResult::All {
            hints: gethints.into_iter().map(|h| one(h)).collect(),
            eq: eq.clone(),
        };
    }
    if !known(hint) {
        not_recognized();
    } else if !hints.matches.contains_key(hint) {
        no_match();
    }
    DesolveResult::One(one(hint))
}

/// An argument that must be a SymPy object, or `None`.
pub(crate) fn optional_expr(o: Option<Obj>) -> Option<Expr> {
    o.filter(|o| !matches!(o, Obj::None))
        .map(|o| sympify_expr(&o))
}

/// A SymPy object as given.
pub(crate) fn expr_arg(o: Option<Obj>, what: &str) -> Expr {
    match o.expect("required") {
        Obj::Expr(e) => e,
        o => rsympy_core::error::not_ported(format!("{what} of a {}", type_name(&o))),
    }
}

/// The equation of dsolve, classify_ode, pdsolve, classify_pde and rsolve,
/// which look for its methods without sympifying it.
pub(crate) fn equation_arg(o: Option<Obj>, what: &str) -> Expr {
    match o.expect("required") {
        Obj::None
        | Obj::Bool(_)
        | Obj::Int(_)
        | Obj::Float(_)
        | Obj::Str(_)
        | Obj::List(_)
        | Obj::Tuple(_) => raise(
            ErrorKind::AttributeError,
            format!("{what}: the equation has no such attribute"),
        ),
        o => expr_arg(Some(o), what),
    }
}

/// The equation of checkodesol and checkpdesol, which goes to `Eq(ode, 0)`.
pub(crate) fn checked_equation_arg(o: Option<Obj>, what: &str) -> Expr {
    match o {
        Some(o @ (Obj::None | Obj::Str(_) | Obj::List(_) | Obj::Tuple(_))) => raise(
            ErrorKind::SympifyError,
            format!("{what} of a {}", type_name(&o)),
        ),
        o => equation_arg(o, what),
    }
}

/// The functions of this module, by the name after `sympy.solvers.deutils.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "ode_order" => {
            let [expr, func] = args.bind(["expr", "func"], 2);
            let order = ode_order(&expr_arg(expr, name), &expr_arg(func, name));
            Obj::Int(Int::from(order))
        }
        "_preprocess" => {
            let [expr, func, hint] = args.bind(["expr", "func", "hint"], 1);
            let hint = match hint {
                None => Some("_Integral".to_string()),
                Some(Obj::None) => None,
                Some(Obj::Str(h)) => Some(h.to_string()),
                Some(_) => rsympy_core::error::not_ported("_preprocess with this hint"),
            };
            let (eq, func) = _preprocess(
                &expr_arg(expr, name),
                optional_expr(func).as_ref(),
                hint.as_deref(),
            );
            Obj::tuple(vec![Obj::Expr(eq), Obj::Expr(func)])
        }
        _ => return Err(args),
    })
}
