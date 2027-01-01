//! `sympy.integrals.integrals`: `integrate`, `Integral.doit` and
//! `Integral._eval_integral`, which tries one method of integration after
//! another. The other methods of `Integral` are in [`super::methods`].
//!
//! The order of the methods decides the answer, so a method that is not
//! ported stops the engine with its name: a later one may find another
//! antiderivative.

use crate::Fact;
use crate::add::add;
use crate::basic::{Pattern, has};
use crate::concrete::{self, Limit};
use crate::derivative::is_deep;
use crate::error::{ErrorKind, catch, catch_kind, not_ported, raise, reraise};
use crate::expr::Expr;
use crate::functions::piecewise::{piecewise, piecewise_fold, piecewise_with};
use crate::functions::{HintValue, Hints, call, floor, log, sign};
use crate::generated::{ClassId as C, Tag};
use crate::matching::replace_where;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::polys::poly::Poly;
use crate::power::pow;
use crate::py::PyDict;
use crate::relational::unequality;
use crate::series::formal;
use crate::symbol::{dummy, wild_with};

use super::interval::{eval_interval, piecewise_eval_integral, piecewise_integrate};
use super::{checked, needs, risch};

/// The keywords of `integrate` and `Integral.doit` that choose a method.
#[derive(Clone, Debug, Default)]
pub struct IntegrateHints {
    pub meijerg: Option<bool>,
    /// `conds`: "piecewise" (the default), "separate" or "none".
    pub conds: Option<String>,
    pub risch: Option<bool>,
    pub heurisch: Option<bool>,
    pub manual: Option<bool>,
}

/// What an integration gives: an expression, or the value and its condition
/// (a Python tuple) with `conds='separate'`.
#[derive(Clone, Debug, PartialEq)]
pub enum Integrated {
    Expr(Expr),
    Separate(Expr, Expr),
}

impl Integrated {
    /// The expression, for a caller that cannot use the tuple either.
    fn expr(self) -> Expr {
        match self {
            Integrated::Expr(e) => e,
            Integrated::Separate(..) => not_ported("an operation on the tuple of conds='separate'"),
        }
    }
}

impl IntegrateHints {
    fn conds(&self) -> &str {
        self.conds.as_deref().unwrap_or("piecewise")
    }

    pub(crate) fn from_hints(hints: &Hints) -> IntegrateHints {
        let flag = |k: &str| match hints.get(k) {
            None | Some(HintValue::None) => None,
            Some(_) => Some(hints.is_set(k)),
        };
        IntegrateHints {
            meijerg: flag("meijerg"),
            conds: match hints.get("conds") {
                None => None,
                Some(HintValue::Str(c)) => Some(c.to_string()),
                Some(c) => raise(
                    ErrorKind::ValueError,
                    format!(
                        "conds must be one of \"separate\", \"piecewise\", \"none\", got: {c:?}"
                    ),
                ),
            },
            risch: flag("risch"),
            heurisch: flag("heurisch"),
            manual: flag("manual"),
        }
    }

    /// These keywords as the `**hints` of a `doit`.
    fn to_hints(&self) -> Hints {
        let flag = |v: Option<bool>| v.map_or(HintValue::None, HintValue::Bool);
        let mut h = Hints::default();
        h.set("meijerg", flag(self.meijerg));
        h.set("conds", HintValue::Str(self.conds().into()));
        h.set("risch", flag(self.risch));
        h.set("heurisch", flag(self.heurisch));
        h.set("manual", flag(self.manual));
        h
    }
}

/// `integrate(f, *limits, **hints)`.
pub fn integrate(f: &Expr, limits: &[Limit], hints: &IntegrateHints) -> Expr {
    integrate_separate(f, limits, hints).expr()
}

/// `integrate(f, x, **hints)`.
pub fn integrate_1(f: &Expr, x: &Expr, hints: &IntegrateHints) -> Expr {
    integrate(f, &[Limit::Expr(x.clone())], hints)
}

/// [`integrate`] for every value of `conds`.
pub fn integrate_separate(f: &Expr, limits: &[Limit], hints: &IntegrateHints) -> Integrated {
    let mut doit_flags = hints.to_hints();
    doit_flags.set("deep", HintValue::Bool(false));

    let integral = concrete::integral(f, limits);
    if integral.is_integral() {
        return doit_separate(&integral, &doit_flags);
    }
    // (an Eq of two integrals, or nan)
    if integral.is_Atom() {
        // self.func() of an atom
        if matches!(
            integral.cls(),
            C::NaN | C::Zero | C::BooleanTrue | C::BooleanFalse
        ) {
            return Integrated::Expr(integral);
        }
        not_ported("integrate of an atom");
    }
    let new_args = integral
        .args()
        .iter()
        .map(|a| {
            if a.is_integral() {
                doit_separate(a, &doit_flags).expr()
            } else {
                a.clone()
            }
        })
        .collect();
    Integrated::Expr(integral.func(new_args))
}

/// `Integral.doit(**hints)`, for an expression.
pub fn doit(e: &Expr, hints: &Hints) -> Expr {
    doit_separate(e, hints).expr()
}

/// `self.func(function, xab)`.
fn wrap(e: &Expr, function: &Expr, xab: &Expr) -> Expr {
    concrete::with_limits(e.cls(), function, std::slice::from_ref(xab))
}

/// `function = self.func(function, xab)`, factored if that takes something
/// out of the integral.
fn undone(e: &Expr, function: &Expr, xab: &Expr) -> Expr {
    let function = wrap(e, function, xab);
    let factored = needs::factor(&function);
    if factored.is_integral() {
        function
    } else {
        factored
    }
}

/// `Integral.doit(**hints)`.
pub fn doit_separate(e: &Expr, hints: &Hints) -> Integrated {
    if concrete::limits(e).iter().all(|l| l.args().len() == 3) {
        // Antiderivatives that differ by a constant give the same value.
        super::set_order::in_both_orders(|| doit_ordered(e, hints), |a, b| a == b)
    } else {
        doit_ordered(e, hints)
    }
}

/// [`doit_separate`], with the order of sets that is asked for.
fn doit_ordered(e: &Expr, hints: &Hints) -> Integrated {
    let done = |e: Expr| Integrated::Expr(e);
    if hints.get("integrals").is_some() && !hints.is_set("integrals") {
        return done(e.clone());
    }
    let deep = is_deep(hints);
    let mut kw = IntegrateHints::from_hints(hints);
    let chosen = [kw.manual, kw.meijerg, kw.risch, kw.heurisch];
    if chosen.iter().filter(|v| **v == Some(true)).count() > 1 {
        raise(
            ErrorKind::ValueError,
            "At most one of manual, meijerg, risch, heurisch can be True",
        );
    } else if chosen.contains(&Some(true)) {
        for v in [
            &mut kw.manual,
            &mut kw.meijerg,
            &mut kw.risch,
            &mut kw.heurisch,
        ] {
            *v = Some(*v == Some(true));
        }
    }
    let (kw, meijerg) = (&kw, kw.meijerg);
    let conds = kw.conds();
    if !matches!(conds, "separate" | "piecewise" | "none") {
        raise(
            ErrorKind::ValueError,
            format!("conds must be one of \"separate\", \"piecewise\", \"none\", got: {conds}"),
        );
    }

    let limits = concrete::limits(e);
    if kw.risch == Some(true) && limits.iter().any(|xab| xab.args().len() > 1) {
        raise(
            ErrorKind::ValueError,
            "risch=True is only allowed for indefinite integrals.",
        );
    }

    // check for the trivial zero
    if e.is_zero() == Some(true) {
        return done(s::zero());
    }

    // hacks to handle integrals of
    // nested summations
    let sum = e.arg(0);
    if sum.is_cls(C::Sum) {
        let first = concrete::limits(sum)[0].args();
        if concrete::variables(e).iter().any(|v| first.contains(v)) {
            raise(
                ErrorKind::ValueError,
                "Limit of the sum cannot be an integration variable.",
            );
        }
        if first[1..].iter().any(|l| l.is_infinite() == Some(true)) {
            return done(e.clone());
        }
        let none = Hints::default();
        let inner = concrete::with_limits(e.cls(), sum.arg(0), limits).doit(&none);
        return done(concrete::with_limits(C::Sum, &inner, concrete::limits(sum)).doit(&none));
    }

    // hack to use a consistent Heaviside(x, 1/2)
    let mut function = replace_where(
        e.arg(0),
        &|x| {
            x.is_cls(C::Heaviside)
                && !crate::numbers::py_eq(&ops::mul(x.arg(1), &Expr::integer(2)), &s::one())
        },
        &|x| call(C::Heaviside, vec![x.arg(0).clone()]),
    );
    if deep {
        function = function.doit(hints);
    }
    // (Poly.is_zero is that of the polynomial)
    let zero_poly = function.is_cls(C::Poly) && function.arg(0).is_zero() == Some(true);
    if zero_poly || function.is_zero() == Some(true) {
        return done(s::zero());
    }
    if formal::is_formal(&function) {
        if limits.len() > 1 {
            raise(ErrorKind::NotImplementedError, "");
        }
        let xab = &limits[0];
        return done(match xab.args() {
            [x] => formal::integrate(&function, x),
            // `integrate(self.function, x)`
            _ => crate::polyhooks::integrate(&formal::function(&function), xab),
        });
    }
    if let Some(m) = function.as_mat() {
        let each = |f: &Expr| doit(&concrete::with_limits(e.cls(), f, limits), hints);
        return done(m.applyfunc(&mut { each }).to_expr());
    }

    // first make sure any definite limits have integration
    // variables with matching assumptions
    let mut reps: PyDict<Expr, Expr> = PyDict::new();
    for xab in limits {
        let [x, l @ ..] = xab.args() else { continue };
        if l.len() != 2 {
            continue;
        }
        let all = |f: fn(&Expr) -> Option<bool>| {
            l.iter().all(|i| f(i) == Some(true)) && f(x) != Some(true)
        };
        let fact = if all(Expr::is_nonnegative) {
            Fact::Positive
        } else if all(Expr::is_nonpositive) {
            Fact::Negative
        } else if all(Expr::is_real) {
            Fact::Real
        } else {
            continue;
        };
        reps.insert(x.clone(), dummy(None, &[(fact, true)]));
    }
    if !reps.is_empty() {
        let undo: PyDict<Expr, Expr> = reps.iter().map(|(k, v)| (v.clone(), k.clone())).collect();
        let new = e.xreplace(&reps);
        let did = if new.is_integral() {
            doit_separate(&new, hints)
        } else {
            done(new.doit(hints))
        };
        return match did {
            Integrated::Expr(d) => done(d.xreplace(&undo)),
            // when separate=True
            Integrated::Separate(f, c) => {
                Integrated::Separate(f.xreplace(&undo), c.xreplace(&undo))
            }
        };
    }

    // continue with existing assumptions
    let mut undone_limits: Vec<Expr> = Vec::new();
    // ulj = free symbols of any undone limits' upper and lower limits
    let mut ulj: Vec<Expr> = Vec::new();
    for xab in limits {
        let x = xab.arg(0);
        // compute uli, the free symbols in the
        // Upper and Lower limits of limit I
        let uli: Vec<Expr> = match xab.args() {
            [x] => vec![x.clone()],
            [_, ab @ ..] => ab.iter().flat_map(Expr::free_symbols).collect(),
            [] => unreachable!("a limit has a variable"),
        };
        // this integral can be done as long as there is no blocking
        // limit that has been undone. An undone limit is blocking if
        // it contains an integration variable that is in this limit's
        // upper or lower free symbols or vice versa
        if ulj.contains(x) || undone_limits.iter().any(|v| uli.contains(v.arg(0))) {
            undone_limits.push(xab.clone());
            ulj.extend(uli);
            function = undone(e, &function, xab);
            continue;
        }

        let real = |x: &Expr| x.is_extended_real() == Some(true);
        if has(
            &function,
            &[Pattern::Class(C::Abs), Pattern::Class(C::Sign)],
        ) && if xab.args().len() < 3 {
            xab.args().iter().all(real)
        } else {
            xab.args()[1..]
                .iter()
                .all(|x| real(x) && x.is_infinite() != Some(true))
        } {
            // some improper integrals are better off with Abs
            let xr = dummy(Some("xr"), &[(Fact::Real, true)]);
            let rule = |a: &Expr, b: &Expr| -> PyDict<Expr, Expr> {
                [(a.clone(), b.clone())].into_iter().collect()
            };
            function = function
                .xreplace(&rule(x, &xr))
                .rewrite("Piecewise")
                .xreplace(&rule(&xr, x));
        } else if has(&function, &[Pattern::Class(C::Min), Pattern::Class(C::Max)]) {
            function = function.rewrite("Piecewise");
        }
        if function.has_cls(C::Piecewise) && !function.is_cls(C::Piecewise) {
            function = piecewise_fold(&function, Some(true));
        }

        let antideriv = if function.is_cls(C::Piecewise) {
            if xab.args().len() == 1 {
                Some(piecewise_eval_integral(&function, x, true, kw))
            } else {
                eval_integral(&function, x, kw)
            }
        } else {
            // There are a number of tradeoffs in using the
            // Meijer G method. It can sometimes be a lot faster
            // than other methods, and sometimes slower. And
            // there are certain types of integrals for which it
            // is more likely to work than others. These
            // heuristics are incorporated in deciding what
            // integration methods to try, in what order. See the
            // integrate() docstring for details.
            let try_meijerg = |function: &Expr| -> Option<Integrated> {
                let [x, a, b] = xab.args() else { return None };
                if meijerg == Some(false) {
                    return None;
                }
                let (f, cond) = catch_kind(ErrorKind::NotImplementedError, || {
                    super::meijerint::meijerint_definite(function, x, a, b)
                })??;
                Some(match conds {
                    "piecewise" => {
                        // if Piecewise modifies cond too
                        // much it may not be recognized by
                        // _condsimp pattern matching so just
                        // turn off all evaluation
                        let u = wrap(e, function, xab);
                        let pairs = [(f, cond), (u, s::true_())];
                        done(piecewise_with(
                            pairs
                                .iter()
                                .map(|(e, c)| crate::functions::piecewise::expr_cond_pair(e, c))
                                .collect(),
                            Some(false),
                        ))
                    }
                    "separate" => {
                        if limits.len() != 1 {
                            raise(
                                ErrorKind::ValueError,
                                "conds=separate not supported in multiple integrals",
                            );
                        }
                        Integrated::Separate(f, cond)
                    }
                    _ => done(f),
                })
            };

            let mut meijerg1 = meijerg;
            let ab = &xab.args()[1..];
            let infinite = [
                Pattern::Class(C::Infinity),
                Pattern::Class(C::NegativeInfinity),
            ];
            if meijerg != Some(false)
                && !function.is_cls(C::Poly)
                && ab.len() == 2
                && ab.iter().all(real)
                && ab.iter().any(|v| has(v, &infinite))
            {
                match try_meijerg(&function) {
                    Some(Integrated::Expr(ret)) => {
                        function = ret;
                        continue;
                    }
                    Some(ret) => return ret, // (there is no other limit)
                    None => meijerg1 = Some(false),
                }
            }
            // If the special meijerg code did not succeed in
            // finding a definite integral, then the code using
            // meijerint_indefinite will not either (it might
            // find an antiderivative, but the answer is likely
            // to be nonsensical). Thus if we are requested to
            // only use Meijer G-function methods, we give up at
            // this stage. Otherwise we just disable G-function
            // methods.
            if meijerg1 == Some(false) && meijerg == Some(true) {
                None
            } else {
                let anti = eval_integral(&function, x, kw);
                if anti.is_none() && meijerg == Some(true) {
                    match try_meijerg(&function) {
                        Some(Integrated::Expr(ret)) => {
                            function = ret;
                            continue;
                        }
                        Some(ret) => return ret,
                        None => {}
                    }
                }
                anti
            }
        };

        let is_final = hints.get("final").is_none() || hints.is_set("final");
        let Some(mut antideriv) = antideriv else {
            undone_limits.push(xab.clone());
            function = needs::factor(&wrap(e, &function, xab));
            let factored = needs::factor(&function);
            if !factored.is_integral() {
                function = factored;
            }
            continue;
        };
        // dotit may be iterated but floor terms making atan and acot
        // continuous should only be added in the final round
        if is_final && !antideriv.is_integral() {
            antideriv = continuous_atan(antideriv);
        }

        let (a, b) = match xab.args() {
            [_] => {
                function = antideriv;
                continue;
            }
            [_, b] => (None, b),
            [_, a, b] => (Some(a), b),
            _ => raise(ErrorKind::NotImplementedError, ""),
        };
        let (a, b) = if deep {
            (a.map(|a| a.doit(hints)), b.doit(hints))
        } else {
            (a.cloned(), b.clone())
        };
        if let Some(p) = Poly::of(&antideriv) {
            let gens: Vec<Expr> = p.gens.iter().filter(|g| *g != x).cloned().collect();
            let value = eval_interval(&p.as_expr(), x, a.as_ref(), Some(&b));
            function = Poly::with_gens(&value, &gens).into_expr();
            continue;
        }
        function = match at_limits(&antideriv, x, a.as_ref(), &b) {
            Some(f) => f,
            None => {
                // This can happen if _eval_interval depends in a
                // complicated way on limits that cannot be computed
                undone_limits.push(xab.clone());
                undone(e, &function, xab)
            }
        };
    }
    done(function)
}

/// The antiderivative at the limits; `None` where SymPy catches
/// `NotImplementedError`.
fn at_limits(antideriv: &Expr, x: &Expr, a: Option<&Expr>, b: &Expr) -> Option<Expr> {
    let is_indef_int = |g: &Expr| {
        g.is_integral()
            && concrete::limits(g)
                .iter()
                .any(|i| i.args().len() == 1 && i.arg(0) == x)
    };
    let (mut integrals, mut others, mut piecewises) = (vec![], vec![], vec![]);
    for f in antideriv.add_args() {
        if f.mul_args().iter().any(is_indef_int) {
            integrals.push(f);
        } else if f.mul_args().iter().any(|g| g.is_cls(C::Piecewise)) {
            piecewises.push(piecewise_fold(&f, Some(true)));
        } else {
            others.push(f);
        }
    }
    let uneval = add(integrals
        .iter()
        .map(|f| {
            // _eval_interval for integrals with
            // (constant) factors
            // a single indefinite integral is assumed
            mul(f
                .mul_args()
                .iter()
                .map(|g| {
                    if is_indef_int(g) {
                        eval_interval(g, x, a, Some(b))
                    } else {
                        g.clone()
                    }
                })
                .collect())
        })
        .collect());
    catch_kind(ErrorKind::NotImplementedError, || {
        let evalued = eval_interval(&add(others), x, a, Some(b));
        let pw = piecewise_fold(&add(piecewises), Some(true));
        let evalued_pw = eval_interval(&pw, x, a, Some(b));
        ops::add(&ops::add(&uneval, &evalued), &evalued_pw)
    })
}

/// The floor terms that make `atan(a*tan(..) + b)` and `atan(a*cot(..) + b)`
/// continuous.
fn continuous_atan(mut antideriv: Expr) -> Expr {
    let atoms = antideriv.atoms_where(|t| t.is_cls(C::Atan));
    for atan_term in atoms {
        let atan_arg = atan_term.arg(0);
        // Checking `atan_arg` to be linear combination of `tan` or `cot`
        for cls in [C::Tan, C::Cot] {
            for part in atan_arg.atoms_where(|t| t.is_cls(cls)) {
                let x1 = dummy(Some("x1"), &[]);
                // The coefficient of `tan` should be constant
                let coeff = atan_arg.subs(&part, &x1).diff(&x1);
                if coeff.free_symbols().contains(&x1) {
                    continue;
                }
                let mut a = part.arg(0).clone();
                if cls == C::Tan {
                    a = ops::sub(&a, &ops::div(&s::pi(), &Expr::integer(2)));
                }
                let steps = floor(&ops::div(&a, &s::pi()));
                let term = ops::mul(&ops::mul(&sign(&coeff), &s::pi()), &steps);
                antideriv = antideriv.subs(&atan_term, &add(vec![atan_term.clone(), term]));
            }
        }
    }
    antideriv
}

/// `try: f() except (ValueError, PolynomialError): pass`.
fn catch_value_error<T>(f: impl FnOnce() -> T) -> Option<T> {
    match catch(f) {
        Ok(v) => Some(v),
        Err(e)
            if e.kind.is_subclass_of(ErrorKind::ValueError)
                || e.kind.is_subclass_of(ErrorKind::PolynomialError) =>
        {
            None
        }
        Err(e) => reraise(e),
    }
}

/// The options of `risch_integrate` with these `conds`.
fn options(conds: &str) -> risch::RischOptions<'_> {
    risch::RischOptions {
        conds,
        ..Default::default()
    }
}

/// `result + i.doit(risch=False)` with the parts `risch_integrate` gives.
fn finish_risch(result: &Expr, i: &Expr) -> Expr {
    ops::add(result, &i.doit(&Hints::flags(&[("risch", false)])))
}

/// `self._eval_integral(f, x, **kw)`: the antiderivative of `f`, `None` if
/// no method finds it.
pub fn eval_integral(f: &Expr, x: &Expr, kw: &IntegrateHints) -> Option<Expr> {
    let on = |v: Option<bool>| v == Some(true);
    let mut eval_kwargs = kw.clone();
    let IntegrateHints {
        meijerg,
        risch,
        heurisch,
        manual,
        ..
    } = eval_kwargs;
    let conds = kw.conds();

    if on(risch) {
        return catch_kind(ErrorKind::NotImplementedError, || {
            risch::risch_integrate_with(f, x, options(conds))
        });
    }

    if on(manual)
        && let Some(result) = catch_value_error(|| super::manual::manualintegrate(f, x))
        && !result.is_integral()
    {
        return Some(result);
    }

    // if it is a poly(x) then let the polynomial integrate itself (fast)
    if let Some(p) = Poly::of(f)
        && !(on(manual) || on(meijerg) || on(risch))
    {
        return Some(p.integrate(&[(p.level_of(x), 1)], true).into_expr());
    }

    if f.is_cls(C::Tuple) {
        if !f.has(x) {
            return Some(crate::containers::tuple_mul(f, x));
        }
        raise(
            ErrorKind::AttributeError,
            "'Tuple' object has no attribute 'as_poly'",
        );
    }
    if f.is_Matrix() || !f.is_a(Tag::Expr) {
        not_ported(format!("the integral of a {}", f.class_name()));
    }

    // Piecewise antiderivatives need to call special integrate.
    if f.is_cls(C::Piecewise) {
        return Some(piecewise_integrate(f, x, &eval_kwargs));
    }

    // let's cut it short if `f` does not depend on `x`; if
    // x is only a dummy, that will be handled below
    if !f.has(x) {
        return Some(ops::mul(f, x));
    }

    // try to convert to poly(x) and then integrate if successful (fast)
    let special = on(manual) || on(meijerg) || on(risch);
    if !special && let Some(poly) = needs::as_poly(f, x) {
        return Some(poly.integrate(&[], true).as_expr());
    }

    let try_risch = |f: &Expr| {
        catch_kind(ErrorKind::NotImplementedError, || {
            let (result, i) = risch::risch_integrate_parts(f, x, options(conds));
            (result, i.unwrap_or_else(s::zero))
        })
    };
    if risch != Some(false)
        && let Some((result, i)) = try_risch(f)
    {
        if !i.truthy() {
            return Some(result);
        }
        // There was a nonelementary integral. Try integrating it.

        // if no part of the NonElementaryIntegral is integrated by
        // the Risch algorithm, then use the original function to
        // integrate, instead of re-written one
        if crate::numbers::py_eq(&result, &s::zero()) {
            return Some(
                risch::non_elementary_integral(f, x).doit(&Hints::flags(&[("risch", false)])),
            );
        }
        return Some(finish_risch(&result, &i));
    }

    // since Integral(f=g1+g2+...) == Integral(g1) + Integral(g2) + ...
    // we are going to handle Add terms separately,
    // if `f` is not Add -- we only have one term

    // Note that in general, this is a bad idea, because Integral(g1) +
    // Integral(g2) might not be computable, even if Integral(g1 + g2) is.
    // For example, Integral(x**x + x**x*log(x)).  But many heuristics only
    // work term-wise.  So we compute this step last, after trying
    // risch_integrate.  We also try risch_integrate again in this loop,
    // because maybe the integral is a sum of an elementary part and a
    // nonelementary part (like erf(x) + exp(x)).  risch_integrate() is
    // quite fast, so this is acceptable.
    let mut parts: Vec<Expr> = Vec::new();
    let args = f.add_args();
    for g in &args {
        let (coeff, g) = g.as_independent(&[Pattern::Expr(x.clone())], None);

        // g(x) = const
        if g.is_cls(C::One) && !on(meijerg) {
            parts.push(ops::mul(&coeff, x));
            continue;
        }

        // g(x) = expr + O(x**n)
        if g.is_Order() {
            // (g.removeO() is 0)
            let h = eval_integral(&s::zero(), x, &eval_kwargs)?;
            let h_order = eval_integral(g.arg(0), x, &eval_kwargs)?;
            let vars: Vec<Expr> = g.args()[1..].iter().map(|v| v.arg(0).clone()).collect();
            let h_order_term = crate::order::order(&h_order, &vars);
            parts.push(ops::mul(&coeff, &ops::add(&h, &h_order_term)));
            continue;
        }

        //               c
        // g(x) = (a*x+b)
        if g.is_Pow() && !g.arg(1).has(x) && !on(meijerg) {
            let (base, exp) = (g.arg(0), g.arg(1));
            let exclude = || vec![Pattern::Expr(x.clone())];
            let a = wild_with("a", exclude(), vec![], &[]);
            let b = wild_with("b", exclude(), vec![], &[]);
            if let Some(m) = base.match_(&ops::add(&ops::mul(&a, x), &b)) {
                let up = || {
                    let n = ops::add(exp, &s::one());
                    ops::div(&pow(base, &n), &n)
                };
                let h = if crate::numbers::py_eq(exp, &s::negative_one()) {
                    log(base)
                } else if conds != "piecewise" {
                    up()
                } else {
                    let h1 = log(base);
                    piecewise(vec![
                        (up(), unequality(exp, &s::negative_one())),
                        (h1, s::true_()),
                    ])
                };
                let a = m.get(&a).expect("a wild of the pattern");
                parts.push(ops::div(&ops::mul(&coeff, &h), a));
                continue;
            }
        }

        //        poly(x)
        // g(x) = -------
        //        poly(x)
        if g.is_rational_function(std::slice::from_ref(x)) == Some(true) && !special {
            let h = super::rationaltools::ratint(&g, x, None);
            parts.push(ops::mul(&coeff, &h));
            continue;
        }

        let mut h = None;
        let mut wrong = None; // (only looked for with fixes on)
        if !special {
            // g(x) = Mul(trig)
            let found = super::trigonometry::trigintegrate(&g, x, conds)
                // g(x) has at least a DiracDelta term
                .or_else(|| super::deltafunctions::deltaintegrate(&g, x))
                // g(x) has at least a Singularity Function term
                .or_else(|| super::singularityfunctions::singularityintegrate(&g, x));
            if let Some(h) = found {
                parts.push(ops::mul(&coeff, &h));
                continue;
            }

            // Try risch again.
            if risch != Some(false)
                && let Some((mut h, i)) = try_risch(&g)
            {
                if i.truthy() {
                    h = finish_risch(&h, &i);
                }
                parts.push(ops::mul(&coeff, &h));
                continue;
            }

            // fall back to heurisch
            if heurisch != Some(false) {
                // XXX: PolynomialError means there is a bug in the
                // implementation of heuristic Risch integration
                // algorithm.
                h = catch_kind(ErrorKind::PolynomialError, || {
                    needs::heurisch_with_hints(&g, x, conds)
                })
                .flatten();
            }
        }

        if meijerg != Some(false) && h.is_none() {
            // rewrite using G functions
            h = catch_kind(ErrorKind::NotImplementedError, || {
                super::meijerint::meijerint_indefinite(&g, x)
            })
            .flatten();
            if rsympy_num::fixes::on() {
                wrong = h.take_if(|h| checked::is_wrong(h, &g, x));
            }
            if let Some(h) = h {
                parts.push(ops::mul(&coeff, &h));
                continue;
            }
        }

        if h.is_none() && manual != Some(false) {
            let eval_kwargs = &mut eval_kwargs;
            let result = catch_value_error(|| {
                let mut result = super::manual::manualintegrate(&g, x);
                if result.is_integral() {
                    return None;
                }
                if result.has_integral() && !on(manual) {
                    // Try to have other algorithms do the integrals
                    // manualintegrate can't handle,
                    // unless we were asked to use manual only.
                    // Keep the rest of eval_kwargs in case another
                    // method was set to False already
                    // (the same dict: later terms see the change too)
                    eval_kwargs.manual = Some(false);
                    let mut kwargs = eval_kwargs.to_hints();
                    kwargs.set("final", HintValue::Bool(false));
                    let args = result
                        .args()
                        .iter()
                        .map(|arg| {
                            if arg.has_integral() {
                                arg.doit(&kwargs)
                            } else {
                                arg.clone()
                            }
                        })
                        .collect();
                    result = result.func(args).expand(
                        true,
                        &Hints::flags(&[
                            ("multinomial", false),
                            ("log", false),
                            ("power_exp", false),
                            ("power_base", false),
                        ]),
                    );
                }
                (!result.has_integral()).then_some(result)
            });
            let result = result.map(|r| {
                // (what takes the place of a wrong answer is tested as well)
                r.filter(|r| wrong.is_none() || checked::is_right(r, &g, x))
            });
            if let Some(Some(result)) = result {
                parts.push(ops::mul(&coeff, &result));
                continue;
            }
        }

        if let Some(h) = wrong.and_then(|h| checked::mended(&h, &g, x)) {
            parts.push(ops::mul(&coeff, &h));
            continue;
        }

        // if we failed maybe it was because we had
        // a product that could have been expanded,
        // so let's try an expansion of the whole
        // thing before giving up; we don't try this
        // at the outset because there are things
        // that cannot be solved unless they are
        // NOT expanded e.g., x**x*(1+log(x)). There
        // should probably be a checker somewhere in this
        // routine to look for such cases and try to do
        // collection on the expressions if they are already
        // in an expanded form
        if !h.as_ref().is_some_and(Expr::truthy) && args.len() == 1 {
            let f = crate::fu::sincos_to_sum(f).expand(false, &Hints::flags(&[("mul", true)]));
            if f.is_Add() {
                // Note: risch will be identical on the expanded
                // expression, but maybe it will be able to pick out parts,
                // like x*(exp(x) + erf(x)).
                return eval_integral(&f, x, &eval_kwargs);
            }
        }

        parts.push(ops::mul(&coeff, &h?));
    }
    Some(add(parts))
}
