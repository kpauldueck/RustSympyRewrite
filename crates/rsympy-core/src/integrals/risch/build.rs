//! `DifferentialExtension(f, x)`: the extension that an integrand needs.

use rsympy_num::InOrder;
use std::cell::Cell;

use crate::basic::{Pattern, has};
use crate::compare::{default_sort_key, key_lt, ordered, py_sort_by, sorted_default};
use crate::error::{ErrorKind, catch, raise, reraise};
use crate::expr::Expr;
use crate::functions::exponential::{exp_arg, is_exp};
use crate::functions::{Hints, exp, lambda, log};
use crate::generated::ClassId as C;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;
use crate::parsing::{Obj, dispatch};
use crate::polys::options::Options;
use crate::polys::poly::Poly;
use crate::polys::polytools::cancel;
use crate::py::PyDict;
use crate::symbol::{dummy, symbol};

use super::super::prde::{is_deriv_k, is_log_deriv_k_t_radical};
use super::extension::{
    DifferentialExtension, PolyLike, as_poly_with, derivation, frac_in, no_poly, poly_int,
};

/// `handle_first`: which extensions are tried first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum First {
    Log,
    Exp,
}

/// The arguments of [`DifferentialExtension::new`] after `f` and `x`.
#[derive(Clone, Copy, Debug)]
pub struct BuildOptions {
    pub handle_first: First,
    pub dummy: bool,
    pub rewrite_complex: Option<bool>,
}

impl Default for BuildOptions {
    fn default() -> Self {
        BuildOptions {
            handle_first: First::Log,
            dummy: false,
            rewrite_complex: None,
        }
    }
}

/// `f(x)` for an element of `DE.Tfuncs`.
pub(super) fn apply(f: &Obj, x: &Expr) -> Expr {
    match f {
        Obj::Expr(l) if l.is_cls(C::Lambda) => lambda::call(l, std::slice::from_ref(x)),
        _ => match dispatch::call(f, vec![Obj::Expr(x.clone())], vec![]) {
            Obj::Expr(e) => e,
            _ => raise(
                ErrorKind::TypeError,
                "an extension function of no expression",
            ),
        },
    }
}

thread_local! {
    /// Which of the groups of [`in_either_order`] take their base term from
    /// the exponents of the other sign, one bit for each, and how many such
    /// groups there were.
    static ORDER: Cell<(u32, u32)> = const { Cell::new((0, 0)) };
}

/// `integer_powers` of the exponents in `list(exps)`. The list comes from a
/// set, and the base term of exponents of both signs has the sign of the
/// first one.
fn integer_powers_of_set(expargs: &[Expr]) -> Vec<(Expr, Vec<(Expr, Expr)>)> {
    let mut v = integer_powers(expargs);
    let (flips, found) = ORDER.get();
    let mut mixed = 0;
    for (base, others) in &mut v {
        let positive = |o: &(Expr, Expr)| o.1.is_positive() == Some(true);
        if others.iter().all(positive) {
            continue; // the first has ratio 1
        }
        if flips >> mixed & 1 == 1 {
            *base = ops::neg(base);
            for (_, n) in others {
                *n = ops::neg(n);
            }
        }
        mixed += 1;
    }
    ORDER.set((flips, found.max(mixed)));
    if flips != 0 {
        let key = |e: &Expr| default_sort_key(e, None);
        py_sort_by(&mut v, |a, b| key_lt(&key(&a.0), &key(&b.0)));
    }
    v
}

/// The result of `f`, which builds an extension, if it is the same for every
/// order of the exponentials that SymPy could find in its sets.
pub(super) fn in_either_order<T: PartialEq>(f: impl Fn() -> T) -> T {
    let run = |flips: u32| {
        let outer = ORDER.replace((flips, 0));
        let v = catch(&f);
        (v, ORDER.replace(outer).1)
    };
    let (first, mixed) = run(0);
    if crate::ctx::any_set_order() || matches!(&first, Err(e) if e.kind == ErrorKind::NotPortedYet)
    {
        return first.unwrap_or_else(|e| reraise(e));
    }
    for flips in 1..1 << mixed.min(3) {
        let same = match (&first, &run(flips).0) {
            (Ok(a), Ok(b)) => a == b,
            (Err(a), Err(b)) => a.kind == b.kind,
            _ => false,
        };
        if !same {
            if super::super::set_order::take_reversed("risch_integrate") {
                return run((1 << mixed) - 1).0.unwrap_or_else(|e| reraise(e));
            }
            break;
        }
    }
    first.unwrap_or_else(|e| reraise(e))
}

/// The set and the list operations on the lists of atoms.
fn update_sets(seq: &[Expr], atoms: Vec<Expr>, func: impl Fn(&Expr) -> bool) -> Vec<Expr> {
    // (sets in SymPy: the order here is the one of the atoms)
    atoms
        .into_iter()
        .filter(|a| seq.contains(a) || func(a))
        .collect()
}

/// `e.has(*T)`.
fn has_any(e: &Expr, t: &[Expr]) -> bool {
    let patterns: Vec<Pattern> = t.iter().cloned().map(Pattern::Expr).collect();
    has(e, &patterns)
}

/// `e.is_rational_function(*T)`.
fn rational_in(e: &Expr, t: &[Expr]) -> bool {
    e.is_rational_function(t) == Some(true)
}

fn exps_of(e: &Expr) -> Vec<Expr> {
    e.atoms_where(is_exp)
}

/// `e.xreplace({old: new})`.
fn replace(e: &Expr, old: &Expr, new: &Expr) -> Expr {
    let rule: PyDict<Expr, Expr> = [(old.clone(), new.clone())].into_iter().collect();
    e.xreplace(&rule)
}

/// `p.as_poly(t, expand=False)` where SymPy uses the result without a check.
fn unexpanded<P: PolyLike>(p: &P, t: &Expr) -> Poly {
    let opt = Options {
        expand: Some(false),
        ..Options::with_gens(std::slice::from_ref(t))
    };
    as_poly_with(p, &opt).unwrap_or_else(|| no_poly())
}

/// `integer_powers(exprs)`: the expressions as integer multiples of each
/// other.
pub fn integer_powers(exprs: &[Expr]) -> Vec<(Expr, Vec<(Expr, Expr)>)> {
    // First, go through each term and determine if it can be rewritten as a
    // rational multiple of any of the terms gathered so far.
    let mut terms: Vec<(Expr, Vec<(Expr, Expr)>)> = vec![];
    'terms: for term in exprs {
        for (trm, trm_list) in &mut terms {
            let a = cancel(&ops::div(term, trm));
            if a.is_Rational() {
                trm_list.push((term.clone(), a));
                continue 'terms;
            }
        }
        match terms.iter_mut().find(|(t, _)| t == term) {
            Some(slot) => slot.1 = vec![(term.clone(), s::one())],
            None => terms.push((term.clone(), vec![(term.clone(), s::one())])),
        }
    }

    // After we have done this, we have all the like terms together, so we
    // just need to find a common denominator so that we can get the base term
    // and integer multiples such that each term can be written as an integer
    // multiple of the base term, and the content of the integers is 1.
    let mut newterms: PyDict<Expr, Vec<(Expr, Expr)>> = PyDict::new();
    for (term, term_list) in terms {
        let common = term_list
            .iter()
            .map(|(_, i)| i.as_numer_denom().1)
            .reduce(|a, b| crate::polys::polytools::lcm_expr(&a, &b))
            .expect("the term itself");
        let newterm = ops::div(&term, &common);
        let newmults = term_list
            .into_iter()
            .map(|(i, j)| (i, ops::mul(&j, &common)))
            .collect();
        newterms.insert(newterm, newmults);
    }
    let mut v: Vec<(Expr, Vec<(Expr, Expr)>)> = newterms.into_iter().collect();
    let key = |e: &Expr| default_sort_key(e, None);
    py_sort_by(&mut v, |a, b| key_lt(&key(&a.0), &key(&b.0)));
    v
}

/// The integrand and the lists while the extension grows.
struct Builder {
    de: DifferentialExtension,
    f: Expr,
    newf: Expr,
    backsubs: Vec<(Expr, Expr)>,
    tfuncs: Vec<Obj>,
    exps: Vec<Expr>,
    pows: Vec<Expr>,
    numpows: Vec<Expr>,
    sympows: Vec<Expr>,
    logs: Vec<Expr>,
    symlogs: Vec<Expr>,
}

impl DifferentialExtension {
    /// `DifferentialExtension(f, x, handle_first=..., dummy=...,
    /// rewrite_complex=...)`. Raises `NotImplementedError` if there is no
    /// such extension, or SymPy finds none.
    pub fn new(f: &Expr, x: &Expr, options: BuildOptions) -> DifferentialExtension {
        let mut de = DifferentialExtension::blank(vec![]);
        de.x = x.clone();
        de.dummy = options.dummy;
        let mut b = Builder {
            de,
            f: f.clone(),
            newf: f.clone(),
            backsubs: vec![],
            tfuncs: vec![],
            exps: vec![],
            pows: vec![],
            numpows: vec![],
            sympows: vec![],
            logs: vec![],
            symlogs: vec![],
        };
        b.reset();
        b.build(f, options);
        b.finish()
    }

    /// `self.exts` and `self.extargs` with one more.
    fn extend(&mut self, kind: &str, arg: &Expr) {
        let exts = self.exts.as_mut().expect("set by reset");
        exts.push(Some(kind.to_string()));
        let extargs = self.extargs.as_mut().expect("set by reset");
        extargs.push(Some(arg.clone()));
    }
}

fn not_implemented(what: impl Into<String>) -> ! {
    raise(ErrorKind::NotImplementedError, what)
}

impl Builder {
    fn reset(&mut self) {
        let x = self.de.x.clone();
        self.de.D = vec![poly_int(1, &x)];
        self.de.T = vec![x];
        self.de.exts = Some(vec![None]);
        self.de.extargs = Some(vec![None]);
        self.de.ts = 0;
        // For various things that we change to make things work that we need
        // to change back when we are done.
        self.backsubs = vec![];
        self.tfuncs = vec![];
        self.newf = self.f.clone();
    }

    fn finish(mut self) -> DifferentialExtension {
        let (fa, fd) = frac_in(&self.newf, self.de.t());
        self.de.fa = Some(fa);
        self.de.fd = Some(fd);
        self.de.f = Some(self.f);
        self.de.newf = Some(self.newf);
        self.de.tfuncs = Some(self.tfuncs);
        self.de.backsubs = Some(self.backsubs);
        self.de.set_cases();
        self.de
    }

    fn build(&mut self, f: &Expr, options: BuildOptions) {
        let (mut exp_new_extension, mut log_new_extension) = (true, true);

        // case of 'automatic' choosing
        let rewrite_complex = options
            .rewrite_complex
            .unwrap_or_else(|| self.f.has_cls(C::ImaginaryUnit));

        if rewrite_complex {
            let rewritables: [(&[C], &str); 2] = [
                (
                    &[
                        C::Sin,
                        C::Cos,
                        C::Cot,
                        C::Tan,
                        C::Sinh,
                        C::Cosh,
                        C::Coth,
                        C::Tanh,
                    ],
                    "exp",
                ),
                (&[C::Asin, C::Acos, C::Acot, C::Atan], "log"),
            ];
            // rewrite the trigonometric components
            for (candidates, rule) in rewritables {
                let candidates: Vec<Pattern> =
                    candidates.iter().map(|c| Pattern::Class(*c)).collect();
                self.newf =
                    crate::rewrite::rewrite(&self.newf, &candidates, rule, true, &Hints::default());
            }
            self.newf = cancel(&self.newf);
        } else {
            let trig = [C::Sin, C::Cos, C::Tan, C::Atan, C::Asin, C::Acos];
            let atoms = self.f.atoms_where(|e| trig.contains(&e.cls()));
            if atoms.iter().any(|i| i.has(&self.de.x)) {
                not_implemented("Trigonometric extensions are not supported (yet!)");
            }
        }

        while !rational_in(&self.newf, &self.de.T) {
            if !exp_new_extension && !log_new_extension {
                // We couldn't find a new extension on the last pass, so I
                // guess we can't do it.
                not_implemented(format!(
                    "Couldn't find an elementary transcendental extension for {f}.  \
                     Try using a manual extension with the extension flag."
                ));
            }

            log_new_extension = self.rewrite_exps_pows(log_new_extension);
            self.rewrite_logs();

            if options.handle_first == First::Exp || !log_new_extension {
                match self.exp_part() {
                    Some(new) => exp_new_extension = new,
                    None => {
                        // reset and restart
                        self.f = self.newf.clone();
                        self.reset();
                        exp_new_extension = true;
                        continue;
                    }
                }
            }

            if options.handle_first == First::Log || !exp_new_extension {
                let logs = self.logs.clone();
                log_new_extension = self.log_part(&logs);
            }
        }
    }

    /// `self.newf = self.newf.xreplace({old: new})`.
    fn put(&mut self, old: &Expr, new: &Expr) {
        self.newf = replace(&self.newf, old, new);
    }

    /// The exponentials of `newf` that can be handled now, with those that
    /// are known already.
    fn find_exps(&mut self) {
        let t = &self.de.T;
        self.exps = update_sets(&self.exps, exps_of(&self.newf), |i| {
            let e = exp_arg(i);
            rational_in(e, t) && has_any(e, t)
        });
    }

    /// `_rewrite_exps_pows(...)`: rewrites exps and pows for better
    /// processing.
    fn rewrite_exps_pows(&mut self, mut log_new_extension: bool) -> bool {
        // Pre-preparsing.
        // ---------------
        // Get all exp arguments, so we can avoid ahead of time doing
        // something like t1 = exp(x), t2 = exp(x/2) == sqrt(t1).

        // Things like sqrt(exp(x)) do not automatically simplify to
        // exp(x/2), so they will be viewed as algebraic.  The easiest way
        // to handle this is to convert all instances of exp(a)**Rational
        // to exp(Rational*a) before doing anything else.  Note that the
        // _exp_part code can generate terms of this form, so we do need to
        // do this at each pass (or else modify it to not do that).
        let ratpows = self
            .newf
            .atoms_where(|i| i.is_Pow() && is_exp(i.arg(0)) && i.arg(1).is_Rational());
        let ratpows_repl: Vec<(Expr, Expr)> = ratpows
            .into_iter()
            .map(|i| {
                let new = exp(&ops::mul(i.arg(1), exp_arg(i.arg(0))));
                (i, new)
            })
            .collect();
        self.backsubs
            .extend(ratpows_repl.iter().map(|(i, j)| (j.clone(), i.clone())));
        self.newf = self.newf.xreplace(&ratpows_repl.into_iter().collect());

        // To make the process deterministic, the args are sorted
        // so that functions with smaller op-counts are processed first.
        // Ties are broken with the default_sort_key.
        self.find_exps();
        let t = self.de.T.clone();
        let atoms = self.newf.atoms_where(Expr::is_Pow);
        self.pows = update_sets(&self.pows, atoms, |i| {
            rational_in(i.arg(1), &t) && has_any(i.arg(1), &t)
        });
        self.numpows = update_sets(&self.numpows, self.pows.clone(), |i| !has_any(i.arg(0), &t));
        let others = (self.pows.iter())
            .filter(|i| !self.numpows.contains(i))
            .cloned()
            .collect();
        self.sympows = update_sets(&self.sympows, others, |i| {
            rational_in(i.arg(0), &t) && !i.arg(1).is_Integer()
        });

        // The easiest way to deal with non-base E powers is to convert them
        // into base E, integrate, and then convert back.
        for i in ordered(self.pows.clone()) {
            let (base, e) = (i.arg(0), i.arg(1));
            let new = exp(&ops::mul(e, &log(base)));
            // If exp is ever changed to automatically reduce exp(x*log(2))
            // to 2**x, then this will break.  The solution is to not change
            // exp to do that :)
            let newterm;
            if self.sympows.contains(&i) {
                if e.is_Rational() {
                    not_implemented(format!("Algebraic extensions are not supported ({i})."));
                }
                // We can add a**b only if log(a) in the extension, because
                // a**b == exp(b*log(a)).
                let (basea, based) = frac_in(base, self.de.t());
                match is_deriv_k(&basea, &based, &self.de) {
                    None => {
                        // Nonelementary monomial (so far)

                        // TODO: Would there ever be any benefit from just
                        // adding log(base) as a new monomial?
                        // ANSWER: Yes, otherwise we can't integrate x**x (or
                        // rather prove that it has no elementary integral)
                        // without first manually rewriting it as exp(x*log(x))
                        self.put(&i, &new);
                        self.backsubs.push((new, i.clone()));
                        log_new_extension = self.log_part(&[log(base)]);
                        self.find_exps();
                        continue;
                    }
                    Some((_, u, constant)) => {
                        newterm = exp(&ops::mul(e, &ops::add(&log(&constant), &u)));
                        // Under the current implementation, exp kills terms
                        // only if they are of the form a*log(x), where a is a
                        // Number.  This case should have already been killed
                        // by the above tests.
                        self.put(&i, &newterm);
                    }
                }
            } else if !self.numpows.contains(&i) {
                continue;
            } else {
                // i in numpows
                newterm = new.clone();
            }
            // TODO: Just put it in self.Tfuncs
            self.backsubs.push((new, i.clone()));
            self.put(&i, &newterm);
            self.exps.push(newterm);
        }
        log_new_extension
    }

    /// `_rewrite_logs(logs, symlogs)`: rewrites logs for better processing.
    fn rewrite_logs(&mut self) {
        let t = &self.de.T;
        let atoms = self.newf.atoms_where(|e| e.is_cls(C::Log));
        self.logs = update_sets(&self.logs, atoms.clone(), |i| {
            rational_in(i.arg(0), t) && has_any(i.arg(0), t)
        });
        self.symlogs = update_sets(&self.symlogs, atoms, |i| {
            let a = i.arg(0);
            has_any(i, t) && a.is_Pow() && rational_in(a.arg(0), t) && !a.arg(1).is_Integer()
        });

        // We can handle things like log(x**y) by converting it to y*log(x)
        // This will fix not only symbolic exponents of the argument, but any
        // non-Integer exponent, like log(sqrt(x)).  The exponent can also
        // depend on x, like log(x**x).
        for i in ordered(self.symlogs.clone()) {
            // Unlike in the exponential case above, we do not ever
            // potentially add new monomials (above we had to add log(a)).
            // Therefore, there is no need to run any is_deriv functions
            // here.  Just convert log(a**b) to b*log(a) and let
            // log_new_extension() handle it from there.
            let lbase = log(i.arg(0).arg(0));
            let new = ops::mul(i.arg(0).arg(1), &lbase);
            self.logs.push(lbase);
            self.put(&i, &new);
            self.backsubs.push((new, i));
        }

        // remove any duplicates
        let mut logs: Vec<Expr> = vec![];
        for l in self.logs.drain(..) {
            if !logs.contains(&l) {
                logs.push(l);
            }
        }
        sorted_default(&mut logs);
        self.logs = logs;
    }

    /// `argd*D(arga) - arga*D(argd)`.
    fn numerator_of_derivative(&self, arga: &Poly, argd: &Poly) -> Poly {
        let de = &self.de;
        argd.mul(&derivation(arga, de))
            .sub(&arga.mul(&derivation(argd, de)))
    }

    /// The new variable, with `Lambda(i, f(arg.subs(self.x, i)))` for it.
    fn new_variable(&mut self, kind: &str, arg: &Expr, f: fn(&Expr) -> Expr) -> Expr {
        let t = self.de.next_t();
        self.de.T.push(t.clone());
        self.de.extend(kind, arg);
        let i = if self.de.dummy {
            dummy(Some("i"), &[])
        } else {
            symbol("i")
        };
        let l = lambda::lambda(&i, &f(&arg.subs(&self.de.x, &i)));
        self.tfuncs.push(Obj::Expr(l));
        t
    }

    /// `_exp_part(exps)`: `Some(true)` for a new extension, `Some(false)` if
    /// the exponentials were rewritten in terms of the existing one, `None`
    /// to restart.
    fn exp_part(&mut self) -> Option<bool> {
        let mut new_extension = false;
        let expargs: Vec<Expr> = self.exps.iter().map(|i| exp_arg(i).clone()).collect();
        for (arg, mut others) in integer_powers_of_set(&expargs) {
            // Minimize potential problems with algebraic substitution
            others.in_order_by(|a, b| a.1.as_int().cmp(&b.1.as_int()));

            let (arga, argd) = frac_in(&arg, self.de.t());
            if let Some((mut ans, mut _u, mut n, mut constant)) =
                is_log_deriv_k_t_radical(&arga, &argd, &self.de, true)
            {
                // if n is 1 or -1, it's algebraic, but we can handle it
                if n == s::negative_one() {
                    // This probably will never happen, because
                    // Rational.as_numer_denom() returns the negative term in
                    // the numerator.  But in case that changes, reduce it to
                    // n == 1.
                    n = s::one();
                    constant = ops::neg(&constant);
                    ans = ans.into_iter().map(|(i, j)| (i, ops::neg(&j))).collect();
                }
                let product = |over: Option<&Expr>| {
                    mul((ans.iter())
                        .map(|(u, power)| match over {
                            None => ops::pow(u, power),
                            Some(n) => ops::pow(u, &ops::div(power, n)),
                        })
                        .collect())
                };
                let put_others = |newf: &Expr, rad: &Expr| {
                    let rule = others.iter().map(|(exparg, p)| {
                        let new = ops::mul(&exp(&ops::mul(&constant, p)), rad);
                        (exp(&ops::mul(p, exparg)), new)
                    });
                    newf.xreplace(&rule.collect())
                };

                if n == s::one() {
                    // Example: exp(x + x**2) over QQ(x, exp(x), exp(x**2))
                    let rad = product(None);
                    self.put(&exp(&arg), &ops::mul(&exp(&constant), &rad));
                    self.newf = put_others(&self.newf, &rad);
                    // TODO: Add something to backsubs to put exp(const*p)
                    // back together.
                    continue;
                }
                // Bad news: we have an algebraic radical.  But maybe we
                // could still avoid it by choosing a different extension.
                // For example, integer_powers() won't handle exp(x/2 + 1)
                // over QQ(x, exp(x)), but if we pull out the exp(1), it
                // will.  Or maybe we have exp(x + x**2/2), over
                // QQ(x, exp(x), exp(x**2)), which is exp(x)*sqrt(exp(x**2)),
                // but if we use QQ(x, exp(x), exp(x**2/2)), then they will
                // all work.
                //
                // So here is what we do: If there is a non-zero const, pull
                // it out and retry.  Also, if len(ans) > 1, then rewrite
                // exp(arg) as the product of exponentials from ans, and
                // retry that.  If const == 0 and len(ans) == 1, then we
                // assume that it would have been handled by either
                // integer_powers() or n == 1 above if it could be handled,
                // so we give up at that point.  For example, you can never
                // handle exp(log(x)/2) because it equals sqrt(x).
                if constant.truthy() || ans.len() > 1 {
                    let rad = product(Some(&n));
                    self.newf = put_others(&self.newf, &rad);
                    let rule = (self.de.T.iter().rev().cloned())
                        .zip(self.tfuncs.iter().rev().map(|f| apply(f, &self.de.x)))
                        .collect();
                    self.newf = self.newf.xreplace(&rule);
                    return None;
                }
                // TODO: give algebraic dependence in error string
                not_implemented("Cannot integrate over algebraic extensions.");
            }

            let darga = self.numerator_of_derivative(&arga, &argd);
            let (darga, dargd) = darga.cancel_include(&argd.pow(2));
            let darg = ops::div(&darga.as_expr(), &dargd.as_expr());
            let t = self.new_variable("exp", &arg, exp);
            let d = unexpanded(&darg, &t).mul(&unexpanded(&t, &t));
            self.de.D.push(d);
            let rule = (others.iter())
                .map(|(exparg, p)| (exp(exparg), ops::pow(&t, p)))
                .collect();
            self.newf = self.newf.xreplace(&rule);
            new_extension = true;
        }
        Some(new_extension)
    }

    /// `_log_part(logs)`: whether there is a new extension.
    fn log_part(&mut self, logs: &[Expr]) -> bool {
        let mut new_extension = false;
        let logargs: Vec<Expr> = logs.iter().map(|i| i.arg(0).clone()).collect();
        for arg in ordered(logargs) {
            // The log case is easier, because whenever a logarithm is
            // algebraic over the base field, it is of the form
            // a1*t1 + ... an*tn + c, which is a polynomial, so we can just
            // replace it with that. In other words, we don't have to worry
            // about radicals.
            let (arga, argd) = frac_in(&arg, self.de.t());
            if let Some((_, u, constant)) = is_deriv_k(&arga, &argd, &self.de) {
                let newterm = ops::add(&log(&constant), &u);
                self.put(&log(&arg), &newterm);
                continue;
            }
            let darga = self.numerator_of_derivative(&arga, &argd);
            let darg = ops::div(&darga.as_expr(), &argd.pow(2).as_expr());
            let t = self.new_variable("log", &arg, log);
            let d = cancel(&ops::div(&darg, &arg));
            self.de.D.push(unexpanded(&d, &t));
            self.put(&log(&arg), &t);
            new_extension = true;
        }
        new_extension
    }
}
