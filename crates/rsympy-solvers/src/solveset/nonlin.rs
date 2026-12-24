//! `substitution` and `nonlinsolve`.

use std::cell::RefCell;
use std::rc::Rc;

use rsympy_core::compare::{default_sort_key, key_lt, ordered_with, py_sort_by};
use rsympy_core::functions::lambda;
use rsympy_core::logic::boolalg::{and, eq_py_bool};

use super::*;

/// A partial solution, `{symbol: value}`. SymPy changes these dicts and the
/// lists of them in place while other lists hold them, too, so they are
/// shared here as they are there.
type Sol = Rc<RefCell<PyDict<Expr, Expr>>>;
/// A list of partial solutions, shared the same way.
type Sols = Rc<RefCell<Vec<Sol>>>;

fn new_sol(d: PyDict<Expr, Expr>) -> Sol {
    Rc::new(RefCell::new(d))
}

/// `a == b` for two dicts.
fn dict_eq(a: &Sol, b: &Sol) -> bool {
    if Rc::ptr_eq(a, b) {
        return true;
    }
    let (a, b) = (a.borrow(), b.borrow());
    a.len() == b.len() && a.iter().all(|(k, v)| b.get(k) == Some(v))
}

/// `l.remove(x)`.
fn remove(l: &Sols, x: &Sol) {
    let at = l.borrow().iter().position(|y| dict_eq(y, x));
    match at {
        Some(i) => {
            l.borrow_mut().remove(i);
        }
        None => raise(ErrorKind::ValueError, "list.remove(x): x not in list"),
    }
}

/// `if x not in l: l.append(x)`.
fn append_new(l: &Sols, x: &Sol) {
    if !l.borrow().iter().any(|y| dict_eq(y, x)) {
        l.borrow_mut().push(x.clone());
    }
}

fn subs_sol(e: &Expr, sol: &PyDict<Expr, Expr>) -> Expr {
    let pairs = sol.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    rsympy_core::basic::subs(e, rsympy_core::basic::SubsArgs::Unordered(pairs), false)
}

/// Which elements `set.pop()` gives in one run of `substitution`, where the
/// sets have several. Python's choice hangs on the hash seed.
#[derive(Default)]
struct Picks {
    /// The choices to make, then always the first element.
    path: Vec<usize>,
    /// The sizes of the sets met so far.
    sizes: Vec<usize>,
}

thread_local! {
    static PICKS: RefCell<Picks> = RefCell::default();
}

/// `set(set_).pop()`.
fn pop(set: &Expr) -> Expr {
    match set.args() {
        [e] => e.clone(),
        [] => raise(ErrorKind::KeyError, "pop from an empty set"),
        several => PICKS.with_borrow_mut(|p| {
            let i = p.path.get(p.sizes.len()).copied().unwrap_or(0);
            p.sizes.push(several.len());
            several[i].clone()
        }),
    }
}

/// What `run` gives whichever elements [`pop`] takes; `NotPortedYet` if that
/// makes a difference, as SymPy's own answer is not determined then.
fn for_every_pick(run: impl Fn() -> Expr) -> Expr {
    const MANY: usize = 16;
    let undetermined =
        || -> ! { not_ported("substitution: the pop() of a set with several elements") };
    let mut path: Vec<usize> = Vec::new();
    let mut answer: Option<Expr> = None;
    for _ in 0..MANY {
        PICKS.set(Picks {
            path: path.clone(),
            sizes: vec![],
        });
        let got = catch(&run);
        let sizes = PICKS.take().sizes;
        let got = match got {
            Ok(got) => got,
            Err(e) if sizes.is_empty() && answer.is_none() => reraise(e),
            Err(e) if e.kind == ErrorKind::NotPortedYet => reraise(e),
            Err(_) => undetermined(),
        };
        if answer.as_ref().is_some_and(|a| *a != got) {
            undetermined();
        }
        answer = Some(got);
        // the next choices
        path.resize(sizes.len(), 0);
        while path.last().is_some_and(|i| i + 1 == sizes[path.len() - 1]) {
            path.pop();
        }
        match path.last_mut() {
            Some(i) => *i += 1,
            None => return answer.expect("one"),
        }
    }
    undetermined()
}

/// `e == S.Reals`.
fn is_reals(e: &Expr) -> bool {
    e.is_cls(C::Reals) || *e == interval_with(&s::negative_infinity(), &s::infinity(), true, true)
}

/// `_return_conditionset(eqs, symbols)`.
fn return_conditionset(eqs: &[Expr], symbols: &[Expr]) -> Expr {
    let eqs = eqs.iter().map(|lhs| equality(lhs, &s::zero())).collect();
    let space = product_set(vec![complexes(); symbols.len()]);
    conditionset::new(&tuple(symbols.to_vec()), &and(eqs), &space)
}

/// What the functions inside `substitution` share.
struct Substitution<'a> {
    known_symbols: &'a [Expr],
    exclude: &'a [Expr],
    all_symbols: &'a [Expr],
    eqs_in_better_order: Vec<Expr>,
    /// complements and intersection for particular symbol
    complements: PyDict<Expr, Expr>,
    intersections: PyDict<Expr, Expr>,
}

/// The images of `Lambda`s that solutions stand for: `{expr: ImageSet}`.
type Images = PyDict<Expr, Expr>;

impl Substitution<'_> {
    fn unsolved_syms(&self, eq: &Expr) -> Vec<Expr> {
        let mut unsolved: Vec<Expr> = eq
            .free_symbols()
            .into_iter()
            .filter(|x| !self.known_symbols.contains(x) && self.all_symbols.contains(x))
            .collect();
        py_sort_by(&mut unsolved, |a, b| {
            key_lt(&default_sort_key(a, None), &default_sort_key(b, None))
        });
        unsolved
    }

    /// `add_intersection_complement(result, intersections, complements)`: if
    /// solveset has returned some intersection/complement for any symbol, it
    /// is added in the final solution.
    fn add_intersection_complement(&self, result: Vec<Sol>) -> Vec<Sol> {
        let mut final_result = Vec::new();
        'sols: for res in result {
            let items: Vec<(Expr, Expr)> = res
                .borrow()
                .iter()
                .map(|(k, v)| (k.clone(), v.clone()))
                .collect();
            for (key_res, value_res) in items {
                let intersect_set = self.intersections.get(&key_res).filter(|e| e.truthy());
                let complement_set = self.complements.get(&key_res).filter(|e| e.truthy());
                if intersect_set.is_none() && complement_set.is_none() {
                    continue;
                }
                let mut new_value = finite_set(vec![value_res]);
                if let Some(i) = intersect_set
                    && *i != complexes()
                {
                    new_value = intersection(vec![new_value, i.clone()]);
                }
                if let Some(c) = complement_set {
                    new_value = complement(&new_value, c);
                }
                if is_empty_set(&new_value) {
                    continue 'sols;
                }
                if is_finite_set(&new_value) && new_value.args().len() == 1 {
                    new_value = new_value.arg(0).clone();
                }
                res.borrow_mut().insert(key_res, new_value);
            }
            final_result.push(res);
        }
        final_result
    }

    /// `_extract_main_soln(sym, sol, soln_imageset)`.
    fn extract_main_soln(&mut self, sym: &Expr, sol: &Expr, soln_imageset: &mut Images) -> Expr {
        // if there is union, then need to check
        // Complement, Intersection, Imageset.
        // Order should not be changed.
        let mut sol = sol.clone();
        if is_condition_set(&sol) {
            // extracts any solution in ConditionSet
            sol = sol.arg(2).clone();
        }
        if sol.is_cls(C::Complement) {
            // extract solution and complement
            self.complements.insert(sym.clone(), sol.arg(1).clone());
            sol = sol.arg(0).clone();
        }
        // if there is union of Imageset or other in soln.
        if sol.is_cls(C::Union) {
            let sol_args = sol.args().to_vec();
            sol = s::empty_set();
            // We need in sequence so append finteset elements
            // and then imageset or other.
            for sol_arg2 in sol_args {
                let part = if is_finite_set(&sol_arg2) {
                    sol_arg2
                } else {
                    finite_set(vec![sol_arg2])
                };
                sol = union(vec![sol, part]);
            }
        }
        if sol.is_cls(C::Intersection) {
            // Interval/Set will be at 0th index always
            if !is_reals(sol.arg(0)) && *sol.arg(0) != complexes() {
                self.intersections.insert(sym.clone(), sol.arg(0).clone());
            }
            sol = sol.arg(1).clone();
        }
        // after intersection and complement Imageset should be checked.
        if sol.is_cls(C::ImageSet) {
            let expr2 = lambda::expr(sol.arg(0));
            soln_imageset.insert(expr2.clone(), sol);
            sol = finite_set(vec![expr2]);
        }
        if !is_finite_set(&sol) {
            sol = finite_set(vec![sol]);
        }
        sol
    }

    /// `_check_exclude(rnew, imgset_yes)`: whether the solution satisfies an
    /// expression of `exclude`; None if that cannot be found out.
    fn check_exclude(&self, rnew: &Sol, imgset_yes: &Option<(Expr, Expr)>) -> Option<bool> {
        let mut rnew_ = rnew.borrow().clone();
        let copied = imgset_yes.is_some();
        if let Some((dummy_n, _)) = imgset_yes {
            // replace all dummy variables (Imageset lambda variables) with
            // zero before `checksol`. Considering fundamental soln for
            // `checksol`.
            for (_, v) in rnew_.iter_mut() {
                *v = v.subs(dummy_n, &s::zero());
            }
        }
        // something like : `Mod(-log(3), 2*I*pi)` can't be
        // simplified right now, so `checksol` returns `TypeError`.
        let satisfy = catch_kind(ErrorKind::TypeError, || {
            self.exclude
                .iter()
                .any(|d| need::checksol(std::slice::from_ref(d), &mut rnew_, false) == Some(true))
        });
        if !copied {
            // checksol got the solution itself, and may have simplified it
            *rnew.borrow_mut() = rnew_;
        }
        satisfy
    }

    /// `_append_new_soln(...)`: whether the solution must be deleted.
    #[allow(clippy::too_many_arguments)]
    fn append_new_soln(
        &self,
        rnew: &Sol,
        new: Option<(&Expr, &Expr)>, // (sym, sol)
        imgset_yes: &Option<(Expr, Expr)>,
        soln_imageset: &Images,
        original_imageset: &Images,
        newresult: &Sols,
        eq: Option<&Expr>,
    ) -> bool {
        let mut rnew = rnew.clone();
        let mut delete_soln = false;
        let restore_imgset = |rnew: &Sol| {
            for (key, img) in original_imageset.iter() {
                if rnew.borrow().contains_key(key) {
                    rnew.borrow_mut().insert(key.clone(), img.clone());
                }
            }
            append_new(newresult, rnew);
        };
        // `_append_eq(eq, newresult, rnew, delete_soln, n)`
        let append_eq = |eq: &Expr, rnew: &mut Sol, delete_soln: &mut bool, n: Option<&Expr>| {
            let u = dummy(Some("u"), &[]);
            let eq = match n {
                Some(n) => eq.subs(n, &s::zero()),
                None => eq.clone(),
            };
            let known = eq_py_bool(&eq, true) || eq_py_bool(&eq, false);
            let satisfy = if known {
                Some(true) // `eq` itself, which is not `False`
            } else {
                need::checksol(std::slice::from_ref(&u), &mut dict1(&u, &eq), true)
            };
            if satisfy == Some(false) {
                *delete_soln = true;
                *rnew = new_sol(PyDict::new());
            } else {
                newresult.borrow_mut().push(rnew.clone());
            }
        };
        // soln should not satisfy expr present in `exclude` list.
        if self.check_exclude(&rnew, imgset_yes) == Some(true) {
            delete_soln = true;
            rnew = new_sol(PyDict::new());
        } else if let Some((local_n, base)) = imgset_yes {
            // if it is imageset
            if let Some((sym, sol)) = new
                && sol.truthy()
            {
                // use one dummy `n` which is in previous imageset
                let pairs = atoms(sol, &[Pattern::Class(C::Dummy)])
                    .into_iter()
                    .map(|d| (d, local_n.clone()))
                    .collect();
                let body = rsympy_core::basic::subs(
                    sol,
                    rsympy_core::basic::SubsArgs::Sequence(pairs),
                    false,
                );
                let image = image_set(&lambda(local_n, &body), vec![base.clone()]);
                rnew.borrow_mut().insert(sym.clone(), image);
            }
            if let Some(eq) = eq {
                append_eq(eq, &mut rnew, &mut delete_soln, Some(local_n));
            }
        } else if let Some(eq) = eq {
            append_eq(eq, &mut rnew, &mut delete_soln, None);
        } else if let Some((sym, sol)) = new
            && let Some(img) = soln_imageset.get(sol)
        {
            rnew.borrow_mut().insert(sym.clone(), img.clone());
            // restore original imageset
            restore_imgset(&rnew);
        } else {
            newresult.borrow_mut().push(rnew.clone());
        }
        restore_imgset(&rnew);
        delete_soln
    }

    /// `_solve_using_known_values(result, solver)`, with `solveset_real` or
    /// `solveset_complex`: the solutions, and how often solveset was called
    /// and gave a ConditionSet.
    fn solve_using_known_values(&mut self, result: &Sols, real: bool) -> (Sols, i64, i64) {
        let solver = if real {
            solveset_real
        } else {
            solveset_complex
        };
        let mut result = result.clone();
        // stores imageset <expr: imageset(Lambda(n, expr), base)>.
        let mut soln_imageset = Images::new();
        let mut total_solvest_call = 0;
        let mut total_conditionst = 0;

        // sort equations so the one with the fewest potential
        // symbols appears first
        for (index, eq) in self.eqs_in_better_order.clone().iter().enumerate() {
            let newresult: Sols = Rc::default();
            // if imageset, expr is used to solve for other symbol
            let mut imgset_yes: Option<(Expr, Expr)> = None;
            // (the list can lose items while Python iterates over it)
            let mut at = 0;
            loop {
                let Some(res) = result.borrow().get(at).cloned() else {
                    break;
                };
                at += 1;
                let mut original_imageset = Images::new();
                let mut got_symbol: Vec<Expr> = Vec::new(); // symbols solved in one iteration
                // find the imageset and use its expr.
                for (k, v) in res.borrow_mut().iter_mut() {
                    if v.is_cls(C::ImageSet) {
                        let image = v.clone();
                        let expr = lambda::expr(image.arg(0));
                        let dummies = atoms(&expr, &[Pattern::Class(C::Dummy)]);
                        *v = expr;
                        original_imageset.insert(k.clone(), image.clone());
                        let dummy_n = match dummies.as_slice() {
                            [n] => n.clone(),
                            [] => raise(ErrorKind::KeyError, "pop from an empty set"),
                            _ => not_ported("substitution: an ImageSet with several Dummies"),
                        };
                        let [_, base] = image.args() else {
                            raise(ErrorKind::ValueError, "too many values to unpack");
                        };
                        imgset_yes = Some((dummy_n, base.clone()));
                    } else if is_finite_set(v) {
                        raise(ErrorKind::AssertionError, ""); // internal error
                    }
                }
                // update eq with everything that is known so far
                let eq2 = expand(&subs_sol(eq, &res.borrow()));
                if let Some((n, _)) = &imgset_yes
                    && !eq2.has(n)
                {
                    // The substituted equation simplified in such a way that
                    // it's no longer necessary to encapsulate a potential
                    // new solution in an ImageSet.
                    imgset_yes = None;
                }
                let unsolved_syms = self.unsolved_syms(&eq2);
                if unsolved_syms.is_empty() {
                    if !res.borrow().is_empty() {
                        let delete_res = self.append_new_soln(
                            &res,
                            None,
                            &imgset_yes,
                            &soln_imageset,
                            &original_imageset,
                            &newresult,
                            Some(&eq2),
                        );
                        if delete_res {
                            // substituting `res` in eq2 doesn't return `zero`
                            // or it satisfies expr of `exclude` list.
                            remove(&result, &res);
                        }
                    }
                    continue; // skip as it's independent of desired symbols
                }
                let deps: Vec<Pattern> = unsolved_syms.iter().cloned().map(Pattern::Expr).collect();
                let (depen1, depen2) = eq2.as_independent(&deps, None);
                if (depen1.has_cls(C::Abs) || depen2.has_cls(C::Abs)) && !real {
                    // Absolute values cannot be inverted in the complex domain
                    continue;
                }
                soln_imageset = Images::new();
                for sym in &unsolved_syms {
                    let mut not_solvable = false;
                    let attempt = catch(|| {
                        let mut soln = solver(&eq2, sym);
                        total_solvest_call += 1;
                        if soln.is_cls(C::Complement) {
                            // separate solution and complement
                            self.complements.insert(sym.clone(), soln.arg(1).clone());
                            soln = soln.arg(0).clone();
                        }
                        if soln.is_cls(C::Intersection) {
                            // Interval will be at 0th index always
                            if !is_reals(soln.arg(0)) {
                                self.intersections.insert(sym.clone(), soln.arg(0).clone());
                            }
                            let soln_new = soln.arg(1).clone();
                            if soln_new.truthy() {
                                soln = soln_new;
                            }
                        }
                        if index > 0
                            && real
                            && !soln.is_cls(C::ImageSet)
                            && !is_condition_set(&soln)
                        {
                            // one symbol's real soln, another symbol may
                            // have corresponding complex soln.
                            soln = union(vec![soln, solveset_complex(&eq2, sym)]);
                        }
                        soln
                    });
                    let mut soln = match attempt {
                        Ok(soln) => soln,
                        // If solveset is not able to solve equation `eq2`.
                        // Next time we may get soln using next equation
                        Err(e)
                            if e.kind.is_subclass_of(ErrorKind::NotImplementedError)
                                || e.kind.is_subclass_of(ErrorKind::ValueError) =>
                        {
                            continue;
                        }
                        Err(e) => reraise(e),
                    };
                    if is_condition_set(&soln) {
                        let base_set = soln.arg(2).clone();
                        if is_reals(&base_set) || base_set == complexes() {
                            soln = s::empty_set();
                            // don't do `continue` we may get soln
                            // in terms of other symbol(s)
                            not_solvable = true;
                            total_conditionst += 1;
                        } else {
                            soln = base_set;
                        }
                    }
                    if !is_empty_set(&soln) {
                        soln = self.extract_main_soln(sym, &soln, &mut soln_imageset);
                    }
                    for sol in soln.args() {
                        // sol is not a `Union` since we checked it
                        // before this loop
                        let sol = self.extract_main_soln(sym, sol, &mut soln_imageset);
                        let sol = pop(&sol);
                        let free = sol.free_symbols();
                        if got_symbol.iter().any(|ss| free.contains(ss)) {
                            // sol depends on previously solved symbols
                            continue;
                        }
                        // put each solution in res and append the new result
                        // in the new result list (solution for symbol `s`)
                        // along with old results.
                        let mut rnew = res.borrow().clone();
                        for (_, v) in rnew.iter_mut() {
                            if v.is_a(Tag::Expr) && sol.is_a(Tag::Expr) {
                                // if any unsolved symbol is present
                                // Then subs known value
                                *v = v.subs(sym, &sol);
                            }
                        }
                        // and add this new solution
                        let value = match soln_imageset.get(&sol) {
                            Some(imgst) => {
                                // replace all lambda variables with 0.
                                let lamda = imgst.arg(0);
                                let zeros = vec![s::zero(); lambda::variables(lamda).len()];
                                lambda::call(lamda, &zeros)
                            }
                            None => sol.clone(),
                        };
                        rnew.insert(sym.clone(), value);
                        let delete_res = self.append_new_soln(
                            &new_sol(rnew),
                            Some((sym, &sol)),
                            &imgset_yes,
                            &soln_imageset,
                            &original_imageset,
                            &newresult,
                            None,
                        );
                        if delete_res {
                            // deleting the `res` (a soln) since it satisfies
                            // eq of `exclude` list
                            remove(&result, &res);
                        }
                    }
                    // solution got for sym
                    if !not_solvable && !got_symbol.contains(sym) {
                        got_symbol.push(sym.clone());
                    }
                }
            }
            // next time use this new soln
            if !newresult.borrow().is_empty() {
                result = newresult;
            }
        }
        (result, total_solvest_call, total_conditionst)
    }
}

/// `substitution(system, symbols, result, known_symbols, exclude,
/// all_symbols)`. (`result=[{}]` is one empty dict.) The solutions that it
/// removes from that list are missing in `left` afterwards.
pub fn substitution(
    system: &[Expr],
    symbols: &[Expr],
    result: Vec<PyDict<Expr, Expr>>,
    left: &RefCell<Vec<PyDict<Expr, Expr>>>,
    known_symbols: &[Expr],
    exclude: &[Expr],
    all_symbols: Option<&[Expr]>,
) -> Expr {
    for_every_pick(|| {
        substitute(
            system,
            symbols,
            result.clone(),
            left,
            known_symbols,
            exclude,
            all_symbols,
        )
    })
}

fn substitute(
    system: &[Expr],
    symbols: &[Expr],
    result: Vec<PyDict<Expr, Expr>>,
    left: &RefCell<Vec<PyDict<Expr, Expr>>>,
    known_symbols: &[Expr],
    exclude: &[Expr],
    all_symbols: Option<&[Expr]>,
) -> Expr {
    if system.is_empty() {
        return s::empty_set();
    }
    let system: Vec<Expr> = system
        .iter()
        .map(|e| match e.cls() {
            C::Equality => ops::sub(e.arg(0), e.arg(1)),
            _ => e.clone(),
        })
        .collect();
    let Some(first) = symbols.first() else {
        raise(
            ErrorKind::ValueError,
            "Symbols must be given, for which solution of the system is to be found.",
        )
    };
    if !first.is_Symbol() {
        raise(
            ErrorKind::ValueError,
            "Iterable of symbols must be given as second argument",
        );
    }
    // By default `all_symbols` will be same as `symbols`
    let all_symbols = all_symbols.unwrap_or(symbols);

    let mut st = Substitution {
        known_symbols,
        exclude,
        all_symbols,
        eqs_in_better_order: vec![],
        complements: PyDict::new(),
        intersections: PyDict::new(),
    };
    // sort such that equation with the fewest potential symbols is first.
    let order = |e: &Expr| {
        // (a sort key that is just a number)
        default_sort_key(&int(st.unsolved_syms(e).len() as i64), None)
    };
    let better_order = ordered_with(system, &[&order], true);
    st.eqs_in_better_order = better_order;

    let old_result: Sols = Rc::new(RefCell::new(result.into_iter().map(new_sol).collect()));
    let (new_result_real, solve_call1, cnd_call1) = st.solve_using_known_values(&old_result, true);
    let (new_result_complex, solve_call2, cnd_call2) =
        st.solve_using_known_values(&old_result, false);
    *left.borrow_mut() = old_result
        .borrow()
        .iter()
        .map(|d| d.borrow().clone())
        .collect();

    // If total_solveset_call is equal to total_conditionset
    // then solveset failed to solve all of the equations.
    // In this case we return a ConditionSet here.
    let total_conditionset = -1 + cnd_call1 + cnd_call2;
    let total_solveset_call = -1 + solve_call1 + solve_call2;
    if total_conditionset == total_solveset_call && total_solveset_call != -1 {
        return return_conditionset(&st.eqs_in_better_order, all_symbols);
    }

    // don't keep duplicate solutions
    let same = |i: &Sol, j: &Sol| {
        let (i, j) = (i.borrow(), j.borrow());
        i.len() == j.len()
            && i.keys().all(|k| j.contains_key(k))
            && i.values()
                .zip(j.values())
                .all(|(a, b)| dummy_eq(a, b, None))
    };
    let filtered_complex: Vec<Sol> = new_result_complex
        .borrow()
        .iter()
        .filter(|i| !new_result_real.borrow().iter().any(|j| same(i, j)))
        .cloned()
        .collect();
    // overall result
    let mut result = new_result_real.borrow().clone();
    result.extend(filtered_complex);

    let all: Sols = Rc::default();
    let mut result_infinite = Vec::new();
    for res in result {
        if res.borrow().is_empty() {
            // means {None : None}
            continue;
        }
        // If length < len(all_symbols) means infinite soln.
        // Some or all the soln is dependent on 1 symbol.
        // eg. {x: y+2} then final soln {x: y+2, y: y}
        if res.borrow().len() < all_symbols.len() {
            for sym in all_symbols {
                if !res.borrow().contains_key(sym) {
                    res.borrow_mut().insert(sym.clone(), sym.clone());
                }
            }
            result_infinite.push(res.clone());
        }
        append_new(&all, &res);
    }
    let mut result_all_variables = all.take();
    if !result_infinite.is_empty() {
        // we have general soln
        // eg : [{x: -1, y : 1}, {x : -y, y: y}] then
        // return [{x : -y, y : y}]
        result_all_variables = result_infinite;
    }
    if !st.intersections.is_empty() || !st.complements.is_empty() {
        result_all_variables = st.add_intersection_complement(result_all_variables);
    }

    // convert to ordered tuple
    let mut result = s::empty_set();
    for r in result_all_variables {
        let point = to_tuple(&r.borrow(), all_symbols);
        result = union(vec![result, finite_set(vec![point])]);
    }
    result
}

/// `tuple(sol[s] for s in symbols)`.
fn to_tuple(sol: &PyDict<Expr, Expr>, symbols: &[Expr]) -> Expr {
    let value = |x: &Expr| match sol.get(x) {
        Some(v) => v.clone(),
        None => raise(ErrorKind::KeyError, x.to_string()),
    };
    tuple(symbols.iter().map(value).collect())
}

/// `_solveset_work(system, symbols)`.
fn solveset_work(system: &[Expr], symbols: &[Expr]) -> Expr {
    let soln = solveset(&system[0], Some(&symbols[0]), &complexes());
    if is_finite_set(&soln) {
        let points = soln.args().iter().map(|s_| tuple(vec![s_.clone()]));
        finite_set(points.collect())
    } else {
        finite_set(vec![tuple(vec![soln])])
    }
}

/// What `_separate_poly_nonpoly` returns.
struct Separated {
    polys: Vec<Poly>,
    nonpolys: Vec<Expr>,
    denominators: Vec<Expr>,
    /// expressions containing radicals that were processed using unrad
    unrad_changed: Vec<Expr>,
}

/// `_separate_poly_nonpoly(system, symbols)`.
fn separate_poly_nonpoly(system: &[Expr], symbols: &[Expr]) -> Separated {
    let mut out = Separated {
        polys: vec![],
        nonpolys: vec![],
        denominators: vec![],
        unrad_changed: vec![],
    };
    let mut poly = None;
    for eq in system {
        // Store denom expressions that contain symbols
        for d in need::simple_dens(eq, symbols) {
            if !out.denominators.contains(&d) {
                out.denominators.push(d);
            }
        }
        // Convert equality to expression
        let mut eq = match eq.cls() {
            C::Equality => ops::sub(eq.arg(0), eq.arg(1)),
            _ => eq.clone(),
        };
        // try to remove sqrt and rational power
        if let Some((eq_unrad, cov)) = need::unrad(&need::simplify(&eq), symbols) {
            out.unrad_changed.push(eq.clone());
            if cov.is_empty() {
                eq = eq_unrad;
            }
        }
        if eq.is_a(Tag::Expr) {
            eq = eq.as_numer_denom().0;
            poly = Poly::as_poly_extension(&eq, symbols);
        } else if need::simplify(&eq).is_number() {
            continue;
        }
        // (for an equation that is no Expr, `poly` is the previous one's)
        match &poly {
            Some(p) => out.polys.push(p.clone()),
            None => out.nonpolys.push(eq),
        }
    }
    out
}

/// `_handle_poly(polys, symbols)`: `(poly_sol, poly_eqs)`, the possible
/// solutions and a new system of polynomial equations to be solved if not
/// everything can be solved directly here.
fn handle_poly(polys: &[Poly], symbols: &[Expr]) -> (Vec<PyDict<Expr, Expr>>, Vec<Expr>) {
    let no_information = || vec![PyDict::new()]; // No equations solved yet
    let inexact = polys.iter().any(|p| !p.is_exact());
    let polys: Vec<Poly> = if inexact {
        // The use of Groebner over RR is likely to result incorrectly in an
        // inconsistent Groebner basis. So, convert any float coefficients to
        // Rational before computing the Groebner basis.
        polys.iter().map(Poly::rationalized).collect()
    } else {
        polys.to_vec()
    };
    let floats = |basis: Vec<Expr>| -> Vec<Expr> {
        if inexact {
            basis.iter().map(need::nfloat).collect()
        } else {
            basis
        }
    };

    // Compute a Groebner basis in grevlex order wrt the ordering given. We
    // will try to convert this to lex order later.
    let basis = need::groebner_polys(&polys, symbols, "grevlex");

    if basis.exprs().contains(&s::one()) {
        // No solutions (inconsistent equations)
        (vec![], vec![])
    } else if basis.is_zero_dimensional() {
        // Finite number of solutions: convert Groebner basis to lex ordering
        let basis = floats(basis.fglm("lex").exprs());
        // Solve the zero-dimensional case using solve_poly_system if
        // possible. strict=True ensures that we either get a complete
        // solution set in radicals or UnsolvableFactorError will be raised.
        match catch(|| need::solve_poly_system(&basis, symbols, true)) {
            // Failure... not fully solvable in radicals. Return the
            // lex-order basis for substitution to handle.
            Err(e) if is_error(&e, "UnsolvableFactorError") => (no_information(), basis),
            Err(e) => reraise(e),
            Ok(result) => {
                let sols = result
                    .into_iter()
                    .map(|res| symbols.iter().cloned().zip(res).collect())
                    .collect();
                (sols, vec![])
            }
        }
    } else {
        // Infinite families of solutions: compute the lex basis directly
        let basis = need::groebner_polys(&polys, symbols, "lex").exprs();
        (no_information(), floats(basis))
    }
}

/// `nonlinsolve(system, *symbols)`.
pub fn nonlinsolve(system: &[Expr], symbols: &[Expr]) -> Expr {
    if system.is_empty() {
        return s::empty_set();
    }
    if symbols.is_empty() {
        raise(
            ErrorKind::IndexError,
            "Symbols must be given, for which solution of the system is to be found.",
        );
    }
    let mut system = system.to_vec();
    let mut symbols = symbols.to_vec();
    // (`recast_to_symbols` leaves a system in Symbols as it is)
    if !symbols.iter().all(Expr::is_Symbol) {
        let swap;
        (system, symbols, swap) = need::recast_to_symbols(&system, &symbols);
        if !swap.is_empty() {
            let soln = nonlinsolve(&system, &symbols);
            let back = |i: &Expr| xreplace(i, &swap);
            return finite_set(
                sets::iter::list(&soln)
                    .iter()
                    .map(|s_| tuple(s_.args().iter().map(back).collect()))
                    .collect(),
            );
        }
    }

    if let ([_], [_]) = (system.as_slice(), symbols.as_slice()) {
        return solveset_work(&system, &symbols);
    }

    // main code of def nonlinsolve() starts from here
    let Separated {
        polys,
        nonpolys,
        denominators,
        unrad_changed,
    } = separate_poly_nonpoly(&system, &symbols);

    let mut poly_eqs = vec![];
    let mut poly_sol = vec![PyDict::new()];
    if !polys.is_empty() {
        (poly_sol, poly_eqs) = handle_poly(&polys, &symbols);
        if poly_sol.first().is_some_and(|d| !d.is_empty()) && !unrad_changed.is_empty() {
            let free = |l: Vec<Expr>| -> std::collections::HashSet<Expr> {
                l.iter().flat_map(Expr::free_symbols).collect()
            };
            let poly_syms = free(polys.iter().map(Poly::as_expr).collect());
            if free(unrad_changed.clone()) == poly_syms {
                // if all the symbols have been solved by _handle_poly
                // and unrad has been used then check solutions
                poly_sol.retain_mut(|sol| need::checksol(&unrad_changed, sol, false) == Some(true));
            }
        }
    }

    // Collect together the unsolved polynomials with the non-polynomial
    // equations.
    let mut remaining = poly_eqs;
    remaining.extend(nonpolys);
    if remaining.is_empty() {
        // If there is nothing left to solve then return the solution from
        // solve_poly_system directly.
        return finite_set(poly_sol.iter().map(|sol| to_tuple(sol, &symbols)).collect());
    }

    // Here we handle:
    //
    //  1. The Groebner basis if solve_poly_system failed.
    //  2. The Groebner basis in the positive-dimensional case.
    //  3. Any non-polynomial equations
    let subs_res = substitution(
        &remaining,
        &symbols,
        poly_sol,
        &RefCell::default(),
        &[],
        &denominators,
        None,
    );
    if !is_finite_set(&subs_res) || unrad_changed.is_empty() {
        return subs_res;
    }
    // check solutions produced by substitution. (SymPy means to skip those
    // with Set values, but looks for them among the symbols.)
    let correct_sols = subs_res
        .args()
        .iter()
        .filter_map(|point| {
            let mut sol = symbols.iter().cloned().zip(point.args().to_vec()).collect();
            // (which may simplify the values)
            let ok = need::checksol(&unrad_changed, &mut sol, false) != Some(false);
            ok.then(|| to_tuple(&sol, &symbols))
        })
        .collect();
    finite_set(correct_sols)
}
