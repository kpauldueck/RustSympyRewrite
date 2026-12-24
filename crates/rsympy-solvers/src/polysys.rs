//! `sympy.solvers.polysys`: systems of polynomial equations.

use std::rc::Rc;

use rsympy_core::compare::{SortKey, default_sort_key, key_lt, py_sort_by, py_sort_by_reverse};
use rsympy_core::error::{ErrorKind, catch, not_ported, raise, reraise};
use rsympy_core::expr::Expr;
use rsympy_core::exprtools::factor_terms;
use rsympy_core::functions::Hints;
use rsympy_core::logic::boolalg::{and, or};
use rsympy_core::parsing::Obj;
use rsympy_core::parsing::dispatch::iterate;
use rsympy_core::parsing::eval::{Args, py_eq as obj_eq, sympify_expr, type_name};
use rsympy_core::parsing::ext;
use rsympy_core::polys::options::Options;
use rsympy_core::relational::equality;
use rsympy_core::symbol::dummy;
use rsympy_core::{ClassId as C, Tag, s};

use crate::need_systems::{self as need, Domain, Poly, PolyArgs, Rep};

/// A solution: a value for each generator.
pub type Solution = Vec<Expr>;

/// `sorted(solutions, key=default_sort_key)` for tuples of expressions.
fn sort_solutions(solutions: Vec<Solution>) -> Vec<Solution> {
    let one = || SortKey::tuple(vec![SortKey::Int(1)]);
    let mut keyed: Vec<(SortKey, Solution)> = solutions
        .into_iter()
        .map(|t| {
            // ((10, 0, 'tuple'), (len(args), args), S.One.sort_key(), S.One):
            // all but the args is the same for each
            let args = t.iter().map(|e| default_sort_key(e, None)).collect();
            let key = SortKey::tuple(vec![
                SortKey::Int(t.len() as i64),
                SortKey::tuple(args),
                one(),
            ]);
            (key, t)
        })
        .collect();
    py_sort_by(&mut keyed, |a, b| key_lt(&a.0, &b.0));
    keyed.into_iter().map(|(_, t)| t).collect()
}

fn roots(f: &Expr, gens: &[Expr], strict: bool) -> Vec<Expr> {
    // UnsolvableFactorError if strict=True and the solution from
    // `roots` is incomplete
    need::roots(f, gens, &[("strict", strict)])
        .keys()
        .cloned()
        .collect()
}

/// `solve_poly_system(seq, *gens, strict=strict, **args)`
pub(crate) fn solve_poly_system(
    seq: &[Expr],
    gens: &[Expr],
    strict: bool,
    args: &PolyArgs,
) -> Option<Vec<Solution>> {
    let (polys, opt) = match catch(|| need::parallel_poly_from_expr(seq, gens, args)) {
        Ok(v) => v,
        Err(e) if e.kind == ErrorKind::PolificationFailed => raise(
            ErrorKind::ComputationFailed,
            format!(
                "Cannot compute solve_poly_system({}) without generators",
                e.message
            ),
        ),
        Err(e) => reraise(e),
    };

    if let ([f, g], 2) = (&polys[..], opt.gens.len())
        && f.degree_list()
            .into_iter()
            .chain(g.degree_list())
            .all(|i| i <= Some(2))
    {
        match catch(|| solve_biquadratic(f, g, &opt.gens)) {
            Ok(v) => return v,
            Err(e) if e.kind == ErrorKind::SolveFailed => {}
            Err(e) => reraise(e),
        }
    }

    let polys: Vec<Expr> = polys.into_iter().map(|p| p.0).collect();
    solve_generic(&polys, &opt.gens, strict)
}

/// `solve_biquadratic(f, g, opt)`, which reads `opt.gens`
pub(crate) fn solve_biquadratic(f: &Poly, g: &Poly, gens: &[Expr]) -> Option<Vec<Solution>> {
    let basis = need::groebner(&[f.0.clone(), g.0.clone()], &[]);

    if let [g0] = &basis[..]
        && g0.is_ground()
    {
        return None;
    }

    let [p, q] = &basis[..] else {
        raise(ErrorKind::SolveFailed, "");
    };

    let [x, y] = gens else {
        raise(ErrorKind::ValueError, "expected 2 values to unpack");
    };
    if !p.gcd(q).is_ground() {
        // not 0-dimensional
        raise(ErrorKind::SolveFailed, "");
    }

    let p = Poly::new_unexpanded(p, std::slice::from_ref(x));
    let p_roots: Vec<Expr> = need::roots(&p.0, &[], &[])
        .keys()
        .map(|expr| need::rcollect(expr, std::slice::from_ref(y)))
        .collect();

    let q = q.ltrim(q.gens().last().expect("generators"));
    let q_roots: Vec<Expr> = need::roots(&q.0, &[], &[]).keys().cloned().collect();

    let mut solutions = Vec::new();
    for q_root in &q_roots {
        for p_root in &p_roots {
            solutions.push(vec![p_root.subs(y, q_root), q_root.clone()]);
        }
    }

    Some(sort_solutions(solutions))
}

fn not_zero_dimensional() -> ! {
    raise(
        ErrorKind::NotImplementedError,
        "only zero-dimensional systems supported (finite number of solutions)",
    )
}

/// `_solve_reduced_system(system, gens, entry)` of `solve_generic`:
/// recursively solves reduced polynomial systems. (The items of `system`
/// are Polys on entry, then expressions.)
fn solve_reduced_system(
    system: &[Expr],
    gens: &[Expr],
    entry: bool,
    strict: bool,
) -> Option<Vec<Solution>> {
    // Returns True if 'f' is univariate in its last variable.
    let is_univariate = |f: &Poly| {
        f.monoms().iter().all(|monom| {
            let n = monom.len().saturating_sub(1);
            monom[..n].iter().all(|i| *i == 0)
        })
    };
    // Replace generator with a root so that the result is nice.
    let subs_root = |f: &Poly, gen_: &Expr, zero: &Expr| {
        let p = f.as_expr_with(gen_, zero);
        if f.degree_of(gen_) >= Some(2) {
            p.expand(false, &Hints::default())
        } else {
            p
        }
    };
    let singles = |zeros: Vec<Expr>| Some(zeros.into_iter().map(|z| vec![z]).collect());

    if let ([f], [gen_]) = (system, gens) {
        return singles(roots(f, std::slice::from_ref(gen_), strict));
    }

    let basis = need::groebner(system, gens);

    if let [b] = &basis[..]
        && b.is_ground()
    {
        return if entry { None } else { Some(vec![]) };
    }

    let univariate: Vec<&Poly> = basis.iter().filter(|f| is_univariate(f)).collect();

    if basis.len() < gens.len() {
        not_zero_dimensional();
    }

    let [f] = univariate[..] else {
        not_zero_dimensional();
    };

    let gens = f.gens();
    let (gen_, new_gens) = gens.split_last().expect("generators");

    let zeros = roots(&f.ltrim(gen_).0, &[], strict);

    if zeros.is_empty() {
        return Some(vec![]);
    }

    if basis.len() == 1 {
        return singles(zeros);
    }

    let mut solutions = Vec::new();

    for zero in zeros {
        let new_system: Vec<Expr> = basis[..basis.len() - 1]
            .iter()
            .map(|b| subs_root(b, gen_, &zero))
            .filter(|eq| !eq.is_cls(C::Zero))
            .collect();

        let inner = solve_reduced_system(&new_system, new_gens, false, strict);
        for mut solution in inner.expect("None is for the entry only") {
            solution.push(zero.clone());
            solutions.push(solution);
        }
    }

    if solutions.first().is_some_and(|s| s.len() != gens.len()) {
        not_zero_dimensional();
    }
    Some(solutions)
}

/// `solve_generic(polys, opt, strict)`, which reads `opt.gens`
pub(crate) fn solve_generic(polys: &[Expr], gens: &[Expr], strict: bool) -> Option<Vec<Solution>> {
    match catch(|| solve_reduced_system(polys, gens, true, strict)) {
        Ok(result) => result.map(sort_solutions),
        Err(e) if e.kind == ErrorKind::CoercionFailed => raise(ErrorKind::NotImplementedError, ""),
        Err(e) => reraise(e),
    }
}

/// `solve_triangulated(polys, *gens, **args)`
pub(crate) fn solve_triangulated(polys: &[Expr], gens: &[Expr], args: &PolyArgs) -> Vec<Solution> {
    // opt = build_options(gens, args)
    let opt = |name: &str| args.iter().find(|(k, _)| k == name).map(|(_, v)| v);

    let mut basis = need::groebner(polys, gens);
    basis.reverse();

    let extension = opt("extension").is_some_and(Obj::truthy);
    if !extension && let Some(domain) = opt("domain").filter(|d| !matches!(d, Obj::None)) {
        let domain = Domain::from_obj(domain);
        for g in &mut basis {
            *g = g.set_domain(&domain);
        }
    }
    let solve_univariate = |f: &Poly| -> Vec<Expr> {
        if extension {
            f.all_roots().into_iter().map(|(r, _)| r).collect()
        } else {
            f.ground_roots()
        }
    };

    let Some((f, basis)) = basis.split_first() else {
        raise(ErrorKind::IndexError, "list index out of range");
    };
    let f = f.ltrim(f.gens().last().expect("generators"));
    let dom = f.domain();

    let mut solutions: Vec<(Solution, Domain)> = Vec::new();
    for zero in solve_univariate(&f) {
        let dom = if extension {
            dom.algebraic_field(&zero)
        } else {
            dom.clone()
        };
        solutions.push((vec![zero], dom));
    }

    // var_seq = reversed(gens[:-1]), vars_seq = postfixes(gens[1:])
    for i in (0..gens.len().saturating_sub(1)).rev() {
        let (var, vars) = (&gens[i], &gens[i + 1..]);
        let mut solutions_: Vec<(Solution, Domain)> = Vec::new();

        for (values, dom) in &solutions {
            let mapping: Vec<(Expr, Expr)> =
                vars.iter().cloned().zip(values.iter().cloned()).collect();
            let mut h_ = Vec::new();

            for g in basis {
                if g.has_only_gens(&gens[i..]) && g.degree_of(var) != Some(0) {
                    let g = if extension {
                        g.set_domain(&g.domain().unify(dom))
                    } else {
                        g.clone()
                    };
                    let h = g.ltrim(var).eval(&mapping);

                    if g.degree_of(var) == h.degree() {
                        h_.push(h);
                    }
                }
            }

            let Some(p) = h_.iter().min_by_key(|h| h.degree()) else {
                raise(ErrorKind::ValueError, "min() iterable argument is empty");
            };

            for zero in solve_univariate(p) {
                let dom_zero = if !dom.contains(&zero) {
                    dom.algebraic_field(&zero)
                } else {
                    dom.clone()
                };
                let mut new = vec![zero];
                new.extend(values.iter().cloned());
                let new = (new, dom_zero);
                if !solutions_.contains(&new) {
                    solutions_.push(new);
                }
            }
        }

        solutions = solutions_;
    }
    sort_solutions(solutions.into_iter().map(|(s, _)| s).collect())
}

fn as_exprs(systems: &[Vec<Poly>]) -> Vec<Vec<Expr>> {
    systems
        .iter()
        .map(|system| system.iter().map(Poly::as_expr).collect())
        .collect()
}

/// `factor_system(eqs, gens, **kwargs)`
pub(crate) fn factor_system(eqs: &[Expr], gens: &[Expr], args: &PolyArgs) -> Vec<Vec<Expr>> {
    let mut systems = factor_system_poly_from_expr(eqs, gens, args);
    systems.retain(|sys| !is_degenerate(sys));
    as_exprs(&systems)
}

/// `_is_degenerate(system)`
fn is_degenerate(system: &[Poly]) -> bool {
    system.iter().any(Poly::is_ground)
}

/// `factor_system_bool(eqs, gens, **kwargs)`
pub(crate) fn factor_system_bool(eqs: &[Expr], gens: &[Expr], args: &PolyArgs) -> Expr {
    let zero = s::zero();
    let systems = factor_system_cond(eqs, gens, args);
    or(systems
        .iter()
        .map(|sys| and(sys.iter().map(|eq| equality(eq, &zero)).collect()))
        .collect())
}

/// `factor_system_cond(eqs, gens, **kwargs)`
pub(crate) fn factor_system_cond(eqs: &[Expr], gens: &[Expr], args: &PolyArgs) -> Vec<Vec<Expr>> {
    as_exprs(&factor_system_poly_from_expr(eqs, gens, args))
}

/// `_factor_system_poly_from_expr(eqs, gens, **kwargs)`
fn factor_system_poly_from_expr(eqs: &[Expr], gens: &[Expr], args: &PolyArgs) -> Vec<Vec<Poly>> {
    match catch(|| need::parallel_poly_from_expr(eqs, gens, args)) {
        Ok((polys, _)) => factor_system_poly(&polys),
        Err(e)
            if matches!(
                e.kind,
                ErrorKind::GeneratorsNeeded | ErrorKind::PolificationFailed
            ) =>
        {
            let u = dummy(Some("u"), &[]);
            let (polys, opts) = need::parallel_poly_from_expr(eqs, &[u], args);
            if !opts.domain.is_Numerical() {
                raise(ErrorKind::AssertionError, "");
            }
            if polys.iter().all(Poly::is_zero) {
                vec![vec![]]
            } else {
                vec![]
            }
        }
        Err(e) => reraise(e),
    }
}

/// `factor_system_poly(polys)`
pub(crate) fn factor_system_poly(polys: &[Poly]) -> Vec<Vec<Poly>> {
    let Some((first, rest)) = polys.split_first() else {
        return vec![vec![]];
    };

    let base_domain = first.domain();
    let base_gens = first.gens();
    if !rest
        .iter()
        .all(|p| p.domain() == base_domain && p.gens() == base_gens)
    {
        raise(
            ErrorKind::DomainError,
            "All polynomials must have the same domain and generators",
        );
    }

    let mut factor_sets: Vec<Vec<Poly>> = Vec::new();
    for poly in polys {
        let (constant, factors_mult) = poly.factor_list();
        let mut factors: Vec<Poly> = factors_mult.into_iter().map(|(f, _)| f).collect();

        match constant.is_zero() {
            Some(true) => continue,
            Some(false) => {
                if factors.is_empty() {
                    return vec![];
                }
            }
            None => {
                let c = factor_terms(&constant, false, false, false, true);
                let constant = need::sqf_part(&c.as_coeff_Mul(false).1);
                factors.push(Poly::with_domain(&constant, &base_gens, &base_domain));
            }
        }
        factor_sets.push(factors);
    }

    if factor_sets.is_empty() {
        return vec![vec![]];
    }

    sort_systems(factor_sets_(&factor_sets, |a, b| a == b))
}

/// `{s1 for s1 in result if not any(s1 > s2 for s2 in result)}` for a set
/// of sets, the second of which is a proper subset of the first.
fn minimal<T: Clone>(result: Vec<Vec<T>>, eq: impl Fn(&T, &T) -> bool) -> Vec<Vec<T>> {
    let proper_superset =
        |a: &[T], b: &[T]| a.len() > b.len() && b.iter().all(|y| a.iter().any(|x| eq(x, y)));
    result
        .iter()
        .filter(|s1| !result.iter().any(|s2| proper_superset(s1, s2)))
        .cloned()
        .collect()
}

/// Adds a set to a set of sets.
fn put<T>(sets: &mut Vec<Vec<T>>, new: Vec<T>, eq: impl Fn(&T, &T) -> bool) {
    let same = |a: &[T]| a.len() == new.len() && new.iter().all(|x| a.iter().any(|y| eq(x, y)));
    if !sets.iter().any(|a| same(a)) {
        sets.push(new);
    }
}

/// `_factor_sets_slow(eqs)`; the items are compared with `eq`. The order of
/// the sets and of their elements means nothing.
pub(crate) fn factor_sets_slow<T: Clone>(
    eqs: &[Vec<T>],
    eq: impl Fn(&T, &T) -> bool,
) -> Vec<Vec<T>> {
    // systems_set = {frozenset(sys) for sys in cartes(*eqs)}
    let mut product: Vec<Vec<T>> = vec![vec![]];
    for s in eqs {
        let mut next = Vec::new();
        for sys in &product {
            for x in s {
                let mut sys = sys.clone();
                if !sys.iter().any(|y| eq(x, y)) {
                    sys.push(x.clone());
                }
                next.push(sys);
            }
        }
        product = next;
    }
    let mut systems_set = Vec::new();
    for sys in product {
        put(&mut systems_set, sys, &eq);
    }
    minimal(systems_set, eq)
}

/// `_factor_sets(eqs)`, as [`factor_sets_slow`].
pub(crate) fn factor_sets_<T: Clone>(eqs: &[Vec<T>], eq: impl Fn(&T, &T) -> bool) -> Vec<Vec<T>> {
    // the index of min(sets, key=len)
    let shortest = |sets: &[&Vec<T>]| {
        (0..sets.len())
            .min_by_key(|i| sets[*i].len())
            .expect("not empty")
    };
    let without = |sets: &[&Vec<T>], factor: &T| -> Vec<usize> {
        (0..sets.len())
            .filter(|i| !sets[*i].iter().any(|x| eq(x, factor)))
            .collect()
    };

    if eqs.is_empty() {
        return vec![vec![]];
    }

    let mut other_sets: Vec<&Vec<T>> = eqs.iter().collect();
    let current_set = other_sets.remove(shortest(&other_sets));

    let mut stack: Vec<(Vec<&Vec<T>>, Vec<T>)> = current_set
        .iter()
        .map(|factor| {
            let rest = without(&other_sets, factor);
            let rest = rest.into_iter().map(|i| other_sets[i]).collect();
            (rest, vec![factor.clone()])
        })
        .collect();

    let mut result = Vec::new();

    while let Some((mut remaining_sets, current_solution)) = stack.pop() {
        if remaining_sets.is_empty() {
            put(&mut result, current_solution, &eq);
            continue;
        }

        let next_set = remaining_sets.remove(shortest(&remaining_sets));

        for next_factor in next_set {
            let valid = without(&remaining_sets, next_factor);
            let valid_remaining = valid.into_iter().map(|i| remaining_sets[i]).collect();
            // (next_factor is not in current_solution: next_set would have
            // been dropped)
            let mut new_solution = current_solution.clone();
            new_solution.push(next_factor.clone());
            stack.push((valid_remaining, new_solution));
        }
    }

    minimal(result, eq)
}

/// `_poly_sort_key(poly)`
type PolyKey = (Vec<Option<i64>>, Rep);

fn poly_sort_key(poly: &Poly) -> PolyKey {
    let mut poly = poly.clone();
    if poly.domain().is_FF() {
        poly = poly.set_domain(&Domain::zz());
    }
    (poly.degree_list(), poly.rep_to_list())
}

fn rep_eq(a: &Rep, b: &Rep) -> bool {
    match (a, b) {
        (Rep::List(a), Rep::List(b)) => {
            a.len() == b.len() && a.iter().zip(b).all(|(a, b)| rep_eq(a, b))
        }
        (Rep::Element(_, a), Rep::Element(_, b)) => need::element_eq(a, b),
        _ => false,
    }
}

/// `a < b` of two lists (or tuples): decided by the first items that differ.
fn list_lt<T>(a: &[T], b: &[T], eq: impl Fn(&T, &T) -> bool, lt: impl Fn(&T, &T) -> bool) -> bool {
    match a.iter().zip(b).find(|(x, y)| !eq(x, y)) {
        Some((x, y)) => lt(x, y),
        None => a.len() < b.len(),
    }
}

fn rep_lt(a: &Rep, b: &Rep) -> bool {
    match (a, b) {
        (Rep::List(a), Rep::List(b)) => list_lt(a, b, rep_eq, rep_lt),
        (Rep::Element(d, a), Rep::Element(_, b)) => need::element_lt(d, a, b),
        _ => raise(
            ErrorKind::TypeError,
            "'<' not supported between a list and a domain element",
        ),
    }
}

/// `_sort_systems(systems)`
fn sort_systems(systems: Vec<Vec<Poly>>) -> Vec<Vec<Poly>> {
    type Keyed = (Vec<PolyKey>, Vec<Poly>);
    let mut systems_list: Vec<Keyed> = systems
        .into_iter()
        .map(|sys| {
            let mut sys: Vec<(PolyKey, Poly)> =
                sys.into_iter().map(|p| (poly_sort_key(&p), p)).collect();
            py_sort_by_reverse(&mut sys, |(a, _), (b, _)| {
                if a.0 != b.0 {
                    a.0 < b.0
                } else {
                    rep_lt(&a.1, &b.1)
                }
            });
            sys.into_iter().unzip()
        })
        .collect();
    // _sys_sort_key: list(zip(*keys)), the tuple of all degree lists and
    // then the tuple of all representations ([] for an empty system)
    py_sort_by_reverse(&mut systems_list, |(a, _), (b, _)| {
        if a.is_empty() || b.is_empty() {
            return a.is_empty() && !b.is_empty();
        }
        let degrees_eq = a.len() == b.len() && a.iter().zip(b).all(|(x, y)| x.0 == y.0);
        if !degrees_eq {
            list_lt(a, b, |x, y| x.0 == y.0, |x, y| x.0 < y.0)
        } else {
            list_lt(a, b, |x, y| rep_eq(&x.1, &y.1), |x, y| rep_lt(&x.1, &y.1))
        }
    });
    systems_list.into_iter().map(|(_, sys)| sys).collect()
}

// ---------------------------------------------------------------------------

/// Splits `**kwargs` off: the keyword arguments that are not in `names`.
fn split_kwargs(args: &mut Args, names: &[&str]) -> Vec<(String, Obj)> {
    let (known, rest) = std::mem::take(&mut args.kw)
        .into_iter()
        .partition(|(k, _)| names.contains(&k.as_str()));
    args.kw = known;
    rest
}

fn sympified(v: &[Obj]) -> Vec<Expr> {
    v.iter().map(sympify_expr).collect()
}

/// `*gens`: one iterable stands for its items (`Gens.preprocess`).
fn generators(v: &[Obj]) -> Vec<Expr> {
    match v {
        [Obj::Expr(e)] if !e.is_cls(C::Tuple) => vec![e.clone()],
        [o @ (Obj::Tuple(_) | Obj::List(_) | Obj::Expr(_))] => sympified(&iterate(o)),
        v => sympified(v),
    }
}

/// The items of an iterable that may be a set.
fn items(o: &Obj) -> Vec<Obj> {
    match o {
        Obj::Set(v) => v.to_vec(),
        Obj::Expr(e) if e.is_a(Tag::Set) => rsympy_core::sets::iter::list(e)
            .into_iter()
            .map(Obj::Expr)
            .collect(),
        o => iterate(o),
    }
}

fn is_poly(o: &Obj) -> Option<Poly> {
    match o {
        Obj::Expr(e) if matches!(e.class_name(), "Poly" | "PurePoly") => Some(Poly(e.clone())),
        Obj::Py(_) => not_ported("this object as a Poly"),
        _ => None,
    }
}

fn solutions(v: Option<Vec<Solution>>) -> Obj {
    let tuple = |t: Solution| Obj::tuple(t.into_iter().map(Obj::Expr).collect());
    v.map_or(Obj::None, |v| Obj::list(v.into_iter().map(tuple).collect()))
}

fn systems(v: Vec<Vec<Expr>>) -> Obj {
    let list = |v: Vec<Expr>| Obj::list(v.into_iter().map(Obj::Expr).collect());
    Obj::list(v.into_iter().map(list).collect())
}

/// `opt.gens`
fn option_gens(opt: &Obj) -> Vec<Expr> {
    match opt {
        Obj::Options(o) => o.gens.clone(),
        o => not_ported(format!("a {} as Options", type_name(o))),
    }
}

/// Reads an `Options` object as `oracle/suite/codec.py` writes it: a dict
/// of what was given and what followed from it.
pub(crate) fn read(class: &str, text: &str) -> Option<Obj> {
    if class != "sympy.polys.polyoptions.Options" {
        return None;
    }
    // (the names of these domains are no expressions)
    let text = ["ZZ", "QQ"].iter().fold(text.to_string(), |t, d| {
        t.replace(&format!("'domain': {d}"), &format!("'domain': '{d}'"))
    });
    let (_, Obj::Dict(d), _) = ext::parse_new(&text)? else {
        return None;
    };
    let d = d.borrow();
    let kw = d.iter().map(|(k, v)| match k {
        Obj::Str(k) => Some((k.to_string(), v.clone())),
        _ => None,
    });
    let kw = kw.collect::<Option<Vec<_>>>()?;
    Some(Obj::Options(Rc::new(Options::build(&[], &kw))))
}

/// The functions of this module, by the name after `sympy.solvers.polysys.`.
pub(crate) fn route(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "solve_poly_system" | "solve_triangulated" => {
            let strict = if name == "solve_poly_system" {
                args.take("strict").is_some_and(|s| s.truthy())
            } else {
                false
            };
            let kw = std::mem::take(&mut args.kw);
            let Some((seq, gens)) = args.pos.split_first() else {
                raise(
                    ErrorKind::TypeError,
                    format!("{name}() missing 1 required positional argument"),
                );
            };
            let (seq, gens) = (sympified(&items(seq)), generators(gens));
            if name == "solve_poly_system" {
                solutions(solve_poly_system(&seq, &gens, strict, &kw))
            } else {
                solutions(Some(solve_triangulated(&seq, &gens, &kw)))
            }
        }
        "factor_system" | "factor_system_cond" | "factor_system_bool" => {
            let kw = split_kwargs(&mut args, &["eqs", "gens"]);
            let [eqs, gens] = args.bind(["eqs", "gens"], 1);
            let eqs = sympified(&items(&eqs.expect("required")));
            let gens = gens.map_or_else(Vec::new, |g| sympified(&items(&g)));
            match name {
                "factor_system" => systems(factor_system(&eqs, &gens, &kw)),
                "factor_system_cond" => systems(factor_system_cond(&eqs, &gens, &kw)),
                _ => Obj::Expr(factor_system_bool(&eqs, &gens, &kw)),
            }
        }
        "factor_system_poly" => {
            let [polys] = args.bind(["polys"], 1).map(|o| o.expect("required"));
            let polys: Option<Vec<Poly>> = iterate(&polys).iter().map(is_poly).collect();
            let Some(polys) = polys else {
                raise(
                    ErrorKind::TypeError,
                    "polys should be a list of Poly instances",
                );
            };
            let list = |v: Vec<Poly>| Obj::list(v.into_iter().map(|p| Obj::Expr(p.0)).collect());
            Obj::list(factor_system_poly(&polys).into_iter().map(list).collect())
        }
        "_factor_sets" | "_factor_sets_slow" => {
            let [eqs] = args.bind(["eqs"], 1).map(|o| o.expect("required"));
            let eqs: Vec<Vec<Obj>> = iterate(&eqs).iter().map(iterate).collect();
            let sets = if name == "_factor_sets" {
                factor_sets_(&eqs, obj_eq)
            } else {
                factor_sets_slow(&eqs, obj_eq)
            };
            Obj::Set(Rc::new(
                sets.into_iter()
                    .map(|s| Obj::FrozenSet(Rc::new(s)))
                    .collect(),
            ))
        }
        "solve_biquadratic" => {
            let [f, g, opt] = args
                .bind(["f", "g", "opt"], 3)
                .map(|o| o.expect("required"));
            let (Some(f), Some(g)) = (is_poly(&f), is_poly(&g)) else {
                not_ported("solve_biquadratic of no Polys");
            };
            solutions(solve_biquadratic(&f, &g, &option_gens(&opt)))
        }
        "solve_generic" => {
            let [polys, opt, strict] = args.bind(["polys", "opt", "strict"], 2);
            let polys = sympified(&items(&polys.expect("required")));
            let strict = strict.is_some_and(|s| s.truthy());
            let gens = option_gens(&opt.expect("required"));
            solutions(solve_generic(&polys, &gens, strict))
        }
        _ => return Err(args),
    })
}
