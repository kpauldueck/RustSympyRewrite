//! `classify_sysode` and the solvers of special systems in
//! `sympy.solvers.ode.ode`.

use rsympy_core::basic::{Pattern, atoms};
use rsympy_core::error::{ErrorKind, raise};
use rsympy_core::expr::Expr;
use rsympy_core::functions::{call_undefined, exp, log, undefined_function};
use rsympy_core::matching::Repl;
use rsympy_core::py::PyDict;
use rsympy_core::relational::equality;
use rsympy_core::simptools::collect;
use rsympy_core::symbol::{dummy, symbol, wild, wild_with};
use rsympy_core::{ClassId as C, Tag, concrete, derivative, ops, s};

use super::alg::X;
use super::{Sols, classify_ode, doit, expand, get_numbered_constants, get_wild, solution_rhs};
use crate::deutils::{DesolveOptions, derivatives, ode_order};
use crate::need::{self, SolveFlags};

/// An item of `match['func']`: a function, or a list of the functions whose
/// highest order is in the same equation.
#[derive(Clone, Debug)]
pub enum FuncItem {
    One(Expr),
    Many(Vec<FuncItem>),
}

impl FuncItem {
    /// `recur_len`
    pub(super) fn len(&self) -> usize {
        match self {
            FuncItem::One(_) => 1,
            FuncItem::Many(v) => v.iter().map(FuncItem::len).sum(),
        }
    }

    /// Where SymPy uses the item as a function.
    pub(super) fn func(&self) -> &Expr {
        match self {
            FuncItem::One(f) => f,
            FuncItem::Many(_) => raise(
                ErrorKind::AttributeError,
                "'list' object has no attribute 'func'",
            ),
        }
    }
}

/// The dict `classify_sysode` returns.
#[derive(Clone, Debug)]
pub struct SysodeMatch {
    pub no_of_equation: usize,
    pub eq: Vec<Expr>,
    pub func: Vec<FuncItem>,
    pub order: PyDict<Expr, i64>,
    /// `func_coeff[j, func, k]`
    pub func_coeff: FuncCoeff,
    pub is_linear: bool,
    pub type_of_equation: Option<&'static str>,
}

/// `{(equation, function, order): coefficient}`
pub type FuncCoeff = PyDict<(usize, Expr, i64), Expr>;

fn first<T>(v: Vec<T>) -> T {
    v.into_iter()
        .next()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// `list(list(eq.atoms(Derivative))[0].atoms(Symbol))[0]`
pub(super) fn independent(eq: &Expr) -> Expr {
    first(atoms(&first(derivatives(eq)), &[Pattern::Tag(Tag::Symbol)]))
}

/// `diff(f, t, k)`
pub(super) fn diff_n(f: &Expr, t: &Expr, k: i64) -> Expr {
    derivative::diff(f, &[t.clone(), Expr::integer(k)])
}

/// `eq.as_independent(dep, as_Add=True)[1]`
fn dependent(eq: &Expr, dep: &Expr) -> Expr {
    eq.as_independent(&[Pattern::Expr(dep.clone())], Some(true))
        .1
}

/// `classify_sysode(eq, funcs=None)`. SymPy puts the functions through a
/// set, here they keep their order.
pub fn classify_sysode(eq: &[Expr], funcs: Option<&[Expr]>) -> SysodeMatch {
    let mut eq: Vec<Expr> = eq
        .iter()
        .map(|fi| {
            if fi.is_cls(C::Equality) {
                ops::sub(fi.arg(0), fi.arg(1))
            } else {
                fi.clone()
            }
        })
        .collect();
    if eq.is_empty() {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    let t = independent(&eq[0]);
    if eq.len() == 1 {
        raise(
            ErrorKind::ValueError,
            "classify_sysode() works for systems of ODEs. \
             For scalar ODEs, classify_ode should be used",
        );
    }

    // find all the functions if not given
    let given = match funcs {
        Some(f) => f.to_vec(),
        None => super::_extract_funcs(&eq),
    };
    let mut funcs: Vec<Expr> = Vec::new();
    for f in given {
        if !funcs.contains(&f) {
            funcs.push(f);
        }
    }
    if funcs.len() != eq.len() {
        raise(
            ErrorKind::ValueError,
            "Number of functions given is not equal to the number of equations",
        );
    }

    // This logic of list of lists in funcs to
    // be replaced later.
    let mut order: PyDict<Expr, i64> = PyDict::new();
    let mut func_dict: PyDict<usize, FuncItem> = PyDict::new();
    let mut eq_no: Option<usize> = None;
    for func in &funcs {
        let mut max_order = 0;
        for (i, eqs_) in eq.iter().enumerate() {
            let order_ = ode_order(eqs_, func);
            if max_order < order_ {
                max_order = order_;
                eq_no = Some(i);
            }
        }
        let Some(no) = eq_no else {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'eq_no'",
            );
        };
        let item = FuncItem::One(func.clone());
        let item = match func_dict.get(&no) {
            Some(old) => FuncItem::Many(vec![old.clone(), item]),
            None => item,
        };
        func_dict.insert(no, item);
        order.insert(func.clone(), max_order);
    }
    let funcs: Vec<FuncItem> = (0..func_dict.len())
        .map(|i| match func_dict.get(&i) {
            Some(f) => f.clone(),
            None => raise(ErrorKind::KeyError, i.to_string()),
        })
        .collect();
    let one_variable = |f: &Expr| {
        if f.args().len() != 1 {
            raise(
                ErrorKind::ValueError,
                "dsolve() and classify_sysode() work with functions of one variable only",
            );
        }
    };
    for func in &funcs {
        match func {
            FuncItem::Many(v) => v.iter().for_each(|f| one_variable(f.func())),
            FuncItem::One(f) => one_variable(f),
        }
    }

    // find coefficients of terms f(t), diff(f(t),t) and higher derivatives
    // and similarly for other functions g(t), diff(g(t),t) in all equations.
    let flat: Vec<&Expr> = funcs
        .iter()
        .flat_map(|f| match f {
            FuncItem::Many(v) => v.iter().map(FuncItem::func).collect(),
            FuncItem::One(f) => vec![f],
        })
        .collect();
    let mut func_coef: FuncCoeff = PyDict::new();
    // linearity_check(eqs, j, func, is_linear_)
    let mut linearity_check = |eqs: &Expr, j: usize, func: &Expr, is_linear_: bool| -> bool {
        let mut is_linear_ = is_linear_;
        for k in 0..=*order.get(func).expect("set above") {
            let dk = diff_n(func, &t, k);
            let coef =
                collect(&expand(eqs), std::slice::from_ref(&dk), None, false).coeff(&dk, 1, false);
            func_coef.insert((j, func.clone(), k), coef.clone());
            if !is_linear_ {
                continue;
            }
            if coef == s::zero() {
                if k == 0 {
                    let mut coef = X(dependent(eqs, func));
                    for xr in 1..=ode_order(eqs, func) {
                        coef = coef - X(dependent(eqs, &diff_n(func, &t, xr)));
                    }
                    if coef.0 != s::zero() {
                        is_linear_ = false;
                    }
                } else if dependent(eqs, &dk).truthy() {
                    is_linear_ = false;
                }
            } else {
                for func_ in &flat {
                    if dependent(&coef, func_) != s::zero() {
                        is_linear_ = false;
                    }
                }
            }
        }
        is_linear_
    };
    let mut is_linear = true;
    for (j, eqs) in eq.iter().enumerate() {
        for func in &flat {
            is_linear = linearity_check(eqs, j, func, is_linear);
        }
    }

    let orders: Vec<i64> = order.values().copied().collect();
    let same = orders.iter().all(|o| *o == orders[0]);
    let type_of_equation = match (same && orders[0] == 1, is_linear, eq.len()) {
        (true, true, 2) => check_linear_2eq_order1(&eq, &funcs, &func_coef),
        (true, false, 2) => check_nonlinear_2eq_order1(&mut eq, &funcs, &func_coef),
        (true, false, 3) => check_nonlinear_3eq_order1(&mut eq, &funcs, &func_coef),
        _ => None,
    };

    SysodeMatch {
        no_of_equation: eq.len(),
        eq,
        func: funcs,
        order,
        func_coeff: func_coef,
        is_linear,
        type_of_equation,
    }
}

/// `f(t)` for the function class of `f`.
fn at(f: &Expr, t: &Expr) -> X {
    X(f.func(vec![t.clone()]))
}

fn coefficient(fc: &FuncCoeff, j: usize, f: &Expr, k: i64) -> X {
    match fc.get(&(j, f.clone(), k)) {
        Some(e) => X(e.clone()),
        None => raise(ErrorKind::KeyError, format!("({j}, {f}, {k})")),
    }
}

/// The linear system's coefficients: `r['a'..'d']` of
/// `x' = a*x + b*y`, `y' = c*x + d*y`.
struct Linear {
    a: X,
    b: X,
    c: X,
    d: X,
}

fn linear(fc: &FuncCoeff, xt: &Expr, yt: &Expr) -> Linear {
    let fc = |j, f: &Expr, k| coefficient(fc, j, f, k);
    Linear {
        a: -fc(0, xt, 0) / fc(0, xt, 1),
        c: -fc(1, xt, 0) / fc(1, yt, 1),
        b: -fc(0, yt, 0) / fc(0, xt, 1),
        d: -fc(1, yt, 0) / fc(1, yt, 1),
    }
}

/// The terms of `eq` without `x(t)` and `y(t)`.
fn forcing(eq: &Expr, xt: &Expr, yt: &Expr) -> X {
    eq.add_args()
        .iter()
        .filter(|j| !j.has(xt) && !j.has(yt))
        .fold(X::int(0), |acc, j| acc + X::from(j))
}

/// `cancel(p/cancel(p/q).as_numer_denom()[0])`
fn proportion(p: &X, q: &X) -> Expr {
    let ratio = need::cancel(&(p / q)).as_numer_denom().0;
    need::cancel(&(p / X(ratio)))
}

/// `check_linear_2eq_order1(eq, func, func_coef)`.
fn check_linear_2eq_order1(eq: &[Expr], func: &[FuncItem], fc: &FuncCoeff) -> Option<&'static str> {
    let t = independent(&eq[0]);
    let nth = |i: usize| {
        func.get(i)
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
            .func()
    };
    let (xt, yt) = (at(nth(0), &t), at(nth(1), &t));
    // for equations Eq(a1*diff(x(t),t), b1*x(t) + c1*y(t) + d1)
    // and Eq(a2*diff(y(t),t), b2*x(t) + c2*y(t) + d2)
    let a1 = coefficient(fc, 0, &xt, 1);
    let a2 = coefficient(fc, 1, &yt, 1);
    let Linear {
        a: b1,
        b: c1,
        c: b2,
        d: c2,
    } = linear(fc, &xt, &yt);
    let d1 = forcing(&eq[0], &xt, &yt);
    let d2 = forcing(&eq[1], &xt, &yt);
    if d1.has(&t) || d2.has(&t) {
        // Issue #9244: nonhomogeneous linear systems are not supported
        return None;
    }

    // Conditions to check for type 6 whose equations are
    // Eq(diff(x(t),t), f(t)*x(t) + g(t)*y(t)) and
    // Eq(diff(y(t),t), a*[f(t) + a*h(t)]x(t) + a*[g(t) - h(t)]*y(t))
    let mut p = 0;
    let mut q = false;
    let p1 = proportion(&b2, &c2);
    let p2 = proportion(&b1, &c1);
    for (n, i) in [p1, p2].iter().enumerate() {
        for j in need::collect_const(i).mul_args() {
            if !j.has(&t) {
                q = j.truthy();
            }
            let j = X(j);
            if q && n == 0 {
                if ((&b2 / &j - &b1) / (&c1 - &c2 / &j)).0 == j.0 {
                    p = 1;
                }
            } else if q && n == 1 && ((&b1 / &j - &b2) / (&c2 - &c1 / &j)).0 == j.0 {
                p = 2;
            }
        }
    }
    // End of condition for type 6

    if d1.0 != s::zero() || d2.0 != s::zero() {
        return None;
    }
    if ![&a1, &a2, &b1, &b2, &c1, &c2].iter().any(|r| r.has(&t)) {
        return None;
    }
    // Equations for type 7 are Eq(diff(x(t),t), f(t)*x(t) + g(t)*y(t))
    // and Eq(diff(y(t),t), h(t)*x(t) + p(t)*y(t))
    Some(if p != 0 { "type6" } else { "type7" })
}

/// `eq[i] = sum(terms/fc[i, func[i], 1] for terms in Add.make_args(eq[i]))`
fn normalize(eq: &mut [Expr], func: &[FuncItem], fc: &FuncCoeff) {
    for (i, e) in eq.iter_mut().enumerate() {
        let lead = coefficient(fc, i, func[i].func(), 1);
        *e = e
            .add_args()
            .iter()
            .fold(X::int(0), |eqs, terms| eqs + X::from(terms) / &lead)
            .0;
    }
}

/// A match that Python takes for true.
fn found(r: Option<Repl>) -> Option<Repl> {
    r.filter(|r| !r.is_empty())
}

/// The match of a Clairaut system in `x`, `y`: `check_type(x, y)` of
/// `_nonlinear_2eq_order1_type5`.
fn clairaut(eq: &[Expr], t: &Expr, xt: &X, yt: &X, f: &X, g: &X) -> (Option<Repl>, Option<Repl>) {
    let tx = X::from(t);
    let whole = |x: &X, f: &X| &tx * x.d(t) - x + f;
    let divided = |x: &X, f: &X| x.d(t) - x / &tx + f / &tx;
    let m = |e: &Expr, p: X| found(e.match_(&p));
    let both = |r: &(Option<Repl>, Option<Repl>)| r.0.is_some() && r.1.is_some();
    let mut r = (m(&eq[0], whole(xt, f)), m(&eq[1], whole(yt, g)));
    if !both(&r) {
        r = (m(&eq[0], divided(xt, f)), m(&eq[1], divided(yt, g)));
    }
    let (n0, n1) = (ops::neg(&eq[0]), ops::neg(&eq[1]));
    if !both(&r) {
        r = (m(&n0, whole(xt, f)), m(&n1, whole(yt, g)));
    }
    if !both(&r) {
        r = (m(&n0, divided(xt, f)), m(&n1, divided(yt, g)));
    }
    r
}

/// `x = func[0][0].func; y = func[0][1].func`
fn first_pair(func: &[FuncItem], t: &Expr) -> (X, X) {
    match &func[0] {
        FuncItem::Many(v) => (at(v[0].func(), t), at(v[1].func(), t)),
        FuncItem::One(f) => raise(
            ErrorKind::TypeError,
            format!("'{}' object is not subscriptable", f.class_name()),
        ),
    }
}

/// `check_nonlinear_2eq_order1(eq, func, func_coef)`.
fn check_nonlinear_2eq_order1(
    eq: &mut [Expr],
    func: &[FuncItem],
    fc: &FuncCoeff,
) -> Option<&'static str> {
    let t = &independent(&eq[0]);
    let f = X(wild("f", &[]));
    let g = X(wild("g", &[]));
    let u = &dummy(Some("u"), &[]);
    let v = &dummy(Some("v"), &[]);
    if func.iter().any(|f| matches!(f, FuncItem::Many(_))) {
        let check_type = |xt: &X, yt: &X| -> Option<&'static str> {
            let (Some(r1), Some(r2)) = clairaut(eq, t, xt, yt, &f, &g) else {
                return None;
            };
            let free = |e: Expr| X(e).sub_s(&xt.d(t), u).sub_s(&yt.d(t), v).has(t);
            let depends = free(get(&r1, &f)) || free(get(&r2, &g));
            (!depends).then_some("type5")
        };
        let (xt, yt) = first_pair(func, t);
        return check_type(&xt, &yt).or_else(|| check_type(&yt, &xt));
    }
    let xt = at(func[0].func(), t);
    let yt = at(func[1].func(), t);
    let no = |v: &[&Expr]| v.iter().map(|e| Pattern::Expr((*e).clone())).collect();
    let n = X(wild_with("n", no(&[&xt, &yt]), vec![], &[]));
    let f1 = X(wild_with("f1", no(&[v, t]), vec![], &[]));
    let f2 = X(wild_with("f2", no(&[v, t]), vec![], &[]));
    let g1 = X(wild_with("g1", no(&[u, t]), vec![], &[]));
    let g2 = X(wild_with("g2", no(&[u, t]), vec![], &[]));
    normalize(eq, func, fc);
    let in_uv = |e: &Expr| X::from(e).sub_s(&xt, u).sub_s(&yt, v);
    for (kind, factor) in [("type1", xt.pw(&n)), ("type2", X(exp(&(&n * &xt))))] {
        if let Some(r) = found(eq[0].match_(&(xt.d(t) - factor * &f))) {
            let rf = X(get(&r, &f));
            let g = (yt.d(t) - X::from(&eq[1])) / &rf;
            if !(g.has(&xt) || g.subs(&yt, v).has(t) || in_uv(&rf).has(t)) {
                return Some(kind);
            }
        }
    }
    let r1 = found(eq[0].match_(&(xt.d(t) - &f)));
    let r2 = found(eq[1].match_(&(yt.d(t) - &g)));
    let a = in_uv(&get_wild(&r1, &f));
    let b = in_uv(&get_wild(&r2, &g));
    if !(a.has(t) || b.has(t)) {
        return Some("type3");
    }
    let (num, den) = (a / b).as_numer_denom();
    let found1 = found(num.match_(&(f1 * g1)));
    let found2 = found(den.match_(&(f2 * g2)));
    (found1.is_some() && found2.is_some()).then_some("type4")
}

/// `r[key]` of a match.
fn get(r: &Repl, key: &Expr) -> Expr {
    match r.get(key) {
        Some(e) => e.clone(),
        None => raise(ErrorKind::KeyError, key.to_string()),
    }
}

/// `r1 = collect_const(a).match(p); r1.update(collect_const(b).match(q))`
fn split_constants(a: &Expr, p: &Expr, b: &Expr, q: &Expr) -> Repl {
    let Some(mut r) = need::collect_const(a).match_(p) else {
        raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'update'",
        );
    };
    update(&mut r, need::collect_const(b).match_(q));
    r
}

/// `r.update(other)`
fn update(r: &mut Repl, other: Option<Repl>) {
    let Some(other) = other else {
        raise(ErrorKind::TypeError, "'NoneType' object is not iterable");
    };
    for (k, v) in other {
        r.insert(k, v);
    }
}

/// `if eq.has(r[F2]) and not eq.has(r[F3])`: swaps `F2` and `F3`, and `c`
/// and `b` with their signs.
fn swap_if_needed(eq: &Expr, r: &mut Repl, f2: &Expr, f3: &Expr, c: &Expr, b: &Expr) {
    let (v2, v3) = (get(r, f2), get(r, f3));
    if eq.has(&v2) && !eq.has(&v3) {
        r.insert(f2.clone(), v3);
        r.insert(f3.clone(), v2);
        let (vb, vc) = (ops::neg(&get(r, b)), ops::neg(&get(r, c)));
        r.insert(c.clone(), vb);
        r.insert(b.clone(), vc);
    }
}

/// `check_nonlinear_3eq_order1(eq, func, func_coef)`.
fn check_nonlinear_3eq_order1(
    eq: &mut [Expr],
    func: &[FuncItem],
    fc: &FuncCoeff,
) -> Option<&'static str> {
    let nth = |i: usize| {
        func.get(i)
            .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
            .func()
    };
    let classes = [nth(0), nth(1), nth(2)];
    let t = &independent(&eq[0]);
    let [xt, yt, zt] = classes.map(|f| at(f, t));
    let [u, v, w] = ["u", "v", "w"].map(|n| X(dummy(Some(n), &[])));
    let exclude = || {
        [&xt.0, &yt.0, &zt.0, t]
            .map(|e| Pattern::Expr(e.clone()))
            .to_vec()
    };
    let [a, b, c] = ["a", "b", "c"].map(|n| X(wild_with(n, exclude(), vec![], &[])));
    let [f, f1, f2, f3] = ["f", "F1", "F2", "F3"].map(|n| X(wild(n, &[])));
    normalize(eq, func, fc);
    let e = [0, 1, 2].map(|i| X::from(&eq[i]));
    // whether solve finds u and v for the constants r1[a], r2[b], r3[c]
    let solvable = |r1: &Repl, r2: &Repl, r3: &Repl| -> bool {
        let nd = |r: &Repl, k: &X| {
            let (n, d) = get(r, k).as_numer_denom();
            (X(n), X(d))
        };
        let (num1, den1) = nd(r1, &a);
        let (num2, den2) = nd(r2, &b);
        let (num3, den3) = nd(r3, &c);
        let system = [
            (num1 * &u - den1 * (&v - &w)).0,
            (num2 * &v - den2 * (&w - &u)).0,
            (num3 * &w - den3 * (&u - &v)).0,
        ];
        !need::solve_dicts(&system, &[u.0.clone(), v.0.clone()]).is_empty()
    };
    let mut r1 = found(e[0].match_(&(xt.d(t) - &a * &yt * &zt)));
    let mut r2 = found(e[1].match_(&(yt.d(t) - &b * &zt * &xt)));
    let mut r3 = found(e[2].match_(&(zt.d(t) - &c * &xt * &yt)));
    if let (Some(r1), Some(r2), Some(r3)) = (&r1, &r2, &r3)
        && solvable(r1, r2, r3)
    {
        return Some("type1");
    }
    if let Some(r) = found(e[0].match_(&(xt.d(t) - &yt * &zt * &f))) {
        r1 = found(need::collect_const(&get(&r, &f)).match_(&(&a * &f)));
        let rf = X(get_wild(&r1, &f));
        r2 = found(((yt.d(t) - &e[1]) / &rf).match_(&(&b * &zt * &xt)));
        r3 = found(((zt.d(t) - &e[2]) / &rf).match_(&(&c * &xt * &yt)));
    }
    if let (Some(r1), Some(r2), Some(r3)) = (&r1, &r2, &r3)
        && solvable(r1, r2, r3)
    {
        return Some("type2");
    }
    // (SymPy's r1, r2 and r3 keep their values from one test to the next)
    let mut r3 = r3.is_some();
    for kind in ["type3", "type4", "type5"] {
        let r = found(match kind {
            "type3" => e[0].match_(&(xt.d(t) - (&f2 - &f3))),
            "type4" => e[0].match_(&(xt.d(t) - &zt * &f2 + &yt * &f3)),
            _ => (xt.d(t) - &e[0]).match_(&(&xt * (&f2 - &f3))),
        });
        let Some(r) = r else { continue };
        let mut r1 = split_constants(&get(&r, &f2), &(&c * &f2), &get(&r, &f3), &(&b * &f3));
        swap_if_needed(&e[1], &mut r1, &f2, &f3, &c, &b);
        let v = |k: &X| X(get(&r1, k));
        r2 = found(match kind {
            "type3" => e[1].match_(&(yt.d(t) - &a * v(&f3) + v(&c) * &f1)),
            "type4" => (yt.d(t) - &e[1]).match_(&(&a * &xt * v(&f3) - v(&c) * &zt * &f1)),
            _ => (yt.d(t) - &e[1]).match_(&(&yt * (&a * v(&f3) - v(&c) * &f1))),
        });
        if let Some(r2) = &r2 {
            let v2 = |k: &X| X(get(r2, k));
            r3 = match kind {
                "type3" => e[2].0 == (zt.d(t) - v(&b) * v2(&f1) + v2(&a) * v(&f2)).0,
                "type4" => (zt.d(t) - &e[2]).0 == (v(&b) * &yt * v2(&f1) - v2(&a) * &xt * v(&f2)).0,
                _ => (zt.d(t) - &e[2]).0 == (&zt * (v(&b) * v2(&f1) - v2(&a) * v(&f2))).0,
            };
        }
        if r2.is_some() && r3 {
            return Some(kind);
        }
    }
    None
}

/// `Integral(f, v)`
fn integral(f: &X, v: &Expr) -> X {
    X(concrete::integral(f, &[v.clone().into()]))
}

fn eq_(a: &X, b: &X) -> Expr {
    equality(a, b)
}

/// `dsolve(eq)`
fn dsolve(eq: &Expr, func: Option<&Expr>) -> Sols {
    dsolve_hint(eq, func, "default")
}

/// `dsolve(eq, hint=hint)`
fn dsolve_hint(eq: &Expr, func: Option<&Expr>, hint: &str) -> Sols {
    #[cfg(test)]
    if crate::recorded::active() {
        let mut sols = crate::recorded::rows("dsolve", &[eq], "").concat();
        return match sols.len() {
            1 => Sols::One(sols.remove(0)),
            _ => Sols::Many(sols),
        };
    }
    super::dsolve_hint(eq, func, hint)
}

/// `dsolve(eq).rhs`
fn dsolve_rhs(eq: &X) -> X {
    X(solution_rhs(&dsolve(eq, None)))
}

/// `sysode_linear_2eq_order1(match_)`.
pub(super) fn sysode_linear_2eq_order1(m: &mut SysodeMatch) -> Vec<Expr> {
    let t = &independent(&m.eq[0]);
    let xt = at(m.func[0].func(), t);
    let yt = at(m.func[1].func(), t);
    for i in 0..2 {
        let lead = coefficient(&m.func_coeff, i, m.func[i].func(), 1);
        let terms = m.eq[i].add_args();
        let terms = terms.iter().map(|e| (X::from(e) / &lead).0).collect();
        m.eq[i] = rsympy_core::add::add(terms);
    }
    // for equations Eq(a1*diff(x(t),t), a*x(t) + b*y(t) + k1)
    // and Eq(a2*diff(x(t),t), c*x(t) + d*y(t) + k2)
    let r = linear(&m.func_coeff, &xt, &yt);
    if forcing(&m.eq[0], &xt, &yt).has(t) || forcing(&m.eq[1], &xt, &yt).has(t) {
        raise(
            ErrorKind::NotImplementedError,
            "Only homogeneous problems are supported (and constant inhomogeneity)",
        );
    }
    match m.type_of_equation {
        Some("type6") => _linear_2eq_order1_type6(&xt, &yt, t, &r, &m.eq),
        Some("type7") => _linear_2eq_order1_type7(&xt, &yt, t, &r, &m.eq),
        _ => unbound("sol"),
    }
}

/// Python's error for a local variable that no branch has set.
fn unbound(name: &str) -> ! {
    raise(
        ErrorKind::UnboundLocalError,
        format!("cannot access local variable '{name}' where it is not associated with a value"),
    )
}

/// `_linear_2eq_order1_type6(x, y, t, r, eq)`.
fn _linear_2eq_order1_type6(xt: &X, yt: &X, t: &Expr, r: &Linear, eq: &[Expr]) -> Vec<Expr> {
    let c1 = X(get_numbered_constants(eq, 4, 1, "C").remove(0));
    let mut p = 0;
    let mut q = false;
    let mut s_ = X::int(0);
    let p1 = proportion(&r.c, &r.d);
    let p2 = proportion(&r.a, &r.b);
    for (n, i) in [p1, p2].iter().enumerate() {
        for j in need::collect_const(i).mul_args() {
            if !j.has(t) {
                q = j != s::zero();
            }
            let j = X(j);
            if q && n == 0 && ((&r.c / &j - &r.a) / (&r.b - &r.d / &j)).0 == j.0 {
                p = 1;
                s_ = j;
                break;
            }
            if q && n == 1 && ((&r.a / &j - &r.c) / (&r.d - &r.b / &j)).0 == j.0 {
                p = 2;
                s_ = j;
                break;
            }
        }
    }
    let s = &s_;
    let by_hint = |equ: &X| {
        let hints = classify_ode(equ, None, &DesolveOptions::default());
        let Some(hint1) = hints.get(1) else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        let hint = format!("{hint1}_Integral");
        X(solution_rhs(&dsolve_hint(equ, None, &hint)))
    };
    let e = |g: X| &c1 * X(exp(&(-s * integral(&g, t))));
    let (sol1, sol2) = match p {
        1 => {
            let e = e(&r.b - &r.d / s);
            let equ = xt.d(t) - &r.a * xt - &r.b * (s * xt + &e);
            let sol1 = by_hint(&equ);
            let sol2 = s * &sol1 + e;
            (sol1, sol2)
        }
        2 => {
            let e = e(&r.d - &r.b / s);
            let equ = yt.d(t) - &r.c * yt - &r.d * s * yt + &e;
            let sol2 = by_hint(&equ);
            (s * &sol2 + e, sol2)
        }
        _ => unbound("sol1"),
    };
    vec![eq_(xt, &sol1), eq_(yt, &sol2)]
}

/// `_linear_2eq_order1_type7(x, y, t, r, eq)`.
fn _linear_2eq_order1_type7(xt: &X, yt: &X, t: &Expr, r: &Linear, eq: &[Expr]) -> Vec<Expr> {
    let cs = get_numbered_constants(eq, 4, 1, "C");
    let (c1, c2) = (X::from(&cs[0]), X::from(&cs[1]));
    let Linear { a, b, c, d } = r;
    let two = &Expr::integer(2);
    let e1 = a * b * c - b.pw(two) * c + a * b.d(t) - a.d(t) * b;
    let e2 = a * c * d - b * c.pw(two) + c.d(t) * d - c * d.d(t);
    let m1 = a * b + b * d + b.d(t);
    let m2 = a * c + c * d + c.d(t);
    let zero = s::zero();
    let dtt = |f: &X| X(diff_n(f, t, 2));
    // y from x by the second equation, and x from y by the first
    let y_of = |sol1: &X| dsolve_rhs(&(yt.d(t) - c * sol1 - d * yt));
    let x_of = |sol2: &X| dsolve_rhs(&(xt.d(t) - a * xt - b * sol2));
    let (sol1, sol2);
    if e1.0 == zero {
        sol1 = dsolve_rhs(&(b * dtt(xt) - &m1 * xt.d(t)));
        sol2 = y_of(&sol1);
    } else if e2.0 == zero {
        sol2 = dsolve_rhs(&(c * dtt(yt) - &m2 * yt.d(t)));
        sol1 = x_of(&sol2);
    } else if !(&e1 / b).has(t) && !(&m1 / b).has(t) {
        sol1 = dsolve_rhs(&(dtt(xt) - (&m1 / b) * xt.d(t) - (&e1 / b) * xt));
        sol2 = y_of(&sol1);
    } else if !(&e2 / c).has(t) && !(&m2 / c).has(t) {
        sol2 = dsolve_rhs(&(dtt(yt) - (&m2 / c) * yt.d(t) - (&e2 / c) * yt));
        sol1 = x_of(&sol2);
    } else {
        // x0 and y0 being particular solutions
        let part = |n: &str| X(call_undefined(&undefined_function(n, &[]), vec![t.clone()]));
        let (x0, y0) = (part("x0"), part("y0"));
        let f = X(exp(&integral(a, t)));
        let p = X(exp(&integral(d, t)));
        let int = integral(&(b * &f * &p / x0.pw(two)), t);
        sol1 = &c1 * &x0 + &c2 * &x0 * &int;
        sol2 = &c1 * &y0 + &c2 * (&f * &p / &x0 + &y0 * &int);
    }
    vec![eq_(xt, &sol1), eq_(yt, &sol2)]
}

/// What a solver of nonlinear systems returns.
pub(super) enum SystemSolution {
    List(Vec<Expr>),
    Set(Vec<Expr>),
    /// A list whose items `dsolve` returned.
    Nested(Vec<Sols>),
}

fn new_set(v: Vec<Expr>) -> SystemSolution {
    let mut set: Vec<Expr> = Vec::new();
    for e in v {
        if !set.contains(&e) {
            set.push(e);
        }
    }
    SystemSolution::Set(set)
}

/// `sysode_nonlinear_2eq_order1(match_)`.
pub(super) fn sysode_nonlinear_2eq_order1(m: &mut SysodeMatch) -> SystemSolution {
    let t = &independent(&m.eq[0]);
    if m.type_of_equation == Some("type5") {
        return new_set(_nonlinear_2eq_order1_type5(&m.func, t, &m.eq));
    }
    let xt = &at(m.func[0].func(), t);
    let yt = &at(m.func[1].func(), t);
    normalize(&mut m.eq, &m.func, &m.func_coeff);
    let eq = &m.eq;
    match m.type_of_equation {
        Some("type1") => SystemSolution::List(_nonlinear_2eq_order1_type1_2(xt, yt, t, eq, false)),
        Some("type2") => SystemSolution::List(_nonlinear_2eq_order1_type1_2(xt, yt, t, eq, true)),
        Some("type3") => SystemSolution::List(_nonlinear_2eq_order1_type3(xt, yt, t, eq)),
        Some("type4") => new_set(_nonlinear_2eq_order1_type4(xt, yt, t, eq)),
        _ => unbound("sol"),
    }
}

/// `solve(f, x)`
fn solve(f: &X, x: &Expr) -> Vec<Expr> {
    need::solve_one(f, x, SolveFlags::default())
}

/// `_nonlinear_2eq_order1_type1(x, y, t, eq)`, and with `exponential`
/// `_nonlinear_2eq_order1_type2`, which differs in the match and in `phi`.
fn _nonlinear_2eq_order1_type1_2(
    xt: &X,
    yt: &X,
    t: &Expr,
    eq: &[Expr],
    exponential: bool,
) -> Vec<Expr> {
    let cs = get_numbered_constants(eq, 2, 1, "C");
    let (c1, c2) = (X::from(&cs[0]), X::from(&cs[1]));
    let exclude = vec![Pattern::Expr(xt.0.clone()), Pattern::Expr(yt.0.clone())];
    let n = X(wild_with("n", exclude, vec![], &[]));
    let f = X(wild("f", &[]));
    let (u, v) = (&symbol("u"), &symbol("v"));
    let factor = if exponential {
        X(exp(&(&n * xt)))
    } else {
        xt.pw(&n)
    };
    let r = eq[0].match_(&(xt.d(t) - factor * &f));
    let rf = X(get_wild(&r, &f));
    let g = ((yt.d(t) - X::from(&eq[1])) / &rf).sub_s(yt, v);
    let f_uv = rf.sub_s(xt, u).sub_s(yt, v);
    let n = X(get_wild(&r, &n));
    let one = X::int(1);
    let int = integral(&(&one / &g), v);
    let phi = if exponential {
        if n.truthy() {
            X::int(-1) / &n * X(log(&(&c1 - &n * int)))
        } else {
            &c1 + int
        }
    } else if n.0 != one.0 {
        (&c1 + (&one - &n) * int).pw(&(&one / (&one - &n)))
    } else {
        &c1 * X(exp(&int))
    };
    let phi = X(doit(&phi));
    let inner = &one / (&g * f_uv.sub_s(u, &phi));
    let sol2 = solve(&(X(doit(&integral(&inner, v))) - X::from(t) - &c2), v);
    sol2.iter()
        .flat_map(|sols| [equality(xt, &phi.subs(v, sols)), equality(yt, sols)])
        .collect()
}

/// `_nonlinear_2eq_order1_type3(x, y, t, eq)`.
fn _nonlinear_2eq_order1_type3(xt: &X, yt: &X, t: &Expr, eq: &[Expr]) -> Vec<Expr> {
    let c2 = X(get_numbered_constants(eq, 4, 1, "C").remove(1));
    let u = &symbol("u");
    let vu = &X(call_undefined(
        &undefined_function("v", &[]),
        vec![u.clone()],
    ));
    let f = X(wild("f", &[]));
    let g = X(wild("g", &[]));
    let r1 = eq[0].match_(&(xt.d(t) - &f));
    let r2 = eq[1].match_(&(yt.d(t) - &g));
    let big_f = X(get_wild(&r1, &f)).sub_s(xt, u).sub_s(yt, vu);
    let big_g = X(get_wild(&r2, &g)).sub_s(xt, u).sub_s(yt, vu);
    let sol2r = dsolve(&equality(&vu.d(u), &(big_g / &big_f)), None).into_vec();
    // (only the last of sol2r is used)
    let mut last: Option<(Vec<Expr>, X)> = None;
    for sol2s in sol2r {
        let rhs = X(solution_rhs(&Sols::One(sol2s)));
        let inner = X::int(1) / big_f.sub_s(vu, &rhs);
        let sol1 = solve(&(X(doit(&integral(&inner, u))) - X::from(t) - &c2), u);
        last = Some((sol1, rhs));
    }
    let Some((sol1, rhs)) = last else {
        unbound("sol1")
    };
    sol1.iter()
        .flat_map(|sols| [equality(xt, sols), equality(yt, &rhs.subs(u, sols))])
        .collect()
}

/// `_nonlinear_2eq_order1_type4(x, y, t, eq)`.
fn _nonlinear_2eq_order1_type4(xt: &X, yt: &X, t: &Expr, eq: &[Expr]) -> Vec<Expr> {
    let c1 = X(get_numbered_constants(eq, 2, 1, "C").remove(0));
    let (u, v) = (&symbol("u"), &symbol("v"));
    let of_t = |n: &str| X(call_undefined(&undefined_function(n, &[]), vec![t.clone()]));
    let (ut, vt) = (&of_t("U"), &of_t("V"));
    let f = X(wild("f", &[]));
    let g = X(wild("g", &[]));
    let w = |n: &str, not: &Expr| {
        let exclude = vec![Pattern::Expr(not.clone()), Pattern::Expr(t.clone())];
        X(wild_with(n, exclude, vec![], &[]))
    };
    let (f1, f2, g1, g2) = (w("f1", v), w("f2", v), w("g1", u), w("g2", u));
    let r1 = eq[0].match_(&(xt.d(t) - &f));
    let r2 = eq[1].match_(&(yt.d(t) - &g));
    let a = X(get_wild(&r1, &f)).sub_s(xt, u).sub_s(yt, v);
    let b = X(get_wild(&r2, &g)).sub_s(xt, u).sub_s(yt, v);
    let (num, den) = (&a / b).as_numer_denom();
    let found1 = num.match_(&(&f1 * &g1));
    let found2 = den.match_(&(&f2 * &g2));
    let phi = a / X(num);
    let f1 = X(get_wild(&found1, &f1));
    let f2 = X(get_wild(&found2, &f2));
    let g1 = X(get_wild(&found1, &g1));
    let g2 = X(get_wild(&found2, &g2));
    let first_integral =
        X(doit(&integral(&(&f2 / &f1), u))) - X(doit(&integral(&(&g1 / &g2), v))) - &c1;
    let sol1r = solve(&first_integral, u);
    let sol2r = solve(&first_integral, v);
    let mut sol = Vec::new();
    for sols in &sol1r {
        let rate =
            f2.sub_s(u, sols).sub_s(v, vt) * g2.sub_s(v, vt) * phi.sub_s(u, sols).sub_s(v, vt);
        sol.push(eq_(yt, &dsolve_rhs(&(vt.d(t) - rate))));
    }
    for sols in &sol2r {
        let rate =
            f1.sub_s(u, ut) * g1.sub_s(v, sols).sub_s(u, ut) * phi.sub_s(v, sols).sub_s(u, ut);
        sol.push(eq_(xt, &dsolve_rhs(&(ut.d(t) - rate))));
    }
    sol
}

/// `_nonlinear_2eq_order1_type5(func, t, eq)`.
fn _nonlinear_2eq_order1_type5(func: &[FuncItem], t: &Expr, eq: &[Expr]) -> Vec<Expr> {
    let cs = get_numbered_constants(eq, 2, 1, "C");
    let f = X(wild("f", &[]));
    let g = X(wild("g", &[]));
    if !func.iter().any(|f| matches!(f, FuncItem::Many(_))) {
        unbound("x");
    }
    let (mut xt, mut yt) = first_pair(func, t);
    let (mut r1, mut r2) = clairaut(eq, t, &xt, &yt, &f, &g);
    if r1.is_none() || r2.is_none() {
        (r1, r2) = clairaut(eq, t, &yt, &xt, &f, &g);
        std::mem::swap(&mut xt, &mut yt);
    }
    let (x1, y1) = (xt.d(t), yt.d(t));
    let line = |lhs: &X, c: &Expr, r: &Option<Repl>, k: &X| {
        let value = X(get_wild(r, k)).sub_s(&x1, &cs[0]).sub_s(&y1, &cs[1]);
        eq_(lhs, &(X::from(c) * X::from(t) + value))
    };
    vec![line(&xt, &cs[0], &r1, &f), line(&yt, &cs[1], &r2, &g)]
}

/// `sysode_nonlinear_3eq_order1(match_)`.
pub(super) fn sysode_nonlinear_3eq_order1(m: &SysodeMatch) -> SystemSolution {
    let t = &independent(&m.eq[0]);
    let xyz = [0, 1, 2].map(|i| at(m.func[i].func(), t));
    let eq = [0, 1, 2].map(|i| X::from(&m.eq[i]));
    match m.type_of_equation {
        Some("type1") => SystemSolution::Nested(_nonlinear_3eq_order1_type1_2(&xyz, t, &eq, false)),
        Some("type2") => SystemSolution::Nested(_nonlinear_3eq_order1_type1_2(&xyz, t, &eq, true)),
        Some(kind @ ("type3" | "type4" | "type5")) => {
            SystemSolution::List(_nonlinear_3eq_order1_type3_4_5(&xyz, t, &eq, kind))
        }
        _ => unbound("sol"),
    }
}

/// `Wild(n, exclude=[x(t), y(t), z(t), t])`
fn constant_wild(n: &str, xyz: &[X; 3], t: &Expr) -> X {
    let mut exclude: Vec<Pattern> = xyz.iter().map(|e| Pattern::Expr(e.0.clone())).collect();
    exclude.push(Pattern::Expr(t.clone()));
    X(wild_with(n, exclude, vec![], &[]))
}

/// `_nonlinear_3eq_order1_type1(x, y, z, t, eq)`, and with `general`
/// `_nonlinear_3eq_order1_type2`, whose equations have the common factor
/// `r[f]`.
fn _nonlinear_3eq_order1_type1_2(xyz: &[X; 3], t: &Expr, eq: &[X; 3], general: bool) -> Vec<Sols> {
    let cs = get_numbered_constants(
        &[eq[0].0.clone(), eq[1].0.clone(), eq[2].0.clone()],
        2,
        1,
        "C",
    );
    let (c1, c2) = (X::from(&cs[0]), X::from(&cs[1]));
    let [xt, yt, zt] = xyz;
    let [u, v, w] = ["u", "v", "w"].map(|n| X(symbol(n)));
    let [p, q, s_] = ["p", "q", "s"].map(|n| constant_wild(n, xyz, t));
    let f = X(wild("f", &[]));
    let mut r;
    let rest: [X; 2];
    let factor;
    if general {
        let r1 = (xt.d(t) - &eq[0]).match_(&(yt * zt * &f));
        r = need::collect_const(&get_wild(&r1, &f)).match_(&(&p * &f));
        let rf = X(get_wild(&r, &f));
        rest = [(yt.d(t) - &eq[1]) / &rf, (zt.d(t) - &eq[2]) / &rf];
        factor = Some(rf);
    } else {
        r = (xt.d(t) - &eq[0]).match_(&(&p * yt * zt));
        rest = [yt.d(t) - &eq[1], zt.d(t) - &eq[2]];
        factor = None;
    }
    let Some(r) = &mut r else {
        raise(
            ErrorKind::AttributeError,
            "'NoneType' object has no attribute 'update'",
        );
    };
    update(r, rest[0].match_(&(&q * zt * xt)));
    update(r, rest[1].match_(&(&s_ * xt * yt)));
    let nd = |k: &X| {
        let (n, d) = get(r, k).as_numer_denom();
        (X(n), X(d))
    };
    let (n1, d1) = nd(&p);
    let (n2, d2) = nd(&q);
    let (n3, d3) = nd(&s_);
    let last = if general {
        -&d3 * &u + &d3 * &v + n3 * &w
    } else {
        &d3 * &u - &d3 * &v - n3 * &w
    };
    let system = [
        (n1 * &u - &d1 * &v + &d1 * &w).0,
        (&d2 * &u + n2 * &v - &d2 * &w).0,
        last.0,
    ];
    let val = need::solve_dicts(&system, &[u.0.clone(), v.0.clone()]);
    let Some(val) = val.first() else {
        raise(
            ErrorKind::TypeError,
            "list indices must be integers or slices, not Symbol",
        );
    };
    let vals = [get(val, &v), get(val, &u)];
    let c = X(need::lcm(
        &vals[0].as_numer_denom().1,
        &vals[1].as_numer_denom().1,
    ));
    let vals = vals.map(|e| X(e).sub_s(&w, &c));
    // (the two types take them in opposite order)
    let (a, b) = if general {
        (&vals[0], &vals[1])
    } else {
        (&vals[1], &vals[0])
    };
    let c = &c;
    let two = &Expr::integer(2);
    let [xx, yy, zz] = [xt, yt, zt].map(|e| e.pw(two));
    let y_x = (((c * &c1 - &c2) - a * (c - a) * &xx) / (b * (c - b))).sqrt();
    let z_x = (((b * &c1 - &c2) - a * (b - a) * &xx) / (c * (b - c))).sqrt();
    let z_y = (((a * &c1 - &c2) - b * (a - b) * &yy) / (c * (a - c))).sqrt();
    let x_y = (((c * &c1 - &c2) - b * (c - b) * &yy) / (a * (c - a))).sqrt();
    let x_z = (((b * &c1 - &c2) - c * (b - c) * &zz) / (a * (b - a))).sqrt();
    let y_z = (((a * &c1 - &c2) - c * (a - c) * &zz) / (b * (a - b))).sqrt();
    let times = |e: X| match &factor {
        Some(rf) => e * rf,
        None => e,
    };
    vec![
        dsolve(&(a * xt.d(t) - times((b - c) * y_x * z_x)), None),
        dsolve(&(b * yt.d(t) - times((c - a) * z_y * x_y)), None),
        dsolve(&(c * zt.d(t) - times((a - b) * x_z * y_z)), None),
    ]
}

/// `_nonlinear_3eq_order1_type3(x, y, z, t, eq)`, `..._type4` and
/// `..._type5`, which follow the same steps.
fn _nonlinear_3eq_order1_type3_4_5(xyz: &[X; 3], t: &Expr, eq: &[X; 3], kind: &str) -> Vec<Expr> {
    let c1 = X(get_numbered_constants(
        &[eq[0].0.clone(), eq[1].0.clone(), eq[2].0.clone()],
        1,
        1,
        "C",
    )
    .remove(0));
    let [xt, yt, zt] = xyz;
    let [u, v, w] = ["u", "v", "w"].map(|n| X(symbol(n)));
    let (u, v, w) = (&u, &v, &w);
    let [p, q, s_] = ["p", "q", "s"].map(|n| constant_wild(n, xyz, t));
    let [f1, f2, f3] = ["F1", "F2", "F3"].map(|n| X(wild(n, &[])));
    let r1 = match kind {
        "type3" => (xt.d(t) - &eq[0]).match_(&(&f2 - &f3)),
        "type4" => eq[0].match_(&(xt.d(t) - zt * &f2 + yt * &f3)),
        _ => eq[0].match_(&(xt.d(t) - xt * &f2 + xt * &f3)),
    };
    let mut r = split_constants(
        &get_wild(&r1, &f2),
        &(&s_ * &f2),
        &get_wild(&r1, &f3),
        &(&q * &f3),
    );
    swap_if_needed(&eq[1], &mut r, &f2, &f3, &s_, &q);
    let (r_f3, r_s) = (X(get(&r, &f3)), X(get(&r, &s_)));
    let pattern = match kind {
        "type3" => &p * &r_f3 - &r_s * &f1,
        "type4" => &p * xt * &r_f3 - &r_s * zt * &f1,
        _ => yt * (&p * &r_f3 - &r_s * &f1),
    };
    update(&mut r, (yt.d(t) - &eq[1]).match_(&pattern));
    let get_x = |k: &X| X(get(&r, k));
    let (a, b, c) = (&get_x(&p), &get_x(&q), &get_x(&s_));
    let in_uvw = |k: &X| get_x(k).sub_s(xt, u).sub_s(yt, v).sub_s(zt, w);
    let (f1, f2, f3) = (&in_uvw(&f1), &in_uvw(&f2), &in_uvw(&f3));
    if kind == "type4" {
        // SymPy calls the Symbols u, v and w as functions here
        raise(ErrorKind::TypeError, "'Symbol' object is not callable");
    }
    // x' = dx, y' = dy, z' = dz, and each variable by the first integral
    let (z_xy, y_zx, x_yz, dx, dy, dz);
    {
        let (px, py, pz) = (c * f2 - b * f3, a * f3 - c * f1, b * f1 - a * f2);
        if kind == "type3" {
            z_xy = (&c1 - a * u - b * v) / c;
            y_zx = (&c1 - a * u - c * w) / b;
            x_yz = (&c1 - b * v - c * w) / a;
            (dx, dy, dz) = (px, py, pz);
        } else {
            let (na, nb, nc) = (-a, -b, -c);
            x_yz = (&c1 * v.pw(&nb) * w.pw(&nc)).pw(&na);
            y_zx = (&c1 * w.pw(&nc) * u.pw(&na)).pw(&nb);
            z_xy = (&c1 * u.pw(&na) * v.pw(&nb)).pw(&nc);
            (dx, dy, dz) = (u * px, v * py, w * pz);
        }
    }
    let of = |name: &X, arg: &Expr| {
        let f = undefined_function(name.name().expect("a Symbol"), &[]);
        X(call_undefined(&f, vec![arg.clone()]))
    };
    // dsolve(diff(g(h), h) - (dg/dh).subs(other, known).subs(g, g(h))).rhs
    let ratio = |g: &X, h: &X, dg: &X, dh: &X, other: &X, known: &X| {
        let gh = of(g, h);
        let rate = (dg / dh).sub_s(other, known).sub_s(g, &gh);
        dsolve_rhs(&(gh.d(h) - rate))
    };
    let y_x = ratio(v, u, &dy, &dx, w, &z_xy);
    let z_x = ratio(w, u, &dz, &dx, v, &y_zx);
    let z_y = ratio(w, v, &dz, &dy, u, &x_yz);
    let x_y = ratio(u, v, &dx, &dy, w, &z_xy);
    let y_z = ratio(v, w, &dy, &dz, u, &x_yz);
    let x_z = ratio(u, w, &dx, &dz, v, &y_zx);
    // dsolve(diff(g(t), t) - dg.subs(..).subs(..).subs(g, g(t))).rhs
    let last = |g: &X, dg: &X, (o1, k1): (&X, &X), (o2, k2): (&X, &X)| {
        let gt = of(g, t);
        let rate = dg.sub_s(o1, k1).sub_s(o2, k2).sub_s(g, &gt);
        dsolve_rhs(&(gt.d(t) - rate)).0
    };
    vec![
        last(u, &dx, (v, &y_x), (w, &z_x)),
        last(v, &dy, (u, &x_y), (w, &z_y)),
        last(w, &dz, (u, &x_z), (v, &y_z)),
    ]
}
