//! `Derivative` and `diff`: `sympy.core.function.Derivative`,
//! `Expr.diff`, the `_eval_derivative` methods of `core`, and
//! `Function.fdiff` and `Function._eval_derivative`.
//!
//! Every class's `_eval_derivative` is reached through
//! [`eval_derivative`]: applied functions through their `Head`
//! (`Head::eval_derivative`, whose default is the chain rule over
//! `Head::fdiff`), the classes of `core` here, `Subs` in `subs_node`, the
//! `ExprWithLimits` in `concrete` and `integrals`, `Order` in `order`.

use std::cell::RefCell;

use crate::basic::{self, _subs, Pattern, SubsArgs, eval_subs as basic_eval_subs, has, xreplace};
use crate::compare::{default_sort_key, key_eq, key_lt, ordered, py_sort_by};
use crate::error::{ErrorKind, catch_kind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::factor_terms;
use crate::functions::{Head, HintValue, Hints, call, head_of};
use crate::generated::{ClassId as C, Method, Tag};
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::py::PyDict;
use crate::symbol::{dummy, dummy_with_index};

/// The keyword arguments of `Derivative(expr, *variables, **kwargs)`.
#[derive(Clone, Copy, Debug)]
pub struct Options {
    /// `evaluate`, false unless given.
    pub evaluate: bool,
    /// `simplify`, true unless given.
    pub simplify: bool,
}

/// `evaluate=False`, the default of `Derivative`.
pub const UNEVALUATED: Options = Options {
    evaluate: false,
    simplify: true,
};

/// `evaluate=True`, the default of `diff`.
pub const EVALUATED: Options = Options {
    evaluate: true,
    simplify: true,
};

fn attribute_error(e: &Expr, name: &str) -> ! {
    raise(
        ErrorKind::AttributeError,
        format!("'{}' object has no attribute '{name}'", e.class_name()),
    )
}

/// `Tuple(v, count)`.
pub(crate) fn pair(v: &Expr, count: &Expr) -> Expr {
    crate::construct::raw(C::Tuple, vec![v.clone(), count.clone()])
}

/// `a, b = t` for a Tuple.
pub(crate) fn unpack2(t: &Expr) -> (Expr, Expr) {
    if !t.is_cls(C::Tuple) {
        raise(
            ErrorKind::TypeError,
            format!("cannot unpack non-iterable {} object", t.class_name()),
        );
    }
    match t.args() {
        [a, b] => (a.clone(), b.clone()),
        _ => raise(
            ErrorKind::ValueError,
            "wrong number of values to unpack (expected 2)",
        ),
    }
}

/// `isinstance(e, Derivative)`.
pub(crate) fn is_derivative(e: &Expr) -> bool {
    matches!(e.cls(), C::Derivative | C::ArrayDerivative)
}

/// `e._diff_wrt`: whether one can differentiate with respect to `e`.
pub fn diff_wrt(e: &Expr) -> bool {
    match e.cls() {
        C::AppliedUndef | C::Indexed | C::Idx | C::MatrixSymbol | C::MatrixElement => true,
        // An expression may be differentiated wrt a Derivative if it is in
        // elementary form.
        C::Derivative | C::ArrayDerivative => {
            diff_wrt(e.arg(0)) && is_derivative(&doit(e, &Hints::default()))
        }
        _ if e.is_Symbol() || e.as_mat().is_some() || e.is_a(Tag::NDimArray) => true,
        _ if e.is_a(Tag::Expr) => false,
        _ => attribute_error(e, "_diff_wrt"),
    }
}

/// `getattr(e, '_diff_wrt', False)`.
pub(crate) fn has_diff_wrt(e: &Expr) -> bool {
    (e.is_a(Tag::Expr) || e.is_a(Tag::NDimArray)) && diff_wrt(e)
}

/// `e.is_scalar`.
pub(crate) fn is_scalar(e: &Expr) -> bool {
    e.is_a(Tag::Expr) && !e.is_cls(C::ArrayDerivative)
}

/// `hasattr(e, '_eval_derivative')`.
fn has_eval_derivative(e: &Expr) -> bool {
    !e.method_owner(Method::EvalDerivative).is_empty()
}

/// `e.diff(*variables)`: each variable a symbol-like object, an Integer
/// (the count of the one before it) or a Tuple `(variable, count)`. With no
/// variables, `e`'s only free symbol.
pub fn diff(e: &Expr, variables: &[Expr]) -> Expr {
    diff_with(e, variables, EVALUATED)
}

/// `e.diff(*variables, **options)`.
pub fn diff_with(e: &Expr, variables: &[Expr], options: Options) -> Expr {
    if e.is_cls(C::Quaternion) {
        return crate::algebras::quaternion::diff(e, &|a| diff_with(a, variables, options));
    }
    if e.is_a(Tag::Expr) {
        return dispatch(e, variables, options);
    }
    if e.is_a(Tag::BooleanFunction) {
        return derivative_with(e, variables, options);
    }
    if e.is_a(Tag::NDimArray) {
        // (through ArrayDerivative, whatever the variables)
        return construct(C::ArrayDerivative, e, variables, options);
    }
    attribute_error(e, "diff")
}

/// `diff(f, *symbols, **options)`, the function: like the method, and a
/// `Derivative` for an object without one.
pub fn diff_function(f: &Expr, symbols: &[Expr], options: Options) -> Expr {
    if f.is_a(Tag::Expr) || f.is_a(Tag::BooleanFunction) || f.is_a(Tag::NDimArray) {
        return diff_with(f, symbols, options);
    }
    dispatch(f, symbols, options)
}

impl Expr {
    /// `self.diff(x)`.
    pub fn diff(&self, x: &Expr) -> Expr {
        diff(self, std::slice::from_ref(x))
    }
}

/// `_derivative_dispatch(expr, *variables, **options)`.
pub(crate) fn dispatch(expr: &Expr, variables: &[Expr], options: Options) -> Expr {
    let array = |i: &Expr| i.is_cls(C::Tuple) || i.is_a(Tag::NDimArray);
    let matrix = |i: &Expr| i.is_a(Tag::MatrixExpr);
    if matrix(expr) && options.evaluate {
        return crate::matrices::expressions::derivatives::diff_by(expr, variables);
    }
    if matrix(expr) || variables.iter().any(matrix) {
        not_ported("ArrayDerivative");
    }
    let by_array = variables.iter().any(|i| {
        if i.is_cls(C::Tuple) {
            match i.args().first() {
                Some(v) => array(v),
                None => raise(ErrorKind::IndexError, "tuple index out of range"),
            }
        } else {
            array(i)
        }
    });
    let cls = if array(expr) || by_array {
        C::ArrayDerivative
    } else {
        C::Derivative
    };
    construct(cls, expr, variables, options)
}

/// `Derivative(expr, *variables)`, not evaluated.
pub fn derivative(expr: &Expr, variables: &[Expr]) -> Expr {
    derivative_with(expr, variables, UNEVALUATED)
}

/// `Expr.__new__(cls, expr, *variable_count)`.
fn new_node(cls: C, expr: &Expr, variable_count: Vec<Expr>) -> Expr {
    let mut args = vec![expr.clone()];
    args.extend(variable_count);
    crate::construct::raw(cls, args)
}

/// The variables given to `Derivative` as `(variable, count)` pairs, those
/// that follow each other merged, checked.
fn variable_counts(expr: &Expr, variables: &[Expr]) -> Option<Vec<(Expr, Expr)>> {
    let own;
    let mut variables = variables;
    // determine value for variables if it wasn't given
    if variables.is_empty() {
        own = expr.free_symbols();
        variables = &own;
        if variables.len() != 1 {
            if expr.is_number() {
                return None;
            }
            raise(
                ErrorKind::ValueError,
                "the variable(s) of differentiation must be supplied",
            );
        }
    }

    // Split the list of variables into a list of the variables we are diff
    // wrt, where each element of the list has the form (s, count)
    let zero = s::zero();
    let one = s::one();
    let mut variable_count: Vec<(Expr, Expr)> = Vec::new();
    for (i, v) in variables.iter().enumerate() {
        if v.is_cls(C::Tuple) {
            match v.args().first() {
                // Ignore empty tuples: Derivative(expr, ... , (), ... )
                None => continue,
                // Derive by array: Derivative(expr, ... , [[x, y, z]], ... )
                Some(v0) if v0.is_cls(C::Tuple) => {
                    let array = |v: &Expr| {
                        crate::tensor::array::rebuild(
                            C::ImmutableDenseNDimArray,
                            std::slice::from_ref(v),
                        )
                    };
                    let (v, count) = if v.args().len() == 1 {
                        (array(v0), one.clone())
                    } else {
                        let (v, count) = unpack2(v);
                        (array(&v), count)
                    };
                    if !py_eq(&count, &zero) {
                        variable_count.push((v, count));
                    }
                    continue;
                }
                Some(_) => {}
            }
            let (v, count) = unpack2(v);
            if py_eq(&count, &zero) {
                continue;
            }
            variable_count.push((v, count));
            continue;
        }
        if v.is_Integer() {
            if i == 0 {
                raise(
                    ErrorKind::ValueError,
                    format!("First variable cannot be a number: {v}"),
                );
            }
            let Some((_, prevcount)) = variable_count.last_mut() else {
                raise(ErrorKind::IndexError, "list index out of range")
            };
            if !py_eq(prevcount, &one) {
                raise(ErrorKind::TypeError, "tuple followed by number");
            }
            if *v == zero {
                variable_count.pop();
            } else {
                *prevcount = v.clone();
            }
        } else {
            variable_count.push((v.clone(), one.clone()));
        }
    }

    // light evaluation of contiguous, identical
    // items: (x, 1), (x, 1) -> (x, 2)
    let mut merged: Vec<(Expr, Expr)> = Vec::new();
    for (v, c) in variable_count {
        if c.is_negative() == Some(true) {
            raise(
                ErrorKind::ValueError,
                "order of differentiation must be nonnegative",
            );
        }
        match merged.last_mut() {
            Some((v0, c0)) if *v0 == v => {
                let c = ops::add(&c, c0);
                if !c.truthy() {
                    merged.pop();
                } else {
                    *v0 = v;
                    *c0 = c;
                }
            }
            _ => merged.push((v, c)),
        }
    }

    // sanity check of variables of differentation; we waited
    // until the counts were computed since some variables may
    // have been removed because the count was 0
    for (v, _) in &merged {
        // v must have _diff_wrt True
        if !diff_wrt(v) {
            raise(
                ErrorKind::ValueError,
                format!("Can't calculate derivative wrt {v}."),
            );
        }
    }
    Some(merged)
}

/// `Derivative(expr, *variables, **options)`.
pub fn derivative_with(expr: &Expr, variables: &[Expr], options: Options) -> Expr {
    construct(C::Derivative, expr, variables, options)
}

/// `cls(expr, *variables, **options)` for `Derivative` or
/// `ArrayDerivative`.
pub(crate) fn construct(cls: C, expr: &Expr, variables: &[Expr], options: Options) -> Expr {
    let mut expr = expr.clone();
    let Some(mut variable_count) = variable_counts(&expr, variables) else {
        return s::zero();
    };

    // We make a special case for 0th derivative, because there is no
    // good way to unambiguously print this.
    if variable_count.is_empty() {
        return expr;
    }

    let evaluate = options.evaluate;
    if evaluate {
        if is_derivative(&expr) {
            expr = canonical(&expr);
        }
        for (v, _) in &mut variable_count {
            if is_derivative(v) {
                *v = canonical(v);
            }
        }
        let matrix = |e: &Expr| e.is_a(Tag::MatrixExpr);
        if cls == C::ArrayDerivative
            && (matrix(&expr) || variable_count.iter().any(|(v, _)| matrix(v)))
        {
            not_ported("an ArrayDerivative with a matrix");
        }
        // Look for a quick exit if there are symbols that don't appear in
        // expression at all.
        let free = expr.free_symbols();
        for (v, c) in &variable_count {
            let vfree = v.free_symbols();
            if c.is_positive() != Some(true) || vfree.is_empty() {
                continue;
            }
            let absent = if v.is_cls(C::AppliedUndef) {
                // these match exactly since
                // x.diff(f(x)) == g(x).diff(f(x)) == 0
                // and are not created by differentiation
                !contains_node(&expr, v)
            } else if v.is_Symbol() {
                !free.contains(v)
            } else {
                // e.g. v is IndexedBase or Matrix
                !free.iter().any(|x| vfree.contains(x))
            };
            if absent {
                if cls == C::ArrayDerivative {
                    return crate::tensor::array::derivatives::zero_with_shape_like(&expr);
                }
                return s::zero();
            }
        }

        // make the order of symbols canonical
        variable_count = sort_variable_count(variable_count);
    }

    let pairs = |vc: &[(Expr, Expr)]| -> Vec<Expr> { vc.iter().map(|(v, c)| pair(v, c)).collect() };

    // denest
    if is_derivative(&expr) {
        let mut vc = expr.args()[1..].to_vec();
        vc.extend(pairs(&variable_count));
        return dispatch(expr.arg(0), &vc, options);
    }

    // we return here if evaluate is False or if there is no
    // _eval_derivative method
    if !evaluate || !has_eval_derivative(&expr) {
        // return an unevaluated Derivative
        if evaluate
            && let [(v, c)] = variable_count.as_slice()
            && *v == expr
            && py_eq(c, &s::one())
            && is_scalar(&expr)
        {
            // special hack providing evaluation for classes
            // that have defined is_scalar=True but have no
            // _eval_derivative defined
            return s::one();
        }
        return new_node(cls, &expr, pairs(&variable_count));
    }

    // evaluate the derivative by calling _eval_derivative method
    // of expr for each variable
    let mut nderivs = s::zero(); // how many derivatives were performed
    let mut unhandled: Vec<Expr> = Vec::new();
    for (i, (v, count)) in variable_count.iter().enumerate() {
        let old_expr = expr.clone();
        let mut old_v = None;
        let mut v = v.clone();

        let is_array =
            v.is_cls(C::Tuple) || v.is_a(Tag::NDimArray) || crate::tensor::is_iterable(&v);
        if !v.is_symbol() && !is_array {
            let xi = dummy(Some("xi"), &[]);
            expr = xreplace(&expr, &rule(&v, &xi));
            // Derivatives and UndefinedFunctions are independent
            // of all others
            let clashing = !matches!(v.cls(), C::Derivative | C::AppliedUndef);
            old_v = Some(std::mem::replace(&mut v, xi));
            if !clashing && !expr.free_symbols().contains(&v) {
                return expr.diff(&v); // expr's version of 0
            }
        }

        let mut obj = if cls == C::ArrayDerivative {
            crate::tensor::array::derivatives::eval_derivative_n_times(&expr, &v, count)
        } else {
            eval_derivative_n_times(&expr, &v, count)
        };
        if let Some(o) = &obj
            && o.is_zero() == Some(true)
        {
            return o.clone();
        }

        nderivs = ops::add(&nderivs, count);

        if let Some(old_v) = &old_v {
            // remove the dummy that was used
            obj = obj.map(|o| o.subs(&v, old_v));
            // restore expr
            expr = old_expr;
        }

        match obj {
            None => {
                // we've already checked for quick-exit conditions
                // that give 0 so the remaining variables
                // are contained in the expression but the expression
                // did not compute a derivative so we stop taking
                // derivatives
                unhandled = pairs(&variable_count[i..]);
                break;
            }
            Some(o) => expr = o,
        }
    }

    // what we have so far can be made canonical
    expr = crate::matching::replace_where(&expr, &|x| is_derivative(x), &canonical);

    if !unhandled.is_empty() {
        if is_derivative(&expr) {
            let mut vc = expr.args()[1..].to_vec();
            vc.append(&mut unhandled);
            unhandled = vc;
            expr = expr.arg(0).clone();
        }
        expr = new_node(cls, &expr, unhandled);
    }

    if options.simplify && ops::gt(&nderivs, &s::one()) == s::true_() {
        expr = factor_terms(
            &crate::simplify::signsimp(&expr, None),
            false,
            false,
            false,
            true,
        );
    }
    expr
}

fn rule(k: &Expr, v: &Expr) -> PyDict<Expr, Expr> {
    [(k.clone(), v.clone())].into_iter().collect()
}

/// `e.xreplace({v: D}).has(D)` for a new Dummy `D`.
fn contains_node(e: &Expr, v: &Expr) -> bool {
    let d = dummy(None, &[]);
    has(&xreplace(e, &rule(v, &d)), &[Pattern::Expr(d)])
}

/// `(variable, count)` of each of `d.variable_count`.
pub(crate) fn variable_count(d: &Expr) -> Vec<(Expr, Expr)> {
    d.args()[1..].iter().map(unpack2).collect()
}

/// `d.variables`: each variable as often as it is differentiated by.
pub fn variables(d: &Expr) -> Vec<Expr> {
    let mut rv = Vec::new();
    for (v, count) in variable_count(d) {
        if !count.is_Integer() {
            raise(
                ErrorKind::TypeError,
                "Cannot give expansion for symbolic count.",
            );
        }
        let n = count
            .p()
            .as_i64()
            .unwrap_or_else(|| raise(ErrorKind::MemoryError, "too many variables"));
        rv.extend(std::iter::repeat_n(v, n.max(0) as usize));
    }
    rv
}

/// `d.derivative_count`.
pub fn derivative_count(d: &Expr) -> Expr {
    variable_count(d)
        .iter()
        .fold(s::zero(), |acc, (_, c)| ops::add(&acc, c))
}

/// `d.canonical`: the variables in canonical order.
pub fn canonical(d: &Expr) -> Expr {
    let vc: Vec<Expr> = sort_variable_count(variable_count(d))
        .iter()
        .map(|(v, c)| pair(v, c))
        .collect();
    construct(d.cls(), d.arg(0), &vc, UNEVALUATED)
}

/// `Derivative._sort_variable_count(vc)`: canonical order, keeping the
/// order of variables that do not commute during differentiation.
pub fn sort_variable_count(vc: Vec<(Expr, Expr)>) -> Vec<(Expr, Expr)> {
    if vc.len() <= 1 {
        return vc;
    }
    let mut edges: Vec<(usize, usize)> = Vec::new();
    for i in 0..vc.len() {
        for j in 0..i {
            if block(&vc[j].0, &vc[i].0, false) {
                edges.push((j, i));
            }
        }
    }
    // this is the default ordering to use in case of ties
    let mut uniq: Vec<Expr> = Vec::new();
    for (v, _) in &vc {
        if !uniq.contains(v) {
            uniq.push(v.clone());
        }
    }
    let order: PyDict<Expr, usize> = ordered(uniq)
        .into_iter()
        .enumerate()
        .map(|(i, v)| (v, i))
        .collect();
    let ix = topological_sort(vc.len(), edges, &|i| {
        *order.get(&vc[i].0).expect("a variable")
    });
    // merge counts of contiguously identical items
    let mut merged: Vec<(Expr, Expr)> = Vec::new();
    for i in ix {
        let (v, c) = &vc[i];
        match merged.last_mut() {
            Some((v0, c0)) if v0 == v => *c0 = ops::add(c0, c),
            _ => merged.push((v.clone(), c.clone())),
        }
    }
    merged
}

/// `_block(d, v, wrt)` in `_sort_variable_count`: true if `v` should not
/// come before `d`.
fn block(d: &Expr, v: &Expr, wrt: bool) -> bool {
    if d == v {
        return wrt;
    }
    if d.is_Symbol() {
        return false;
    }
    if is_derivative(d) {
        // a derivative blocks if any of it's variables contain
        // v; the wrt flag will return True for an exact match
        // and will cause an AppliedUndef to block if v is in
        // the arguments
        return variable_count(d).iter().any(|(k, _)| block(k, v, true));
    }
    if !wrt && d.is_cls(C::AppliedUndef) {
        return false;
    }
    if v.is_Symbol() {
        return d.free_symbols().contains(v);
    }
    if v.is_cls(C::AppliedUndef) {
        let dd = dummy(None, &[]);
        return block(&xreplace(d, &rule(v, &dd)), &dd, false);
    }
    let vfree = v.free_symbols();
    d.free_symbols().iter().any(|x| vfree.contains(x))
}

/// `topological_sort((range(n), edges), key=key)`.
pub(crate) fn topological_sort(
    n: usize,
    mut edges: Vec<(usize, usize)>,
    key: &dyn Fn(usize) -> usize,
) -> Vec<usize> {
    let mut out = Vec::new();
    let mut ready: Vec<usize> = (0..n)
        .filter(|i| !edges.iter().any(|(_, u)| u == i))
        .collect();
    // sorted(S, key=key, reverse=True)
    crate::compare::py_sort_by_reverse(&mut ready, |a, b| key(*a) < key(*b));
    while let Some(node) = ready.pop() {
        out.push(node);
        for (u, v) in edges.clone() {
            if u != node {
                continue;
            }
            let at = edges.iter().position(|e| *e == (u, v)).expect("an edge");
            edges.remove(at);
            if edges.iter().any(|(_, w)| *w == v) {
                continue;
            }
            let kv = key(v);
            match ready.iter().position(|s| kv > key(*s)) {
                Some(i) => ready.insert(i, v),
                None => ready.push(v),
            }
        }
    }
    if !edges.is_empty() {
        raise(ErrorKind::ValueError, "cycle detected");
    }
    out
}

// ---------------------------------------------------------------------------
// _eval_derivative

/// `e._eval_derivative_n_times(s, n)`: `None` leaves the derivative
/// unevaluated.
pub(crate) fn eval_derivative_n_times(e: &Expr, v: &Expr, n: &Expr) -> Option<Expr> {
    if e.is_a(Tag::AtomicExpr) {
        return Some(atomic_n_times(e, v, n));
    }
    // (other types of s may not be well behaved, e.g.
    // (cos(x)*sin(y)).diff([[x, y, z]]))
    if e.is_Mul() && (v.is_cls(C::AppliedUndef) || v.is_Symbol()) {
        return Some(mul_n_times(e, v, n));
    }
    // Basic._eval_derivative_n_times
    if !n.is_Integer() {
        return None;
    }
    let mut obj = e.clone();
    let mut left = n.p();
    while left.is_positive() {
        let next = eval_derivative(&obj, v)?;
        if next == obj {
            break;
        }
        obj = next;
        left = &left - &rsympy_num::Int::ONE;
    }
    Some(obj)
}

/// `AtomicExpr._eval_derivative_n_times(s, n)`.
fn atomic_n_times(e: &Expr, v: &Expr, n: &Expr) -> Expr {
    let (zero, one) = (s::zero(), s::one());
    if n.is_Integer() {
        // the Piecewise below, evaluated
        return if *n == zero {
            e.clone()
        } else if e == v && *n == one {
            one
        } else {
            zero
        };
    }
    let mut pieces = vec![pair(e, &crate::relational::equality(n, &zero))];
    if e == v {
        pieces.push(pair(&one, &crate::relational::equality(n, &one)));
    }
    pieces.push(pair(&zero, &s::true_()));
    call(C::Piecewise, pieces)
}

/// `Mul._eval_derivative_n_times(s, n)`.
fn mul_n_times(e: &Expr, v: &Expr, n: &Expr) -> Expr {
    let args = e.args();
    let m = args.len();
    if n.is_Integer() {
        // https://en.wikipedia.org/wiki/General_Leibniz_rule#More_than_two_factors
        let n = n
            .p()
            .as_i64()
            .unwrap_or_else(|| not_ported("Mul._eval_derivative_n_times of a huge order"));
        let mut terms = Vec::new();
        for (kvals, c) in crate::expand::multinomial_coefficients(m, n).iter() {
            let p = crate::mul::mul(
                kvals
                    .iter()
                    .zip(args)
                    .map(|(k, arg)| diff(arg, &[pair(v, &Expr::integer(*k))]))
                    .collect(),
            );
            terms.push(ops::mul(&Expr::integer(c.clone()), &p));
        }
        return crate::add::add(terms);
    }
    let factorial = |x: &Expr| call(C::Factorial, vec![x.clone()]);
    let kvals: Vec<Expr> = (1..m).map(|i| dummy(Some(&format!("k{i}")), &[])).collect();
    let klast = ops::sub(n, &kvals.iter().fold(s::zero(), |acc, k| ops::add(&acc, k)));
    let nfact = factorial(n);
    let prod = kvals
        .iter()
        .fold(s::one(), |acc, k| ops::mul(&acc, &factorial(k)));
    let coeff = ops::div(&ops::div(&nfact, &prod), &factorial(&klast));
    let firsts = crate::mul::mul(
        kvals
            .iter()
            .zip(args)
            .map(|(k, arg)| diff(arg, &[pair(v, k)]))
            .collect(),
    );
    let last = diff(
        &args[m - 1],
        &[pair(v, &call(C::Max, vec![s::zero(), klast]))],
    );
    let term = ops::mul(&ops::mul(&coeff, &firsts), &last);
    let limits: Vec<Expr> = kvals
        .iter()
        .map(|k| crate::construct::raw(C::Tuple, vec![k.clone(), s::zero(), n.clone()]))
        .collect();
    crate::concrete::with_limits(C::Sum, &term, &limits)
}

/// `e._eval_derivative(s)`: `None` leaves the derivative unevaluated.
pub fn eval_derivative(e: &Expr, v: &Expr) -> Option<Expr> {
    if e.is_a(Tag::Application) {
        return head_of(e).eval_derivative(e, v);
    }
    if e.is_a(Tag::MatrixExpr)
        || matches!(
            e.cls(),
            C::MatrixElement | C::MatTrace | C::MatDeterminant | C::MatPermanent
        )
    {
        return crate::matrices::expressions::derivatives::eval(e, v);
    }
    let one_zero = |b: bool| Some(if b { s::one() } else { s::zero() });
    match e.method_owner(Method::EvalDerivative) {
        "AtomicExpr" => one_zero(e == v),
        // self.func(*[a.diff(s) for a in self.args])
        "Add" => Some(e.func(e.args().iter().map(|a| a.diff(v)).collect())),
        "Mul" => {
            let args = e.args();
            let mut terms = Vec::new();
            for (i, a) in args.iter().enumerate() {
                let d = a.diff(v);
                if d.truthy() {
                    // Note: reduce is used in step of Mul as Mul is unable to
                    // handle subtypes and operation priority:
                    let factors = args[..i].iter().chain([&d]).chain(&args[i + 1..]);
                    terms.push(factors.fold(s::one(), |x, y| ops::mul(&x, y)));
                }
            }
            Some(crate::add::add(terms))
        }
        "Pow" => {
            let (base, exp) = (e.arg(0), e.arg(1));
            let dbase = base.diff(v);
            let dexp = exp.diff(v);
            // self * (dexp * log(self.base) + dbase * self.exp/self.base)
            Some(ops::mul(
                e,
                &ops::add(
                    &ops::mul(&dexp, &crate::functions::log(base)),
                    &ops::div(&ops::mul(&dbase, exp), base),
                ),
            ))
        }
        "Derivative" => Some(derivative_eval_derivative(e, v)),
        "Subs" => Some(crate::subs_node::eval_derivative(e, v)),
        "Integral" => Some(crate::integrals::eval_derivative(e, v)),
        "Sum" => crate::concrete::sum_eval_derivative(e, v),
        "Product" => crate::concrete::product_eval_derivative(e, v),
        "Order" => Some(crate::order::eval_derivative(e, v)),
        "Indexed" => Some(indexed_eval_derivative(e, v)),
        "" => attribute_error(e, "_eval_derivative"),
        o => not_ported(format!("{o}._eval_derivative")),
    }
}

/// `Indexed._eval_derivative(wrt)`.
fn indexed_eval_derivative(e: &Expr, wrt: &Expr) -> Expr {
    let indices = &e.args()[1..];
    if wrt.is_cls(C::Indexed) && wrt.arg(0) == e.arg(0) {
        let other = &wrt.args()[1..];
        if indices.len() != other.len() {
            raise(
                ErrorKind::IndexException,
                format!("Different # of indices: d({e})/d({wrt})"),
            );
        }
        return indices.iter().zip(other).fold(s::one(), |acc, (i, j)| {
            ops::mul(&acc, &call(C::KroneckerDelta, vec![i.clone(), j.clone()]))
        });
    }
    if crate::tensor::is_array(e.arg(0)) {
        // Indexed(derive_by_array(self.base, wrt), *self.args[1:])
        let base = crate::tensor::array::derive_by_array(e.arg(0), wrt);
        return crate::tensor::indexed(&base, indices.to_vec());
    }
    if indices
        .iter()
        .any(|i| has(i, &[Pattern::Expr(wrt.clone())]))
    {
        s::nan()
    } else {
        s::zero()
    }
}

/// `Derivative._eval_derivative(v)`.
fn derivative_eval_derivative(e: &Expr, v: &Expr) -> Expr {
    // If v (the variable of differentiation) is not in
    // self.variables, we might be able to take the derivative.
    if !variable_count(e).iter().any(|(w, _)| w == v) {
        let dedv = e.arg(0).diff(v);
        if is_derivative(&dedv) {
            let mut vc = e.args()[1..].to_vec();
            vc.extend_from_slice(&dedv.args()[1..]);
            return construct(dedv.cls(), dedv.arg(0), &vc, UNEVALUATED);
        }
        // dedv (d(self.expr)/dv) could have simplified things such that the
        // derivative wrt things in self.variables can now be done. Thus,
        // we set evaluate=True to see if there are any other derivatives
        // that can be done.
        return construct(e.cls(), &dedv, &variables(e), EVALUATED);
    }
    // In this case v was in self.variables so the derivative wrt v has
    // already been attempted and was not computed, either because it
    // couldn't be or evaluate=False originally.
    let mut vc = e.args()[1..].to_vec();
    vc.push(pair(v, &s::one()));
    construct(e.cls(), e.arg(0), &vc, UNEVALUATED)
}

/// `Function._eval_derivative(s)`: the chain rule.
pub(crate) fn function_eval_derivative<H: Head + ?Sized>(h: &H, e: &Expr, v: &Expr) -> Expr {
    // f(x).diff(s) -> x.diff(s) * f.fdiff(1)(s)
    let mut l = Vec::new();
    for (i, a) in e.args().iter().enumerate() {
        let da = a.diff(v);
        if da.is_zero() == Some(true) {
            continue;
        }
        let df = catch_kind(ErrorKind::ArgumentIndexError, || h.fdiff(e, i + 1))
            .unwrap_or_else(|| function_fdiff(e, i + 1));
        l.push(ops::mul(&df, &da));
    }
    crate::add::add(l)
}

/// `BooleanFunction._eval_derivative(x)`.
pub(crate) fn boolean_eval_derivative(e: &Expr, x: &Expr) -> Option<Expr> {
    if crate::relational::binary_symbols(e).contains(x) {
        let at = |v: Expr| e.subs(x, &v);
        return Some(call(
            C::Piecewise,
            vec![
                pair(
                    &s::zero(),
                    &crate::relational::equality(&at(s::zero()), &at(s::one())),
                ),
                pair(&s::one(), &s::true_()),
            ],
        ));
    }
    // not implemented, see https://www.encyclopediaofmath.org/
    // index.php/Boolean_differential_calculus
    if e.free_symbols().contains(x) {
        None
    } else {
        Some(s::zero())
    }
}

/// `Function.fdiff(self, argindex)`: the derivative by the argument, as a
/// `Derivative` or, when the argument is no variable of differentiation,
/// a `Subs`.
pub fn function_fdiff(e: &Expr, argindex: usize) -> Expr {
    let args = e.args();
    if !(1 <= argindex && argindex <= args.len()) {
        raise(
            ErrorKind::ArgumentIndexError,
            format!("Invalid operation with argument number {argindex} for Function {e}"),
        );
    }
    let ix = argindex - 1;
    let a = &args[ix];
    if diff_wrt(a) {
        // it can't be in any other argument's free symbols (issue 8510)
        let alone = || {
            !args
                .iter()
                .enumerate()
                .any(|(i, v)| i != ix && v.free_symbols().contains(a))
        };
        if args.len() == 1 || !a.is_Symbol() || alone() {
            return dispatch(e, std::slice::from_ref(a), UNEVALUATED);
        }
    }
    // See issue 4624 and issue 4719, 5600 and 8510
    // (dummy_index is hash(A) in SymPy; any index that depends only on A
    // makes the same Subs)
    let d = dummy_with_index(&format!("xi_{argindex}"), a.hash_value() >> 1, &[]);
    let mut new_args = args.to_vec();
    new_args[ix] = d.clone();
    let inner = derivative(&e.func(new_args), std::slice::from_ref(&d));
    crate::subs_node::subs_node(&inner, &d, a)
}

// ---------------------------------------------------------------------------
// doit and subs

/// `hints.get('deep', True)`.
pub(crate) fn is_deep(hints: &Hints) -> bool {
    match hints.get("deep") {
        None => true,
        Some(HintValue::Bool(b)) => *b,
        Some(HintValue::None) => false,
        Some(HintValue::Int(i)) => !i.is_zero(),
        Some(HintValue::Expr(e)) => e.truthy(),
    }
}

/// `Derivative.doit(**hints)`.
pub fn doit(d: &Expr, hints: &Hints) -> Expr {
    let mut expr = d.arg(0).clone();
    if is_deep(hints) {
        expr = expr.doit(hints);
    }
    let mut hints = hints.clone();
    hints.set("evaluate", HintValue::Bool(true));
    let simplify = !matches!(
        hints.get("simplify"),
        Some(HintValue::Bool(false) | HintValue::None)
    );
    let options = Options {
        evaluate: true,
        simplify,
    };
    let rv = construct(d.cls(), &expr, &d.args()[1..], options);
    if rv != *d && has(&rv, &[Pattern::Class(C::Derivative)]) {
        return rv.doit(&hints);
    }
    rv
}

/// `_atomic(e, recursive=True)`: the free Symbols, Derivatives and
/// Functions in `e`.
fn atomic_recursive(e: &Expr) -> Vec<Expr> {
    let free = e.free_symbols();
    let mut out: Vec<Expr> = Vec::new();
    for p in crate::traversal::preorder_traversal(e, crate::traversal::Keys::None) {
        if (p.is_Symbol() && free.contains(&p) || is_derivative(&p) || p.is_a(Tag::Function))
            && !out.contains(&p)
        {
            out.push(p);
        }
    }
    out
}

/// `_atomic(e) == {e}`.
pub(crate) fn is_atomic(e: &Expr) -> bool {
    e.is_Symbol() || is_derivative(e) || e.is_a(Tag::Function)
}

thread_local! {
    /// The Dummy each `Derivative._eval_subs(old, new)` made.
    static SUBS_DUMMIES: RefCell<PyDict<(Expr, Expr, Expr), Expr>> =
        RefCell::new(PyDict::new());
}

/// Forgets the Dummies of [`subs_dummy`], as `clear_cache()` does.
pub(crate) fn reset() {
    SUBS_DUMMIES.with(|d| *d.borrow_mut() = PyDict::new());
}

/// The `Dummy('xi')` of `Derivative._eval_subs(old, new)`. `Basic._subs` is
/// cached, so the same substitution gives the same Dummy again, and what it
/// gave can be found by a later `subs`.
fn subs_dummy(e: &Expr, old: &Expr, new: &Expr) -> Expr {
    let key = (e.clone(), old.clone(), new.clone());
    let known = SUBS_DUMMIES.with(|d| d.borrow().get(&key).cloned());
    known.unwrap_or_else(|| {
        let xi = dummy(Some("xi"), &[]);
        SUBS_DUMMIES.with(|d| d.borrow_mut().insert(key, xi.clone()));
        xi
    })
}

/// `Derivative._eval_subs(old, new)`.
pub(crate) fn eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Option<Expr> {
    // The substitution (old, new) cannot be done inside
    // Derivative(expr, vars) for a variety of reasons
    // as handled below.
    let vc = variable_count(e);
    if vc.iter().any(|(v, _)| v == old) {
        // first handle the counts
        let counts: Vec<Expr> = vc.iter().map(|(v, c)| pair(v, &c.subs(old, new))).collect();
        let expr = construct(e.cls(), e.arg(0), &counts, UNEVALUATED);
        if expr != *e {
            return basic_eval_subs(&expr, old, new);
        }
        // quick exit case
        if !has_diff_wrt(new) {
            // case (0): new is not a valid variable of
            // differentiation
            if old.is_Symbol() {
                // don't introduce a new symbol if the old will do
                return Some(crate::subs_node::subs_node(e, old, new));
            }
            let xi = subs_dummy(e, old, new);
            return Some(crate::subs_node::subs_node(
                &xreplace(e, &rule(old, &xi)),
                &xi,
                new,
            ));
        }
    }

    // If both are Derivatives with the same expr, check if old is
    // equivalent to self or if old is a subderivative of self.
    if old.is_Derivative() && old.arg(0) == e.arg(0) {
        if canonical(e) == canonical(old) {
            return Some(new.clone());
        }
        // Counter(dict(reversed(variable_count)))
        let counter =
            |d: &Expr| -> PyDict<Expr, Expr> { variable_count(d).into_iter().rev().collect() };
        let (old_vars, self_vars) = (counter(old), counter(e));
        let count = |c: &PyDict<Expr, Expr>, k: &Expr| c.get(k).cloned().unwrap_or_else(s::zero);
        // _subset(old_vars, self_vars)
        if old_vars
            .iter()
            .all(|(k, c)| ops::le(c, &count(&self_vars, k)) == s::true_())
        {
            // self_vars - old_vars
            let mut rest = Vec::new();
            for (k, c) in self_vars.iter() {
                let n = ops::sub(c, &count(&old_vars, k));
                let more = ops::gt(&n, &s::zero());
                if !more.is_a(Tag::BooleanAtom) {
                    // bool() raises a TypeError whose lazy message the
                    // cache around _subs cannot read
                    raise(
                        ErrorKind::AttributeError,
                        "'LazyExceptionMessage' object has no attribute 'startswith'",
                    );
                }
                if more.truthy() {
                    rest.push(pair(k, &n));
                }
            }
            for (k, c) in old_vars.iter() {
                if !self_vars.contains_key(k) && ops::lt(c, &s::zero()).truthy() {
                    rest.push(pair(k, &ops::sub(&s::zero(), c)));
                }
            }
            let d = dispatch(new, &rest, UNEVALUATED);
            if !is_derivative(&d) {
                attribute_error(&d, "canonical");
            }
            return Some(canonical(&d));
        }
    }

    Some(subs_args(
        e,
        e.arg(0) == old,
        &|a| _subs(a, old, new),
        &|syms| {
            let nfree = xreplace(new, syms).free_symbols();
            let ofree = xreplace(old, syms).free_symbols();
            nfree.into_iter().filter(|x| !ofree.contains(x)).collect()
        },
        &|| crate::subs_node::subs_node(e, old, new),
    ))
}

/// The end of `Derivative._eval_subs`, the substitution in each arg: `sub`
/// is `x._subs(old, new)`, `introduced(syms)` the free symbols `new` has
/// and `old` has not once `syms` are replaced in both, `wrapped()` is
/// `Subs(self, old, new)`. (`old` and `new` may be function classes.)
pub(crate) fn subs_args(
    e: &Expr,
    whole: bool,
    sub: &dyn Fn(&Expr) -> Expr,
    introduced: &dyn Fn(&PyDict<Expr, Expr>) -> Vec<Expr>,
    wrapped: &dyn Fn() -> Expr,
) -> Expr {
    let args = e.args();
    let newargs: Vec<Expr> = args.iter().map(sub).collect();
    let done = || dispatch(&newargs[0], &newargs[1..], UNEVALUATED);
    if whole {
        // complete replacement of self.expr
        // we already checked that the new is valid so we know
        // it won't be a problem should it appear in variables
        return done();
    }
    let vc = variable_count(e);

    if newargs[0] != args[0] {
        // case (1) can't change expr by introducing something that is in
        // the _wrt_variables if it was already in the expr
        // e.g.
        // for Derivative(f(x, g(y)), y), x cannot be replaced with
        // anything that has y in it; for f(g(x), g(y)).diff(g(y))
        // g(x) cannot be replaced with anything that has g(y)
        let syms: PyDict<Expr, Expr> = vc
            .iter()
            .filter(|(v, _)| !v.is_Symbol())
            .map(|(v, _)| (v.clone(), dummy(None, &[])))
            .collect();
        let wrt: Vec<Expr> = vc
            .iter()
            .map(|(v, _)| syms.get(v).unwrap_or(v).clone())
            .collect();
        let mut forbidden = xreplace(&args[0], &syms).free_symbols();
        forbidden.retain(|x| wrt.contains(x));
        if introduced(&syms).iter().any(|x| forbidden.contains(x)) {
            return wrapped();
        }
    }

    let new_vc: Vec<(Expr, Expr)> = newargs[1..].iter().map(unpack2).collect();
    if new_vc.iter().zip(&vc).any(|((i, _), (j, _))| i != j) {
        // a wrt-variable change
        // case (2) can't change vars by introducing a variable
        // that is contained in expr, e.g.
        // for Derivative(f(z, g(h(x), y)), y), y cannot be changed to
        // x, h(x), or g(h(x), y)
        for a in atomic_recursive(&args[0]) {
            if new_vc
                .iter()
                .zip(&vc)
                .any(|((vi, _), (v, _))| a == *vi && vi != v)
            {
                return wrapped();
            }
        }
        // more arg-wise checks
        let mut newe = args[0].clone();
        let mut out_vc: Vec<Expr> = newargs[1..].to_vec();
        let mut subs: Vec<(Expr, Expr)> = Vec::new();
        for (i, (vi, ci)) in new_vc.iter().enumerate() {
            if !diff_wrt(vi) {
                // case (3) invalid differentiation expression so
                // create a replacement dummy
                let xi = dummy(Some(&format!("xi_{i}")), &[]);
                // replace the old valid variable with the dummy
                // in the expression
                newe = xreplace(&newe, &rule(&vc[i].0, &xi));
                // and replace the bad variable with the dummy
                out_vc[i] = pair(&xi, ci);
                // and record the dummy with the new (invalid)
                // differentiation expression
                subs.push((xi, vi.clone()));
            }
        }
        if !subs.is_empty() {
            // handle any residual substitution in the expression
            newe = sub(&newe);
            // return the Subs-wrapped derivative
            let (vars, points): (Vec<Expr>, Vec<Expr>) = subs.into_iter().unzip();
            let tuple = |v| crate::construct::raw(C::Tuple, v);
            return crate::subs_node::subs_node(
                &derivative(&newe, &out_vc),
                &tuple(vars),
                &tuple(points),
            );
        }
    }

    // everything was ok
    done()
}

// ---------------------------------------------------------------------------
// as_finite_difference

/// The `points` of `as_finite_difference`.
#[derive(Clone, Debug)]
pub enum Points {
    /// The step size.
    Step(Expr),
    /// The values of the variable to use.
    List(Vec<Expr>),
}

/// `d.as_finite_difference(points, x0, wrt)`
/// (`sympy.calculus.finite_diff._as_finite_diff`).
pub fn as_finite_difference(
    d: &Expr,
    points: &Points,
    x0: Option<&Expr>,
    wrt: Option<&Expr>,
) -> Expr {
    if !d.is_Derivative() {
        if d.is_Atom() {
            return d.clone();
        }
        return d.func(
            d.args()
                .iter()
                .map(|a| as_finite_difference(a, points, x0, wrt))
                .collect(),
        );
    }
    let Some(wrt) = wrt else {
        let mut d = d.clone();
        let mut old: Option<Expr> = None;
        for v in variables(&d) {
            if old.as_ref().is_some_and(|o| o.ptr_eq(&v)) {
                continue;
            }
            d = as_finite_difference(&d, points, x0, Some(&v));
            old = Some(v);
        }
        return d;
    };

    let vars = variables(d);
    let order = vars.iter().filter(|v| *v == wrt).count() as i64;
    let x0 = x0.unwrap_or(wrt);
    let points: Vec<Expr> = match points {
        Points::List(v) => v.clone(),
        Points::Step(h) => {
            let mut h = h.clone();
            if h.is_Function() && h.args().contains(wrt) {
                h = h.subs(wrt, x0);
            }
            // points is simply the step-size, let's make it a
            // equidistant sequence centered around x0
            if order % 2 == 0 {
                // even order => odd number of points, grid point included
                (-order / 2..=order / 2)
                    .map(|i| ops::add(x0, &ops::mul(&h, &Expr::integer(i))))
                    .collect()
            } else {
                // odd order => even number of points, half-way wrt grid point
                (0..=order)
                    .map(|i| {
                        let step = ops::mul(&h, &Expr::integer(2 * i - order));
                        ops::add(x0, &ops::div(&step, &Expr::integer(2)))
                    })
                    .collect()
            }
        }
    };
    let mut others = vec![wrt.clone(), s::zero()];
    let mut seen: Vec<&Expr> = Vec::new();
    for v in &vars {
        if v == wrt || seen.contains(&v) {
            continue;
        }
        seen.push(v);
        let n = vars.iter().filter(|w| *w == v).count() as i64;
        others.extend([v.clone(), Expr::integer(n)]);
    }
    if (points.len() as i64) < order + 1 {
        raise(
            ErrorKind::ValueError,
            format!("Too few points for order {order}"),
        );
    }
    let ys: Vec<Expr> = points
        .iter()
        .map(|x| {
            let pairs = vec![(wrt.clone(), x.clone())];
            let at = basic::subs(d.arg(0), SubsArgs::Unordered(pairs), false);
            derivative(&at, &others)
        })
        .collect();
    // apply_finite_diff(order, points, ys, x0)
    let delta = finite_diff_weights(order as usize, &points, x0);
    let n = points.len() - 1;
    ys.iter().enumerate().fold(s::zero(), |acc, (nu, y)| {
        ops::add(&acc, &ops::mul(&delta[order as usize][n][nu], y))
    })
}

/// `finite_diff_weights(order, x_list, x0)`: `weights[m][n][nu]`.
pub fn finite_diff_weights(order: usize, x_list: &[Expr], x0: &Expr) -> Vec<Vec<Vec<Expr>>> {
    let len = x_list.len();
    let mut delta = vec![vec![vec![s::zero(); len]; len]; order + 1];
    if len == 0 {
        raise(ErrorKind::IndexError, "list index out of range");
    }
    delta[0][0][0] = s::one();
    let mut c1 = s::one();
    // m*delta[m-1][..] is an int 0 for m = 0, whatever delta[-1] is
    let scaled = |delta: &[Vec<Vec<Expr>>], m: usize, n: usize, nu: usize| {
        let prev = if m == 0 { order } else { m - 1 };
        ops::mul(&Expr::integer(m as i64), &delta[prev][n][nu])
    };
    for n in 1..len {
        let mut c2 = s::one();
        for nu in 0..n {
            let c3 = ops::sub(&x_list[n], &x_list[nu]);
            c2 = ops::mul(&c2, &c3);
            if n <= order {
                delta[n][n - 1][nu] = s::zero();
            }
            for m in 0..=n.min(order) {
                let a = ops::mul(&ops::sub(&x_list[n], x0), &delta[m][n - 1][nu]);
                let b = scaled(&delta, m, n - 1, nu);
                delta[m][n][nu] = ops::div(&ops::sub(&a, &b), &c3);
            }
        }
        for m in 0..=n.min(order) {
            let a = scaled(&delta, m, n - 1, n - 1);
            let b = ops::mul(&ops::sub(&x_list[n - 1], x0), &delta[m][n - 1][n - 1]);
            delta[m][n][n] = ops::mul(&ops::div(&c1, &c2), &ops::sub(&a, &b));
        }
        c1 = c2;
    }
    delta
}

/// Python's `sorted(set(v), key=default_sort_key)`.
pub(crate) fn sorted_set(v: &[Expr]) -> Vec<Expr> {
    let mut keyed: Vec<(crate::compare::SortKey, Expr)> = Vec::new();
    for e in v {
        if !keyed.iter().any(|(_, x)| x == e) {
            keyed.push((default_sort_key(e, None), e.clone()));
        }
    }
    py_sort_by(&mut keyed, |a, b| !key_eq(&a.0, &b.0) && key_lt(&a.0, &b.0));
    keyed.into_iter().map(|(_, e)| e).collect()
}
