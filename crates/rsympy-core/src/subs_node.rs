//! `sympy.core.function.Subs`: an unevaluated substitution.
//!
//! Two `Subs` are equal when they mean the same whatever their variables
//! are called: SymPy compares `_hashable_content`, the expression with the
//! variables replaced by symbols named after the points, not the args. The
//! node keeps that content in its payload (`Data::Subs`), worked out when
//! it is built.

use std::sync::Arc;

use crate::basic::{self, _subs, Pattern, SubsArgs, has, xreplace};
use crate::compare::ordered;
use crate::derivative::{is_atomic, is_deep, sorted_set, unpack2, variable_count};
use crate::error::{ErrorKind, catch_kind, raise};
use crate::expr::{Data, Expr};
use crate::functions::Hints;
use crate::generated::ClassId as C;
use crate::ops;
use crate::printing::str::sstr_dummy_index;
use crate::py::PyDict;
use crate::symbol::{dummy, symbol};

fn tuple(args: Vec<Expr>) -> Expr {
    crate::construct::raw(C::Tuple, args)
}

/// `Subs(expr, variables, point)`: `variables` and `point` each a Tuple or
/// a single object.
pub fn subs_node(expr: &Expr, variables: &Expr, point: &Expr) -> Expr {
    let items = |t: &Expr| {
        if t.is_cls(C::Tuple) {
            t.args().to_vec()
        } else {
            vec![t.clone()]
        }
    };
    subs_seq(expr, items(variables), items(point))
}

/// `Subs(expr, variables, point)` for two sequences.
pub fn subs_seq(expr: &Expr, mut variables: Vec<Expr>, mut point: Vec<Expr>) -> Expr {
    if variables
        .iter()
        .enumerate()
        .any(|(i, v)| variables[..i].contains(v))
    {
        raise(
            ErrorKind::ValueError,
            "The following expressions appear more than once",
        );
    }
    if point.len() != variables.len() {
        raise(
            ErrorKind::ValueError,
            "Number of point values must be the same as the number of variables.",
        );
    }
    if point.is_empty() {
        return expr.clone();
    }
    // denest
    let mut expr = expr.clone();
    if expr.is_cls(C::Subs) {
        let prepend = |t: &Expr, v: &mut Vec<Expr>| {
            v.splice(0..0, t.args().iter().cloned());
        };
        prepend(expr.arg(1), &mut variables);
        prepend(expr.arg(2), &mut point);
        expr = expr.arg(0).clone();
    }
    crate::construct::raw(C::Subs, vec![expr, tuple(variables), tuple(point)])
}

/// `Expr.__new__(Subs, expr, variables, point)` with its `_expr`, for
/// `variables` and `point` Tuples of the same length.
pub(crate) fn raw(args: Vec<Expr>) -> Expr {
    let ok = matches!(args.as_slice(), [_, v, p]
        if v.is_cls(C::Tuple) && p.is_cls(C::Tuple) && v.args().len() == p.args().len());
    if !ok {
        return Expr::make(C::Subs, Data::None, args);
    }
    let data = match catch_kind(ErrorKind::NotPortedYet, || hashable_content(&args)) {
        Some(content) => Data::Subs(Arc::new(content)),
        None => Data::SubsUnknown,
    };
    Expr::make(C::Subs, data, args)
}

/// `Subs._hashable_content()`: the expression without its variables, then
/// `(variable, point)` for each variable that is not in the expression.
fn hashable_content(args: &[Expr]) -> Vec<Expr> {
    let (expr, variables, point) = (&args[0], args[1].args(), args[2].args());
    // use symbols with names equal to the point value (with prepended _)
    // to give a variable-independent expression
    let mut pre = "_".to_string();
    let names: PyDict<Expr, String> = sorted_set(point)
        .into_iter()
        .map(|p| {
            let name = sstr_dummy_index(&p);
            (p, name)
        })
        .collect();
    let free = expr.free_symbols();
    let reps: PyDict<Expr, Expr> = loop {
        let sym = |p: &Expr| symbol(&format!("{pre}{}", names.get(p).expect("a point")));
        // if any underscore-prepended symbol is already a free symbol
        // and is a variable with a different point value, then there
        // is a clash, e.g. _0 clashes in Subs(_0 + _1, (_0, _1), (1, 0))
        // because the new symbol that would be created is _1 but _1
        // is already mapped to 0 so __0 and __1 are used for the new
        // symbols
        let clash = point.iter().any(|p| {
            let r = sym(p);
            free.contains(&r)
                && variables
                    .iter()
                    .position(|v| *v == r)
                    .is_some_and(|i| sym(&point[i]) != r)
        });
        if !clash {
            break variables
                .iter()
                .zip(point)
                .map(|(v, p)| (v.clone(), sym(p)))
                .collect();
        }
        pre.push('_');
    };
    let expr_ = xreplace(expr, &reps);
    // (canonical_variables reads the args only)
    let plain = Expr::make(C::Subs, Data::None, args.to_vec());
    let mut out = vec![xreplace(
        &expr_,
        &crate::binding::canonical_variables(&plain),
    )];
    let rest = variables
        .iter()
        .zip(point)
        .filter(|(v, _)| !has(expr, &[Pattern::Expr((*v).clone())]))
        .map(|(v, p)| tuple(vec![v.clone(), p.clone()]))
        .collect();
    out.extend(ordered(rest));
    out
}

fn parts(e: &Expr) -> (&Expr, &[Expr], &[Expr]) {
    (e.arg(0), e.arg(1).args(), e.arg(2).args())
}

/// `Subs.doit(**hints)`.
pub fn doit(slf: &Expr, hints: &Hints) -> Expr {
    let e = slf.arg(0);
    let (mut v, mut p) = (slf.arg(1).args().to_vec(), slf.arg(2).args().to_vec());

    // remove self mappings
    // (v and p shrink while the loop counts along the originals, so what
    // follows a self mapping is removed at a shifted index)
    let remove = |t: &mut Vec<Expr>, i: usize| {
        // t[:i] + t[i + 1:]
        if i < t.len() {
            t.remove(i);
        }
    };
    let (_, v0, p0) = parts(slf);
    for (i, (vi, pi)) in v0.iter().zip(p0).enumerate() {
        if vi == pi {
            remove(&mut v, i);
            remove(&mut p, i);
        }
    }
    if v.is_empty() {
        return e.clone();
    }
    let pairs: Vec<(Expr, Expr)> = v.into_iter().zip(p).collect();
    let subs =
        |e: &Expr, pairs: Vec<(Expr, Expr)>| basic::subs(e, SubsArgs::Sequence(pairs), false);

    let mut rv = if e.is_cls(C::Derivative) {
        // (applying function classes first: none are among the args)
        // do Subs that aren't related to differentiation
        let mut e = e.clone();
        let mut undone = Vec::new();
        let d = dummy(None, &[]);
        let contains = |e: &Expr, old: &Expr| {
            let rule = [(old.clone(), d.clone())].into_iter().collect();
            xreplace(e, &rule).free_symbols().contains(&d)
        };
        let arg = e.arg(0).clone();
        for (vi, pi) in pairs {
            if !contains(&e, &vi) {
                if has(&arg, &[Pattern::Expr(vi.clone())]) {
                    e = e.subs(&vi, &pi);
                }
            } else {
                undone.push((vi, pi));
            }
        }
        derivative_doit(e, undone)
    } else {
        subs(&e.doit(hints), pairs)
    };

    if is_deep(hints) && rv != *slf {
        rv = rv.doit(hints);
    }
    rv
}

/// The rest of `Subs.doit` for a `Derivative` `e` and the pairs that are left
/// to replace.
pub(crate) fn derivative_doit(e: Expr, undone: Vec<(Expr, Expr)>) -> Expr {
    // differentiate wrt variables that are present
    let mut wrt = Vec::new();
    let d = dummy(None, &[]);
    let mut expr = e.arg(0).clone();
    let free = expr.free_symbols();
    let at = |e: &Expr, vc: &Expr| crate::derivative::diff(e, std::slice::from_ref(vc));
    let vcs: Vec<Expr> = if e.is_cls(C::Derivative) {
        variable_count(&e);
        e.args()[1..].to_vec()
    } else {
        // `e.variable_count` of what is no Derivative any more
        raise(
            ErrorKind::AttributeError,
            format!(
                "'{}' object has no attribute 'variable_count'",
                e.class_name()
            ),
        )
    };
    for vc in vcs {
        let (vi, _) = unpack2(&vc);
        if vi.is_Symbol() && free.contains(&vi) || expr.subs(&vi, &d).free_symbols().contains(&d) {
            expr = at(&expr, &vc);
        } else {
            wrt.push(vc);
        }
    }
    // inject remaining subs
    let mut rv = basic::subs(&expr, SubsArgs::Sequence(undone), false);
    // do remaining differentiation *in order given*
    for vc in wrt {
        rv = at(&rv, &vc);
    }
    rv
}

/// `Subs._eval_subs(old, new)`.
pub(crate) fn eval_subs(e: &Expr, old: &Expr, new: &Expr) -> Expr {
    // Subs doit will do the variables in order; the semantics
    // of subs for Subs is have the following invariant for
    // Subs object foo:
    //    foo.doit().subs(reps) == foo.subs(reps).doit()
    let (expr, variables, point) = parts(e);
    let mut pt = point.to_vec();
    if let Some(i) = variables.iter().position(|v| v == old) {
        let new_pat = [Pattern::Expr(new.clone())];
        if is_atomic(new) && !e.args().iter().any(|i| has(i, &new_pat)) {
            // the substitution is neutral
            return xreplace(e, &[(old.clone(), new.clone())].into_iter().collect());
        }
        // any occurrence of old before this point will get
        // handled by replacements from here on
        for p in &mut pt[i..] {
            *p = _subs(p, old, new);
        }
        return subs_seq(expr, variables.to_vec(), pt);
    }
    let v: Vec<Expr> = variables.iter().map(|i| _subs(i, old, new)).collect();
    if v != variables {
        let mut variables = variables.to_vec();
        variables.push(old.clone());
        pt.push(new.clone());
        return subs_seq(expr, variables, pt);
    }
    let expr = _subs(expr, old, new);
    let pt = pt.iter().map(|i| _subs(i, old, new)).collect();
    subs_seq(&expr, v, pt)
}

/// `Subs._eval_derivative(s)`.
pub(crate) fn eval_derivative(e: &Expr, sym: &Expr) -> Expr {
    // Apply the chain rule of the derivative on the substitution variables:
    let (f, variables, point) = parts(e);
    let doit_at =
        |f: &Expr| subs_seq(f, variables.to_vec(), point.to_vec()).doit(&Hints::default());
    let mut val = crate::add::add(
        variables
            .iter()
            .zip(point)
            .map(|(v, p)| {
                let dp = p.diff(sym);
                ops::mul(&dp, &doit_at(&f.diff(v)))
            })
            .collect(),
    );

    // these are all the free symbols in the expr
    let efree = f.free_symbols();
    // some symbols like IndexedBase include themselves and args
    // as free symbols
    let compound: Vec<Expr> = efree
        .into_iter()
        .filter(|i| i.free_symbols().len() > 1)
        .collect();
    // hide them and see what independent free symbols remain
    let dums: PyDict<Expr, Expr> = compound
        .iter()
        .map(|i| (i.clone(), dummy(None, &[])))
        .collect();
    let mut free = xreplace(f, &dums).free_symbols();
    free.retain(|x| !dums.values().any(|d| d == x));
    // include the compound symbols
    free.extend(compound.iter().cloned());
    // remove the variables already handled
    free.retain(|x| !variables.contains(x));
    // add back any free symbols of remaining compound symbols
    for j in free.clone() {
        if compound.contains(&j) {
            free.extend(j.free_symbols());
        }
    }
    // if symbols of s are in free then there is more to do
    let sfree = sym.free_symbols();
    if free.iter().any(|x| sfree.contains(x)) {
        val = ops::add(&val, &doit_at(&f.diff(sym)));
    }
    val
}
