//! Routes to parts of `sympy.core` that expressions seldom need: the checks
//! of assumptions, `_symbol`, `kernS`, the arguments breadth first, `gcd_terms`
//! of a sequence, `get_integer_part`, and `subs` with a function class.

use rsympy_num::Int;

use crate::basic::{Pattern, has};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools;
use crate::facts::Fact;
use crate::functions::FunctionClass;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::s;
use crate::subs_class::{self, SubsItem};
use crate::sympify::{SympifyOptions, sympify_str_with};

use super::dispatch;
use super::eval::{self, Args, index, sympify_expr, type_error, type_name};
use super::pyobj::Obj;
use super::routes_gaps::{dict, expr, exprs, flag, given, items, set};

fn required(o: Option<Obj>) -> Obj {
    o.expect("required")
}

/// The `FunctionClass` that `o` is, if it is one.
pub(crate) fn function_class(o: &Obj) -> Option<FunctionClass> {
    match o {
        Obj::UndefFunction(f) => Some(FunctionClass::Undefined(f.clone())),
        Obj::Entry(e) => {
            let cls = eval::basic_class(e)?;
            (crate::generated::CLASSES[cls as usize].tags >> Tag::Application as u8 & 1 == 1)
                .then_some(FunctionClass::Defined(cls))
        }
        Obj::Run(_) => super::pyrun::nodes::function_class(o),
        _ => None,
    }
}

// ---------------------------------------------------------------------------
// assumptions

/// `assumptions(expr)`: the known facts of `expr`, by name.
fn assumptions(e: &Expr) -> Vec<(Fact, bool)> {
    if e.is_Symbol() {
        // assumptions0
        let facts = e.assumptions_kb().items(false);
        return facts
            .into_iter()
            .filter_map(|(f, v)| Some((f, v?)))
            .collect();
    }
    crate::generated::ALL_FACTS
        .iter()
        .filter_map(|f| Some((*f, e.is(*f)?)))
        .collect()
}

fn fact_dict(v: Vec<(Fact, Option<bool>)>) -> Obj {
    dict(
        v.into_iter()
            .map(|(f, b)| (Obj::str(f.name()), b.map_or(Obj::None, Obj::Bool)))
            .collect(),
    )
}

/// The keywords of `failing_assumptions` and `check_assumptions`.
fn wanted(args: &mut Args) -> Vec<(Fact, Obj)> {
    std::mem::take(&mut args.kw)
        .into_iter()
        .map(|(k, v)| match Fact::from_name(&k) {
            Some(f) if matches!(v, Obj::None | Obj::Bool(_)) => (f, v),
            _ => not_ported(format!("the assumption {k} of this value")),
        })
        .collect()
}

/// `check_assumptions(expr, against=None, **assume)`.
fn check_assumptions(mut args: Args) -> Obj {
    let against = args.take("against");
    let mut assume: Vec<(Fact, Option<bool>)> = wanted(&mut args)
        .into_iter()
        .map(|(f, v)| (f, matches!(v, Obj::Bool(_)).then(|| v.truthy())))
        .collect();
    let [e, positional] = args.bind(["expr", "against"], 1);
    let e = sympify_expr(&required(e));
    if let Some(against) = given(against.or(positional)) {
        if !assume.is_empty() {
            raise(
                ErrorKind::ValueError,
                "Expecting `against` or `assume`, not both.",
            );
        }
        assume = assumptions(&sympify_expr(&against))
            .into_iter()
            .map(|(f, b)| (f, Some(b)))
            .collect();
    }
    let mut known = Obj::Bool(true);
    let mut mismatch = false;
    for (f, v) in assume {
        let Some(v) = v else { continue };
        match e.is(f) {
            None => known = Obj::None,
            Some(b) => mismatch |= b != v,
        }
    }
    if mismatch { Obj::Bool(false) } else { known }
}

/// The facts of a `check` argument: all of them without one.
fn facts_named(check: Option<Obj>) -> Vec<Fact> {
    let Some(check) = check else {
        return crate::generated::ALL_FACTS.to_vec();
    };
    dispatch::iterate(&check)
        .iter()
        .map(|o| match o {
            Obj::Str(n) => {
                Fact::from_name(n).unwrap_or_else(|| not_ported("an unknown assumption"))
            }
            _ => not_ported("an assumption that is no string"),
        })
        .collect()
}

/// `common_assumptions(exprs, check=None)`.
fn common_assumptions(mut args: Args) -> Obj {
    let [v, check] = args.bind(["exprs", "check"], 1);
    let check = facts_named(given(check));
    let v: Vec<Expr> = items(&required(v), "common_assumptions")
        .iter()
        .map(sympify_expr)
        .collect();
    let Some((first, rest)) = v.split_first() else {
        return dict(vec![]);
    };
    let rest: Vec<_> = rest.iter().map(assumptions).collect();
    let common = assumptions(first)
        .into_iter()
        .filter(|p| check.contains(&p.0) && rest.iter().all(|r| r.contains(p)))
        .map(|(f, b)| (f, Some(b)))
        .collect();
    fact_dict(common)
}

// ---------------------------------------------------------------------------
// symbols and strings

/// `_symbol(s, matching_symbol, **assumptions)`.
fn symbol(name: &Obj, matching: Option<Expr>, kw: &[(String, Obj)]) -> Expr {
    match name {
        Obj::Str(n) => match matching {
            Some(m) if m.name() == Some(&**n) => m,
            _ => crate::symbol::symbol_keys(n, &eval::assumptions(kw)),
        },
        Obj::Expr(e) if e.is_Symbol() => e.clone(),
        _ => raise(
            ErrorKind::ValueError,
            "symbol must be string for symbol name or Symbol",
        ),
    }
}

/// `numbered_string_incr(s)`: the number at the end of `s` counted up.
fn next_name(name: &str) -> String {
    let stem = name.trim_end_matches(|c: char| c.is_ascii_digit());
    let n: Int = match &name[stem.len()..] {
        "" => Int::ZERO,
        digits => &digits.parse::<Int>().expect("digits") + &Int::ONE,
    };
    format!("{stem}{n}")
}

/// `uniquely_named_symbol(xname, exprs, compare, modify, **assumptions)`.
fn uniquely_named_symbol(mut args: Args) -> Obj {
    let names = ["xname", "exprs", "compare", "modify"];
    let mut bound: [Option<Obj>; 4] = names.map(|n| args.take(n));
    let kw = std::mem::take(&mut args.kw);
    for (slot, o) in bound.iter_mut().zip(std::mem::take(&mut args.pos)) {
        *slot = Some(o);
    }
    let [name, v, compare, modify] = bound;
    // (`compare=str`)
    let (compare, modify) = (given(compare), given(modify));
    let key = |x: &str| match &compare {
        Some(f) => super::eval::call(f, vec![Obj::str(x)], vec![]),
        None => Obj::str(x),
    };
    let Some(name) = name else {
        type_error("uniquely_named_symbol() missing 1 required positional argument");
    };
    let (name, default) = match &name {
        Obj::Tuple(_) | Obj::List(_) => match items(&name, "a name").as_slice() {
            [n, d] => (n.clone(), given(Some(d.clone())).map(|d| sympify_expr(&d))),
            _ => raise(ErrorKind::ValueError, "not two values to unpack"),
        },
        _ => (name, None),
    };
    let mut x = match &name {
        Obj::Str(n) => n.to_string(),
        Obj::Expr(e) if e.is_Symbol() => e.name().expect("a Symbol").to_string(),
        _ => not_ported("str() of this name"),
    };
    let v = match v {
        None => vec![],
        Some(o @ (Obj::Tuple(_) | Obj::List(_) | Obj::Set(_))) => {
            items(&o, "exprs").iter().map(sympify_expr).collect()
        }
        Some(Obj::Expr(e)) if e.is_a(Tag::Expr) => vec![e],
        Some(_) => not_ported("uniquely_named_symbol with these exprs"),
    };
    if compare.is_some() {
        match key(&x) {
            Obj::Str(t) => x = t.to_string(),
            _ => not_ported("uniquely_named_symbol whose compare gives no str"),
        }
    }
    let taken: Vec<Obj> = v
        .iter()
        .flat_map(|e| e.atoms_where(|a| a.is_a(Tag::Symbol) || a.is_a(Tag::AppliedUndef)))
        .map(|a| match a.is_a(Tag::Symbol) {
            true => a.name().expect("a Symbol").to_string(),
            false => a.class_name().to_string(),
        })
        .map(|name| key(&name))
        .collect();
    while taken.iter().any(|t| super::eval::py_eq(&Obj::str(&x), t)) {
        x = match &modify {
            None => next_name(&x),
            Some(f) => match super::eval::call(f, vec![Obj::str(&x)], vec![]) {
                Obj::Str(t) => t.to_string(),
                _ => not_ported("uniquely_named_symbol whose modify gives no str"),
            },
        };
    }
    expr(symbol(&Obj::str(&x), default, &kw))
}

/// `kernS(s)`: `sympify(s)` without distributing a number over a sum in
/// parentheses.
fn kern_s(s: &str) -> Obj {
    let quoted = s.contains('"') || s.contains('\'');
    let mut plain = s.to_string();
    let count = |c: char| s.chars().filter(|x| *x == c).count();
    let mut text: Vec<char> = s.chars().collect();
    let mut hit = false;
    let mut kern = vec!['_'];
    if s.contains('(') && !quoted {
        if count('(') != count(')') {
            raise(ErrorKind::SympifyError, "unmatched left parenthesis");
        }
        // strip all space from s
        let t: String = s.split_whitespace().collect();
        plain.clone_from(&t);
        // now use space to represent a symbol that will
        // step 1. turn potential 2-arg Muls into 3-arg versions
        // 1a. *( -> * *(
        let t = t.replace("*(", "* *(").replace("** *", "**");
        // 2. handle the implied multiplication of a negated
        // parenthesized expression in two steps
        // 2a:  -(...)  -->  -( *(...)
        let target: Vec<char> = "-( *(".chars().collect();
        let mut t: Vec<char> = t.replace("-(", "-( *(").chars().collect();
        // 2b: double the matching closing parenthesis
        // -( *(...)  -->  -( *(...))
        let mut i = 0;
        let mut nest = 0;
        while let Some(at) = t
            .get(i..)
            .and_then(|r| r.windows(target.len()).position(|w| *w == target[..]))
        {
            let mut j = i + at + target.len() - 1;
            while j < t.len() {
                match t[j] {
                    '(' => nest += 1,
                    ')' => nest -= 1,
                    _ => {}
                }
                if nest == 0 {
                    break;
                }
                j += 1;
            }
            t.insert(j.min(t.len()), ')');
            i = j + 2; // the first char after 2nd )
        }
        if t.contains(&' ') {
            // (SymPy goes on with random letters)
            while t.windows(kern.len()).any(|w| *w == kern[..]) {
                kern.push('a');
            }
            let new = t.into_iter();
            t = new
                .flat_map(|c| if c == ' ' { kern.clone() } else { vec![c] })
                .collect();
            hit = true;
        }
        text = t;
    }
    let read = |t: &str| sympify_str_with(t, SympifyOptions::default());
    if !hit {
        return read(&text.into_iter().collect::<String>());
    }
    let text: String = text.into_iter().collect();
    let v = match crate::error::catch_kind(ErrorKind::TypeError, || read(&text)) {
        Some(v) => v,
        // maybe it didn't like the kern; use un-kerned s
        None => return read(&plain),
    };
    fn clear(o: &Obj, kern: &Expr) -> Obj {
        let each = |v: &[Obj]| v.iter().map(|o| clear(o, kern)).collect::<Vec<_>>();
        match o {
            Obj::List(v) => Obj::list(each(&v.borrow())),
            Obj::Tuple(v) => Obj::tuple(each(v)),
            Obj::Set(_) => not_ported("kernS of a set"),
            Obj::Expr(e) => {
                let pairs = crate::basic::SubsArgs::Unordered(vec![(kern.clone(), s::one())]);
                expr(crate::basic::subs_with_hints(e, pairs, false, true))
            }
            o => o.clone(),
        }
    }
    clear(&v, &crate::symbol::symbol(&kern.iter().collect::<String>()))
}

// ---------------------------------------------------------------------------
// traversal

/// `iterargs(expr)`: `expr` and all its args, breadth first.
fn iterargs(e: &Expr) -> Vec<Expr> {
    let mut v = vec![e.clone()];
    let mut i = 0;
    while i < v.len() {
        v.extend(v[i].clone().args().iter().cloned());
        i += 1;
    }
    v
}

/// `iterfreeargs(expr, _first)`: the same without what is bound.
fn iterfreeargs(e: &Expr, first: bool) -> Vec<Expr> {
    let mut out = Vec::new();
    let mut args = vec![e.clone()];
    let mut i = 0;
    while i < args.len() {
        let mut x = args[i].clone();
        out.push(x.clone());
        if first && crate::binding::bound_symbols(&x).is_some() {
            let void: Vec<Pattern> = crate::binding::canonical_variables(&x)
                .iter()
                .map(|(_, v)| Pattern::Expr(v.clone()))
                .collect();
            // (the loop variable of the generator is i too)
            for y in iterfreeargs(&crate::binding::as_dummy(&x), false) {
                if !has(&y, &void) {
                    out.push(y.clone());
                }
                x = y;
            }
        }
        args.extend(x.args().iter().cloned());
        i += 1;
    }
    out
}

// ---------------------------------------------------------------------------
// traversal and sorting of Python objects

/// `iterable(o)`: its items (a string or a dict is none).
fn iterable(o: &Obj) -> Option<Vec<Obj>> {
    match o {
        Obj::List(_) | Obj::Tuple(_) | Obj::PyRange(..) | Obj::Matrix(_) => {
            Some(dispatch::iterate(o))
        }
        Obj::Set(v) | Obj::FrozenSet(v) if v.len() < 2 => Some(v.to_vec()),
        Obj::None
        | Obj::Bool(_)
        | Obj::Int(_)
        | Obj::Float(_)
        | Obj::Complex(..)
        | Obj::Str(_)
        | Obj::Dict(_)
        | Obj::UndefFunction(_) => None,
        Obj::Entry(e) if eval::basic_class(e).is_some() => None,
        o if let Some(v) = super::core::held::parts(o) => Some(v),
        o if let Some(v) = super::pyrun::classes::basic_args(o) => Some(v),
        o if super::objects::as_finite_set(o).is_some() => Some(dispatch::iterate(o)),
        o => not_ported(format!("the items of a {}", type_name(o))),
    }
}

/// `bottom_up(rv, F, atoms, nonbasic)` for any `F`.
fn bottom_up(rv: &Obj, f: &Obj, atoms: bool, nonbasic: bool) -> Obj {
    let apply = |o: Obj| super::eval::call(f, vec![o], vec![]);
    let Obj::Expr(e) = rv else {
        if matches!(rv, Obj::Inst(_) | Obj::Matrix(_)) {
            not_ported(format!("bottom_up of a {}", type_name(rv)));
        }
        if !nonbasic {
            return rv.clone();
        }
        return crate::error::catch_kind(ErrorKind::TypeError, || apply(rv.clone()))
            .unwrap_or_else(|| rv.clone());
    };
    if e.args().is_empty() {
        return match atoms {
            true => apply(rv.clone()),
            false => rv.clone(),
        };
    }
    let args: Vec<Expr> = (e.args().iter())
        .map(|a| sympify_expr(&bottom_up(&Obj::Expr(a.clone()), f, atoms, nonbasic)))
        .collect();
    apply(match args.as_slice() == e.args() {
        true => rv.clone(),
        false => Obj::Expr(e.func(args)),
    })
}

/// `preorder_traversal(node)` (with `pre`) or `postorder_traversal(node)`;
/// `basic` has the nodes of a `Basic`.
pub(super) fn traverse(
    node: &Obj,
    out: &mut Vec<Obj>,
    pre: bool,
    basic: &dyn Fn(&Expr) -> Vec<Expr>,
) {
    if let Obj::Expr(e) = node {
        out.extend(basic(e).into_iter().map(expr));
        return;
    }
    if pre {
        out.push(node.clone());
    }
    for item in iterable(node).into_iter().flatten() {
        traverse(&item, out, pre, basic);
    }
    if !pre {
        out.push(node.clone());
    }
}

/// `Basic.is_same(a, b)` for any objects.
pub(super) fn is_same(a: &Obj, b: &Obj) -> bool {
    let nodes = |o: &Obj| {
        let mut v = Vec::new();
        traverse(o, &mut v, false, &|e| {
            crate::traversal::postorder_traversal(e, crate::traversal::Keys::None)
        });
        v
    };
    let (a, b) = (nodes(a), nodes(b));
    a.len() == b.len()
        && a.iter().zip(&b).all(|(x, y)| match (x, y) {
            (Obj::Expr(x), Obj::Expr(y)) => {
                (!x.is_Number() || y.is_Number()) && x == y && x.cls() == y.cls()
            }
            (Obj::Expr(_), _) | (_, Obj::Expr(_)) => false,
            (x, y) => type_name(x) == type_name(y) && eval::py_eq(x, y),
        })
}

/// `_nodes(e)` for a Python object.
fn nodes(o: &Obj) -> f64 {
    match o {
        Obj::Expr(e) => crate::compare::nodes(e),
        Obj::Dict(d) => {
            let d = d.borrow();
            1.0 + d.iter().map(|(k, v)| nodes(k) + nodes(v)).sum::<f64>()
        }
        o => 1.0 + iterable(o).iter().flatten().map(nodes).sum::<f64>(),
    }
}

/// `list(ordered(seq))`: groups by the number of nodes, then by the sort
/// key; equal keys keep their order.
pub(super) fn ordered(seq: &Obj) -> Obj {
    let mut out = Vec::new();
    ordered_into(&mut out, dispatch::iterate(seq), false);
    Obj::list(out)
}

/// `ordered(seq, warn=warn)`, whose items before a `ValueError` are in `out`.
pub(super) fn ordered_into(out: &mut Vec<Obj>, seq: Vec<Obj>, warn: bool) {
    fn grouped<K>(
        seq: Vec<Obj>,
        key: impl Fn(&Obj) -> K,
        eq: impl Fn(&K, &K) -> bool,
        lt: impl Fn(&K, &K) -> bool,
    ) -> Vec<Vec<Obj>> {
        let mut groups: Vec<(K, Vec<Obj>)> = Vec::new();
        for o in seq {
            let k = key(&o);
            match groups.iter_mut().find(|(g, _)| eq(g, &k)) {
                Some((_, v)) => v.push(o),
                None => groups.push((k, vec![o])),
            }
        }
        // (keys that are not equal need not be in an order: 1.0 and 1)
        crate::compare::py_sort_by(&mut groups, |a, b| lt(&a.0, &b.0));
        groups.into_iter().map(|(_, v)| v).collect()
    }
    if seq.len() < 2 {
        out.extend(seq);
        return;
    }
    let key = |o: &Obj| super::objects::default_sort_key(o, None);
    let lt = |a: &Obj, b: &Obj| dispatch::binary("<", a, b).truthy();
    for same_size in grouped(seq, nodes, |a, b| a == b, |a, b| a < b) {
        if same_size.len() == 1 {
            out.extend(same_size);
            continue;
        }
        for tied in grouped(same_size, key, eval::py_eq, lt) {
            if warn && tied.iter().any(|o| !eval::py_eq(o, &tied[0])) {
                raise(ErrorKind::ValueError, "not enough keys to break ties");
            }
            out.extend(tied);
        }
    }
}

// ---------------------------------------------------------------------------
// evalf

/// A raw mpf as the tuple `(sign, man, exp, bc)`.
fn mpf(x: &rsympy_mpf::Mpf) -> Obj {
    let parts = [
        Obj::Int(Int::from(i64::from(x.sign))),
        Obj::Int(x.man.clone()),
        Obj::Int(x.exp.clone()),
        Obj::Int(Int::from(x.bc)),
    ];
    Obj::tuple(parts.to_vec())
}

/// `(re, im, re_acc, im_acc)`.
fn evalf_result(r: crate::evalf::Res) -> Obj {
    use crate::evalf::Res;
    let Res::Quad(q) = r else {
        return expr(s::complex_infinity());
    };
    let part = |x: &Option<_>| x.as_ref().map_or(Obj::None, mpf);
    let acc = |x: Option<i128>| x.map_or(Obj::None, |x| Obj::Int(Int::from(x)));
    let acc = [acc(q.re_acc), acc(q.im_acc)];
    let [re_acc, im_acc] = acc;
    Obj::tuple(vec![part(&q.re), part(&q.im), re_acc, im_acc])
}

/// A result of `evalf` given as a tuple.
fn read_evalf_result(o: &Obj) -> crate::evalf::Res {
    use crate::evalf::{Quad, Res};
    if matches!(o, Obj::Expr(e) if e.is_cls(C::ComplexInfinity)) {
        return Res::ComplexInfinity;
    }
    let small = |o: &Obj| index(o).and_then(|i| i.as_i64());
    let part = |o: &Obj| match o {
        Obj::None => None,
        o => match items(o, "complex_accuracy").as_slice() {
            [_, Obj::Int(man), exp, _] => {
                let negative = small(&items(o, "a mpf")[0]) == Some(1);
                let man = if negative { -man } else { man.clone() };
                let exp = small(exp).unwrap_or_else(|| not_ported("a mpf with this exponent"));
                Some(rsympy_mpf::from_man_exp(
                    &man,
                    exp,
                    0,
                    rsympy_mpf::Rnd::Nearest,
                ))
            }
            _ => not_ported("this mpf"),
        },
    };
    // (the test writes a part that is zero as the int)
    let part = |o: &Obj| match o {
        Obj::Int(i) if i.is_zero() => None,
        o => part(o),
    };
    let acc = |o: &Obj| small(o).map(i128::from);
    match items(o, "complex_accuracy").as_slice() {
        [re, im, re_acc, im_acc] => Res::Quad(Quad {
            re: part(re),
            im: part(im),
            re_acc: acc(re_acc),
            im_acc: acc(im_acc),
        }),
        _ => raise(ErrorKind::ValueError, "not enough values to unpack"),
    }
}

fn no_options(o: Option<Obj>) {
    match given(o) {
        None => {}
        Some(Obj::Dict(d)) if d.borrow().is_empty() => {}
        Some(_) => not_ported("evalf with options"),
    }
}

// ---------------------------------------------------------------------------
// functions

/// Calls the SymPy function called `target`.
pub(super) fn function(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.core.") else {
        return Err(args);
    };
    Ok(match name {
        "assumptions.assumptions" => {
            let [e, check] = args.bind(["expr", "_check"], 1);
            let check = facts_named(given(check));
            let mut v = assumptions(&sympify_expr(&required(e)));
            v.retain(|p| check.contains(&p.0));
            fact_dict(v.into_iter().map(|(f, b)| (f, Some(b))).collect())
        }
        "assumptions.common_assumptions" => common_assumptions(args),
        "assumptions.failing_assumptions" => {
            let assume = wanted(&mut args);
            let [e] = args.bind(["expr"], 1);
            let e = sympify_expr(&required(e));
            let failed = assume.into_iter().filter_map(|(f, v)| {
                let test = e.is(f);
                let same = match (&v, test) {
                    (Obj::None, None) => true,
                    (Obj::Bool(a), Some(b)) => *a == b,
                    _ => false,
                };
                (!same).then_some((f, test))
            });
            fact_dict(failed.collect())
        }
        "assumptions.check_assumptions" => check_assumptions(args),
        "symbol._symbol" => {
            let matching = args.take("matching_symbol");
            let kw = std::mem::take(&mut args.kw);
            let [name, m] = args.bind(["s", "matching_symbol"], 1);
            let m = given(matching.or(m)).map(|m| sympify_expr(&m));
            expr(symbol(&required(name), m, &kw))
        }
        "symbol.uniquely_named_symbol" => uniquely_named_symbol(args),
        "sympify.kernS" => {
            let [t] = args.bind(["s"], 1);
            match required(t) {
                Obj::Str(t) => kern_s(&t),
                o => super::eval::sympify(&o), // (no parentheses to look at)
            }
        }
        "traversal.bottom_up" => {
            let [rv, f, atoms, nonbasic] = args.bind(["rv", "F", "atoms", "nonbasic"], 2);
            let (atoms, nonbasic) = (flag(atoms, false), flag(nonbasic, false));
            bottom_up(&required(rv), &required(f), atoms, nonbasic)
        }
        "traversal.iterargs" => {
            let [e] = args.bind(["expr"], 1);
            Obj::list(exprs(iterargs(&sympify_expr(&required(e)))))
        }
        "traversal.iterfreeargs" => {
            let [e, first] = args.bind(["expr", "_first"], 1);
            let e = sympify_expr(&required(e));
            Obj::list(exprs(iterfreeargs(&e, flag(first, true))))
        }
        "exprtools._gcd_terms" => {
            let [t, prim, fraction] = args.bind(["terms", "isprimitive", "fraction"], 1);
            let (prim, fraction) = (flag(prim, false), flag(fraction, true));
            let (a, b, c) = match required(t) {
                Obj::Expr(e) => exprtools::_gcd_terms(&e, prim, fraction),
                o @ (Obj::List(_) | Obj::Tuple(_)) => {
                    let v: Vec<Expr> = items(&o, name).iter().map(sympify_expr).collect();
                    exprtools::_gcd_terms_seq(&v, prim, fraction)
                }
                o => not_ported(format!("_gcd_terms of a {}", type_name(&o))),
            };
            Obj::tuple(exprs(vec![a, b, c]))
        }
        "exprtools.decompose_power_rat" => {
            let [e] = args.bind(["expr"], 1);
            let (b, x) = exprtools::decompose_power_rat(&sympify_expr(&required(e)));
            Obj::tuple(exprs(vec![b, x]))
        }
        "evalf.evalf" => {
            let [x, prec, options] = args.bind(["x", "prec", "options"], 3);
            no_options(options);
            let prec = index(&required(prec)).and_then(|p| p.as_i64());
            let prec = prec.unwrap_or_else(|| not_ported("evalf to this precision"));
            let x = sympify_expr(&required(x));
            evalf_result(crate::evalf::evalf_(&x, prec, &mut Default::default()))
        }
        "evalf._evalf_with_bounded_error" => {
            let [x, eps, m, options] = args.bind(["x", "eps", "m", "options"], 1);
            no_options(options);
            let eps = given(eps).map(|e| sympify_expr(&e));
            let m = given(m).map_or(0, |m| {
                let m = index(&m).and_then(|m| m.as_i64());
                m.unwrap_or_else(|| not_ported("an error bound of this size"))
            });
            let x = sympify_expr(&required(x));
            evalf_result(crate::evalf::evalf_with_bounded_error(&x, eps.as_ref(), m))
        }
        "evalf.complex_accuracy" => {
            let [r] = args.bind(["result"], 1);
            match read_evalf_result(&required(r)) {
                crate::evalf::Res::Quad(q) if q.re.is_some() || q.im.is_some() => {
                    Obj::Int(Int::from(crate::evalf::complex_accuracy(&q)))
                }
                _ => Obj::Float(f64::INFINITY),
            }
        }
        _ => return Err(args),
    })
}

// ---------------------------------------------------------------------------
// attributes and methods

/// `e.name`.
pub(super) fn attribute(e: &Expr, name: &str) -> Option<Obj> {
    Some(match name {
        "assumptions0" if e.is_Symbol() => fact_dict(
            assumptions(e)
                .into_iter()
                .map(|(f, b)| (f, Some(b)))
                .collect(),
        ),
        "_sorted_args" if e.is_cls(C::Basic) => Obj::tuple(exprs(e.args().to_vec())),
        "_sorted_args" if e.is_Atom() => raise(
            ErrorKind::AttributeError,
            "Atoms have no args. It might be necessary to make a check for \
             Atoms in the calling code.",
        ),
        "_sorted_args" if e.is_Add() => {
            let mut v = e.args().to_vec();
            crate::compare::sorted_default(&mut v);
            Obj::tuple(exprs(v))
        }
        "numerator" if e.is_Rational() => Obj::Int(e.p()),
        "denominator" if e.is_Rational() => Obj::Int(e.q()),
        "expr_free_symbols" => {
            crate::ctx::warn_deprecated();
            set(expr_free_symbols(e))
        }
        _ => return None,
    })
}

/// `e.expr_free_symbols`.
fn expr_free_symbols(e: &Expr) -> Vec<Expr> {
    if e.is_cls(C::Subs) {
        let mut v = expr_free_symbols(e.arg(0));
        v.retain(|x| !e.arg(1).args().contains(x));
        return v; // (a Tuple has none)
    }
    if e.is_cls(C::Indexed) || e.is_a(Tag::Expr) && e.is_Atom() {
        return vec![e.clone()];
    }
    if !e.is_a(Tag::Expr) {
        return vec![];
    }
    let mut out: Vec<Expr> = Vec::new();
    for x in e.args().iter().flat_map(expr_free_symbols) {
        if !out.contains(&x) {
            out.push(x);
        }
    }
    out
}

/// An `old` or `new` of `subs` that may be a function class.
fn subs_item(o: &Obj, is_old: bool) -> Option<SubsItem> {
    Some(match (function_class(o), o) {
        (Some(c), _) => SubsItem::Class(c),
        (None, Obj::Str(t)) if is_old => crate::basic::sympify_old_str(t).into(),
        (None, Obj::Str(t)) => crate::basic::sympify_new_str(t).into(),
        (None, o) => eval::convert(o)?.into(),
    })
}

/// `e.subs(*args, simultaneous=simultaneous)` when a function class is among
/// the args; `None` when there is none, or an object of another kind.
pub(super) fn subs_with_class(e: &Expr, args: &[Obj], simultaneous: bool) -> Option<Obj> {
    let mut unordered = false;
    let pairs: Vec<(Obj, Obj)> = match args {
        [o, n] => vec![(o.clone(), n.clone())],
        [Obj::Dict(d)] => {
            unordered = true;
            d.borrow().to_vec()
        }
        [Obj::List(_) | Obj::Tuple(_)] => items(&args[0], "subs")
            .iter()
            .map(|p| match p {
                Obj::List(_) | Obj::Tuple(_) => match items(p, "subs").as_slice() {
                    [o, n] => Some((o.clone(), n.clone())),
                    _ => None,
                },
                _ => None,
            })
            .collect::<Option<_>>()?,
        _ => return None,
    };
    let is_class = |o: &Obj| function_class(o).is_some();
    if !pairs.iter().any(|(o, n)| is_class(o) || is_class(n)) {
        return None;
    }
    let pairs = pairs
        .iter()
        .map(|(o, n)| Some((subs_item(o, true)?, subs_item(n, false)?)))
        .collect::<Option<_>>()?;
    Some(match subs_class::subs(e, pairs, unordered, simultaneous) {
        SubsItem::Expr(e) => expr(e),
        SubsItem::Class(FunctionClass::Defined(c)) => super::routes::class_named(c),
        SubsItem::Class(FunctionClass::Undefined(f)) => Obj::UndefFunction(f),
        SubsItem::Class(FunctionClass::Python(p)) => super::pyrun::nodes::class_of_function(&p),
    })
}

/// `cls.name` for a function class: what `FunctionClass` defines for
/// `obj.free_symbols` of a mixed sequence.
pub(super) fn class_attribute(obj: &Obj, name: &str) -> Option<Obj> {
    function_class(obj)?;
    match name {
        "free_symbols" => Some(set(vec![])),
        _ => None,
    }
}

/// `cls.xreplace(rule, **_)`: `rule.get(cls, cls)`.
pub(super) fn class_method(obj: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    if name == "from_real"
        && matches!(obj, Obj::Entry(e) if e.target == "sympy.sets.fancysets.ComplexRegion")
    {
        return super::routes_misc::class_method(C::CartesianComplexRegion, name, args);
    }
    if name == "_handle_finite_sets"
        && matches!(obj, Obj::Entry(e) if e.target == "sympy.sets.sets.Intersection")
    {
        let [v] = args.bind(["args"], 1);
        let v: Vec<Expr> = items(&required(v), name).iter().map(sympify_expr).collect();
        return Ok(crate::sets::handlers::handle_finite_sets(&v).map_or(Obj::None, expr));
    }
    if name != "xreplace" || function_class(obj).is_none() {
        return Err(args);
    }
    args.kw.clear();
    let [rule] = args.bind(["rule"], 1);
    let rule = required(rule);
    let Obj::Dict(d) = &rule else {
        not_ported("xreplace of a class with this rule");
    };
    let found = d
        .borrow()
        .iter()
        .find(|(k, _)| function_class(k) == function_class(obj))
        .map(|(_, v)| v.clone());
    Ok(found.unwrap_or_else(|| obj.clone()))
}

/// Whether [`method`] has a route for `e.name(...)`.
pub(super) fn has_method(e: &Expr, name: &str) -> bool {
    match name {
        "gcd" | "lcm" | "cofactors" => e.is_Number(),
        "floor" | "ceiling" => e.is_cls(C::ComplexInfinity),
        "fromiter" => e.is_cls(C::Tuple),
        "as_poly" => e.is_cls(C::Equality),
        "simplify" => e.is_a(Tag::Set) || e.is_cls(C::Poly),
        "_eval_func" => e.is_cls(C::SetExpr),
        "as_powers_dict" | "as_coefficients_dict" => e.is_a(Tag::Expr),
        "equals" => e.is_a(Tag::Relational),
        _ => false,
    }
}

/// `e.name(*args, **kwargs)`.
pub(super) fn method(e: &Expr, name: &str, mut args: Args) -> Result<Obj, Args> {
    if !has_method(e, name) {
        return Err(args);
    }
    Ok(match name {
        "gcd" | "lcm" | "cofactors" => {
            // (_sympifyit takes no strings)
            if e.is_Rational() && matches!(args.pos.as_slice(), [Obj::Str(_)]) {
                return Ok(dispatch::object("builtins.NotImplemented", false));
            }
            let both_rational = args.pos.len() == 1
                && e.is_Rational()
                && eval::convert(&args.pos[0]).is_some_and(|o| o.is_Rational());
            if both_rational {
                return Err(args);
            }
            // Number.gcd: sympy.polys.polytools.gcd(self, other)
            let [o] = args.bind(["other"], 1);
            let f = dispatch::object(&format!("sympy.polys.polytools.{name}"), false);
            let o = expr(sympify_expr(&required(o)));
            dispatch::call(&f, vec![expr(e.clone()), o], vec![])
        }
        "floor" | "ceiling" => {
            args.bind::<0>([], 0);
            expr(e.clone())
        }
        "fromiter" => {
            let [v] = args.bind(["args"], 1);
            let v = dispatch::iterate(&required(v));
            expr(crate::containers::tuple(
                v.iter().map(sympify_expr).collect(),
            ))
        }
        "simplify" => {
            args.pos.insert(0, expr(e.clone()));
            let f = dispatch::object("sympy.simplify.simplify.simplify", false);
            dispatch::call(&f, args.pos, args.kw)
        }
        "_eval_func" => {
            let [f] = args.bind(["func"], 1);
            let f = sympify_expr(&required(f));
            if !f.is_cls(C::Lambda) && !f.is_cls(C::IdentityFunction) {
                not_ported("SetExpr._eval_func of this function");
            }
            let set = crate::sets::arith::set_function(&f, e.arg(0))
                .unwrap_or_else(|| crate::sets::image_set(&f, vec![e.arg(0).clone()]));
            expr(crate::construct::raw(C::SetExpr, vec![set]))
        }
        "as_powers_dict" => {
            args.bind::<0>([], 0);
            let pairs = e.as_powers_dict();
            let pairs = pairs.into_iter().map(|(b, x)| {
                let x = match x {
                    exprtools::Exponent::Int(i) => Obj::Int(i),
                    exprtools::Exponent::Float(x) => Obj::Float(x),
                    exprtools::Exponent::Expr(x) => expr(x),
                };
                (expr(b), x)
            });
            if e.is_cls(C::NegativeInfinity) {
                dict(pairs.collect())
            } else {
                super::objects::facts::default_dict("int", pairs.collect())
            }
        }
        "as_coefficients_dict" => {
            args.no_more_keywords();
            let syms: Vec<Pattern> = args.pos.iter().map(super::routes::pattern).collect();
            let pairs = as_coefficients_dict(e, &syms).into_iter();
            let pairs = pairs.map(|(k, v)| (expr(k), expr(v)));
            super::objects::facts::default_dict("int", pairs.collect())
        }
        "equals" => {
            let [o, failing] = args.bind(["other", "failing_expression"], 1);
            let o = sympify_expr(&required(o));
            if !flag(failing, false) {
                return Err(Args::new(vec![expr(o)], vec![]));
            }
            relational_equals(e, &o)
        }
        "as_poly" => {
            let d = crate::ops::sub(e.arg(0), e.arg(1));
            super::calls::call_method(&expr(d), name, args)
        }
        _ => return Err(args),
    })
}

/// `e.as_coefficients_dict(*syms)`.
fn as_coefficients_dict(e: &Expr, syms: &[Pattern]) -> crate::py::PyDict<Expr, Expr> {
    let terms = |e: &Expr| match e.is_Add() {
        true => e.args().to_vec(),
        false => vec![e.clone()],
    };
    let mut d: crate::py::PyDict<Expr, Vec<Expr>> = crate::py::PyDict::new();
    let mut independent = s::zero();
    if syms.is_empty() {
        for a in terms(e) {
            let (c, m) = a.as_coeff_Mul(false);
            d.setdefault_with(m, Vec::new).push(c);
        }
    } else {
        let (ind, dep) = e.as_independent(syms, Some(true));
        independent = ind;
        for i in terms(&dep) {
            if i.is_Mul() {
                let (c, x) = i.as_coeff_mul_deps(syms);
                let k = match c.is_cls(C::One) {
                    true => i,
                    false => crate::mul::new_rawargs(&i, x),
                };
                d.setdefault_with(k, Vec::new).push(c);
            } else if i.truthy() {
                d.setdefault_with(i, Vec::new).push(s::one());
            }
        }
    }
    let mut out = crate::py::PyDict::new();
    for (k, mut v) in d {
        let v = match v.len() {
            1 => v.remove(0),
            _ => crate::add::add(v),
        };
        out.insert(k, v);
    }
    if !independent.is_cls(C::Zero) {
        out.insert(s::one(), independent);
    }
    out
}

/// `e.equals(other, failing_expression=True)` for a Relational `e`.
fn relational_equals(e: &Expr, other: &Expr) -> Obj {
    if !other.is_a(Tag::Relational) {
        return Obj::None;
    }
    if other == e || *other == crate::relational::reversed(e) {
        return Obj::Bool(true);
    }
    let side = |a: &Expr, b: &Expr| {
        use crate::simplify::constant::{Equality, equals_or_expression};
        if !a.is_a(Tag::Expr) {
            not_ported("equals of a side that is no Expr, with failing_expression");
        }
        match equals_or_expression(a, b) {
            Equality::Known(v) => super::routes_gaps::fuzzy(v),
            Equality::Failing(e) => expr(e),
        }
    };
    let is = |o: &Obj, v: bool| matches!(o, Obj::Bool(b) if *b == v);
    let eq_ne = |e: &Expr| matches!(e.cls(), C::Equality | C::Unequality);
    let (a, mut b) = (e, other.clone());
    if eq_ne(a) || eq_ne(&b) {
        if a.cls() != b.cls() {
            return Obj::Bool(false);
        }
        let left = side(a.arg(0), b.arg(0));
        let right = side(a.arg(1), b.arg(1));
        if is(&left, true) {
            return right;
        }
        if is(&right, true) {
            return left;
        }
        let r = crate::relational::reversed(&b);
        let lr = side(a.arg(0), r.arg(0));
        let rl = side(a.arg(1), r.arg(1));
        if is(&lr, true) {
            return rl;
        }
        if is(&rl, true) {
            return lr;
        }
        // (`i not in (True, False)`: 1 and 0 are in it)
        let undecided = |o: &Obj| {
            !matches!(o, Obj::Bool(_))
                && !matches!(o, Obj::Expr(e) if e.is_cls(C::One) || e.is_cls(C::Zero))
        };
        let sides = [left, right, lr, rl];
        if sides.iter().all(|o| is(o, false)) {
            return Obj::Bool(false);
        }
        return sides.into_iter().find(undecided).unwrap_or(Obj::None);
    }
    if a.cls() != b.cls() {
        b = crate::relational::reversed(&b);
    }
    if a.cls() != b.cls() {
        return Obj::Bool(false);
    }
    let left = side(a.arg(0), b.arg(0));
    if is(&left, false) {
        return left;
    }
    let right = side(a.arg(1), b.arg(1));
    if is(&right, false) {
        return right;
    }
    if is(&left, true) { right } else { left }
}

/// `isqrt(n)` for a SymPy number: `int(n)` is taken first.
pub(super) fn isqrt(n: &Obj) -> Obj {
    let n = match n {
        Obj::Int(n) => n.clone(),
        Obj::Expr(e) if e.is_Rational() => {
            if e.is_negative() == Some(true) {
                raise(ErrorKind::ValueError, "n must be nonnegative");
            }
            e.p().floor_div(&e.q()).expect("a denominator")
        }
        Obj::Str(_) => raise(
            ErrorKind::TypeError,
            "'<' not supported between instances of 'str' and 'int'",
        ),
        _ => not_ported("isqrt of this object"),
    };
    n.isqrt().map_or_else(
        || raise(ErrorKind::ValueError, "n must be nonnegative"),
        Obj::Int,
    )
}

/// `AppliedUndef(*args)`, the class itself: an application of a function
/// that has no name.
fn applied_undef(target: &str, args: Args) -> Result<Obj, Args> {
    if target != "sympy.core.function.AppliedUndef" || !args.kw.is_empty() {
        return Err(args);
    }
    let v: Vec<Obj> = args.pos.iter().map(super::eval::sympify).collect();
    if v.iter().any(|a| matches!(a, Obj::UndefFunction(_))) {
        type_error("Invalid argument: expecting an expression, not UndefinedFunction");
    }
    if v.iter().any(|a| matches!(a, Obj::List(_))) {
        raise(
            ErrorKind::AttributeError,
            "'list' object has no attribute 'is_commutative'",
        );
    }
    let v: Vec<Expr> = v.iter().map(sympify_expr).collect();
    if v.iter().any(|a| a.has_cls(C::Float)) {
        not_ported("AppliedUndef of a Float");
    }
    let class = C::AppliedUndef;
    Ok(Obj::Expr(crate::construct::raw(class, v)))
}

/// `==` of two `Hyper_Function` or `G_Function`: their own
/// `_hashable_content` adds nothing that the args do not say.
fn equal(a: &Obj, b: &Obj) -> Option<bool> {
    let (Obj::Expr(a), Obj::Expr(b)) = (a, b) else {
        return None;
    };
    let known = |e: &Expr| matches!(e.cls(), C::HyperFunction | C::GFunction);
    (known(a) && known(b)).then(|| a == b)
}

pub(super) const AREA: super::areas::Area = super::areas::Area {
    eq: equal,
    call: applied_undef,
    ..super::areas::Area::NONE
};
