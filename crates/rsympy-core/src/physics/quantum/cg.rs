//! `sympy.physics.quantum.cg`: Clebsch-Gordan coefficients and Wigner's
//! 3j, 6j and 9j symbols, kept unevaluated until `doit`.

use crate::basic::{SubsArgs, subs};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::piecewise::piecewise;
use crate::functions::{self, Hints};
use crate::generated::ClassId as C;
use crate::matching::Repl;
use crate::numbers::s;
use crate::ops;
use crate::parsing::areas::Area;
use crate::parsing::dispatch;
use crate::parsing::eval::{Args, sympify_expr, type_error};
use crate::parsing::pyobj::Obj;
use crate::relational;
use crate::symbol::{symbol, wild};

const MODULE: &str = "sympy.physics.quantum.cg.";

pub(crate) static AREA: Area = Area {
    call,
    method,
    attribute,
    latex,
    ..Area::NONE
};

/// `CG(j1, m1, j2, m2, j3, m3)`.
pub(crate) fn cg(args: [&Expr; 6]) -> Expr {
    crate::construct::raw(C::CG, args.into_iter().cloned().collect())
}

fn is_symbol_class(e: &Expr) -> bool {
    matches!(e.cls(), C::CGWigner3j | C::CG | C::Wigner6j | C::Wigner9j)
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix(MODULE) else {
        return Err(args);
    };
    fn new<const K: usize>(cls: C, args: &mut Args, names: [&str; K]) -> Obj {
        let args = args.bind(names, K);
        let args = args.map(|a| sympify_expr(&a.expect("required"))).to_vec();
        Obj::Expr(crate::construct::raw(cls, args))
    }
    const W3: [&str; 6] = ["j1", "m1", "j2", "m2", "j3", "m3"];
    const W6: [&str; 6] = ["j1", "j2", "j12", "j3", "j", "j23"];
    Ok(match name {
        "Wigner3j" => new(C::CGWigner3j, &mut args, W3),
        "CG" => new(C::CG, &mut args, W3),
        "Wigner6j" => new(C::Wigner6j, &mut args, W6),
        "Wigner9j" => new(C::Wigner9j, &mut args, names::<9>(C::Wigner9j)),
        "cg_simp" => {
            let [e] = args.bind(["e"], 1).map(|a| a.expect("required"));
            match &e {
                Obj::Expr(e) => Obj::Expr(cg_simp(e)),
                _ => e,
            }
        }
        _ => return Err(args),
    })
}

/// The names of the args, which are properties.
fn names<const K: usize>(cls: C) -> [&'static str; K] {
    let all: &[&'static str] = match cls {
        C::CGWigner3j | C::CG => &["j1", "m1", "j2", "m2", "j3", "m3"],
        C::Wigner6j => &["j1", "j2", "j12", "j3", "j", "j23"],
        _ => &["j1", "j2", "j12", "j3", "j4", "j34", "j13", "j24", "j"],
    };
    all.try_into().expect("as many names as args")
}

fn attribute(obj: &Obj, name: &str) -> Option<Obj> {
    let e = obj.as_expr().filter(|e| is_symbol_class(e))?;
    if name == "is_symbolic" {
        return Some(Obj::Bool(is_symbolic(e)));
    }
    let i = match e.cls() {
        C::Wigner9j => names::<9>(e.cls()).iter().position(|n| *n == name),
        _ => names::<6>(e.cls()).iter().position(|n| *n == name),
    };
    Some(Obj::Expr(e.arg(i?).clone()))
}

fn method(obj: &Obj, name: &str, args: Args) -> Result<Obj, Args> {
    match obj {
        Obj::Expr(e) if name == "doit" && is_symbol_class(e) => Ok(Obj::Expr(doit(e))),
        _ => Err(args),
    }
}

fn is_symbolic(e: &Expr) -> bool {
    !e.args().iter().all(Expr::is_number)
}

/// `doit()` of the four classes.
pub(crate) fn doit(e: &Expr) -> Expr {
    if is_symbolic(e) {
        raise(
            ErrorKind::ValueError,
            "Coefficients must be numerical".to_string(),
        );
    }
    // the 3j functions take the three j first
    let (function, order): (&str, &[usize]) = match e.cls() {
        C::CGWigner3j => ("wigner_3j", &[0, 2, 4, 1, 3, 5]),
        C::CG => ("clebsch_gordan", &[0, 2, 4, 1, 3, 5]),
        C::Wigner6j => ("wigner_6j", &[0, 1, 2, 3, 4, 5]),
        _ => ("wigner_9j", &[0, 1, 2, 3, 4, 5, 6, 7, 8]),
    };
    let f = dispatch::object(&format!("sympy.physics.wigner.{function}"), false);
    let args = order.iter().map(|i| Obj::Expr(e.arg(*i).clone())).collect();
    sympify_expr(&dispatch::call(&f, args, vec![]))
}

/// `_latex(printer)`.
fn latex(p: &crate::printing::latex::LatexPrinter, e: &Expr, exp: Option<&str>) -> Option<String> {
    if !is_symbol_class(e) {
        return None;
    }
    if exp.is_some() {
        not_ported(format!("{}._latex with exp", e.class_name()));
    }
    let l: Vec<String> = e.args().iter().map(|a| p.print(a)).collect();
    Some(match e.cls() {
        C::CG => format!(
            "C^{{{},{}}}_{{{},{},{},{}}}",
            l[4], l[5], l[0], l[1], l[2], l[3]
        ),
        C::CGWigner3j => format!(
            r"\left(\begin{{array}}{{ccc}} {} & {} & {} \\ {} & {} & {} \end{{array}}\right)",
            l[0], l[2], l[4], l[1], l[3], l[5]
        ),
        C::Wigner6j => format!(
            r"\left\{{\begin{{array}}{{ccc}} {} & {} & {} \\ {} & {} & {} \end{{array}}\right\}}",
            l[0], l[1], l[2], l[3], l[4], l[5]
        ),
        _ => format!(
            r"\left\{{\begin{{array}}{{ccc}} {} & {} & {} \\ {} & {} & {} \\ {} & {} & {} \end{{array}}\right\}}",
            l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7], l[8]
        ),
    })
}

// ---------------------------------------------------------------------------
// cg_simp

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn delta(a: &Expr, b: &Expr) -> Expr {
    functions::call(C::KroneckerDelta, vec![a.clone(), b.clone()])
}

fn sqrt(e: &Expr) -> Expr {
    functions::misc::sqrt(e, None)
}

fn add(v: &[&Expr]) -> Expr {
    v[1..].iter().fold(v[0].clone(), |a, b| ops::add(&a, b))
}

/// `2*a + 1`.
fn multiplicity(a: &Expr) -> Expr {
    ops::add(&ops::mul(&int(2), a), &s::one())
}

/// `e.subs(match)`, the replacements a `dict`.
fn subs_dict(e: &Expr, m: &Repl) -> Expr {
    let pairs = m.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    subs(e, SubsArgs::Unordered(pairs), false)
}

fn subs_list(e: &Expr, m: &[(Expr, Expr)]) -> Expr {
    subs(e, SubsArgs::Sequence(m.to_vec()), false)
}

/// `cg_simp(e)`.
pub(crate) fn cg_simp(e: &Expr) -> Expr {
    match e.cls() {
        C::Add => cg_simp_add(e),
        C::Sum => cg_simp_sum(e),
        C::Mul => crate::mul::mul(e.args().iter().map(cg_simp).collect()),
        C::Pow => crate::power::pow(&cg_simp(e.arg(0)), e.arg(1)),
        _ => e.clone(),
    }
}

/// `_cg_simp_add(e)`.
fn cg_simp_add(e: &Expr) -> Expr {
    let mut cg_part: Vec<Expr> = vec![];
    let mut other_part: Vec<Expr> = vec![];
    let e = e.expand(true, &Hints::default());
    for arg in e.args() {
        if !arg.has_cls(C::CG) {
            other_part.push(arg.clone());
            continue;
        }
        match arg.cls() {
            C::Sum => other_part.push(cg_simp_sum(arg)),
            C::Mul => {
                let mut terms = s::one();
                for term in arg.args() {
                    let term = match term.cls() {
                        C::Sum => cg_simp_sum(term),
                        _ => term.clone(),
                    };
                    terms = ops::mul(&terms, &term);
                }
                if terms.has_cls(C::CG) {
                    cg_part.push(terms);
                } else {
                    other_part.push(terms);
                }
            }
            _ => cg_part.push(arg.clone()),
        }
    }
    for check in [
        check_varsh_871_1,
        check_varsh_871_2,
        check_varsh_872_9 as fn(&mut Vec<Expr>) -> Expr,
    ] {
        let other = check(&mut cg_part);
        other_part.push(other);
    }
    ops::add(&crate::add::add(cg_part), &crate::add::add(other_part))
}

fn wilds<const K: usize>(names: [&str; K]) -> [Expr; K] {
    names.map(|n| wild(n, &[]))
}

/// `_check_varsh_871_1(term_list)`:
/// `Sum(CG(a,alpha,b,0,a,alpha), (alpha, -a, a)) == KroneckerDelta(b,0)`.
fn check_varsh_871_1(term_list: &mut Vec<Expr>) -> Expr {
    let [a, alpha, b, lt] = wilds(["a", "alpha", "b", "lt"]);
    let zero = s::zero();
    check_cg_simp(
        &Rule {
            expr: ops::mul(&lt, &cg([&a, &alpha, &b, &zero, &a, &alpha])),
            simp: ops::mul(&multiplicity(&a), &delta(&b, &zero)),
            sign: ops::div(&lt, &ops::abs(&lt)),
            lt: &lt,
            variables: 4,
            dep_variables: &[&a, &b],
            build_index: multiplicity(&a),
            index: ops::add(&a, &alpha),
        },
        term_list,
    )
}

/// `_check_varsh_871_2(term_list)`:
/// `Sum((-1)**(a-alpha)*CG(a,alpha,a,-alpha,c,0),(alpha,-a,a))`.
fn check_varsh_871_2(term_list: &mut Vec<Expr>) -> Expr {
    let [a, alpha, c, lt] = wilds(["a", "alpha", "c", "lt"]);
    let zero = s::zero();
    let sign = ops::pow(&int(-1), &ops::sub(&a, &alpha));
    check_cg_simp(
        &Rule {
            expr: ops::mul(&lt, &cg([&a, &alpha, &a, &ops::neg(&alpha), &c, &zero])),
            simp: ops::mul(&sqrt(&multiplicity(&a)), &delta(&c, &zero)),
            sign: ops::div(&ops::mul(&sign, &lt), &ops::abs(&lt)),
            lt: &lt,
            variables: 4,
            dep_variables: &[&a, &c],
            build_index: multiplicity(&a),
            index: ops::add(&a, &alpha),
        },
        term_list,
    )
}

/// `_check_varsh_872_9(term_list)`: `Sum(CG(a,alpha,b,beta,c,gamma)*
/// CG(a,alpha',b,beta',c,gamma), (gamma, -c, c), (c, abs(a-b), a+b))`.
fn check_varsh_872_9(term_list: &mut Vec<Expr>) -> Expr {
    let [a, alpha, alphap, b, beta, betap, c, gamma, lt] = wilds([
        "a", "alpha", "alphap", "b", "beta", "betap", "c", "gamma", "lt",
    ]);
    let one = s::one();
    let cg1 = cg([&a, &alpha, &b, &beta, &c, &gamma]);
    let square = ops::mul(&lt, &ops::pow(&cg1, &int(2)));
    let product = ops::mul(&cg1, &cg([&a, &alphap, &b, &betap, &c, &gamma]));
    let sign = ops::div(&lt, &ops::abs(&lt));

    // For numerical alpha, beta
    let numerical = || {
        let x = ops::abs(&ops::sub(&a, &b));
        let y = ops::abs(&ops::add(&alpha, &beta));
        let largest = piecewise(vec![
            (x.clone(), relational::gt(&x, &y)),
            (s::zero(), relational::equality(&x, &y)),
            (y.clone(), relational::gt(&y, &x)),
        ]);
        (
            ops::sub(&add(&[&a, &b, &one]), &largest),
            ops::sub(&ops::add(&a, &b), &c),
        )
    };
    // For symbolic alpha, beta
    let symbolic = || {
        let x = ops::abs(&ops::sub(&a, &b));
        let y = ops::add(&a, &b);
        let index = ops::mul(&ops::sub(&c, &x), &ops::add(&x, &c));
        (
            ops::mul(
                &ops::sub(&ops::add(&y, &one), &x),
                &ops::add(&ops::add(&x, &y), &one),
            ),
            add(&[&index, &c, &gamma]),
        )
    };
    let mut run = |same: bool, (build_index, index): (Expr, Expr)| {
        let rule = if same {
            // Case alpha==alphap, beta==betap
            Rule {
                expr: square.clone(),
                simp: one.clone(),
                sign: sign.clone(),
                lt: &lt,
                variables: 7,
                dep_variables: &[&a, &alpha, &b, &beta],
                build_index,
                index,
            }
        } else {
            // Case alpha!=alphap or beta!=betap
            Rule {
                expr: product.clone(),
                simp: ops::mul(&delta(&alpha, &alphap), &delta(&beta, &betap)),
                sign: one.clone(),
                lt: &one,
                variables: 8,
                dep_variables: &[&a, &alpha, &alphap, &b, &beta, &betap],
                build_index,
                index,
            }
        };
        check_cg_simp(&rule, term_list)
    };
    let other1 = run(true, numerical());
    let other2 = run(true, symbolic());
    let _other3 = run(false, numerical()); // SymPy forgets this one
    let other4 = run(false, symbolic());
    add(&[&other1, &other2, &other4])
}

/// What `_check_cg_simp` is given besides the terms.
struct Rule<'a> {
    expr: Expr,
    simp: Expr,
    sign: Expr,
    lt: &'a Expr,
    /// `len(variables)`.
    variables: usize,
    dep_variables: &'a [&'a Expr],
    build_index: Expr,
    index: Expr,
}

/// A number used as a list's length or index.
fn index(e: &Expr) -> i64 {
    match e.as_int() {
        Some(i) => i
            .as_i64()
            .unwrap_or_else(|| raise(ErrorKind::OverflowError, "cannot fit into an index")),
        None => type_error(format!(
            "'{}' object cannot be interpreted as an integer",
            e.class_name()
        )),
    }
}

/// `_check_cg_simp(...)`: changes `term_list` and returns the terms made.
fn check_cg_simp(r: &Rule<'_>, term_list: &mut Vec<Expr>) -> Expr {
    let mut other_part = s::zero();
    let mut i = 0;
    while i < term_list.len() {
        let Some(sub_1) = check_cg(&term_list[i], &r.expr, r.variables, None) else {
            i += 1;
            continue;
        };
        let size = subs_dict(&r.build_index, &sub_1);
        if !size.is_number() {
            i += 1;
            continue;
        }
        let sub_dep: Vec<(Expr, Expr)> = r
            .dep_variables
            .iter()
            .map(|x| ((*x).clone(), sub_1.get(*x).expect("all matched").clone()))
            .collect();
        let size = index(&size).max(0);
        let mut cg_index: Vec<Option<(usize, Expr, Expr, Expr)>> = vec![None; size as usize];
        for (j, term) in term_list.iter().enumerate().skip(i) {
            let sign = (subs_dict(&r.sign, &sub_1), subs_list(&r.sign, &sub_dep));
            let Some(sub_2) = check_cg(
                term,
                &subs_list(&r.expr, &sub_dep),
                r.variables - r.dep_variables.len(),
                Some(sign),
            ) else {
                continue;
            };
            let at = subs_dict(&subs_list(&r.index, &sub_dep), &sub_2);
            if !at.is_number() {
                continue;
            }
            let bare = subs(
                &r.expr,
                SubsArgs::Pair(r.lt.clone(), s::one()),
                false,
            );
            let entry = (
                j,
                subs_dict(&subs_list(&bare, &sub_dep), &sub_2),
                subs_dict(r.lt, &sub_2),
                subs_dict(&subs_list(&r.sign, &sub_dep), &sub_2),
            );
            let at = index(&at);
            let at = if at < 0 { at + size } else { at };
            if !(0..size).contains(&at) {
                raise(
                    ErrorKind::IndexError,
                    "list assignment index out of range".to_string(),
                );
            }
            cg_index[at as usize] = Some(entry);
        }
        let Some(cg_index) = cg_index.into_iter().collect::<Option<Vec<_>>>() else {
            i += 1;
            continue;
        };
        let min_lt = py_min(cg_index.iter().map(|t| ops::abs(&t.2)).collect());
        let mut indices: Vec<usize> = cg_index.iter().map(|t| t.0).collect();
        indices.sort_unstable();
        for j in indices.into_iter().rev() {
            term_list.remove(j);
        }
        for (_, cg, lt, sign) in &cg_index {
            if relational::gt(&ops::abs(lt), &min_lt).truthy() {
                term_list.push(ops::mul(&ops::sub(lt, &ops::mul(&min_lt, sign)), cg));
            }
        }
        let simp = subs_dict(&ops::mul(&r.sign, &r.simp), &sub_1);
        other_part = ops::add(&other_part, &ops::mul(&min_lt, &simp));
    }
    other_part
}

/// `min(*v)`. Of one value, that is `min(value)`: the least item *of* it,
/// which an expression does not have.
fn py_min(v: Vec<Expr>) -> Expr {
    match v.len() {
        0 => type_error("min expected at least 1 argument, got 0"),
        1 => type_error(format!("'{}' object is not iterable", v[0].class_name())),
        _ => v
            .into_iter()
            .reduce(|m, x| {
                if relational::lt(&x, &m).truthy() {
                    x
                } else {
                    m
                }
            })
            .expect("not empty"),
    }
}

/// `_check_cg(cg_term, expr, length, sign)`.
fn check_cg(term: &Expr, expr: &Expr, length: usize, sign: Option<(Expr, Expr)>) -> Option<Repl> {
    let matches = term.match_(expr)?;
    if let Some((a, b)) = sign
        && a != subs_dict(&b, &matches)
    {
        return None;
    }
    (matches.len() == length).then_some(matches)
}

/// `_cg_simp_sum(e)`.
fn cg_simp_sum(e: &Expr) -> Expr {
    let e = check_varsh_sum_871_1(e);
    let e = check_varsh_sum_871_2(&e);
    check_varsh_sum_872_4(&e)
}

/// `Sum(f, (x, -a, a), ...)`.
fn symmetric_sum(f: &Expr, limits: &[(&Expr, &Expr)]) -> Expr {
    let limits: Vec<crate::concrete::Limit> = limits
        .iter()
        .map(|(x, a)| {
            crate::concrete::Limit::Seq(vec![
                Some((*x).clone()),
                Some(ops::neg(a)),
                Some((*a).clone()),
            ])
        })
        .collect();
    crate::concrete::sum(f, &limits)
}

/// `_check_varsh_sum_871_1(e)`.
fn check_varsh_sum_871_1(e: &Expr) -> Expr {
    let [a, b] = wilds(["a", "b"]);
    let (alpha, zero) = (symbol("alpha"), s::zero());
    let f = cg([&a, &alpha, &b, &zero, &a, &alpha]);
    match e.match_(&symmetric_sum(&f, &[(&alpha, &a)])) {
        Some(m) if m.len() == 2 => {
            subs_dict(&ops::mul(&multiplicity(&a), &delta(&b, &zero)), &m)
        }
        _ => e.clone(),
    }
}

/// `_check_varsh_sum_871_2(e)`.
fn check_varsh_sum_871_2(e: &Expr) -> Expr {
    let [a, c] = wilds(["a", "c"]);
    let (alpha, zero) = (symbol("alpha"), s::zero());
    let f = ops::mul(
        &ops::pow(&int(-1), &ops::sub(&a, &alpha)),
        &cg([&a, &alpha, &a, &ops::neg(&alpha), &c, &zero]),
    );
    match e.match_(&symmetric_sum(&f, &[(&alpha, &a)])) {
        Some(m) if m.len() == 2 => subs_dict(
            &ops::mul(&sqrt(&multiplicity(&a)), &delta(&c, &zero)),
            &m,
        ),
        _ => e.clone(),
    }
}

/// `_check_varsh_sum_872_4(e)`.
fn check_varsh_sum_872_4(e: &Expr) -> Expr {
    let (alpha, beta) = (symbol("alpha"), symbol("beta"));
    let [a, b, c, cp, gamma, gammap] = wilds(["a", "b", "c", "cp", "gamma", "gammap"]);
    let cg1 = cg([&a, &alpha, &b, &beta, &c, &gamma]);
    let cg2 = cg([&a, &alpha, &b, &beta, &cp, &gammap]);
    let limits = [(&alpha, &a), (&beta, &b)];
    if let Some(m) = e.match_(&symmetric_sum(&ops::mul(&cg1, &cg2), &limits))
        && m.len() == 6
    {
        return subs_dict(&ops::mul(&delta(&c, &cp), &delta(&gamma, &gammap)), &m);
    }
    match e.match_(&symmetric_sum(&ops::pow(&cg1, &int(2)), &limits)) {
        Some(m) if m.len() == 4 => s::one(),
        _ => e.clone(),
    }
}
