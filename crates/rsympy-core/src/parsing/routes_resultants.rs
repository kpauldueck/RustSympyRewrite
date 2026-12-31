//! `sympy.polys.multivariate_resultants`: the resultants of Dixon and of
//! Macaulay, as objects with the attributes SymPy's have; and
//! `sympy.polys.monomials.itermonomials`, which they need.
//!
//! Both classes are thin layers over matrices, `Poly` and expressions, so
//! the port calls those the way SymPy does.

use rsympy_num::HashSet;
use rsympy_num::InOrder;
use std::cell::RefCell;
use std::rc::Rc;

use super::areas::Area;
use super::ast::Kind;
use super::dispatch::{attribute, iterate, method, object, subscript};
use super::eval::{self, Args, binop, py_eq, sympify_expr, type_name};
use super::instance::Instance;
use super::pyobj::Obj;
use super::routes::given;
use super::routes_domains::items;
use super::routes_poly::int;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::mul::mul;
use crate::numbers::s;
use crate::ops;

const DIXON: &str = "sympy.polys.multivariate_resultants.DixonResultant";
const MACAULAY: &str = "sympy.polys.multivariate_resultants.MacaulayResultant";

/// Whether objects of this class are modelled here.
pub(super) fn known(path: &str) -> bool {
    path == DIXON || path == MACAULAY
}

// ---------------------------------------------------------------------------
// Python, in short

fn call(target: &str, args: Vec<Obj>) -> Obj {
    eval::call(&object(target, false), args, vec![])
}

fn call_global(name: &str, args: Vec<Obj>) -> Obj {
    eval::call_global(name, args, vec![])
}

fn seq(o: &Obj) -> Vec<Obj> {
    items(o).unwrap_or_else(|| not_ported(format!("a {} for a sequence", type_name(o))))
}

/// `self.name`, a sequence.
fn held(r: &Instance, name: &str) -> Vec<Obj> {
    seq(&r.get(name))
}

/// `v[i]`.
fn at(v: &[Obj], i: usize) -> &Obj {
    v.get(i)
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// `Mul(*v)`.
fn product(v: Vec<Obj>) -> Obj {
    call_global("Mul", v)
}

fn is_zero(o: &Obj) -> bool {
    py_eq(o, &int(0))
}

/// `Poly(f, *variables)`.
fn poly(f: Obj, variables: &[Obj]) -> Obj {
    let args = std::iter::once(f).chain(variables.iter().cloned());
    call_global("Poly", args.collect())
}

/// `Matrix(rows)`.
fn matrix(rows: Vec<Vec<Obj>>) -> Obj {
    let rows = rows.into_iter().map(Obj::list).collect();
    call_global("Matrix", vec![Obj::list(rows)])
}

/// `:`.
fn all() -> Obj {
    Obj::Slice(Rc::new((Obj::None, Obj::None, Obj::None)))
}

/// `matrix[rows, cols]`.
fn part(m: &Obj, rows: Obj, cols: Obj) -> Obj {
    subscript(m, &Obj::tuple(vec![rows, cols]))
}

fn places(v: impl Iterator<Item = usize>) -> Obj {
    Obj::list(v.map(|i| int(i as i64)).collect())
}

/// `matrix.shape`.
fn shape(m: &Obj) -> (usize, usize) {
    if !super::matobj::is_matrix(m) {
        not_ported(format!("a {} for a matrix", type_name(m)));
    }
    let size = |name| match attribute(m, name) {
        Obj::Int(n) => usize::try_from(n.as_i64().expect("a size")).expect("a size"),
        _ => not_ported("a matrix whose shape is no pair of ints"),
    };
    (size("rows"), size("cols"))
}

/// `matrix.row(i)` or `matrix.col(j)`, its entries.
fn line(m: &Obj, which: &str, i: usize) -> Obj {
    method(m, which, vec![int(i as i64)], vec![])
}

/// All ways to pick `n` of `v` with repetition, as `itertools` lists them.
fn combinations_with_replacement(v: usize, n: usize, f: &mut dyn FnMut(&[usize])) {
    let mut pick = vec![0; n];
    if v == 0 && n > 0 {
        return;
    }
    loop {
        f(&pick);
        let Some(i) = pick.iter().rposition(|&p| p + 1 < v) else {
            return;
        };
        let next = pick[i] + 1;
        pick[i..].fill(next);
    }
}

/// `sorted(monomials, reverse=True, key=monomial_key('lex', variables))`.
fn sorted_lex(monomials: Vec<Obj>, variables: &[Obj]) -> Vec<Obj> {
    let key = |m: &Obj| -> Vec<i64> {
        let p = method(m, "as_poly", variables.to_vec(), vec![]);
        if matches!(p, Obj::None) {
            raise(
                ErrorKind::AttributeError,
                "'NoneType' object has no attribute 'degree_list'",
            );
        }
        let degree = |d: &Obj| match d {
            Obj::Int(d) => d.as_i64().expect("a degree"),
            _ => not_ported("the degree of zero"),
        };
        let degrees = method(&p, "degree_list", vec![], vec![]);
        seq(&degrees).iter().map(degree).collect()
    };
    let mut v: Vec<_> = monomials.into_iter().map(|m| (key(&m), m)).collect();
    // (a sort that is reversed keeps the order of equal ones too)
    v.in_order_by(|a, b| b.0.cmp(&a.0));
    v.into_iter().map(|(_, m)| m).collect()
}

// ---------------------------------------------------------------------------
// itermonomials

/// A Python int, or an `Integer`.
fn degree(o: &Obj) -> i64 {
    match o {
        Obj::Int(n) => n.as_i64(),
        Obj::Expr(e) if e.is_Integer() => e.p().as_i64(),
        _ => None,
    }
    .unwrap_or_else(|| not_ported("itermonomials with this degree"))
}

fn bad(msg: &str) -> ! {
    raise(ErrorKind::ValueError, msg)
}

/// All `x**i * y**j * ...` with degrees in the given ranges, one after the
/// other.
fn within(variables: &[Expr], max: &[i64], min: Option<&Obj>) -> Box<dyn Iterator<Item = Expr>> {
    let n = variables.len();
    if max.len() != n {
        bad("Argument sizes do not match");
    }
    let min = match min {
        None => vec![0; n],
        Some(o) => {
            let Some(v) = items(o) else {
                bad("min_degrees is not a list")
            };
            if v.len() != n {
                bad("Argument sizes do not match");
            }
            v.iter().map(degree).collect()
        }
    };
    if min.iter().any(|d| *d < 0) {
        bad("min_degrees cannot contain negative numbers");
    }
    if min.iter().zip(max).any(|(a, b)| a > b) {
        bad("min_degrees[i] must be <= max_degrees[i] for all i");
    }
    let powers: Vec<Vec<Expr>> = variables
        .iter()
        .zip(min.iter().zip(max))
        .map(|(x, (a, b))| (*a..=*b).map(|i| ops::pow(x, &Expr::integer(i))).collect())
        .collect();
    let mut next = Some(vec![0; n]);
    Box::new(std::iter::from_fn(move || {
        let here = next.take()?;
        let item = here.iter().zip(&powers).map(|(i, v)| v[*i].clone());
        let item = mul(item.collect());
        if let Some(i) = (0..n).rev().find(|&i| here[i] + 1 < powers[i].len()) {
            let mut later = here;
            later[i] += 1;
            later[i + 1..].fill(0);
            next = Some(later);
        }
        Some(item)
    }))
}

/// All monomials with a total degree in the range. (SymPy iterates over a
/// set, in any order; here it is the one that [`within`] has.)
fn up_to(variables: &[Expr], max: i64, min: Option<&Obj>) -> Vec<Expr> {
    if max < 0 {
        bad("max_degrees cannot be negative");
    }
    let min = min.map_or(0, degree);
    if min < 0 {
        bad("min_degrees cannot be negative");
    }
    if min > max {
        return vec![];
    }
    if variables.is_empty() || max == 0 {
        return vec![s::one()];
    }
    let mut v = variables.to_vec();
    v.push(s::one());
    let n = usize::try_from(max).expect("not negative");
    let ones = usize::try_from(max - min).expect("min <= max");
    let mut seen = HashSet::default();
    let mut found = vec![];
    let mut add = |pick: &[usize]| {
        let item: Vec<Expr> = pick.iter().map(|&i| v[i].clone()).collect();
        if item.iter().filter(|e| **e == s::one()).count() <= ones {
            let item = mul(item);
            if seen.insert(item.clone()) {
                found.push(item);
            }
        }
    };
    if v.iter().all(|x| x.is_commutative() == Some(true)) {
        combinations_with_replacement(v.len(), n, &mut add);
    } else {
        let mut pick = vec![0; n];
        loop {
            add(&pick);
            let Some(i) = pick.iter().rposition(|&p| p + 1 < v.len()) else {
                break;
            };
            pick[i] += 1;
            pick[i + 1..].fill(0);
        }
    }
    found.into_iter().rev().collect()
}

/// `itermonomials(variables, max_degrees, min_degrees)`, a generator: also
/// its errors come with the first item.
fn itermonomials(variables: Obj, max: Obj, min: Option<Obj>) -> Obj {
    let mut found: Option<Box<dyn Iterator<Item = Expr>>> = None;
    Obj::iter(std::iter::from_fn(move || {
        let found = found.get_or_insert_with(|| {
            let variables: Vec<Expr> = seq(&variables).iter().map(sympify_expr).collect();
            match items(&max) {
                Some(v) => {
                    let v: Vec<i64> = v.iter().map(degree).collect();
                    within(&variables, &v, min.as_ref())
                }
                None => Box::new(up_to(&variables, degree(&max), min.as_ref()).into_iter()),
            }
        });
        found.next().map(Obj::Expr)
    }))
}

// ---------------------------------------------------------------------------
// DixonResultant

fn dixon(polynomials: Obj, variables: Obj) -> Obj {
    let (f, x) = (seq(&polynomials), seq(&variables));
    let a = call_global("IndexedBase", vec![Obj::str("alpha")]);
    let dummies = (0..x.len())
        .map(|i| subscript(&a, &int(i as i64)))
        .collect();
    let max = |i: usize| {
        let degree = |f: &Obj| {
            let degrees = call_global("degree_list", vec![f.clone()]);
            at(&seq(&degrees), i).clone()
        };
        largest(f.iter().map(degree).collect())
    };
    let degrees = (0..x.len()).map(max).collect();
    Obj::Inst(Instance::new(
        DIXON,
        Obj::None,
        vec![
            ("polynomials", polynomials),
            ("variables", variables),
            ("n", int(x.len() as i64)),
            ("m", int(f.len() as i64)),
            ("dummy_variables", Obj::list(dummies)),
            ("_max_degrees", Obj::list(degrees)),
        ],
    ))
}

/// `max(v)` of `Integer`s.
fn largest(v: Vec<Obj>) -> Obj {
    v.into_iter()
        .reduce(|a, b| if degree(&b) > degree(&a) { b } else { a })
        .unwrap_or_else(|| bad("max() iterable argument is empty"))
}

fn dixon_polynomial(r: &Instance) -> Obj {
    let (f, x) = (held(r, "polynomials"), held(r, "variables"));
    let dummies = held(r, "dummy_variables");
    if f.len() != x.len() + 1 {
        bad("Method invalid for given combination.");
    }
    let mut rows = vec![f.clone()];
    let mut now = x.clone();
    for (i, a) in dummies.iter().enumerate() {
        now[i] = a.clone();
        let mut to: Vec<(Obj, Obj)> = vec![];
        for (x, a) in x.iter().zip(&now) {
            match to.iter_mut().find(|(y, _)| py_eq(x, y)) {
                Some(slot) => slot.1 = a.clone(),
                None => to.push((x.clone(), a.clone())),
            }
        }
        let to = Obj::Dict(Rc::new(RefCell::new(to.into())));
        let subs = |f: &Obj| method(f, "subs", vec![to.clone()], vec![]);
        rows.push(f.iter().map(subs).collect());
    }
    let det = method(&matrix(rows), "det", vec![], vec![]);
    let difference = |(x, a)| binop(Kind::Sub, x, a);
    let differences = product(x.iter().zip(&dummies).map(difference).collect());
    let p = binop(Kind::Div, &det, &differences);
    let p = method(&p, "factor", vec![], vec![]);
    let args = vec![p, r.get("dummy_variables")];
    let pair = call("sympy.polys.polytools.poly_from_expr", args);
    seq(&pair).swap_remove(0)
}

fn upper_degree(r: &Instance) -> Obj {
    crate::ctx::warn_deprecated();
    let (x, degrees) = (held(r, "variables"), held(r, "_max_degrees"));
    let power = |(x, d)| binop(Kind::Pow, x, d);
    // math.prod, which starts with 1
    let p = x
        .iter()
        .zip(&degrees)
        .map(power)
        .reduce(|a, b| binop(Kind::Mult, &a, &b))
        .unwrap_or_else(|| int(1));
    let monoms = seq(&method(&poly(p, &[]), "monoms", vec![], vec![]));
    let [m] = &monoms[..] else {
        eval::type_error("monomial_deg() takes 1 positional argument")
    };
    int(seq(m).iter().map(degree).sum())
}

fn max_degrees(r: &Instance, p: &Obj) -> Vec<Obj> {
    let degrees = |c: Obj| {
        let c = call_global("Poly", vec![c, r.get("variables")]);
        seq(&call_global("degree_list", vec![c]))
    };
    let coeffs = seq(&method(p, "coeffs", vec![], vec![]));
    let lists: Vec<Vec<Obj>> = coeffs.into_iter().map(degrees).collect();
    let n = lists.iter().map(Vec::len).min().unwrap_or(0);
    (0..n)
        .map(|i| largest(lists.iter().map(|l| l[i].clone()).collect()))
        .collect()
}

fn dixon_matrix(r: &Instance, p: &Obj) -> Obj {
    let x = held(r, "variables");
    let max = Obj::list(max_degrees(r, p));
    let monomials = iterate(&itermonomials(r.get("variables"), max, None));
    let monomials = sorted_lex(monomials, &x);
    let row = |c: Obj| {
        let entry = |m: &Obj| {
            let c = poly(c.clone(), &x);
            method(&c, "coeff_monomial", vec![m.clone()], vec![])
        };
        monomials.iter().map(entry).collect()
    };
    let coeffs = seq(&method(p, "coeffs", vec![], vec![]));
    let m = matrix(coeffs.into_iter().map(row).collect());
    let (rows, cols) = shape(&m);
    if rows == cols {
        return m;
    }
    let keep = (0..cols).filter(|&j| !iterate(&line(&m, "col", j)).iter().all(is_zero));
    part(&m, all(), places(keep))
}

fn is_zero_matrix(m: &Obj) -> bool {
    attribute(m, "is_zero_matrix").truthy()
}

fn simplify(m: Obj) -> Obj {
    call_global("simplify", vec![m])
}

fn ksy_precondition(m: &Obj) -> bool {
    let (rows, cols) = shape(m);
    if is_zero_matrix(m) {
        return false;
    }
    let reduced = seq(&method(m, "rref", vec![], vec![])).swap_remove(0);
    let m = simplify(reduced);
    let keep = (0..rows).filter(|&i| !iterate(&line(&m, "row", i)).iter().all(is_zero));
    let m = part(&m, places(keep), all());
    let mut last = vec![int(0); cols];
    last[cols - 1] = int(1);
    py_eq(&part(&m, int(-1), all()), &matrix(vec![last]))
}

fn delete_zero_rows_and_columns(m: &Obj) -> Obj {
    let (rows, cols) = shape(m);
    let keep =
        |which: &str, n: usize| places((0..n).filter(|&i| !is_zero_matrix(&line(m, which, i))));
    part(m, keep("row", rows), keep("col", cols))
}

fn product_leading_entries(m: &Obj) -> Obj {
    let (rows, _) = shape(m);
    (0..rows)
        .filter_map(|i| {
            iterate(&line(m, "row", i))
                .into_iter()
                .find(|e| !is_zero(e))
        })
        .fold(int(1), |a, b| binop(Kind::Mult, &a, &b))
}

fn ksy_resultant(m: &Obj) -> Obj {
    let m = delete_zero_rows_and_columns(m);
    let u = seq(&method(&m, "LUdecomposition", vec![], vec![])).swap_remove(1);
    product_leading_entries(&delete_zero_rows_and_columns(&simplify(u)))
}

// ---------------------------------------------------------------------------
// MacaulayResultant

fn macaulay(polynomials: Obj, variables: Obj) -> Obj {
    let x = seq(&variables);
    let total = |f: &Obj| total_degree(f, &x);
    let degrees = seq(&polynomials).iter().map(total).collect();
    let n = int(x.len() as i64);
    let r = Instance::new(
        MACAULAY,
        Obj::None,
        vec![
            ("polynomials", polynomials),
            ("variables", variables),
            ("n", n),
            ("degrees", Obj::list(degrees)),
        ],
    );
    let m = degree_m(&r);
    r.set("degree_m", m.clone());
    r.set("monomials_size", size(&r));
    r.set("monomial_set", Obj::list(monomials_of_degree(&r, &m)));
    Obj::Inst(r)
}

fn total_degree(f: &Obj, gens: &[Obj]) -> Obj {
    let args = std::iter::once(f).chain(gens).cloned().collect();
    call_global("total_degree", args)
}

fn degree_m(r: &Instance) -> Obj {
    let sum = held(r, "degrees")
        .iter()
        .map(|d| binop(Kind::Sub, d, &int(1)))
        .fold(int(0), |a, b| binop(Kind::Add, &a, &b));
    binop(Kind::Add, &int(1), &sum)
}

fn size(r: &Instance) -> Obj {
    let less = |o: &Obj| binop(Kind::Sub, o, &int(1));
    let n = r.get("n");
    let sum = binop(Kind::Add, &r.get("degree_m"), &n);
    call_global("binomial", vec![less(&sum), less(&n)])
}

fn monomials_of_degree(r: &Instance, d: &Obj) -> Vec<Obj> {
    let x = held(r, "variables");
    let Ok(d) = usize::try_from(degree(d)) else {
        bad("r must be non-negative")
    };
    let mut found = vec![];
    combinations_with_replacement(x.len(), d, &mut |pick| {
        found.push(product(pick.iter().map(|&i| x[i].clone()).collect()));
    });
    sorted_lex(found, &x)
}

fn row_coefficients(r: &Instance) -> Vec<Vec<Obj>> {
    let (x, degrees) = (held(r, "variables"), held(r, "degrees"));
    let m = r.get("degree_m");
    let mut divisible: Vec<Obj> = vec![];
    let mut found = vec![];
    for i in 0..x.len() {
        if i > 0 {
            divisible.push(binop(Kind::Pow, &x[i - 1], at(&degrees, i - 1)));
        }
        let d = binop(Kind::Sub, &m, at(&degrees, i));
        let mut rows = monomials_of_degree(r, &d);
        for div in &divisible {
            rows.retain(|p| !is_zero(&call_global("rem", vec![p.clone(), div.clone()])));
        }
        found.push(rows);
    }
    found
}

fn macaulay_matrix(r: &Instance) -> Obj {
    let (f, x) = (held(r, "polynomials"), held(r, "variables"));
    let monomials = held(r, "monomial_set");
    let mut rows = vec![];
    for (i, multipliers) in row_coefficients(r).into_iter().enumerate() {
        for m in multipliers {
            let p = poly(binop(Kind::Mult, at(&f, i), &m), &x);
            let entry = |m: &Obj| method(&p, "coeff_monomial", vec![m.clone()], vec![]);
            rows.push(monomials.iter().map(entry).collect());
        }
    }
    matrix(rows)
}

/// The places of the monomials that are reduced, and of the others.
fn reduced_nonreduced(r: &Instance) -> [Vec<usize>; 2] {
    let (x, degrees) = (held(r, "variables"), held(r, "degrees"));
    let mut found = [vec![], vec![]];
    for (k, m) in held(r, "monomial_set").iter().enumerate() {
        let divisible = |(i, v): &(usize, &Obj)| {
            degree(&total_degree(m, std::slice::from_ref(v))) >= degree(at(&degrees, *i))
        };
        let n = x.iter().enumerate().filter(divisible).count();
        found[usize::from(n + 1 >= x.len())].push(k);
    }
    found
}

fn submatrix(r: &Instance, m: &Obj) -> Obj {
    let [reduced, others] = reduced_nonreduced(r);
    if reduced.is_empty() {
        return call("sympy.matrices.dense.diag", vec![Obj::list(vec![int(1)])]);
    }
    let (f, x) = (held(r, "polynomials"), held(r, "variables"));
    let degrees = held(r, "degrees");
    let powers: Vec<Obj> = x
        .iter()
        .enumerate()
        .map(|(i, v)| binop(Kind::Pow, v, at(&degrees, i)))
        .collect();
    let ais: Vec<Obj> = powers
        .into_iter()
        .enumerate()
        .map(|(i, p)| method(at(&f, i), "coeff", vec![p], vec![]))
        .collect();
    let left = part(m, all(), places(reduced.into_iter()));
    let (rows, _) = shape(&left);
    let keep = |&i: &usize| {
        let row = part(&left, int(i as i64), all());
        let row = iterate(&row);
        !ais.iter().any(|a| row.iter().any(|b| py_eq(a, b)))
    };
    part(
        m,
        places((0..rows).filter(keep)),
        places(others.into_iter()),
    )
}

// ---------------------------------------------------------------------------
// routes

fn route_call(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        DIXON | MACAULAY => {
            let [f, x] = args.bind(["polynomials", "variables"], 2);
            let (f, x) = (f.expect("required"), x.expect("required"));
            let new = if target == DIXON { dixon } else { macaulay };
            new(f, x)
        }
        "sympy.polys.monomials.itermonomials" => {
            let [x, max, min] = args.bind(["variables", "max_degrees", "min_degrees"], 2);
            itermonomials(x.expect("required"), max.expect("required"), given(min))
        }
        _ => return Err(args),
    })
}

fn route_method(o: &Obj, name: &str, mut args: Args) -> Result<Obj, Args> {
    let Obj::Inst(r) = o else { return Err(args) };
    let one = |args: &mut Args, name: &'static str| {
        let [m] = args.bind([name], 1);
        m.expect("required")
    };
    let path = r.path();
    Ok(match (path, name) {
        (DIXON, "get_dixon_polynomial") => {
            args.bind::<0>([], 0);
            dixon_polynomial(r)
        }
        (DIXON, "get_upper_degree") => {
            args.bind::<0>([], 0);
            upper_degree(r)
        }
        (DIXON, "get_max_degrees") => Obj::list(max_degrees(r, &one(&mut args, "polynomial"))),
        (DIXON, "get_dixon_matrix") => dixon_matrix(r, &one(&mut args, "polynomial")),
        (DIXON, "KSY_precondition") => Obj::Bool(ksy_precondition(&one(&mut args, "matrix"))),
        (DIXON, "delete_zero_rows_and_columns") => {
            delete_zero_rows_and_columns(&one(&mut args, "matrix"))
        }
        (DIXON, "product_leading_entries") => product_leading_entries(&one(&mut args, "matrix")),
        (DIXON, "get_KSY_Dixon_resultant") => ksy_resultant(&one(&mut args, "matrix")),
        (MACAULAY, "_get_degree_m") => {
            args.bind::<0>([], 0);
            degree_m(r)
        }
        (MACAULAY, "get_size") => {
            args.bind::<0>([], 0);
            size(r)
        }
        (MACAULAY, "get_monomials_of_certain_degree") => {
            Obj::list(monomials_of_degree(r, &one(&mut args, "degree")))
        }
        (MACAULAY, "get_row_coefficients") => {
            args.bind::<0>([], 0);
            Obj::list(row_coefficients(r).into_iter().map(Obj::list).collect())
        }
        (MACAULAY, "get_matrix") => {
            args.bind::<0>([], 0);
            macaulay_matrix(r)
        }
        (MACAULAY, "get_reduced_nonreduced") => {
            args.bind::<0>([], 0);
            let pair = reduced_nonreduced(r).map(|v| places(v.into_iter()));
            Obj::tuple(pair.to_vec())
        }
        (MACAULAY, "get_submatrix") => submatrix(r, &one(&mut args, "matrix")),
        _ => return Err(args),
    })
}

fn route_attribute(o: &Obj, name: &str) -> Option<Obj> {
    match o {
        Obj::Inst(r) if name == "max_degrees" && r.is(DIXON) => {
            crate::ctx::warn_deprecated();
            Some(r.get("_max_degrees"))
        }
        _ => None,
    }
}

pub(crate) static AREA: Area = Area {
    call: route_call,
    method: route_method,
    attribute: route_attribute,
    ..Area::NONE
};
