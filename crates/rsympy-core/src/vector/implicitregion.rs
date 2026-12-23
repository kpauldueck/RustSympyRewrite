//! `sympy.vector.implicitregion`.

use crate::basic::{SubsArgs, subs};
use crate::construct::raw;
use crate::derivative::diff;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions;
use crate::functions::Hints;
use crate::generated::{ClassId as C, Tag};
use crate::numbers::{py_eq, s};
use crate::py::PyDict;
use crate::{ops, relational, sets, symbol};

use super::deps;
use super::parametricregion::Param;

/// `ImplicitRegion(variables, equation)`, `variables` a Tuple.
pub fn new(variables: &Expr, equation: &Expr) -> Expr {
    let equation = if equation.is_cls(C::Equality) {
        ops::sub(equation.arg(0), equation.arg(1))
    } else {
        equation.clone()
    };
    raw(C::ImplicitRegion, vec![variables.clone(), equation])
}

/// `region.variables`.
pub fn variables(region: &Expr) -> &Expr {
    region.arg(0)
}

/// `region.equation`.
pub fn equation(region: &Expr) -> &Expr {
    region.arg(1)
}

/// `region.degree`.
pub fn degree(region: &Expr) -> i64 {
    deps::total_degree(equation(region))
}

fn no_point() -> ! {
    raise(
        ErrorKind::ValueError,
        "Rational Point on the conic does not exist",
    )
}

fn not_implemented() -> ! {
    raise(ErrorKind::NotImplementedError, "")
}

fn is_zero(e: &Expr) -> bool {
    py_eq(e, &s::zero())
}

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn product(factors: &[&Expr]) -> Expr {
    let mut f = factors.iter();
    let first = (*f.next().expect("a factor")).clone();
    f.fold(first, |a, b| ops::mul(&a, b))
}

/// `list(set)[0]`.
fn first_of(set: &Expr) -> Expr {
    sets::iter::iter(set)
        .next()
        .unwrap_or_else(|| raise(ErrorKind::IndexError, "list index out of range"))
}

/// `region.regular_point()`. With three variables the first two
/// coordinates are Python ints in SymPy.
pub fn regular_point(region: &Expr) -> Vec<Expr> {
    let eq = equation(region);
    let vars = variables(region).args();
    match vars {
        [x] => return vec![first_of(&deps::solveset_reals(eq, x))],
        [_, _] if degree(region) == 2 => {
            let c = conic_coeff(vars, eq);
            let [a, b, c2, ..] = &c;
            let (x, y) = if py_eq(&b.powi(2), &product(&[&int(4), a, c2])) {
                regular_point_parabola(&c)
            } else {
                regular_point_ellipse(&c)
            };
            return vec![x, y];
        }
        [x, y, z] => {
            for x_reg in -10..10 {
                for y_reg in -10..10 {
                    let pairs = vec![(x.clone(), int(x_reg)), (y.clone(), int(y_reg))];
                    let e = subs(eq, SubsArgs::Unordered(pairs), false);
                    if sets::is_empty(&deps::solveset_reals(&e, z)) != Some(true) {
                        return vec![int(x_reg), int(y_reg), first_of(&deps::solveset(&e, None))];
                    }
                }
            }
        }
        _ => {}
    }
    if sets::iter::len(&singular_points(region)) != 0 {
        // return list[self.singular_points()][0]: a subscript of `list`
        raise(
            ErrorKind::TypeError,
            "There are no type variables left in list",
        );
    }
    not_implemented()
}

/// `region._regular_point_parabola(a, b, c, d, e, f)`.
fn regular_point_parabola([a, b, c, d, e, f]: &[Expr; 6]) -> (Expr, Expr) {
    let both_zero = |x: &Expr, y: &Expr| is_zero(x) && is_zero(y);
    let four = int(4);
    let ok = !both_zero(a, d)
        && !both_zero(c, e)
        && py_eq(&b.powi(2), &product(&[&four, a, c]))
        && !both_zero(a, c);
    if !ok {
        no_point();
    }
    // (c != 0 with a == 0 is the mirror image)
    let solve = |a: &Expr, d: &Expr, e: &Expr| {
        let d_dash = ops::sub(&product(&[&four, a, e]), &product(&[&int(2), b, d]));
        let f_dash = ops::sub(&product(&[&four, a, f]), &d.powi(2));
        if is_zero(&d_dash) {
            no_point();
        }
        let v = ops::div(&ops::neg(&f_dash), &d_dash);
        let sum = ops::add(d, &ops::mul(b, &v));
        let u = ops::div(&ops::neg(&sum), &ops::mul(&int(2), a));
        (u, v)
    };
    if !is_zero(a) {
        solve(a, d, e)
    } else {
        let (y, x) = solve(c, e, d);
        (x, y)
    }
}

/// `region._regular_point_ellipse(a, b, c, d, e, f)`.
fn regular_point_ellipse([a, b, c, d, e, f]: &[Expr; 6]) -> (Expr, Expr) {
    let n = |i: i64| int(i);
    let big_d = ops::sub(&product(&[&n(4), a, c]), &b.powi(2));
    if !big_d.truthy() {
        no_point();
    }
    let (k, l);
    if is_zero(a) && is_zero(c) {
        k = n(-1);
        l = ops::mul(&n(4), &ops::sub(&ops::mul(d, e), &ops::mul(b, f)));
    } else if !is_zero(c) {
        k = big_d;
        let l1 = product(&[&n(4), &c.powi(2), &d.powi(2)]);
        let l2 = ops::sub(&l1, &product(&[&n(4), b, c, d, e]));
        let l3 = ops::add(&l2, &product(&[&n(4), a, c, &e.powi(2)]));
        let l4 = ops::add(&l3, &product(&[&n(4), &b.powi(2), c, f]));
        l = ops::sub(&l4, &product(&[&n(16), a, &c.powi(2), f]));
    } else {
        k = big_d;
        let l1 = product(&[&n(4), &a.powi(2), &e.powi(2)]);
        let l2 = ops::sub(&l1, &product(&[&n(4), b, a, d, e]));
        l = ops::add(&l2, &product(&[&n(4), &b.powi(2), a, f]));
    }
    let zero = s::zero();
    let ok =
        !is_zero(&l) && !(relational::gt(&k, &zero).truthy() && relational::lt(&l, &zero).truthy());
    if !ok {
        no_point();
    }

    let k_orig = k;
    let k = deps::rational_limit_denominator(&k_orig);
    let l = deps::rational_limit_denominator(&l);
    let (k1, k2) = (Expr::integer(k.p()), Expr::integer(k.q()));
    let (l1, l2) = (Expr::integer(l.p()), Expr::integer(l.q()));
    let g = deps::gcd(&k2, &l2);

    let a1 = ops::div(&ops::mul(&l2, &k2), &g);
    let b1 = ops::div(&ops::mul(&k1, &l2), &g);
    let c1 = ops::div(&ops::neg(&ops::mul(&l1, &k2)), &g);
    let split = |x: &Expr| {
        let sign = functions::call(C::Sign, vec![x.clone()]);
        let x2 = ops::mul(&sign, &deps::core2(&ops::abs(x)));
        let r = ops::pow(&ops::div(x, &x2), &s::half());
        (x2, r)
    };
    let (mut a2, r1) = split(&a1);
    let (mut b2, r2) = split(&b1);
    let (mut c2, r3) = split(&c1);

    let g = deps::gcd(&deps::gcd(&a2, &b2), &c2);
    a2 = ops::div(&a2, &g);
    b2 = ops::div(&b2, &g);
    c2 = ops::div(&c2, &g);

    let g1 = deps::gcd(&a2, &b2);
    a2 = ops::div(&a2, &g1);
    b2 = ops::div(&b2, &g1);
    c2 = ops::mul(&c2, &g1);

    let g2 = deps::gcd(&a2, &c2);
    a2 = ops::div(&a2, &g2);
    b2 = ops::mul(&b2, &g2);
    c2 = ops::div(&c2, &g2);

    let g3 = deps::gcd(&b2, &c2);
    a2 = ops::mul(&a2, &g3);
    b2 = ops::div(&b2, &g3);
    c2 = ops::div(&c2, &g3);

    let mut xyz = ["x", "y", "z"].map(symbol::symbol);
    let [t1, t2, t3] = [(&a2, 0), (&b2, 1), (&c2, 2)].map(|(k, i)| ops::mul(k, &xyz[i].powi(2)));
    let eq = ops::add(&ops::add(&t1, &t2), &t3);

    let solutions = deps::diophantine(&eq);
    if solutions.is_empty() {
        no_point();
    }
    let mut flag = false;
    for sol in &solutions {
        let sol_z = &sol[2];
        if is_zero(sol_z) {
            flag = true;
            continue;
        }
        // (an integer here leaves x, y and z the symbols: SymPy's bug)
        if !sol_z.is_a(Tag::Integer) {
            xyz = parameters_with_z(sol);
            flag = false;
            break;
        }
    }
    if flag {
        no_point();
    }
    let [x, y, z] = xyz;
    let x = ops::div(&ops::mul(&x, &g3), &r1);
    let y = ops::div(&ops::mul(&y, &g2), &r2);
    let z = ops::div(&ops::mul(&z, &g1), &r3);
    let x = ops::div(&x, &z);
    let y = ops::div(&y, &z);

    let two = |e: &Expr| ops::mul(&n(2), e);
    if is_zero(a) && is_zero(c) {
        let x_reg = ops::div(&ops::sub(&ops::add(&x, &y), &two(e)), &two(b));
        let y_reg = ops::div(&ops::sub(&ops::sub(&x, &y), &two(d)), &two(b));
        (x_reg, y_reg)
    } else if !is_zero(c) {
        let num = ops::add(&ops::sub(&x, &ops::mul(&two(d), c)), &ops::mul(b, e));
        let x_reg = ops::div(&num, &k);
        let num = ops::sub(&ops::sub(&y, &ops::mul(b, &x_reg)), e);
        let y_reg = ops::div(&num, &two(c));
        (x_reg, y_reg)
    } else {
        let num = ops::add(&ops::sub(&x, &ops::mul(&two(e), a)), &ops::mul(b, d));
        let y_reg = ops::div(&num, &k);
        let num = ops::sub(&ops::sub(&y, &ops::mul(b, &y_reg)), d);
        let x_reg = ops::div(&num, &two(a));
        (x_reg, y_reg)
    }
}

/// The body of the loop over `diophantine`'s solutions: the solution at
/// values of its parameters where `z` is not zero.
fn parameters_with_z(sol: &[Expr]) -> [Expr; 3] {
    let tuple = crate::containers::tuple(sol.to_vec());
    let syms = tuple.free_symbols();
    let mut rep: PyDict<Expr, Expr> = syms.iter().map(|s| (s.clone(), int(3))).collect();
    let integers = sets::integers();
    let nonzero = |e: &Expr, p: &Expr| {
        let eq = relational::new_rel(C::Equality, e, &s::zero());
        sets::complement(&integers, &deps::solveset_integers(&eq, p))
    };
    let next = |set: &Expr| {
        sets::iter::iter(set)
            .next()
            .unwrap_or_else(|| crate::error::not_ported("next() of an empty set"))
    };
    let sol_z = &sol[2];
    match crate::compare::ordered(sol_z.free_symbols()).as_slice() {
        [p] => {
            rep.insert(p.clone(), next(&nonzero(sol_z, p)));
        }
        [p, q] => {
            for i in sets::iter::iter(&integers) {
                let q_values = nonzero(&sol_z.subs(p, &i), q);
                if sets::is_empty(&q_values) != Some(true) {
                    rep.insert(p.clone(), i);
                    rep.insert(q.clone(), next(&q_values));
                    break;
                }
            }
        }
        _ => {}
    }
    let items: Vec<Expr> = if syms.is_empty() {
        sol.to_vec()
    } else {
        sol.iter().map(|e| subs_dict(e, &rep)).collect()
    };
    items.try_into().unwrap_or_else(|_| {
        raise(
            ErrorKind::ValueError,
            "not enough values to unpack (expected 3)",
        )
    })
}

fn subs_dict(e: &Expr, d: &PyDict<Expr, Expr>) -> Expr {
    let pairs = d.iter().map(|(k, v)| (k.clone(), v.clone())).collect();
    subs(e, SubsArgs::Unordered(pairs), false)
}

/// `region.singular_points()`.
pub fn singular_points(region: &Expr) -> Expr {
    let eq = equation(region);
    let vars = variables(region).args();
    let mut eq_list = vec![eq.clone()];
    eq_list.extend(vars.iter().map(|v| diff(eq, std::slice::from_ref(v))));
    deps::nonlinsolve(&eq_list, vars)
}

/// The equation with `point` moved to the origin, expanded.
fn shifted(region: &Expr, point: &[Expr]) -> Expr {
    let mut eq = equation(region).clone();
    for (i, var) in variables(region).args().iter().enumerate() {
        let Some(p) = point.get(i) else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        eq = eq.subs(var, &ops::add(var, p));
    }
    eq.expand(true, &Hints::default())
}

/// `region.multiplicity(point)`, for a tuple or the args of a Point.
pub fn multiplicity(region: &Expr, point: &[Expr]) -> i64 {
    let eq = shifted(region, point);
    if eq.args().is_empty() {
        return deps::total_degree(&eq);
    }
    let degrees = eq.args().iter().map(deps::total_degree);
    degrees.min().expect("it has args")
}

/// `region.rational_parametrization(parameters, reg_point)`.
pub fn rational_parametrization(
    region: &Expr,
    parameters: &[Param],
    reg_point: Option<&[Expr]>,
) -> Vec<Expr> {
    let eq = equation(region);
    let vars = variables(region).args();
    let degree = degree(region);

    if degree == 1 {
        return match vars {
            [_] => vec![eq.clone()],
            [x, y] => vec![x.clone(), first_of(&deps::solveset(eq, Some(y)))],
            _ => not_implemented(),
        };
    }

    let mut point: Vec<Expr> = vec![];
    // Finding the (n - 1) fold point of the monoid of degree
    let mut singular = None;
    let mut singular_of = || {
        singular
            .get_or_insert_with(|| singular_points(region))
            .clone()
    };
    if degree == 2 {
        // For degree 2 curves, either a regular point or a singular point can be used.
        point = match reg_point {
            // Using point provided by the user as regular point
            Some(p) => p.to_vec(),
            None => {
                let singular = singular_of();
                if sets::iter::len(&singular) != 0 {
                    first_of(&singular).args().to_vec()
                } else {
                    regular_point(region)
                }
            }
        };
    }
    let singular = singular_of();
    if sets::iter::len(&singular) != 0 {
        for spoint in sets::iter::iter(&singular) {
            let rep: PyDict<Expr, Expr> = spoint
                .free_symbols()
                .into_iter()
                .map(|s| (s, int(2)))
                .collect();
            let spoint: Vec<Expr> = spoint.args().iter().map(|e| subs_dict(e, &rep)).collect();
            if multiplicity(region, &spoint) == degree - 1 {
                point = spoint;
                break;
            }
        }
    }
    if point.is_empty() {
        // The region in not a monoid
        not_implemented();
    }

    // Shifting the region such that fold point moves to origin
    let modified_eq = shifted(region, &point);
    let (mut hn, mut hn_1) = (None::<Expr>, None::<Expr>);
    for term in modified_eq.args() {
        let sum = if deps::total_degree(term) == degree {
            &mut hn
        } else {
            &mut hn_1
        };
        let so_far = sum.take().unwrap_or_else(s::zero);
        *sum = Some(ops::add(&so_far, term));
    }
    let hn_1 = hn_1.map(|h| ops::mul(&s::negative_one(), &h));

    // (the first symbol, its name when a parameter has that one too)
    let (first, clash) = match vars.len() {
        2 => ("s", parameters.first().is_some_and(|p| p.is("s"))),
        3 => ("r", parameters.iter().take(2).any(|p| p.is("r"))),
        _ => not_implemented(),
    };
    let mut new_symbols = vec![deps::real_symbol(&if clash {
        format!("{first}_")
    } else {
        first.to_string()
    })];
    match (vars.len(), parameters) {
        (2, [t, ..]) => new_symbols.push(t.real_symbol()),
        (3, [t, s]) => new_symbols.extend([s.real_symbol(), t.real_symbol()]),
        (2, _) => raise(ErrorKind::IndexError, "tuple index out of range"),
        _ => raise(ErrorKind::ValueError, "not two values to unpack"),
    }
    let (Some(hn), Some(hn_1)) = (hn, hn_1) else {
        raise(
            ErrorKind::AttributeError,
            "'int' object has no attribute 'subs'",
        );
    };
    let pairs: Vec<_> = vars
        .iter()
        .cloned()
        .zip(new_symbols.iter().cloned())
        .collect();
    let hn = subs(&hn, SubsArgs::Unordered(pairs.clone()), false);
    let hn_1 = subs(&hn_1, SubsArgs::Unordered(pairs), false);
    let ratio = ops::div(&hn_1, &hn);
    new_symbols
        .iter()
        .zip(&point)
        .map(|(v, p)| {
            let e = ops::mul(v, &ratio).subs(&new_symbols[0], &s::one());
            ops::add(&e, p)
        })
        .collect()
}

/// `conic_coeff(variables, equation)`: `[a, b, c, d, e, f]`.
pub fn conic_coeff(variables: &[Expr], equation: &Expr) -> [Expr; 6] {
    if deps::total_degree(equation) != 2 {
        raise(ErrorKind::ValueError, "");
    }
    let [x, y, ..] = variables else {
        raise(ErrorKind::IndexError, "tuple index out of range");
    };
    let eq = equation.expand(true, &Hints::default());
    let coeff = |e: &Expr, x: &Expr, n: i64| e.coeff(x, n, false);
    [
        coeff(&eq, &x.powi(2), 1),
        coeff(&eq, &ops::mul(x, y), 1),
        coeff(&eq, &y.powi(2), 1),
        coeff(&coeff(&eq, x, 1), y, 0),
        coeff(&coeff(&eq, y, 1), x, 0),
        coeff(&coeff(&eq, x, 0), y, 0),
    ]
}
