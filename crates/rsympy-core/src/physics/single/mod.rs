//! `sympy.physics`: the single-file modules: `hydrogen`, `matrices`, `pring`, `qho_1d`, `sho`.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::functions::factorials::factorial;
use crate::functions::misc::sqrt;
use crate::functions::{self, Hints};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::areas::Area;
use crate::parsing::ast::Kind;
use crate::parsing::eval::{Args, binop, call_global, compare_op, py_eq, sympify_expr, unary};
use crate::parsing::instance::int;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::routes::small;

/// The `Basic` classes and the functions.
pub(crate) static AREA: Area = Area {
    call,
    subscript,
    ..Area::NONE
};

/// The classes that are not `Basic`.
pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.physics.",
    ..ObjectArea::NONE
};

fn hbar() -> Expr {
    crate::construct::raw(C::HBar, vec![])
}

fn exp(e: &Expr) -> Expr {
    functions::call(C::Exp, vec![e.clone()])
}

fn root(e: &Expr) -> Expr {
    sqrt(e, None)
}

/// A function or class of SymPy by its name, on expressions.
fn global(name: &str, args: &[&Expr]) -> Expr {
    let args = args.iter().map(|a| Obj::Expr((*a).clone())).collect();
    sympify_expr(&call_global(name, args, vec![]))
}

/// `if a <op> b`
fn holds(op: Kind, a: &Expr, b: &Expr) -> bool {
    compare_op(op, &Obj::Expr(a.clone()), &Obj::Expr(b.clone())).truthy()
}

/// `if n.is_integer and n < 1: raise`
fn check_positive(n: &Expr) {
    if n.is_integer() == Some(true) && holds(Kind::Lt, n, &s::one()) {
        raise(ErrorKind::ValueError, "'n' must be positive integer");
    }
}

/// `hydrogen.R_nl(n, l, r, Z)`
pub(crate) fn hydrogen_r_nl(n: &Expr, l: &Expr, r: &Expr, z: &Expr) -> Expr {
    let n_r = n - l - 1;
    let a = Expr::integer(1) / z;
    let na = n * &a;
    let r0 = Expr::integer(2) * r / &na;
    let c = root(
        &((Expr::integer(2) / &na).powi(3) * factorial(&n_r)
            / (Expr::integer(2) * n * factorial(&(n + l)))),
    );
    let laguerre = global("assoc_laguerre", &[&n_r, &(Expr::integer(2) * l + 1), &r0]);
    c * r0.pow(l) * laguerre.expand(true, &Hints::default()) * exp(&(-&r0 / 2))
}

/// `hydrogen.Psi_nlm(n, l, m, r, phi, theta, Z)`
fn psi_nlm([n, l, m, r, phi, theta, z]: &[Expr; 7]) -> Expr {
    check_positive(n);
    if l.is_integer() == Some(true) && !holds(Kind::Gt, n, l) {
        raise(ErrorKind::ValueError, "'n' must be greater than 'l'");
    }
    if m.is_integer() == Some(true) && !holds(Kind::LtE, &ops::abs(m), l) {
        raise(ErrorKind::ValueError, "|'m'| must be less or equal 'l'");
    }
    let harmonic = global("Ynm", &[l, m, theta, phi]);
    hydrogen_r_nl(n, l, r, z) * harmonic.expand(true, &Hints::flags(&[("func", true)]))
}

/// `hydrogen.E_nl(n, Z)`
fn hydrogen_e_nl(n: &Expr, z: &Expr) -> Expr {
    check_positive(n);
    -z.powi(2) / (Expr::integer(2) * n.powi(2))
}

/// `hydrogen.E_nl_dirac(n, l, spin_up, Z, c)`
fn e_nl_dirac(n: &Expr, l: &Expr, spin_up: &Obj, z: &Expr, c: &Expr) -> Expr {
    if !holds(Kind::GtE, l, &s::zero()) {
        raise(ErrorKind::ValueError, "'l' must be positive or zero");
    }
    if !holds(Kind::Gt, n, l) {
        raise(ErrorKind::ValueError, "'n' must be greater than 'l'");
    }
    if py_eq(&Obj::Expr(l.clone()), &int(0)) && matches!(spin_up, Obj::Bool(false)) {
        raise(ErrorKind::ValueError, "Spin must be up for l==0.");
    }
    let skappa = if spin_up.truthy() { -l - 1 } else { -l };
    let (z2, c2) = (z.powi(2), c.powi(2));
    let beta = root(&(skappa.powi(2) - &z2 / &c2));
    let under = Expr::integer(1) + z2 / (n + skappa + beta).powi(2) / &c2;
    &c2 / root(&under) - &c2
}

/// `qho_1d.psi_n(n, x, m, omega)`
fn psi_n(n: &Expr, x: &Expr, m: &Expr, omega: &Expr) -> Expr {
    let nu = m * omega / hbar();
    let c = (&nu / s::pi()).pow(&Expr::rational(1, 4))
        * root(&(Expr::integer(1) / (Expr::integer(2).pow(n) * factorial(n))));
    let gauss = exp(&(-&nu * x.powi(2) / 2));
    c * gauss * global("hermite", &[n, &(root(&nu) * x)])
}

/// `qho_1d.coherent_state(n, alpha)`
fn coherent_state(n: &Expr, alpha: &Expr) -> Expr {
    let size = functions::call(C::Abs, vec![alpha.clone()]);
    exp(&(-size.powi(2) / 2)) * alpha.pow(n) / root(&factorial(n))
}

/// `sho.R_nl(n, l, nu, r)`
fn sho_r_nl(n: &Expr, l: &Expr, nu: &Expr, r: &Expr) -> Expr {
    let two = Expr::integer(2);
    let n = n + 1;
    let double = functions::call(C::Factorial2, vec![&two * &n + &two * l - 1]);
    let c = root(
        &((&two * nu).pow(&(l + Expr::rational(3, 2)))
            * two.pow(&(&n + l + 1))
            * factorial(&(&n - 1))
            / (root(&s::pi()) * double)),
    );
    let args = [&(&n - 1), &(l + s::half()), &(&two * nu * r.powi(2))];
    c * r.pow(l) * exp(&(-nu * r.powi(2))) * global("assoc_laguerre", &args)
}

/// `Matrix(rows)`
pub(crate) fn matrix(rows: Vec<Vec<Obj>>) -> Obj {
    let rows = rows.into_iter().map(Obj::tuple).collect();
    call_global("Matrix", vec![Obj::tuple(rows)], vec![])
}

/// The entries of the gamma and sigma matrices: 0, 1, -1, and `I` as 2.
fn units<const N: usize>(rows: [[i64; N]; N]) -> Obj {
    let entry = |n: i64| match n {
        2 => Obj::Expr(s::imaginary_unit()),
        -2 => Obj::Expr(-s::imaginary_unit()),
        n => int(n),
    };
    matrix(rows.iter().map(|r| r.map(entry).to_vec()).collect())
}

/// `matrices.msigma(i)`
fn msigma(i: &Obj) -> Obj {
    match (1..=3).find(|n| py_eq(i, &int(*n))) {
        Some(1) => units([[0, 1], [1, 0]]),
        Some(2) => units([[0, -2], [2, 0]]),
        Some(3) => units([[1, 0], [0, -1]]),
        _ => raise(ErrorKind::IndexError, "Invalid Pauli index"),
    }
}

/// `matrices.pat_matrix(m, dx, dy, dz)`
fn pat_matrix(m: &Obj, dx: &Obj, dy: &Obj, dz: &Obj) -> Obj {
    let minus = |a: &Obj, b: &Obj| binop(Kind::Mult, &unary(Kind::USub, a), b);
    let square = |a: &Obj| binop(Kind::Pow, a, &int(2));
    let sum = |a: &Obj, b: &Obj| binop(Kind::Add, a, b);
    let (dxdy, dydz, dzdx) = (minus(dx, dy), minus(dy, dz), minus(dz, dx));
    let (dxdx, dydy, dzdz) = (square(dx), square(dy), square(dz));
    let mat = matrix(vec![
        vec![sum(&dydy, &dzdz), dxdy.clone(), dzdx.clone()],
        vec![dxdy, sum(&dxdx, &dzdz), dydz.clone()],
        vec![dzdx, dydz, sum(&dydy, &dxdx)],
    ]);
    binop(Kind::Mult, m, &mat)
}

/// `matrices.mgamma(mu, lower)`
fn mgamma(mu: &Obj, lower: bool) -> Obj {
    let mu = [0, 1, 2, 3, 5].into_iter().find(|n| py_eq(mu, &int(*n)));
    let m = units(match mu {
        Some(0) => [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]],
        Some(1) => [[0, 0, 0, 1], [0, 0, 1, 0], [0, -1, 0, 0], [-1, 0, 0, 0]],
        Some(2) => [[0, 0, 0, -2], [0, 0, 2, 0], [0, 2, 0, 0], [-2, 0, 0, 0]],
        Some(3) => [[0, 0, 1, 0], [0, 0, 0, -1], [-1, 0, 0, 0], [0, 1, 0, 0]],
        Some(_) => [[0, 0, 1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, 1, 0, 0]],
        None => raise(ErrorKind::IndexError, "Invalid Dirac index"),
    });
    if lower && mu != Some(0) {
        unary(Kind::USub, &m)
    } else {
        m
    }
}

/// `matrices.mdft(n)`: the entries of `DFT(n)`.
fn mdft(n: &Obj) -> Obj {
    crate::ctx::warn_deprecated();
    let n = match n {
        Obj::Int(n) if n.signum() > 0 => small(&Obj::Int(n.clone()), "a matrix size"),
        _ => crate::error::not_ported("mdft of a size that is no positive int"),
    };
    // DFT._entry
    let w = exp(&(Expr::integer(-2) * s::pi() * s::imaginary_unit() / n));
    let entry = |i: i64, j: i64| Obj::Expr(w.powi(i * j) / root(&Expr::integer(n)));
    matrix(
        (0..n)
            .map(|i| (0..n).map(|j| entry(i, j)).collect())
            .collect(),
    )
}

/// `matrices.minkowski_tensor[index]`
fn subscript(obj: &Obj, index: &Obj) -> Option<Obj> {
    match obj {
        Obj::Entry(e) if e.target.ends_with("minkowski_tensor") => {
            let m = units([[1, 0, 0, 0], [0, -1, 0, 0], [0, 0, -1, 0], [0, 0, 0, -1]]);
            Some(crate::parsing::eval::subscript(&m, index))
        }
        _ => None,
    }
}

fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let of = |v: Option<Obj>| sympify_expr(&v.expect("required"));
    let or_one = |v: Option<Obj>| v.map_or_else(s::one, |v| sympify_expr(&v));
    let Some(name) = target.strip_prefix("sympy.physics.") else {
        return Err(args);
    };
    Ok(Obj::Expr(match name {
        "hydrogen.R_nl" => {
            let [n, l, r, z] = args.bind(["n", "l", "r", "Z"], 3);
            hydrogen_r_nl(&of(n), &of(l), &of(r), &or_one(z))
        }
        "hydrogen.Psi_nlm" => {
            let [n, l, m, r, phi, theta, z] =
                args.bind(["n", "l", "m", "r", "phi", "theta", "Z"], 6);
            let z = z.or_else(|| Some(int(1)));
            psi_nlm(&[n, l, m, r, phi, theta, z].map(of))
        }
        "hydrogen.E_nl" => {
            let [n, z] = args.bind(["n", "Z"], 1);
            hydrogen_e_nl(&of(n), &or_one(z))
        }
        "hydrogen.E_nl_dirac" => {
            let [n, l, spin_up, z, c] = args.bind(["n", "l", "spin_up", "Z", "c"], 2);
            let c = match c {
                Some(c) => sympify_expr(&c),
                None => crate::numbers::float_from_str("137.035999037", None, None),
            };
            let spin_up = spin_up.unwrap_or(Obj::Bool(true));
            e_nl_dirac(&of(n), &of(l), &spin_up, &or_one(z), &c)
        }
        "matrices.msigma" => {
            let [i] = args.bind(["i"], 1);
            return Ok(msigma(&i.expect("required")));
        }
        "matrices.pat_matrix" => {
            let v = args.bind(["m", "dx", "dy", "dz"], 4);
            let [m, dx, dy, dz] = v.map(|v| v.expect("required"));
            return Ok(pat_matrix(&m, &dx, &dy, &dz));
        }
        "matrices.mgamma" => {
            let [mu, lower] = args.bind(["mu", "lower"], 1);
            let lower = lower.is_some_and(|v| v.truthy());
            return Ok(mgamma(&mu.expect("required"), lower));
        }
        "matrices.mdft" => {
            let [n] = args.bind(["n"], 1);
            return Ok(mdft(&n.expect("required")));
        }
        "qho_1d.psi_n" => {
            let [n, x, m, omega] = args.bind(["n", "x", "m", "omega"], 4).map(of);
            psi_n(&n, &x, &m, &omega)
        }
        "qho_1d.E_n" => {
            let [n, omega] = args.bind(["n", "omega"], 2).map(of);
            hbar() * omega * (n + s::half())
        }
        "qho_1d.coherent_state" => {
            let [n, alpha] = args.bind(["n", "alpha"], 2).map(of);
            coherent_state(&n, &alpha)
        }
        "sho.R_nl" => {
            let [n, l, nu, r] = args.bind(["n", "l", "nu", "r"], 4).map(of);
            sho_r_nl(&n, &l, &nu, &r)
        }
        "sho.E_nl" => {
            // (nothing is sympified: 2*n + l may be computed by Python)
            let [n, l, hw] = args.bind(["n", "l", "hw"], 3).map(|v| v.expect("required"));
            let sum = binop(Kind::Add, &binop(Kind::Mult, &int(2), &n), &l);
            let sum = binop(Kind::Add, &sum, &Obj::Expr(Expr::rational(3, 2)));
            return Ok(binop(Kind::Mult, &sum, &hw));
        }
        "pring.wavefunction" => {
            let [n, x] = args.bind(["n", "x"], 2).map(of);
            exp(&(n * s::imaginary_unit() * x)) / root(&(Expr::integer(2) * s::pi()))
        }
        "pring.energy" => {
            let [n, m, r] = args.bind(["n", "m", "r"], 3).map(of);
            if n.is_integer() != Some(true) {
                raise(ErrorKind::ValueError, "'n' must be integer");
            }
            n.powi(2) * hbar().powi(2) / (Expr::integer(2) * m * r.powi(2))
        }
        _ => return Err(args),
    }))
}
