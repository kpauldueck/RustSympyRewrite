//! What `sympy.solvers.solve` answers for the systems of `sympy.geometry` in
//! `x` and `y`: two conics (one may be a line) with rational coefficients.
//! `None` for the others.
//!
//! The numbers are the only real solutions there are; their form is what
//! `solve` gives where [`intersect`] says so. (Compared with SymPy on
//! thousands of random conics; `oracle/gen_diff_geometry_b.py` has some.)

use rsympy_num::{Int, Rational};

use super::helpers::sqrt;
use crate::expr::Expr;
use crate::functions::Hints;

/// The coefficients of `x**2`, `x*y`, `y**2`, `x`, `y` and 1.
type Conic = [Rational; 6];

fn zero() -> Rational {
    Rational::from(0)
}

/// The conic `e == 0`; `None` if `e` is no polynomial of degree 2 at most.
fn conic(e: &Expr, x: &Expr, y: &Expr) -> Option<Conic> {
    let e = e.expand(true, &Hints::default());
    let mut out: Conic = std::array::from_fn(|_| zero());
    for t in e.add_args() {
        let (c, rest) = t.as_coeff_Mul(false);
        let (mut i, mut j) = (0, 0);
        for f in rest.mul_args() {
            let (b, n) = match f.is_Pow() {
                true => (f.arg(0).clone(), f.arg(1).as_int().and_then(Int::as_i64)?),
                false => (f.clone(), 1),
            };
            match b {
                b if b == *x && n > 0 => i += n,
                b if b == *y && n > 0 => j += n,
                b if b.is_cls(crate::generated::ClassId::One) => {}
                _ => return None,
            }
        }
        let at = match (i, j) {
            (2, 0) => 0,
            (1, 1) => 1,
            (0, 2) => 2,
            (1, 0) => 3,
            (0, 1) => 4,
            (0, 0) => 5,
            _ => return None,
        };
        out[at] = &out[at] + &c.as_rational()?;
    }
    Some(out)
}

/// `a*c - b*d` for each coefficient.
fn combine(a: &Conic, c: &Rational, b: &Conic, d: &Rational) -> Conic {
    std::array::from_fn(|i| &(&a[i] * c) - &(&b[i] * d))
}

/// Whether `sqrt(n)` takes every square out of `n > 0`. It only looks for
/// primes up to 2**15; with a greater one twice in `n`, what is left in the
/// root would depend on how `solve` came to it.
fn is_plain(n: &Int) -> bool {
    let mut n = n.clone();
    let limit = 1i64 << 15;
    for p in std::iter::once(2).chain((3..=limit).step_by(2)) {
        if n < limit * limit {
            return true;
        }
        let p = Int::from(p);
        while let Ok((q, r)) = n.div_mod(&p)
            && r.is_zero()
        {
            n = q;
        }
    }
    n < limit * limit || rsympy_ntheory::isprime(&n)
}

/// The real roots of `a*t**2 + b*t + c`, expanded, and whether they are
/// rational; `None` if every number is one.
fn roots(a: &Rational, b: &Rational, c: &Rational) -> Option<(Vec<Expr>, bool)> {
    let div = |x: &Rational, y: &Rational| x.div(y).expect("not zero");
    if a.is_zero() {
        if b.is_zero() {
            return (!c.is_zero()).then_some((vec![], true));
        }
        return Some((vec![Expr::from_rational(&-&div(c, b))], true));
    }
    let two_a = a * &Rational::from(2);
    let mid = Expr::from_rational(&-&div(b, &two_a));
    let d = &(b * b) - &(&(a * c) * &Rational::from(4));
    if d.is_negative() {
        return Some((vec![], true));
    }
    if !d.is_zero() && !(is_plain(d.numer()) && is_plain(d.denom())) {
        return None;
    }
    let r = sqrt(&Expr::from_rational(&d)) / Expr::from_rational(&two_a);
    let rational = r.is_Rational();
    if d.is_zero() {
        return Some((vec![mid], true));
    }
    Some((vec![&mid - &r, mid + r], rational))
}

fn expand(e: &Expr) -> Expr {
    e.expand(true, &Hints::default())
}

/// The points of the conic `e` on the line `l`.
fn on_line(e: &Conic, l: &Conic) -> Option<Vec<[Expr; 2]>> {
    let (a, b, c) = (&l[3], &l[4], &l[5]);
    // one coordinate, `w`, by the other: w = m*v + n
    let swap = b.is_zero();
    if swap && a.is_zero() {
        return (!c.is_zero()).then(Vec::new);
    }
    let [vv, vw, ww, v, w] = match swap {
        false => [&e[0], &e[1], &e[2], &e[3], &e[4]],
        true => [&e[2], &e[1], &e[0], &e[4], &e[3]],
    };
    let (a, b) = if swap { (b, a) } else { (a, b) };
    let m = -&a.div(b).expect("not zero");
    let n = -&c.div(b).expect("not zero");
    let two = Rational::from(2);
    let sq = &(vv + &(vw * &m)) + &(&(ww * &m) * &m);
    let lin = &(&(vw * &n) + &(&(&(ww * &m) * &n) * &two)) + &(v + &(w * &m));
    let con = &(&(&(ww * &n) * &n) + &(w * &n)) + &e[5];
    let (vs, _) = roots(&sq, &lin, &con)?;
    let (m, n) = (Expr::from_rational(&m), Expr::from_rational(&n));
    let points = vs.into_iter().map(|v| {
        let w = expand(&(&m * &v + &n));
        if swap { [w, v] } else { [v, w] }
    });
    Some(points.collect())
}

/// The real points where the conics `e` and `o` meet, in any order.
///
/// `None` where they are not known here: a quartic, or solutions that `solve`
/// may give in another form (those of two conics with a common axis where a
/// coordinate that has to be put into an equation is not rational).
fn meet(e: &Conic, o: &Conic) -> Option<Vec<[Expr; 2]>> {
    // the same quadratic part: they meet on a line
    let lead = (0..3).find(|&i| !e[i].is_zero())?;
    let l = combine(o, &e[lead], e, &o[lead]);
    if l[..3].iter().all(Rational::is_zero) {
        return on_line(e, &l);
    }
    if !e[1].is_zero() || !o[1].is_zero() {
        return None;
    }
    // without v**2 and v, `v` is x (0) or y (2)
    for v in [0, 2] {
        if e[v].is_zero() || o[v].is_zero() {
            continue;
        }
        let r = combine(o, &e[v], e, &o[v]);
        let w = 2 - v;
        let line = |i: usize| 3 + i / 2;
        if !r[line(v)].is_zero() {
            continue;
        }
        let (ws, rational) = roots(&r[w], &r[line(w)], &r[5])?;
        if !rational {
            continue;
        }
        let mut points = Vec::new();
        for t in ws {
            let t = t.as_rational()?;
            let c = &(&(&(&e[w] * &t) + &e[line(w)]) * &t) + &e[5];
            let (vs, rational) = roots(&e[v], &e[line(v)], &c)?;
            if v == 2 && !rational {
                return None;
            }
            let t = Expr::from_rational(&t);
            points.extend(vs.into_iter().map(|p| match v {
                0 => [p, t.clone()],
                _ => [t.clone(), p],
            }));
        }
        return Some(points);
    }
    None
}

/// `solve([e, o], [x, y], set=True)[1]` for real `x` and `y`.
pub(crate) fn intersect(e: &Expr, o: &Expr, x: &Expr, y: &Expr) -> Option<Vec<Vec<Expr>>> {
    let points = meet(&conic(e, x, y)?, &conic(o, x, y)?)?;
    Some(points.into_iter().map(Vec::from).collect())
}

/// `solve(eqs, t)` where one equation is linear and another quadratic, with
/// rational coefficients: the solution, or `Some(None)` if there is none.
/// `None` for other equations.
pub(crate) fn solve_quadratics(eqs: &[Expr], t: &Expr) -> Option<Option<Expr>> {
    // (any other symbol makes it no conic)
    let polys: Option<Vec<Conic>> = eqs.iter().map(|e| conic(e, t, t)).collect();
    let polys = polys?;
    if polys.iter().all(|p| p[0].is_zero()) {
        return None;
    }
    let line = polys.iter().find(|p| p[0].is_zero() && !p[3].is_zero())?;
    let v = -&line[5].div(&line[3]).expect("not zero");
    let zero = |p: &Conic| (&(&(&(&p[0] * &v) + &p[3]) * &v) + &p[5]).is_zero();
    Some(polys.iter().all(zero).then(|| Expr::from_rational(&v)))
}

/// `solve([slope - dydx, eq], [x, y])` of `Ellipse.tangent_lines`: the
/// points of the ellipse `eq` whose tangent goes through `p`, but for those
/// with a zero denominator in the first equation.
pub(crate) fn tangent_points(eq: &Expr, p: &Expr, x: &Expr, y: &Expr) -> Option<Vec<Vec<Expr>>> {
    let e = conic(eq, x, y)?;
    let (px, py) = (p.arg(0).as_rational()?, p.arg(1).as_rational()?);
    // the polar line of p
    let half = Rational::new(Int::from(1), Int::from(2)).expect("not zero");
    let (b, c) = (&e[3] * &half, &e[4] * &half);
    let polar: Conic = [
        zero(),
        zero(),
        zero(),
        &(&e[0] * &px) + &b,
        &(&e[2] * &py) + &c,
        &(&(&b * &px) + &(&c * &py)) + &e[5],
    ];
    let center = Expr::from_rational(&-&c.div(&e[2]).ok()?);
    let mut points = on_line(&e, &polar)?;
    points.retain(|t| t[1] != center && t[0] != *p.arg(0));
    let tuples = points
        .into_iter()
        .map(|t| crate::containers::tuple(t.into()));
    let mut sorted: Vec<Expr> = tuples.collect();
    crate::compare::sorted_default(&mut sorted);
    Some(sorted.into_iter().map(|t| t.args().to_vec()).collect())
}
