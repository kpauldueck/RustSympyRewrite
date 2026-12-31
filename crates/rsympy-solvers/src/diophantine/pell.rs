//! The integer algorithms of `diophantine.py`: Pell's equation, Cornacchia,
//! Lagrange's descent, Holzer's reduction.

use rsympy_core::ctx::with_nt;
use rsympy_core::error::{ErrorKind, catch_kind, not_ported, raise};
use rsympy_core::mul;
use rsympy_core::power;
use rsympy_core::symbol::symbol_with;
use rsympy_num::Int;

use super::value::{TupleSet, V, igcd, isqrt, nt, range, sqrt_exact, tuple, type_error};

/// `factorint(n)`
pub(super) fn factorint(n: &Int) -> Vec<(Int, u64)> {
    with_nt(|c| {
        rsympy_ntheory::factorint(c, n, &Default::default())
            .iter()
            .map(|(p, e)| (p.clone(), e))
            .collect()
    })
}

/// `divisors(n, generator=True)`
fn divisors_unsorted(n: &V) -> Vec<V> {
    let n = n.abs().as_int();
    with_nt(|c| rsympy_ntheory::divisors_unsorted(c, &n, false))
        .into_iter()
        .map(V::from)
        .collect()
}

/// `divisors(n)`
pub(super) fn divisors(n: &V) -> Vec<V> {
    let n = n.abs().as_int();
    with_nt(|c| rsympy_ntheory::divisors(c, &n))
        .into_iter()
        .map(V::from)
        .collect()
}

/// `sqrt_mod(a, p)`
pub(super) fn sqrt_mod(a: &V, p: &V) -> Option<Int> {
    let (a, p) = (a.as_int(), p.as_int());
    nt(with_nt(|c| rsympy_ntheory::residue::sqrt_mod(c, &a, &p)))
}

/// `_remove_gcd(*x)`
pub fn remove_gcd(x: &[V]) -> Vec<V> {
    if x.len() < 2 {
        type_error("_remove_gcd(a,b,c) or _remove_gcd(*container)");
    }
    let refs: Vec<&V> = x.iter().collect();
    let g = match catch_kind(ErrorKind::ValueError, || igcd(&refs)) {
        Some(g) => g,
        None => {
            let fx: Vec<&V> = x.iter().filter(|a| !a.is_none() && a.truthy()).collect();
            if fx.len() < 2 {
                return x.to_vec();
            }
            let contents: Vec<V> = fx
                .iter()
                .map(|i| match i.expr() {
                    Some(e) => e.as_content_primitive(false, true).0.into(),
                    None => raise(
                        ErrorKind::AttributeError,
                        "object has no attribute 'as_content_primitive'",
                    ),
                })
                .collect();
            igcd(&contents.iter().collect::<Vec<_>>())
        }
    };
    if g.is_one() {
        return x.to_vec();
    }
    x.iter().map(|i| i.fdiv(g.clone())).collect()
}

/// `_rational_pq(a, b)`
pub fn rational_pq(a: &V, b: &V) -> (V, V) {
    two(remove_gcd(&[b.sign() * a, b.abs()]))
}

pub(super) fn two(v: Vec<V>) -> (V, V) {
    let [a, b] = v.try_into().expect("two values");
    (a, b)
}

pub(super) fn three(v: Vec<V>) -> (V, V, V) {
    let [a, b, c] = v.try_into().expect("three values");
    (a, b, c)
}

/// `_nint_or_floor(p, q)`
pub fn nint_or_floor(p: &V, q: &V) -> V {
    let (w, r) = p.divmod(q);
    if r.abs().le(q.abs().fdiv(2)) {
        w
    } else {
        w + 1
    }
}

/// `_odd(i)`
pub fn odd(i: &V) -> bool {
    !(i % 2).equals(0)
}

/// `_even(i)`
pub fn even(i: &V) -> bool {
    (i % 2).equals(0)
}

/// `divisible(a, b)`
pub fn divisible(a: &V, b: &V) -> bool {
    !(a % b).truthy()
}

/// `base_solution_linear(c, a, b, t)`; None for `(None, None)`.
pub fn base_solution_linear(c: &V, a: &V, b: &V, t: Option<&V>) -> Option<(V, V)> {
    let (a, b, c) = three(remove_gcd(&[a.clone(), b.clone(), c.clone()]));
    let signed = |t: &V| if b.lt(0) { -t } else { t.clone() };
    if c.equals(0) {
        let Some(t) = t else {
            return Some((0.into(), 0.into()));
        };
        let t = signed(t);
        return Some((&b * &t, -&a * &t));
    }
    let (d, x0, y0) = rsympy_ntheory::gcdext(&a.abs().to_int(), &b.abs().to_int());
    let x0 = V::from(x0) * a.sign();
    let y0 = V::from(y0) * b.sign();
    if (&c % V::from(d)).truthy() {
        return None;
    }
    let Some(t) = t else {
        return Some((&c * &x0, &c * &y0));
    };
    let t = signed(t);
    Some((&c * &x0 + &b * &t, &c * &y0 - &a * &t))
}

/// `symbols("t", integer=True)`, the default parameter.
pub(super) fn default_t() -> V {
    integer_symbol("t")
}

/// `Symbol(name, integer=True)`
pub(super) fn integer_symbol(name: &str) -> V {
    symbol_with(name, &[(rsympy_core::facts::Fact::Integer, true)]).into()
}

/// `diop_DN(D, N, t)`
#[allow(non_snake_case)]
pub fn diop_DN(D: &V, N: &V, t: &V) -> Vec<(V, V)> {
    if D.lt(0) {
        if N.equals(0) {
            return vec![(0.into(), 0.into())];
        }
        if N.lt(0) {
            return vec![];
        }
        // N > 0:
        let mut sol = vec![];
        for d in divisors_unsorted(&square_factor(N)) {
            let m = N.fdiv(d.pow(2)).to_int();
            for (x, y) in cornacchia(&Int::ONE, &(-D).to_int(), &m) {
                let (x, y) = (V::from(x), V::from(y));
                sol.push((&d * &x, &d * &y));
                if D.equals(-1) {
                    sol.push((&d * &y, &d * &x));
                }
            }
        }
        return sol;
    }
    if D.equals(0) {
        if N.lt(0) {
            return vec![];
        }
        if N.equals(0) {
            return vec![(0.into(), t.clone())];
        }
        let (s, exact) = sqrt_exact(N);
        return if exact {
            vec![(s.into(), t.clone())]
        } else {
            vec![]
        };
    }
    // D > 0
    let (sD, exact) = sqrt_exact(D);
    let sD = V::from(sD);
    if exact {
        if N.equals(0) {
            return vec![(&sD * t, t.clone())];
        }
        let mut sol = vec![];
        // floor(sign(N)*(N - 1)/(2*sD)) + 1
        let stop = V::from((&(N.sign() * (N - 1)) / &(2 * &sD)).s());
        let stop = V(rsympy_core::parsing::call_global(
            "floor",
            vec![stop.0],
            vec![],
        )) + 1;
        for y in range(0, &stop) {
            let sq = D * y.pow(2) + N;
            if let Some((sq, true)) = catch_kind(ErrorKind::ValueError, || sqrt_exact(&sq)) {
                sol.push((sq.into(), y));
            }
        }
        return sol;
    }
    let n2 = N.pow(2);
    if V::from(1).lt(n2.clone()) && n2.lt(D) {
        // It is much faster to call `_special_diop_DN`.
        return special_diop_DN(D, N);
    }
    if N.equals(0) {
        return vec![(0.into(), 0.into())];
    }
    let mut sol = vec![];
    if N.abs().equals(1) {
        let mut pqa = PQa::new(&0.into(), &1.into(), D);
        let first = pqa.step();
        let (mut prev_B, mut prev_G) = (first.B, first.G);
        let mut j = 0;
        let (mut last_B, mut last_G);
        loop {
            let s = pqa.step();
            (last_B, last_G) = (s.B, s.G);
            if s.a.equals(2 * &sD) {
                break;
            }
            (prev_B, prev_G) = (last_B, last_G);
            j += 1;
        }
        if j % 2 == 1 {
            if N.equals(1) {
                sol.push((prev_G, prev_B));
            }
            return sol;
        }
        if N.equals(-1) {
            return vec![(prev_G, prev_B)];
        }
        for _ in 0..j {
            let s = pqa.step();
            (last_B, last_G) = (s.B, s.G);
        }
        return vec![(last_G, last_B)];
    }
    for f in divisors_unsorted(&square_factor(N)) {
        let m = N.fdiv(f.pow(2));
        let am = m.abs();
        let roots = {
            let (d, am) = (D.as_int(), am.as_int());
            nt(with_nt(|c| {
                rsympy_ntheory::residue::sqrt_mod_all(c, &d, &am)
            }))
        };
        for sqm in roots {
            let sqm = V::from(sqm);
            // symmetric_residue(sqm, am)
            let z = if sqm.le(am.fdiv(2)) { sqm } else { sqm - &am };
            let mut pqa = PQa::new(&z, &am, D);
            let first = pqa.step();
            let (mut prev_B, mut prev_G) = (first.B, first.G);
            for _ in 1..length(&z, &am, D) {
                let s = pqa.step();
                if s.Q.abs().equals(1) {
                    if (prev_G.pow(2) - D * prev_B.pow(2)).equals(&m) {
                        sol.push((&f * &prev_G, &f * &prev_B));
                    } else if let Some((a, b)) = diop_DN(D, &(-1).into(), t).first() {
                        sol.push((
                            &f * (&prev_G * a + &prev_B * D * b),
                            &f * (&prev_G * b + &prev_B * a),
                        ));
                    }
                    break;
                }
                (prev_B, prev_G) = (s.B, s.G);
            }
        }
    }
    sol
}

impl From<&V> for V {
    fn from(v: &V) -> V {
        v.clone()
    }
}

/// `_special_diop_DN(D, N)`, for `1 < N**2 < D` and `D` not a square.
#[allow(non_snake_case)]
pub fn special_diop_DN(D: &V, N: &V) -> Vec<(V, V)> {
    let sqrt_D = V::from(isqrt(D));
    let mut F: Vec<(V, V)> = vec![];
    for f in divisors_unsorted(&square_factor(&N.abs())) {
        F.push((N.fdiv(f.pow(2)), f));
    }
    let (mut P, mut Q) = (V::from(0), V::from(1));
    let (mut G0, mut G1) = (V::from(0), V::from(1));
    let (mut B0, mut B1) = (V::from(1), V::from(0));
    let mut solutions = vec![];
    loop {
        for _ in 0..2 {
            let a = (&P + &sqrt_D).fdiv(&Q);
            P = &a * &Q - &P;
            Q = (D - P.pow(2)).fdiv(&Q);
            (G0, G1) = (G1.clone(), &a * &G1 + &G0);
            (B0, B1) = (B1.clone(), &a * &B1 + &B0);
            let s = G1.pow(2) - D * B1.pow(2);
            if let Some((_, f)) = F.iter().find(|(k, _)| k.equals(&s)) {
                solutions.push((f * &G1, f * &B1));
            }
        }
        if Q.equals(1) {
            return solutions;
        }
    }
}

/// `list(cornacchia(a, b, m))`, in the set's order.
pub fn cornacchia(a: &Int, b: &Int, m: &Int) -> Vec<(Int, Int)> {
    let sols = cornacchia_set(a, b, m);
    let int = |v: &V| v.as_int();
    sols.iter()
        .map(|o| {
            let (x, y) = two(super::value::items(o));
            (int(&x), int(&y))
        })
        .collect()
}

/// `cornacchia(a, b, m)`
pub fn cornacchia_set(a: &Int, b: &Int, m: &Int) -> TupleSet {
    let mut sols = TupleSet::default();
    let pair = |r: Int, s: Int| tuple(&[r.into(), s.into()]);
    let root = |x: &Int| nt(rsympy_ntheory::iroot(x, 2));
    let div = |x: &Int, y: &Int| V::from(x.clone()).fdiv(y.clone()).as_int();
    let rem = |x: &Int, y: &Int| (V::from(x.clone()) % V::from(y.clone())).as_int();
    if &(a + b) > m {
        // xy = 0 must hold if there exists a solution
        if a.is_one() {
            // y = 0
            if let (s, true) = root(&div(m, a)) {
                sols.add(pair(s, Int::ZERO));
            }
            if a == b {
                // only keep one solution
                return sols;
            }
        }
        if rem(m, b).is_zero() {
            // x = 0
            if let (s, true) = root(&div(m, b)) {
                sols.add(pair(Int::ZERO, s));
            }
        }
        return sols;
    }
    // the original cornacchia
    let start = &-b * &nt(rsympy_ntheory::invert(a, m));
    let half = div(m, &Int::from(2));
    let roots = nt(with_nt(|c| {
        rsympy_ntheory::residue::sqrt_mod_iter(c, &start, m)
    }));
    for t in roots {
        let t = nt(t);
        if t < half {
            continue;
        }
        let (mut u, mut r) = (m.clone(), t);
        let mut m1;
        loop {
            m1 = m - &(a * &(&r * &r));
            if m1.is_positive() {
                break;
            }
            (u, r) = (r.clone(), rem(&u, &r));
        }
        if !rem(&m1, b).is_zero() {
            continue;
        }
        if let (mut s, true) = root(&div(&m1, b)) {
            if a == b && r < s {
                std::mem::swap(&mut r, &mut s);
            }
            sols.add(pair(r, s));
        }
    }
    sols
}

/// One item of `PQa`: `P_i, Q_i, a_i, A_i, B_i, G_i`.
#[allow(non_snake_case)]
#[derive(Clone, Debug)]
pub struct PQaItem {
    pub P: V,
    pub Q: V,
    pub a: V,
    pub A: V,
    pub B: V,
    pub G: V,
}

/// `PQa(P_0, Q_0, D)`, a generator without end.
#[allow(non_snake_case)]
pub struct PQa {
    D: V,
    sqD: V,
    A: (V, V),
    B: (V, V),
    G: (V, V),
    P_i: V,
    Q_i: V,
}

#[allow(non_snake_case)]
impl PQa {
    pub fn new(P_0: &V, Q_0: &V, D: &V) -> PQa {
        PQa {
            D: D.clone(),
            sqD: isqrt(D).into(),
            A: (1.into(), 0.into()),
            B: (0.into(), 1.into()),
            G: (Q_0.clone(), -P_0),
            P_i: P_0.clone(),
            Q_i: Q_0.clone(),
        }
    }

    pub fn step(&mut self) -> PQaItem {
        let a = (&self.P_i + &self.sqD).fdiv(&self.Q_i);
        for x in [&mut self.A, &mut self.B, &mut self.G] {
            let next = &a * &x.0 + &x.1;
            x.1 = std::mem::replace(&mut x.0, next);
        }
        let item = PQaItem {
            P: self.P_i.clone(),
            Q: self.Q_i.clone(),
            a: a.clone(),
            A: self.A.0.clone(),
            B: self.B.0.clone(),
            G: self.G.0.clone(),
        };
        self.P_i = &a * &self.Q_i - &self.P_i;
        self.Q_i = (&self.D - self.P_i.pow(2)).fdiv(&self.Q_i);
        item
    }
}

/// `diop_bf_DN(D, N, t)`
#[allow(non_snake_case)]
pub fn diop_bf_DN(D: &V, N: &V, t: &V) -> Vec<(V, V)> {
    let (D, N) = (&V::from(D.as_int()), &V::from(N.as_int()));
    let zero = || (V::from(0), V::from(0));
    let mut sol = vec![];
    let a = diop_DN(D, &1.into(), &default_t());
    let Some((u, _)) = a.first() else {
        raise(ErrorKind::IndexError, "list index out of range")
    };
    if N.equals(0) {
        if D.lt(0) {
            return vec![zero()];
        }
        if D.equals(0) {
            return vec![(0.into(), t.clone())];
        }
        let (sD, exact) = sqrt_exact(D);
        let sD = V::from(sD);
        if exact {
            return vec![(&sD * t, t.clone()), (-&sD * t, t.clone())];
        }
        return vec![zero()];
    }
    if N.abs().equals(1) {
        return diop_DN(D, N, &default_t());
    }
    // integer_nthroot(int(a/b), 2)
    let root = |a: V, b: V, minus: bool| {
        let q = V::from((&a / &b).to_int());
        sqrt_exact(&if minus { -q } else { q })
    };
    let L1: Int;
    let L2: Int;
    if N.gt(1) {
        L1 = Int::ZERO;
        L2 = &root(N * (u - 1), 2 * D, false).0 + &Int::ONE;
    } else {
        // N < -1
        let (l, exact) = root(N.clone(), D.clone(), true);
        L1 = if exact { l } else { &l + &Int::ONE };
        L2 = &root(N * (u + 1), 2 * D, true).0 + &Int::ONE;
    }
    let mut y = L1;
    while y < L2 {
        let yv = V::from(y.clone());
        let x2 = N + D * yv.pow(2);
        if let Some((x, true)) = catch_kind(ErrorKind::ValueError, || sqrt_exact(&x2)) {
            let x = V::from(x);
            sol.push((x.clone(), yv.clone()));
            if !equivalent(&x, &yv, &-&x, &yv, D, N) {
                sol.push((-x, yv));
            }
        }
        y = &y + &Int::ONE;
    }
    sol
}

/// `equivalent(u, v, r, s, D, N)`
#[allow(non_snake_case)]
pub fn equivalent(u: &V, v: &V, r: &V, s: &V, D: &V, N: &V) -> bool {
    divisible(&(u * r - D * v * s), N) && divisible(&(u * s - v * r), N)
}

/// `length(P, Q, D)`: the length of the period and of what precedes it in
/// the continued fraction of `(P + sqrt(D))/Q`.
///
/// SymPy counts the terms of `continued_fraction_periodic(P, Q, D)`. This
/// counts the same terms: the states `(p, q)` of that algorithm stand for
/// the complete quotients, which do not depend on how the number is
/// written, and shifting a negative number into (0, 1) (which it does with
/// `continued_fraction`) changes the first term only.
#[allow(non_snake_case)]
pub fn length(P: &V, Q: &V, D: &V) -> usize {
    let (mut p, mut q, mut d) = (P.as_int(), Q.as_int(), D.as_int());
    if d.is_negative() {
        raise(ErrorKind::ValueError, "expected non-negative for `d`");
    }
    if q.is_zero() {
        raise(ErrorKind::ValueError, "The denominator cannot be 0.");
    }
    let (sd, exact) = sqrt_exact(&V::from(d.clone()));
    let div = |a: &Int, b: &Int| a.floor_div(b).expect("not zero");
    if exact {
        // continued_fraction_iterator(Rational(p + sd, q))
        let (mut a, mut b) = (&p + &sd, q);
        let mut n = 0;
        while !b.is_zero() {
            n += 1;
            let r = &a - &(&div(&a, &b) * &b);
            (a, b) = (b, r);
        }
        return n;
    }
    // (p + s*sqrt(d))/q with q > 0
    let negative = q.is_negative();
    if negative {
        (p, q) = (-&p, -&q);
    }
    // floor((p + s*sqrt(d))/q), for a positive or negative q
    let floor = |p: &Int, q: &Int, d: &Int, minus: bool| -> Int {
        let r = d.isqrt().expect("positive");
        // floor(s*sqrt(d)), irrational
        let r = if minus { -&(&r + &Int::ONE) } else { r };
        if q.is_positive() {
            div(&(p + &r), q)
        } else {
            // (p + x)/q = (-p - x)/-q, and floor(-x) = -floor(x) - 1
            div(&(&-&(p + &r) - &Int::ONE), &-q)
        }
    };
    let n = floor(&p, &q, &d, negative);
    if n.is_negative() {
        p = &p - &(&n * &q);
    }
    if !(&d - &(&p * &p)).py_mod(&q).expect("not zero").is_zero() {
        d = &d * &(&q * &q);
        p = &p * &q;
        q = &q * &q;
    }
    let mut seen = rsympy_num::HashSet::default();
    while seen.insert((p.clone(), q.clone())) {
        let a = floor(&p, &q, &d, negative);
        p = &(&a * &q) - &p;
        q = div(&(&d - &(&p * &p)), &q);
    }
    seen.len()
}

/// `square_factor(a)` for an integer.
pub fn square_factor(a: &V) -> V {
    square_factor_of(&factorint(&a.as_int()))
}

/// `square_factor(f)` for the dict `f` of factors.
pub fn square_factor_of(f: &[(Int, u64)]) -> V {
    let factors = f.iter().map(|(p, e)| V::from(p.pow(e / 2)).s()).collect();
    mul::mul(factors).into()
}

/// `sqf_normal(a, b, c, steps=True)`: `sq`, `sqf`, `(a', b', c')`.
#[allow(clippy::type_complexity, non_snake_case)]
pub fn sqf_normal(a: &V, b: &V, c: &V) -> ((V, V, V), (V, V, V), (V, V, V)) {
    let abc = remove_gcd(&[a.clone(), b.clone(), c.clone()]);
    let sq: Vec<V> = abc.iter().map(square_factor).collect();
    let sqf: Vec<V> = abc.iter().zip(&sq).map(|(i, j)| i.fdiv(j.pow(2))).collect();
    let (mut A, mut B, mut C) = three(sqf.clone());
    let gcd = |a: &V, b: &V| V::from(igcd(&[a, b]));
    let pc = gcd(&A, &B);
    A = &A / &pc;
    B = &B / &pc;
    let pa = gcd(&B, &C);
    B = &B / &pa;
    C = &C / &pa;
    let pb = gcd(&A, &C);
    A = &A / &pb;
    B = &B / &pb;
    A = A * pa;
    B = B * pb;
    C = C * pc;
    (three(sq), three(sqf), (A, B, C))
}

/// `reconstruct(A, B, z)`
#[allow(non_snake_case)]
pub fn reconstruct(A: &V, B: &V, z: &V) -> V {
    let mut z = z.clone();
    for (p, e) in factorint(&igcd(&[A, B])) {
        if e != 1 {
            raise(ErrorKind::ValueError, "a and b should be square-free");
        }
        z = z * V::from(p);
    }
    z
}

/// `ldescent(A, B)`
#[allow(non_snake_case)]
pub fn ldescent(A: &V, B: &V) -> Option<(V, V, V)> {
    if A.equals(0) || B.equals(0) {
        raise(ErrorKind::ValueError, "A and B must be non-zero integers");
    }
    let unpack = |v: Option<(V, V, V)>| {
        v.unwrap_or_else(|| type_error("cannot unpack non-iterable NoneType object"))
    };
    if A.abs().gt(B.abs()) {
        let (w, y, x) = unpack(ldescent(B, A));
        return Some((w, x, y));
    }
    if A.equals(1) {
        return Some((1.into(), 1.into(), 0.into()));
    }
    if B.equals(1) {
        return Some((1.into(), 0.into(), 1.into()));
    }
    if B.equals(-1) {
        return None;
    }
    let r = V::from(sqrt_mod(A, B)?);
    let Q = (r.pow(2) - A).fdiv(B);
    if Q.equals(0) {
        return Some((r, (-1).into(), 0.into()));
    }
    for i in divisors(&Q) {
        let (d, exact) = sqrt_exact(&Q.abs().fdiv(&i));
        if exact {
            let B_0 = Q.sign() * &i;
            let (W, X, Y) = unpack(ldescent(A, &B_0));
            return Some(three(remove_gcd(&[
                -A * &X + &r * &W,
                &r * &X - &W,
                Y * B_0 * V::from(d),
            ])));
        }
    }
    None
}

/// `descent(A, B)`
#[allow(non_snake_case)]
pub fn descent(A: &V, B: &V) -> (V, V, V) {
    descent_at(A, B, 0)
}

/// `descent` `depth` calls deep: Python stops at about 1000.
#[allow(non_snake_case)]
fn descent_at(A: &V, B: &V, depth: usize) -> (V, V, V) {
    if depth > 900 {
        raise(
            ErrorKind::RecursionError,
            "maximum recursion depth exceeded",
        );
    }
    if A.abs().gt(B.abs()) {
        let (x, y, z) = descent_at(B, A, depth + 1);
        return (x, z, y);
    }
    if B.equals(1) {
        return (1.into(), 0.into(), 1.into());
    }
    if A.equals(1) {
        return (1.into(), 1.into(), 0.into());
    }
    if B.equals(-A) {
        return (0.into(), 1.into(), 1.into());
    }
    if B.equals(A) {
        let (x, z, y) = descent_at(&(-1).into(), A, depth + 1);
        return (A * y, z, x);
    }
    let w = sqrt_mod(A, B).map_or(V::NONE, V::from);
    let (x_0, z_0) = gaussian_reduce(&w, A, B);
    let t = (x_0.pow(2) - A * z_0.pow(2)).fdiv(B);
    let t_2 = square_factor(&t);
    let t_1 = t.fdiv(t_2.pow(2));
    let (x_1, z_1, y_1) = descent_at(A, &t_1, depth + 1);
    three(remove_gcd(&[
        &x_0 * &x_1 + A * &z_0 * &z_1,
        &z_0 * &x_1 + &x_0 * &z_1,
        t_1 * t_2 * y_1,
    ]))
}

/// `gaussian_reduce(w, a, b)`
pub fn gaussian_reduce(w: &V, a: &V, b: &V) -> (V, V) {
    if w.is_none() {
        type_error("unsupported operand type(s) for *: 'int' and 'NoneType'");
    }
    let a = a.abs();
    let dot = |u: &(V, V), v: &(V, V)| &u.0 * &v.0 + &a * &u.1 * &v.1;
    let mut u = (b.clone(), V::from(0));
    let mut v = if !(b * w).lt(0) {
        (w.clone(), V::from(1))
    } else {
        (-w, V::from(-1))
    };
    if b.pow(2).lt(w.pow(2) + &a) {
        std::mem::swap(&mut u, &mut v);
    }
    loop {
        let dv = dot(&v, &v);
        if !dot(&u, &u).gt(&dv) {
            break;
        }
        let k = dot(&u, &v).fdiv(&dv);
        let next = (&u.0 - &k * &v.0, &u.1 - &k * &v.1);
        u = std::mem::replace(&mut v, next);
    }
    let c = (&v.0 - &u.0, &v.1 - &u.1);
    let uu = dot(&u, &u);
    if dot(&c, &c).le(&uu) && uu.le(2 * dot(&u, &v)) {
        c
    } else {
        u
    }
}

/// `holzer(x, y, z, a, b, c)`
pub fn holzer(x: &V, y: &V, z: &V, a: &V, b: &V, c: &V) -> (V, V, V) {
    let k = if odd(c) { 2 * c } else { c.fdiv(2) };
    let small = a * b * c;
    let mut step = 0;
    let (mut x, mut y, mut z) = (x.clone(), y.clone(), z.clone());
    let (mut x_0, mut y_0, mut z_0) = (x.clone(), y.clone(), z.clone());
    loop {
        let (t1, t2, t3) = (a * x.pow(2), b * y.pow(2), c * z.pow(2));
        // check that it's a solution
        if !(&t1 + &t2).equals(&t3) {
            if step == 0 {
                raise(ErrorKind::ValueError, "bad starting solution");
            }
            break;
        }
        (x_0, y_0, z_0) = (x.clone(), y.clone(), z.clone());
        if t1.le(&small) && t2.le(&small) && t3.le(&small) {
            // Holzer condition
            break;
        }
        let Some((u, v)) = base_solution_linear(&k, &y_0, &-&x_0, None) else {
            break;
        };
        let p = -(a * &u * &x_0 + b * &v * &y_0);
        let q = c * &z_0;
        if q.equals(0) || k.equals(0) {
            not_ported("holzer: a zero denominator");
        }
        // abs(w - Rational(p, q)) <= bound/2
        let check = |w: &V, bound: i64| {
            if ((w * &q - &p).abs() * 2).gt(q.abs() * bound) {
                raise(ErrorKind::AssertionError, "");
            }
        };
        let w = if even(c) {
            let w = nint_or_floor(&p, &q);
            check(&w, 1);
            w
        } else {
            let mut w = p.fdiv(&q); // floor
            if odd(&(a * &u + b * &v + c * &w)) {
                w = w + 1;
            }
            check(&w, 2);
            w
        };
        let big_a = a * u.pow(2) + b * v.pow(2) + c * w.pow(2);
        let big_b = a * &u * &x_0 + b * &v * &y_0 + c * &w * &z_0;
        let next = |x_0: &V, u: &V| {
            let n = x_0 * &big_a - 2 * u * &big_b;
            if (&n % &k).truthy() {
                raise(ErrorKind::AssertionError, "");
            }
            V::from(n.fdiv(&k).as_int())
        };
        (x, y, z) = (next(&x_0, &u), next(&y_0, &v), next(&z_0, &w));
        step += 1;
    }
    let int = |v: V| V::from(v.to_int());
    (int(x_0), int(y_0), int(z_0))
}

/// `sqrt(x)`
pub(super) fn sqrt(x: &V) -> V {
    power::pow(&x.s(), &rsympy_core::numbers::s::half()).into()
}
