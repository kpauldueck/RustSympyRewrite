//! `sympy.discrete`: transforms, convolutions and linear recurrences of
//! lists of numbers or expressions.

use rsympy_num::Int;

use crate::basic::{self, Pattern};
use crate::error::not_ported;
use crate::evalf::evalf;
use crate::expand::expand_mul;
use crate::expr::Expr;
use crate::functions::{cos, sin};
use crate::generated::Tag;
use crate::numbers::s;
use crate::ops::{add, div, mul, sub};

use super::super::eval::{Args, is_plain, sympify_expr, type_error, type_name};
use super::super::routes::{as_int, expr, flag, given};
use super::*;

type Exprs = Vec<Expr>;

/// The items of a sequence (`iterable(seq)`).
fn sequence(o: &Obj, what: &str) -> Vec<Obj> {
    match o {
        Obj::List(_) | Obj::Tuple(_) => items(o),
        Obj::Expr(e) if e.is_cls(crate::generated::ClassId::Tuple) => items(o),
        Obj::Int(_) | Obj::Str(_) | Obj::None | Obj::Bool(_) | Obj::Float(_) => {
            type_error(format!("Expected a sequence of {what}"))
        }
        Obj::Expr(e) if e.is_a(Tag::Expr) => type_error(format!("Expected a sequence of {what}")),
        o => not_ported(format!("a {} as a sequence", type_name(o))),
    }
}

fn sympified(v: &[Obj]) -> Exprs {
    v.iter().map(sympify_expr).collect()
}

fn list(v: Exprs) -> Obj {
    Obj::list(v.into_iter().map(expr).collect())
}

/// Swaps each item with the one whose index has the same bits backwards.
fn reverse_bits<T>(a: &mut [T]) {
    let bits = a.len().trailing_zeros();
    for i in 1..a.len() {
        let j = i.reverse_bits() >> (usize::BITS - bits);
        if i < j {
            a.swap(i, j);
        }
    }
}

/// The butterflies of a fast transform: `f(a[i + j], a[i + j + hf], ut*j)`
/// gives the two new items.
fn butterflies<T>(a: &mut [T], mut f: impl FnMut(&T, &T, usize) -> (T, T)) {
    let n = a.len();
    let mut h = 2;
    while h <= n {
        let (hf, ut) = (h / 2, n / h);
        for i in (0..n).step_by(h) {
            for j in 0..hf {
                let (x, y) = f(&a[i + j], &a[i + j + hf], ut * j);
                a[i + j] = x;
                a[i + j + hf] = y;
            }
        }
        h *= 2;
    }
}

/// `_fourier_transform(seq, dps, inverse)`.
fn fourier(mut a: Exprs, dps: Option<i64>, inverse: bool) -> Exprs {
    if (a.iter()).any(|x| basic::has(x, &[Pattern::Tag(Tag::Symbol)])) {
        value_error("Expected non-symbolic coefficients");
    }
    if a.len() < 2 {
        return a;
    }
    let n = a.len().next_power_of_two();
    a.resize(n, s::zero());
    reverse_bits(&mut a);
    let size = Expr::integer(n as i64);
    let two_pi = mul(&Expr::integer(if inverse { -2 } else { 2 }), &s::pi());
    let mut ang = div(&two_pi, &size);
    if let Some(dps) = dps {
        ang = evalf(&ang, dps + 2);
    }
    let w: Exprs = (0..n / 2)
        .map(|i| {
            let x = mul(&ang, &Expr::integer(i as i64));
            add(&cos(&x), &mul(&s::imaginary_unit(), &sin(&x)))
        })
        .collect();
    butterflies(&mut a, |u, v, i| {
        let v = expand_mul(&mul(v, &w[i]), true);
        (add(u, &v), sub(u, &v))
    });
    if inverse {
        for x in &mut a {
            *x = div(x, &size);
            if let Some(dps) = dps {
                *x = evalf(x, dps);
            }
        }
    }
    a
}

/// `_number_theoretic_transform(seq, prime, inverse)`.
fn number_theoretic(a: &[Int], p: &Int, inverse: bool) -> Vec<Int> {
    if !rsympy_ntheory::isprime(p) {
        value_error("Expected prime modulus for Number Theoretic Transform");
    }
    let md = |x: &Int| x.py_mod(p).expect("a prime");
    let mut a: Vec<Int> = a.iter().map(md).collect();
    if a.is_empty() {
        return a;
    }
    let n = a.len().next_power_of_two();
    let size = Int::from(n as i64);
    if !(p - 1).py_mod(&size).expect("n > 0").is_zero() {
        value_error("Expected prime modulus of the form (m*2**k + 1)");
    }
    a.resize(n, Int::ZERO);
    if n > 1 {
        reverse_bits(&mut a);
    }
    let pow = |b: &Int, e: &Int| b.pow_mod(e, p).expect("a prime");
    let pr = crate::ctx::with_nt(|nt| rsympy_ntheory::residue::primitive_root(nt, p, true));
    let pr = ok(pr).expect("a prime has one");
    let mut rt = pow(&pr, &(p - 1).div_exact(&size));
    if inverse {
        rt = pow(&rt, &(p - 2));
    }
    let mut w = vec![Int::ONE; n / 2];
    for i in 1..n / 2 {
        w[i] = md(&(&w[i - 1] * &rt));
    }
    butterflies(&mut a, |u, v, i| {
        let v = v * &w[i];
        (md(&(u + &v)), md(&(u - &v)))
    });
    if inverse {
        let rv = pow(&size, &(p - 2));
        for x in &mut a {
            *x = md(&(&*x * &rv));
        }
    }
    a
}

/// SymPy's length for a sequence of `n` items: `2**n.bit_length()` if it is
/// no power of 2.
fn padded(n: usize) -> usize {
    n.next_power_of_two()
}

/// `_walsh_hadamard_transform(seq, inverse)`.
fn walsh_hadamard(mut a: Exprs, inverse: bool) -> Exprs {
    if a.len() < 2 {
        return a;
    }
    let n = padded(a.len());
    a.resize(n, s::zero());
    butterflies(&mut a, |u, v, _| (add(u, v), sub(u, v)));
    if inverse {
        let n = Expr::integer(n as i64);
        for x in &mut a {
            *x = div(x, &n);
        }
    }
    a
}

/// `_mobius_transform(seq, sgn, subset)`.
fn mobius(mut a: Exprs, sgn: i64, subset: bool) -> Exprs {
    if a.len() < 2 {
        return a;
    }
    let n = padded(a.len());
    a.resize(n, s::zero());
    let sgn = Expr::integer(sgn);
    let mut i = 1;
    while i < n {
        for j in 0..n {
            if (j & i != 0) == subset {
                a[j] = add(&a[j], &mul(&sgn, &a[j ^ i]));
            }
        }
        i *= 2;
    }
    a
}

/// `[expand_mul(x*y) for x, y in zip(a, b)]`.
fn products(a: &[Expr], b: &[Expr]) -> Exprs {
    (a.iter().zip(b))
        .map(|(x, y)| expand_mul(&mul(x, y), true))
        .collect()
}

/// The length of a convolution, and the power of 2 to pad to.
fn lengths(a: usize, b: usize) -> (i64, usize) {
    let m = a as i64 + b as i64 - 1;
    let n = if m > 0 { padded(m as usize) } else { 0 };
    (m, n)
}

/// `v[:m]`.
fn head<T>(mut v: Vec<T>, m: i64) -> Vec<T> {
    let keep = if m < 0 { v.len() as i64 + m } else { m };
    v.truncate(keep.max(0) as usize);
    v
}

fn pad<T: Clone>(v: &[T], n: usize, zero: T) -> Vec<T> {
    let mut v = v.to_vec();
    if v.len() < n {
        v.resize(n, zero);
    }
    v
}

fn convolution_fft(a: &[Obj], b: &[Obj], dps: Option<i64>) -> Exprs {
    let (m, n) = lengths(a.len(), b.len());
    let transformed = |v: &[Obj]| fourier(pad(&sympified(v), n, s::zero()), dps, false);
    let (a, b) = (transformed(a), transformed(b));
    head(fourier(products(&a, &b), dps, true), m)
}

fn convolution_ntt(a: &[Obj], b: &[Obj], p: &Int) -> Vec<Int> {
    let (m, n) = lengths(a.len(), b.len());
    let transformed = |v: &[Obj]| {
        let v: Vec<Int> = v.iter().map(as_int).collect();
        number_theoretic(&pad(&v, n, Int::ZERO), p, false)
    };
    let (a, b) = (transformed(a), transformed(b));
    let c: Vec<Int> = (a.iter().zip(&b))
        .map(|(x, y)| (x * y).py_mod(p).expect("a prime"))
        .collect();
    head(number_theoretic(&c, p, true), m)
}

/// The product of two sequences by way of a transform and its inverse.
fn by_transform(
    a: &[Obj],
    b: &[Obj],
    transform: impl Fn(Exprs) -> Exprs,
    inverse: impl Fn(Exprs) -> Exprs,
) -> Exprs {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let n = padded(a.len().max(b.len()));
    let a = transform(pad(&sympified(a), n, s::zero()));
    let b = transform(pad(&sympified(b), n, s::zero()));
    inverse(products(&a, &b))
}

fn convolution_fwht(a: &[Obj], b: &[Obj]) -> Exprs {
    by_transform(
        a,
        b,
        |v| walsh_hadamard(v, false),
        |v| walsh_hadamard(v, true),
    )
}

fn convolution_subset(a: &[Obj], b: &[Obj]) -> Exprs {
    if a.is_empty() || b.is_empty() {
        return vec![];
    }
    let n = padded(a.len().max(b.len()));
    let a = pad(&sympified(a), n, s::zero());
    let b = pad(&sympified(b), n, s::zero());
    (0..n)
        .map(|mask| {
            let mut c = s::zero();
            let mut smask = mask;
            loop {
                let product = mul(&a[smask], &b[mask ^ smask]);
                c = add(&c, &expand_mul(&product, true));
                if smask == 0 {
                    return c;
                }
                smask = (smask - 1) & mask;
            }
        })
        .collect()
}

/// `convolution_int(a, b)`, without the zeros at its end.
fn convolution_int(a: &[Int], b: &[Int]) -> Vec<Int> {
    if a.is_empty() || b.is_empty() {
        value_error("max() iterable argument is empty");
    }
    let mut c = vec![Int::ZERO; a.len() + b.len() - 1];
    for (i, x) in a.iter().enumerate() {
        for (j, y) in b.iter().enumerate() {
            c[i + j] = &c[i + j] + &(x * y);
        }
    }
    while c.len() > 1 && c.last().is_some_and(Int::is_zero) {
        c.pop();
    }
    c
}

/// Numerators and the common denominator, if all items are ints or
/// fractions (an `Integer` is neither for SymPy).
fn over_common(v: &[Obj]) -> Option<(Vec<Int>, Int)> {
    let mut l = Int::ONE;
    for o in v {
        match o {
            Obj::Int(_) => {}
            Obj::Expr(e) if e.is_Rational() && !e.is_Integer() => l = l.lcm(&e.q()),
            _ => return None,
        }
    }
    let numerators = v.iter().map(|o| match o {
        Obj::Expr(e) => &e.p() * &l.div_exact(&e.q()),
        o => &as_int(o) * &l,
    });
    Some((numerators.collect(), l))
}

/// `sum(ls[i::c])` for each `i` below `c`.
fn wrapped(v: Vec<Obj>, c: usize) -> Vec<Obj> {
    if c == 0 {
        return v;
    }
    (0..c)
        .map(|i| {
            v.iter()
                .skip(i)
                .step_by(c)
                .fold(int(0), |a, b| super::super::eval::binop(Kind::Add, &a, b))
        })
        .collect()
}

fn convolution(mut args: Args) -> Obj {
    let names = ["a", "b", "cycle", "dps", "prime", "dyadic", "subset"];
    let [a, b, cycle, dps, prime, dyadic, subset] = args.bind(names, 2);
    let c = cycle.map_or(Int::ZERO, |c| as_int(&c));
    if c.is_negative() {
        value_error("The length for cyclic convolution must be non-negative");
    }
    let c = c.as_usize().unwrap_or_else(|| not_ported("a huge cycle"));
    let (dps, prime) = (given(dps), given(prime));
    let (dyadic, subset) = (flag(dyadic, false), flag(subset, false));
    let kinds = [dps.is_some(), prime.is_some(), dyadic, subset];
    if kinds.iter().filter(|k| **k).count() > 1 {
        type_error("Ambiguity in determining the type of convolution");
    }
    let (a, b) = (lists(a), lists(b));
    let v = if let Some(p) = prime {
        let p = as_int(&p);
        let v = wrapped(ints(convolution_ntt(&a, &b, &p)), c);
        let v = v
            .iter()
            .map(|x| int(as_int(x).py_mod(&p).expect("a prime")));
        return Obj::list(v.collect());
    } else if dyadic {
        exprs(convolution_fwht(&a, &b))
    } else if subset {
        exprs(convolution_subset(&a, &b))
    } else if let (Some((ia, ma)), Some((ib, mb))) = (over_common(&a), over_common(&b)) {
        let den = &ma * &mb;
        let v = convolution_int(&ia, &ib);
        if den.is_one() {
            ints(v)
        } else {
            let over = |i: Int| expr(Expr::rational(i, den.clone()));
            v.into_iter().map(over).collect()
        }
    } else {
        exprs(convolution_fft(&a, &b, dps.as_ref().map(small)))
    };
    Obj::list(wrapped(v, c))
}

fn exprs(v: Exprs) -> Vec<Obj> {
    v.into_iter().map(expr).collect()
}

/// The items of an argument that SymPy copies and extends: a list.
fn lists(o: Option<Obj>) -> Vec<Obj> {
    match required(o) {
        Obj::List(l) => l.borrow().clone(),
        // (a number or a symbol has no items to copy)
        Obj::Expr(e) if is_plain(&e) && e.truthy() => {
            type_error(format!("'{}' object is not subscriptable", e.class_name()))
        }
        o => not_ported(format!("a convolution of a {}", type_name(&o))),
    }
}

/// `linrec(coeffs, init, n)`.
fn linrec(coeffs: &Obj, init: &Obj, n: &Obj) -> Obj {
    if !coeffs.truthy() {
        return expr(s::zero());
    }
    let c = sequence(coeffs, "coefficients for the recurrence");
    let b = sequence(init, "values for the initialization of the recurrence");
    let n = as_int(n);
    if n.is_negative() {
        value_error("Point of evaluation of recurrence must be a non-negative integer");
    }
    let (c, b) = (sympified(&c), sympified(&b));
    let k = c.len();
    if b.len() > k {
        type_error("Count of initial values should not exceed the order of the recurrence");
    }
    let b = pad(&b, k, s::zero());
    if let Some(n) = n.as_usize().filter(|n| *n < k) {
        return expr(b[n].clone());
    }
    let u = linrec_coeffs(&c, &n);
    let terms = products_plain(&u, &b);
    let (last, rest) = terms.split_last().expect("k > 0");
    expr(rest.iter().fold(last.clone(), |a, t| add(&a, t)))
}

/// `linrec_coeffs(c, n)`.
pub(crate) fn linrec_coeffs(c: &[Expr], n: &Int) -> Exprs {
    let k = c.len();
    if k == 0 || n.is_negative() {
        not_ported("linrec_coeffs that recurs for ever");
    }
    let square_and_reduce = |u: &[Expr], offset: usize| {
        let mut w = vec![s::zero(); 2 * u.len() - 1 + offset];
        for (i, p) in u.iter().enumerate() {
            for (j, q) in u.iter().enumerate() {
                w[offset + i + j] = add(&w[offset + i + j], &mul(p, q));
            }
        }
        for j in (k..w.len()).rev() {
            for i in 0..k {
                w[j - i - 1] = add(&w[j - i - 1], &mul(&w[j], &c[i]));
            }
        }
        w.truncate(k);
        w
    };
    // from the highest bits of n, as far as they are below k
    let mut shift = 0;
    while (n >> shift) >= k as i64 {
        shift += 1;
    }
    let mut u = vec![s::zero(); k];
    u[(n >> shift).as_usize().expect("below k")] = s::one();
    for i in (0..shift).rev() {
        u = square_and_reduce(&u, usize::from(n.bit(i)));
    }
    u
}

fn products_plain(a: &[Expr], b: &[Expr]) -> Exprs {
    a.iter().zip(b).map(|(x, y)| mul(x, y)).collect()
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let name = target.rsplit('.').next().unwrap_or_default();
    Ok(match name {
        "fft" | "ifft" => {
            let [seq, dps] = args.bind(["seq", "dps"], 1);
            let a = sequence(&required(seq), "numeric coefficients for Fourier Transform");
            let dps = given(dps).map(|d| small(&d));
            list(fourier(sympified(&a), dps, name == "ifft"))
        }
        "ntt" | "intt" => {
            let [seq, prime] = args.bind(["seq", "prime"], 2);
            let a = sequence(&required(seq), "integer coefficients");
            let p = as_int(&required(prime));
            if !rsympy_ntheory::isprime(&p) {
                value_error("Expected prime modulus for Number Theoretic Transform");
            }
            let a: Vec<Int> = a.iter().map(as_int).collect();
            int_list(number_theoretic(&a, &p, name == "intt"))
        }
        "fwht" | "ifwht" => {
            let [seq] = args.bind(["seq"], 1);
            let a = sequence(&required(seq), "coefficients for Walsh Hadamard Transform");
            list(walsh_hadamard(sympified(&a), name == "ifwht"))
        }
        "mobius_transform" | "inverse_mobius_transform" => {
            let [seq, subset] = args.bind(["seq", "subset"], 1);
            let a = sequence(&required(seq), "coefficients");
            let sgn = if name == "mobius_transform" { 1 } else { -1 };
            list(mobius(sympified(&a), sgn, flag(subset, true)))
        }
        "convolution" => convolution(args),
        "convolution_fft" => {
            let [a, b, dps] = args.bind(["a", "b", "dps"], 2);
            let dps = given(dps).map(|d| small(&d));
            list(convolution_fft(&lists(a), &lists(b), dps))
        }
        "convolution_ntt" => {
            let [a, b, p] = args.bind(["a", "b", "prime"], 3);
            let p = as_int(&required(p));
            int_list(convolution_ntt(&lists(a), &lists(b), &p))
        }
        "convolution_fwht" => {
            let [a, b] = args.bind(["a", "b"], 2).map(lists);
            list(convolution_fwht(&a, &b))
        }
        "convolution_subset" => {
            let [a, b] = args.bind(["a", "b"], 2).map(required);
            if !a.truthy() || !b.truthy() {
                return Ok(Obj::list(vec![]));
            }
            let what = "coefficients for convolution";
            list(convolution_subset(&sequence(&a, what), &sequence(&b, what)))
        }
        "covering_product" | "intersecting_product" => {
            let [a, b] = args.bind(["a", "b"], 2).map(lists);
            let subset = name == "covering_product";
            list(by_transform(
                &a,
                &b,
                |v| mobius(v, 1, subset),
                |v| mobius(v, -1, subset),
            ))
        }
        "convolution_int" => {
            let [a, b] = args.bind(["a", "b"], 2);
            let whole = |o| lists(o).iter().map(as_int).collect::<Vec<_>>();
            int_list(convolution_int(&whole(a), &whole(b)))
        }
        "linrec" => {
            let [c, i, n] = args.bind(["coeffs", "init", "n"], 3).map(required);
            linrec(&c, &i, &n)
        }
        "linrec_coeffs" => {
            let [c, n] = args.bind(["c", "n"], 2).map(required);
            let c = sequence(&c, "coefficients for the recurrence");
            let v = linrec_coeffs(&sympified(&c), &as_int(&n));
            Obj::list(v.into_iter().map(expr).collect())
        }
        _ => return Err(args),
    })
}
