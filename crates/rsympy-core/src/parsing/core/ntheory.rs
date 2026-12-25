//! The functions of `sympy.ntheory.primetest` that [`super::super::routes`]
//! does not have.

use rsympy_ntheory as nt;
use rsympy_num::Int;

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::{Args, index};
use crate::parsing::pyobj::Obj;
use crate::parsing::routes::{as_int, sympified};

use super::{int, required};

fn i(n: i64) -> Int {
    Int::from(n)
}

/// `a % b`.
fn rem(a: &Int, b: &Int) -> Int {
    a.py_mod(b)
        .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "integer modulo by zero"))
}

fn ok<T>(r: nt::NtResult<T>) -> T {
    r.unwrap_or_else(|e| {
        let kind = match e {
            nt::NtError::Value(_) => ErrorKind::ValueError,
            nt::NtError::ZeroDivision(_) => ErrorKind::ZeroDivisionError,
        };
        raise(kind, e.to_string())
    })
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let Some(name) = target.strip_prefix("sympy.ntheory.primetest.") else {
        return Err(args);
    };
    Ok(match name {
        "is_fermat_pseudoprime" | "is_euler_pseudoprime" | "is_euler_jacobi_pseudoprime" => {
            let [n, a] = args.bind(["n", "a"], 2);
            let (n, a) = (as_int(&required(n)), as_int(&required(a)));
            let odd_or_two = || n == i(2) || !rem(&n, &i(2)).is_zero();
            Obj::Bool(match name {
                "is_euler_pseudoprime" => is_euler_pseudoprime(&n, &a),
                _ if a == Int::ONE => odd_or_two(),
                "is_fermat_pseudoprime" => ok(nt::is_fermat_prp(&n, &a)),
                _ => ok(nt::is_euler_prp(&n, &a)),
            })
        }
        "is_extra_strong_lucas_prp" => {
            let [n] = args.bind(["n"], 1);
            Obj::Bool(is_extra_strong_lucas_prp(&as_int(&required(n))))
        }
        "proth_test" => {
            let [n] = args.bind(["n"], 1);
            proth_test(&as_int(&required(n)))
        }
        "is_gaussian_prime" => {
            let [num] = args.bind(["num"], 1);
            let (a, b) = sympified(num).as_real_imag();
            let [a, b] = [a, b].map(|x| as_int(&Obj::Expr(x)).abs());
            let three = |x: &Int| nt::isprime(x) && rem(x, &i(4)) == i(3);
            Obj::Bool(if a.is_zero() {
                three(&b)
            } else if b.is_zero() {
                three(&a)
            } else {
                nt::isprime(&(&(&a * &a) + &(&b * &b)))
            })
        }
        "_lucas_extrastrong_params" | "_lucas_lehmer_primality_test" => {
            let Some(n) = args.pos.first().and_then(index).filter(Int::is_positive) else {
                return Err(args);
            };
            if name == "_lucas_extrastrong_params" {
                let (d, p, q) = extra_strong_params(&n);
                Obj::tuple(vec![int(d), int(p), int(q)])
            } else {
                match n.as_u64() {
                    Some(p) if p < 1 << 20 => Obj::Bool(lucas_lehmer(p)),
                    _ => return Err(args),
                }
            }
        }
        _ => return Err(args),
    })
}

fn is_euler_pseudoprime(n: &Int, a: &Int) -> bool {
    if *a < Int::ONE {
        raise(ErrorKind::ValueError, "a should be greater than 0");
    }
    if *n < Int::ONE {
        raise(ErrorKind::ValueError, "n should be greater than 0");
    }
    let even = rem(n, &i(2)).is_zero();
    if *n == Int::ONE {
        return false;
    }
    if *a == Int::ONE {
        return *n == i(2) || !even;
    }
    if even {
        return *n == i(2);
    }
    if n.gcd(a) != Int::ONE {
        raise(ErrorKind::ValueError, "not relatively prime");
    }
    let less = n - &Int::ONE;
    let v = ok(nt::pow_mod(a, &(&less >> 1), n));
    v == Int::ONE || v == less
}

/// `_lucas_extrastrong_params(n)`.
fn extra_strong_params(n: &Int) -> (Int, Int, Int) {
    let mut p = 3;
    loop {
        let d = i(p * p - 4);
        match ok(nt::jacobi(&d, n)) {
            -1 => return (d, i(p), Int::ONE),
            0 if !rem(&d, n).is_zero() => return (Int::ZERO, Int::ZERO, Int::ZERO),
            _ => p += 1,
        }
    }
}

fn is_extra_strong_lucas_prp(n: &Int) -> bool {
    if *n == i(2) {
        return true;
    }
    if *n < i(2) || rem(n, &i(2)).is_zero() || nt::is_square(n) {
        return false;
    }
    let (d, p, q) = extra_strong_params(n);
    if d.is_zero() {
        return false;
    }
    // remove powers of 2 from n+1 (= k * 2**s)
    let next = n + &Int::ONE;
    let s = nt::bit_scan1(&next).expect("not 0");
    let (u, mut v, _) = nt::lucas_sequence(n, &p, &q, &(&next >> s));
    let two = i(2);
    if u.is_zero() && (v == two || v == n - &two) {
        return true;
    }
    for _ in 1..s {
        if v.is_zero() {
            return true;
        }
        v = rem(&(&(&v * &v) - &two), n);
    }
    false
}

fn proth_test(n: &Int) -> Obj {
    let refuse = || -> ! { raise(ErrorKind::ValueError, "n is not Proth number") };
    if *n < i(3) {
        refuse();
    }
    let less = n - &Int::ONE;
    let m = nt::bit_scan1(&less).expect("not 0");
    let k = n >> m;
    if m < k.bit_length() {
        refuse();
    }
    let three = i(3);
    if rem(n, &three).is_zero() {
        return Obj::Bool(*n == three);
    }
    let half = n >> 1;
    let power = |a: &Int| Obj::Bool(ok(nt::pow_mod(a, &half, n)) == less);
    if !rem(&k, &three).is_zero() {
        // n % 12 == 5
        return power(&three);
    }
    // If `n` is a square number, then `jacobi(a, n) = 1` for any `a`
    if nt::is_square(n) {
        return Obj::Bool(false);
    }
    let mut a = i(5);
    while a < *n {
        match ok(nt::jacobi(&a, n)) {
            -1 => return power(&a),
            0 => return Obj::Bool(false),
            _ => a = &a + &Int::ONE,
        }
    }
    Obj::None
}

/// `_lucas_lehmer_primality_test(p)`.
fn lucas_lehmer(p: u64) -> bool {
    let m = &(&Int::ONE << p) - &Int::ONE;
    let two = i(2);
    let mut v = i(4);
    for _ in 2..p {
        v = &rem(&(&v * &v), &m) - &two;
    }
    v.is_zero()
}
