//! `sympy.ntheory`: Python's arguments and answers around the functions of
//! `rsympy-ntheory`, and the parts of the package that work on SymPy objects.

use rsympy_num::InOrder;
use std::rc::Rc;

use rsympy_ntheory::modular::{self as md, Typed};
use rsympy_ntheory::{self as nt, FactorOpts, NtCtx, ecm, qs, residue};
use rsympy_num::{Int, Rational};

use crate::ctx::with_nt;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::exprtools::{self, Exponent};
use crate::functions::{self, Hints};
use crate::generated::ClassId as C;
use crate::mul::mul_with;
use crate::ops;
use crate::power::pow_with;

use super::super::calls;
use super::super::core::sieve;
use super::super::dispatch;
use super::super::eval::{
    Args, index, is_plain, num, sympify_expr, sympify_strict, type_error, type_name,
};
use super::super::instance::Instance;
use super::super::pyobj::PyIter;
use super::super::routes::{as_int, expr, flag, given};
use super::*;

const PRIME_ELEMENT: &str = "sympy.ntheory.qs.FactorBaseElem";
const SIEVE_POLYNOMIAL: &str = "sympy.ntheory.qs.SievePolynomial";
const POINT: &str = "sympy.ntheory.ecm.Point";

/// `as_int` of a required argument.
fn need(o: Option<Obj>) -> Int {
    as_int(&required(o))
}

fn maybe(o: Option<Obj>, default: i64) -> Int {
    o.map_or(Int::from(default), |o| as_int(&o))
}

/// [`maybe`] where SymPy uses the number as it is, without `as_int`: a bool
/// is 0 or 1 then.
fn loose(o: Option<Obj>, default: i64) -> Int {
    match o {
        Some(Obj::Bool(b)) => Int::from(i64::from(b)),
        o => maybe(o, default),
    }
}

/// `int(n)`, for a number that is one already.
fn whole(o: Option<Obj>) -> Int {
    let o = required(o);
    index(&o).unwrap_or_else(|| not_ported(format!("number theory with a {}", type_name(&o))))
}

fn size(i: &Int) -> i64 {
    match i.as_i64() {
        Some(i) if i.unsigned_abs() < 1 << 40 => i,
        _ => not_ported("number theory with a number of this size"),
    }
}

/// `as_int(ceiling(a))`.
fn ceiling(o: Option<Obj>) -> Int {
    let o = required(o);
    if let Some(i) = index(&o) {
        return i;
    }
    as_int(&expr(functions::ceiling(&sympify_expr(&o))))
}

/// A number as SymPy types it: an `Integer` or an int.
fn typed(v: Vec<Typed>) -> Obj {
    Obj::list(
        v.into_iter()
            .map(|(i, sympy)| {
                if sympy {
                    expr(Expr::integer(i))
                } else {
                    Obj::Int(i)
                }
            })
            .collect(),
    )
}

/// `a % b`.
fn rem(a: &Int, b: &Int) -> Int {
    a.py_mod(b)
        .unwrap_or_else(|_| raise(ErrorKind::ZeroDivisionError, "integer modulo by zero"))
}

fn option(v: Option<Int>) -> Obj {
    v.map_or(Obj::None, Obj::Int)
}

fn int_items(o: &Obj) -> Vec<Int> {
    items(o).iter().map(as_int).collect()
}

/// [`int_items`] where SymPy does arithmetic on them without `as_int`.
fn loose_items(o: &Obj) -> Vec<Int> {
    items(o).into_iter().map(|o| loose(Some(o), 0)).collect()
}

fn set(v: Vec<Int>) -> Obj {
    Obj::set(ints(v))
}

/// `sorted(rv)`, or `rv` if a generator is asked for.
fn listed(mut v: Vec<Int>, generator: Option<Obj>) -> Obj {
    if flag(generator, false) {
        return int_iter(v.into_iter());
    }
    v.in_order();
    int_list(v)
}

fn int_iter(it: impl Iterator<Item = Int> + 'static) -> Obj {
    Obj::Iter(Rc::new(PyIter::new(it.map(Obj::Int))))
}

/// `as_int(abs(n))`.
fn magnitude(o: Option<Obj>) -> Int {
    need(o).abs()
}

fn pair((a, b): (Int, Int)) -> Obj {
    Obj::tuple(vec![Obj::Int(a), Obj::Int(b)])
}

pub(super) fn call(target: &str, mut args: Args) -> Result<Obj, Args> {
    let name = &target["sympy.ntheory.".len()..];
    if ["factor_.", "ecm.", "qs."]
        .iter()
        .any(|m| name.starts_with(m))
    {
        // (they look for primes in the sieve)
        sieve::used();
    }
    Ok(match name {
        t if t.starts_with("elliptic_curve.") => return super::elliptic::call(t, args),
        // ------------------------------------------------ deprecated
        "factor_.totient"
        | "factor_.reduced_totient"
        | "factor_.divisor_sigma"
        | "factor_.udivisor_sigma"
        | "factor_.primenu"
        | "factor_.primeomega"
        | "generate.primepi"
        | "partitions_.npartitions"
        | "residue_ntheory.legendre_symbol"
        | "residue_ntheory.jacobi_symbol"
        | "residue_ntheory.mobius" => {
            crate::ctx::warn_deprecated();
            let name = match name.rsplit('.').next().unwrap_or(name) {
                "npartitions" => "partition",
                name => name,
            };
            let f = format!("sympy.functions.combinatorial.numbers.{name}");
            let names: &[&str] = match name {
                "divisor_sigma" | "udivisor_sigma" => &["n", "k"],
                "legendre_symbol" => &["a", "p"],
                "jacobi_symbol" => &["m", "n"],
                "partition" => &["n", "verbose"],
                _ => &["n"],
            };
            let mut v = Vec::new();
            for (i, key) in names.iter().enumerate() {
                match args.take(key).or_else(|| args.pos.get(i).cloned()) {
                    Some(x) => v.push(x),
                    // (`divisor_sigma(n, k=1)` hands its k on)
                    None if i == 1 && name.ends_with("sigma") => v.push(int(1)),
                    None if i == 1 && !name.ends_with("symbol") => {}
                    None => type_error(format!("{name}() missing an argument")),
                }
            }
            if args.pos.len() > names.len() || !args.kw.is_empty() {
                type_error(format!("{name}() got an unexpected argument"));
            }
            if name == "partition" {
                v.truncate(1);
            }
            dispatch::call(&dispatch::object(&f, true), v, vec![])
        }
        // ------------------------------------------------ generate
        "generate.primerange" => {
            let [a, b] = args.bind(["a", "b"], 1);
            let (a, b) = match b {
                None | Some(Obj::None) => (Int::from(2), whole(a)),
                b => (whole(a), whole(b)),
            };
            int_list(nt::primerange(&a, &b))
        }
        "generate.prime" => {
            let [n] = args.bind(["nth"], 1);
            let n = need(n);
            let p = ok(nt::prime(&n));
            sieve::grow_for(size(&n));
            Obj::Int(p)
        }
        "generate._primepi" => {
            let [n] = args.bind(["n"], 1);
            Obj::Int(nt::primepi(&whole(n)))
        }
        "generate.prevprime" => {
            let [n] = args.bind(["n"], 1);
            Obj::Int(ok(nt::prevprime(&ceiling(n))))
        }
        "generate.randprime" => {
            let [a, b] = args.bind(["a", "b"], 2);
            let (a, b) = (whole(a), whole(b));
            option(ok(with_nt(|c| nt::randprime(c, &a, &b))))
        }
        "generate.primorial" => {
            let [n, nth] = args.bind(["n", "nth"], 1);
            let nth = flag(nth, true);
            let n = match required(n) {
                // int(n)
                Obj::Expr(e) if !nth && e.is_number() => {
                    let e = crate::functions::call(C::Floor, vec![e]);
                    need(Some(expr(e)))
                }
                n => need(Some(n)),
            };
            Obj::Int(ok(nt::primorial(&n, nth)))
        }
        "generate.composite" => {
            let [n] = args.bind(["nth"], 1);
            Obj::Int(ok(nt::composite(&need(n))))
        }
        "generate.compositepi" => {
            let [n] = args.bind(["n"], 1);
            Obj::Int(nt::compositepi(&whole(n)))
        }
        "generate.Sieve" => {
            let [n] = args.bind(["sieve_interval"], 0);
            if !maybe(n, 1_000_000).is_positive() {
                value_error("sieve_interval should be a positive integer");
            }
            not_ported("another Sieve than sympy.sieve")
        }
        // ------------------------------------------------ primetest
        "primetest.is_euler_pseudoprime" => {
            let [n, a] = args.bind(["n", "a"], 2);
            Obj::Bool(ok(nt::is_euler_pseudoprime(&need(n), &need(a))))
        }
        "primetest.is_fermat_pseudoprime" | "primetest.is_euler_jacobi_pseudoprime" => {
            let [n, a] = args.bind(["n", "a"], 2);
            let (n, a) = (need(n), need(a));
            Obj::Bool(if a.is_one() {
                n == 2 || n.is_odd()
            } else if name == "primetest.is_fermat_pseudoprime" {
                ok(nt::is_fermat_prp(&n, &a))
            } else {
                ok(nt::is_euler_prp(&n, &a))
            })
        }
        "primetest._lucas_extrastrong_params" => {
            let [n] = args.bind(["n"], 1);
            let v = ok(nt::lucas_extrastrong_params(&need(n)));
            Obj::tuple(ints(v))
        }
        "primetest._lucas_lehmer_primality_test" => {
            let [p] = args.bind(["p"], 1);
            Obj::Bool(nt::lucas_lehmer_primality_test(size(&need(p)).max(0) as u64))
        }
        "primetest.is_gaussian_prime" => {
            let [num] = args.bind(["num"], 1);
            let (a, b) = sympify_expr(&required(num)).as_real_imag();
            let part = |x: Expr| super::super::utilities::as_int(&Obj::Expr(x), false).abs();
            let (a, b) = (part(a), part(b));
            let alone = |b: &Int| nt::isprime(b) && rem(b, &Int::from(4)) == 3;
            Obj::Bool(if a.is_zero() {
                alone(&b)
            } else if b.is_zero() {
                alone(&a)
            } else {
                nt::isprime(&(&(&a * &a) + &(&b * &b)))
            })
        }
        "primetest.is_extra_strong_lucas_prp" => {
            let [n] = args.bind(["n"], 1);
            Obj::Bool(ok(nt::is_extra_strong_lucas_prp(&need(n))))
        }
        "primetest.proth_test" => {
            let [n] = args.bind(["n"], 1);
            ok(nt::proth_test(&need(n))).map_or(Obj::None, Obj::Bool)
        }
        "primetest.is_mersenne_prime" => {
            let [n] = args.bind(["n"], 1);
            Obj::Bool(nt::is_mersenne_prime(&need(n)))
        }
        // ------------------------------------------------- factor_
        t if t.starts_with("factor_.") => return factor(&t["factor_.".len()..], args),
        // ------------------------------------------------- residue_ntheory
        t if t.starts_with("residue_ntheory.") => {
            return residues(&t["residue_ntheory.".len()..], args);
        }
        // ------------------------------------------------- modular
        "modular.crt" => {
            let [m, v, symmetric, check] = args.bind(["m", "v", "symmetric", "check"], 2);
            let (m, v) = (int_items(&required(m)), int_items(&required(v)));
            ok(md::crt(&m, &v, flag(symmetric, false), flag(check, true))).map_or(Obj::None, pair)
        }
        "modular.crt1" => {
            let [m] = args.bind(["m"], 1);
            let (p, e, s) = ok(md::gf_crt1(&int_items(&required(m))));
            Obj::tuple(vec![Obj::Int(p), int_list(e), int_list(s)])
        }
        "modular.crt2" => {
            let [m, v, mm, e, s, symmetric] = args.bind(["m", "v", "mm", "e", "s", "symmetric"], 5);
            let [m, v, e, s] = [m, v, e, s].map(|o| loose_items(&required(o)));
            let mm = need(mm);
            let mut r = ok(md::gf_crt2(&v, &m, &mm, &e, &s));
            if flag(symmetric, false) {
                r = md::symmetric_residue(&r, &mm);
            }
            pair((r, mm))
        }
        "modular.symmetric_residue" => {
            let [a, m] = args.bind(["a", "m"], 2);
            Obj::Int(md::symmetric_residue(&whole(a), &whole(m)))
        }
        "modular.solve_congruence" => {
            let symmetric = flag(args.take("symmetric"), false);
            let check = flag(args.take("check"), true);
            args.kw.clear();
            let pairs: Vec<(Int, Int)> = (args.pos.iter())
                .map(|p| match int_items(p).as_slice() {
                    [r, m] => (r.clone(), m.clone()),
                    _ => value_error("not enough values to unpack (expected 2)"),
                })
                .collect();
            ok(md::solve_congruence(&pairs, symmetric, check)).map_or(Obj::None, pair)
        }
        // ------------------------------------------------- multinomial
        "multinomial.binomial_coefficients" => {
            let [n] = args.bind(["n"], 1);
            coefficients(nt::binomial_coefficients(size(&need(n))))
        }
        "multinomial.binomial_coefficients_list" => {
            let [n] = args.bind(["n"], 1);
            int_list(nt::binomial_row(size(&need(n))))
        }
        "multinomial.multinomial_coefficients" => {
            let [m, n] = args.bind(["m", "n"], 2);
            let (m, n) = (size(&need(m)), size(&need(n)));
            if m < 0 {
                not_ported("multinomial coefficients of less than no variables");
            }
            if n < 0 {
                not_ported("multinomial coefficients of a negative power");
            }
            coefficients(nt::multinomial_coefficients(m as usize, n))
        }
        "multinomial.multinomial_coefficients_iterator" => {
            let [m, n, tuple] = args.bind(["m", "n", "_tuple"], 2);
            if tuple.is_some() {
                not_ported("multinomial_coefficients_iterator with _tuple");
            }
            let (m, n) = (size(&need(m)), size(&need(n)));
            if m < 0 {
                not_ported("multinomial coefficients of less than no variables");
            }
            if n < 0 {
                not_ported("multinomial coefficients of a negative power");
            }
            Obj::list(
                nt::multinomial_coefficients_iterator(m as usize, n)
                    .into_iter()
                    .map(|(k, v)| Obj::tuple(vec![Obj::tuple(ints(k)), Obj::Int(v)]))
                    .collect(),
            )
        }
        // ------------------------------------------------- bbp_pi, digits
        "bbp_pi.pi_hex_digits" => {
            let [n, prec] = args.bind(["n", "prec"], 1);
            let (n, prec) = (need(n), maybe(prec, 14));
            Obj::str(&ok(nt::pi_hex_digits(size(&n), size(&prec))))
        }
        "digits.digits" => {
            let [n, b, digits] = args.bind(["n", "b", "digits"], 1);
            let b = maybe(b, 10);
            let digits = given(digits).map(|d| small(&d));
            int_list(ok(nt::digits(&need(n), &b, digits)))
        }
        "digits.count_digits" => {
            let [n, b] = args.bind(["n", "b"], 1);
            let b = maybe(b, 10);
            let counts = ok(nt::count_digits(&need(n), &b));
            let counts = counts.into_iter().map(|(d, n)| (Obj::Int(d), int(n)));
            super::facts::default_dict("int", counts.collect())
        }
        "digits.is_palindromic" => {
            let [n, b] = args.bind(["n", "b"], 1);
            let b = maybe(b, 10);
            Obj::Bool(ok(nt::is_palindromic(&need(n), &b)))
        }
        // ------------------------------------------------- fractions
        "egyptian_fraction.egyptian_fraction" => egyptian_fraction(args),
        "egyptian_fraction.egypt_harmonic" => {
            let [r] = args.bind(["r"], 1);
            let r = crate::parsing::eval::sympify_expr(&required(r));
            let Some(r) = r.as_rational() else {
                not_ported("egypt_harmonic of what is no Rational");
            };
            let (parts, left) = egypt_harmonic(r);
            let parts = parts.into_iter().map(|i| expr(Expr::integer(i)));
            Obj::tuple(vec![
                Obj::list(parts.collect()),
                expr(Expr::from_rational(&left)),
            ])
        }
        "egyptian_fraction.egypt_greedy"
        | "egyptian_fraction.egypt_graham_jewett"
        | "egyptian_fraction.egypt_takenouchi"
        | "egyptian_fraction.egypt_golomb" => {
            let [x, y] = args.bind(["x", "y"], 2).map(required);
            // (the numbers keep the type of the arguments, but for the ints
            // that golomb works with)
            let sympy = matches!(y, Obj::Expr(_)) || matches!(x, Obj::Expr(_));
            let (x, y) = (whole(Some(x)), whole(Some(y)));
            let v = match name {
                "egyptian_fraction.egypt_greedy" => nt::egypt_greedy(&x, &y),
                "egyptian_fraction.egypt_graham_jewett" => {
                    nt::egypt_graham_jewett(natural(&x, name), &y)
                }
                "egyptian_fraction.egypt_takenouchi" => nt::egypt_takenouchi(natural(&x, name), &y),
                _ => ok(nt::egypt_golomb(&x, &y)),
            };
            match sympy {
                true => Obj::list(v.into_iter().map(|i| expr(Expr::integer(i))).collect()),
                false => int_list(v),
            }
        }
        "continued_fraction.continued_fraction" => {
            let [a] = args.bind(["a"], 1);
            continued_fraction(&sympify_strict(&required(a)))
        }
        "continued_fraction.continued_fraction_periodic" => {
            let [p, q, d, s] = args.bind(["p", "q", "d", "s"], 2);
            continued_fraction_periodic(need(p), need(q), maybe(d, 0), maybe(s, 1))
        }
        "continued_fraction.continued_fraction_iterator" => {
            let [x] = args.bind(["x"], 1);
            iterator(&number(&required(x)))
        }
        "continued_fraction.continued_fraction_convergents" => {
            let [cf] = args.bind(["cf"], 1);
            let cf = required(cf);
            let list = match &cf {
                Obj::List(l) => Some(l.borrow().clone()),
                Obj::Tuple(t) => Some(t.to_vec()),
                _ => None,
            };
            if list.as_ref().is_some_and(Vec::is_empty) {
                raise(ErrorKind::IndexError, "list index out of range");
            }
            // if isinstance(cf[-1], list): the last one goes round for ever
            let period = match list.as_ref().and_then(|v| v.last()) {
                Some(Obj::List(period)) => period.borrow().clone(),
                _ => vec![],
            };
            let terms: Box<dyn Iterator<Item = Obj>> = match list {
                Some(mut v) => {
                    if matches!(v.last(), Some(Obj::List(_))) {
                        v.pop();
                    }
                    Box::new(v.into_iter().chain(period.into_iter().cycle()))
                }
                // (a generator, taken one by one)
                None => super::super::pyrun::items(&cf),
            };
            Obj::iter(convergents(terms.map(|o| number(&o))).map(expr))
        }
        "continued_fraction.continued_fraction_reduce" => {
            let [cf] = args.bind(["cf"], 1);
            continued_fraction_reduce(&required(cf))
        }
        // ------------------------------------------------- partitions_
        "partitions_._partition" | "partitions_._partition_rec" => {
            let [n] = args.bind(["n"], 1);
            Obj::Int(functions::partitions::partition(&whole(n)))
        }
        // ------------------------------------------------- ecm, qs
        "ecm.ecm" => {
            let [n, b1, b2, curves, seed] = args.bind(["n", "B1", "B2", "max_curve", "seed"], 1);
            let n = need(n);
            let (b1, b2) = (maybe(b1, 10000), maybe(b2, 100_000));
            let (curves, seed) = (maybe(curves, 200), maybe(seed, 1234));
            set(ok(with_nt(|c| nt::ecm(c, &n, &b1, &b2, &curves, &seed))))
        }
        "ecm.Point" => {
            let v = (args.bind(["x_cord", "z_cord", "a_24", "mod"], 4)).map(required);
            point(v)
        }
        "qs.qs" | "qs.qs_factor" => {
            let [n, bound, m, error, seed] =
                args.bind(["N", "prime_bound", "M", "ERROR_TERM", "seed"], 3);
            let (n, bound, m) = (whole(n), whole(bound), size(&whole(m)));
            let (error, seed) = (float(error, 25.0), maybe(seed, 1234));
            let f = ok(with_nt(|c| {
                qs::qs_factor(c, &n, &bound, m as usize, error, &seed, &|v| {
                    let mut set = crate::py::PyIntSet::new();
                    v.into_iter().for_each(|p| set.add(p));
                    set.iter().cloned().collect()
                })
            }));
            if name == "qs.qs" {
                set(f.keys().cloned().collect())
            } else {
                factors(&f)
            }
        }
        "qs.SievePolynomial" => {
            let [a, b, n] = args.bind(["a", "b", "N"], 3).map(whole);
            polynomial_obj(qs::SievePolynomial::new(&a, &b, &n))
        }
        "qs.FactorBaseElem" => {
            let [p, t, l] = args.bind(["prime", "tmem_p", "log_p"], 3).map(required);
            prime_element(p, t, l)
        }
        "qs._generate_factor_base" => {
            let [bound, n] = args.bind(["prime_bound", "n"], 2).map(whole);
            let (i1000, i5000, base) = ok(with_nt(|c| qs::generate_factor_base(c, &bound, &n)));
            let index = |i: Option<i64>| i.map_or(Obj::None, int);
            let base = (base.into_iter())
                .map(|f| prime_element(Obj::Int(f.prime), Obj::Int(f.tmem_p), int(f.log_p)));
            Obj::tuple(vec![index(i1000), index(i5000), Obj::list(base.collect())])
        }
        "qs._generate_polynomial" => polynomials(args),
        "qs._gen_sieve_array" => {
            let [m, base] = args.bind(["M", "factor_base"], 2);
            let base = factor_base(&required(base));
            int_list(qs::gen_sieve_array(size(&whole(m)) as usize, &base))
        }
        "qs._check_smoothness" => {
            let [num, base] = args.bind(["num", "factor_base"], 2);
            pair(qs::check_smoothness(
                &whole(num),
                &factor_base(&required(base)),
            ))
        }
        "qs._find_factor" => {
            let [n, relations, col] = args.bind(["N", "smooth_relations", "col"], 3);
            let relations: Vec<qs::Relation> =
                (items(&required(relations)).iter()).map(relation).collect();
            int_list(qs::find_factor(
                &whole(n),
                &relations,
                size(&whole(col)) as u64,
            ))
        }
        "qs._trial_division_stage" => trial_division_stage(args),
        _ => return Err(args),
    })
}

fn coefficients(v: nt::Coefficients) -> Obj {
    dict(
        v.into_iter()
            .map(|(k, v)| (Obj::tuple(ints(k)), Obj::Int(v)))
            .collect(),
    )
}

fn float(o: Option<Obj>, default: f64) -> f64 {
    match o.as_ref().map(num) {
        None => default,
        Some(Some(super::super::eval::Num::I(i))) => i.to_f64().unwrap_or(f64::INFINITY),
        Some(Some(super::super::eval::Num::F(x))) => x,
        _ => not_ported("a number of this type"),
    }
}

// ---------------------------------------------------------------------------
// ecm and qs

fn point(v: [Obj; 4]) -> Obj {
    let [x, z, a, m] = v;
    Obj::Inst(Instance::new(
        POINT,
        Obj::None,
        vec![("x_cord", x), ("z_cord", z), ("a_24", a), ("mod", m)],
    ))
}

fn coordinates(i: &Instance) -> [Int; 4] {
    ["x_cord", "z_cord", "a_24", "mod"].map(|n| whole(i.find(n)))
}

fn as_point([x, z, a24, m]: &[Int; 4]) -> ecm::Point<'_> {
    let (x, z) = (x.clone(), z.clone());
    ecm::Point { x, z, a24, m }
}

fn point_obj(p: ecm::Point) -> Obj {
    point([p.x, p.z, p.a24.clone(), p.m.clone()].map(Obj::Int))
}

pub(super) fn point_eq(a: &Instance, b: &Instance) -> bool {
    let ([ax, az, aa, am], [bx, bz, ba, bm]) = (coordinates(a), coordinates(b));
    aa == ba && am == bm && rem(&(&ax * &bz), &am) == rem(&(&bx * &az), &am)
}

fn prime_element(p: Obj, t: Obj, l: Obj) -> Obj {
    Obj::Inst(Instance::new(
        PRIME_ELEMENT,
        Obj::None,
        vec![
            ("prime", p),
            ("tmem_p", t),
            ("log_p", l),
            ("soln1", Obj::None),
            ("soln2", Obj::None),
            ("b_ainv", Obj::None),
        ],
    ))
}

fn polynomial_obj(p: qs::SievePolynomial) -> Obj {
    Obj::Inst(Instance::new(
        SIEVE_POLYNOMIAL,
        Obj::None,
        vec![
            ("a", Obj::Int(p.a)),
            ("b", Obj::Int(p.b)),
            ("a2", Obj::Int(p.a2)),
            ("ab", Obj::Int(p.ab)),
            ("b2", Obj::Int(p.b2)),
        ],
    ))
}

/// `_generate_polynomial(N, M, factor_base, idx_1000, idx_5000, randint)`,
/// which changes the elements of the factor base as it goes on.
fn polynomials(mut args: Args) -> Obj {
    let names = ["N", "M", "factor_base", "idx_1000", "idx_5000", "randint"];
    let [n, m, base, i1000, i5000, randint] = args.bind(names, 6);
    let (n, m, base, randint) = (whole(n), whole(m), required(base), required(randint));
    let index = |o: Option<Obj>| given(o).map(|o| small(&o));
    let (i1000, i5000) = (index(i1000), index(i5000));
    let mut polys = qs::Polynomials::new(&n, &m, items(&base).len(), i1000, i5000);
    let next = move || {
        let mut elements = factor_base(&base);
        let mut draw = |a: i64, b: i64| {
            Ok(as_int(&dispatch::call(
                &randint,
                vec![int(a), int(b)],
                vec![],
            )))
        };
        let g = ok(polys.next(&mut draw, &n, &mut elements));
        let number = |v: Option<Int>| v.map_or(Obj::None, Obj::Int);
        for (o, f) in items(&base).iter().zip(elements) {
            let Obj::Inst(o) = o else {
                unreachable!("factor_base() took it")
            };
            o.set("soln1", number(f.soln1));
            o.set("soln2", number(f.soln2));
            o.set("b_ainv", f.b_ainv.map_or(Obj::None, int_list));
        }
        Some(polynomial_obj(g))
    };
    Obj::Iter(Rc::new(PyIter::new(std::iter::from_fn(next))))
}

fn factor_base(o: &Obj) -> Vec<qs::FactorBaseElem> {
    items(o)
        .iter()
        .map(|f| {
            let Obj::Inst(f) = f else {
                not_ported("a factor base of other objects")
            };
            let opt = |n: &str| f.find(n).filter(|o| !is_none(o));
            qs::FactorBaseElem {
                prime: whole(f.find("prime")),
                tmem_p: whole(f.find("tmem_p")),
                log_p: size(&whole(f.find("log_p"))),
                soln1: opt("soln1").map(|o| whole(Some(o))),
                soln2: opt("soln2").map(|o| whole(Some(o))),
                b_ainv: opt("b_ainv").map(|o| int_items(&o)),
            }
        })
        .collect()
}

fn relation(o: &Obj) -> qs::Relation {
    match int_items(o).as_slice() {
        [u, v, w] => (u.clone(), v.clone(), w.clone()),
        _ => not_ported("a relation of other than three numbers"),
    }
}

fn relation_obj((u, v, w): qs::Relation) -> Obj {
    Obj::tuple(vec![Obj::Int(u), Obj::Int(v), Obj::Int(w)])
}

fn polynomial(i: &Instance) -> qs::SievePolynomial {
    let get = |n: &str| whole(i.find(n));
    qs::SievePolynomial {
        a: get("a"),
        b: get("b"),
        a2: get("a2"),
        ab: get("ab"),
        b2: get("b2"),
    }
}

fn trial_division_stage(mut args: Args) -> Obj {
    let names = [
        "N",
        "M",
        "factor_base",
        "sieve_array",
        "sieve_poly",
        "partial_relations",
        "ERROR_TERM",
    ];
    let [n, m, base, array, poly, partial, error] = args.bind(names, 7);
    let (n, m) = (whole(n), size(&whole(m)));
    let base = factor_base(&required(base));
    let array: Vec<i64> = items(&required(array)).iter().map(small).collect();
    let Some(Obj::Inst(poly)) = poly else {
        not_ported("a sieve polynomial of another type")
    };
    let Some(Obj::Dict(partial)) = partial else {
        not_ported("partial relations of another type")
    };
    let mut known: Vec<(Int, qs::Relation)> = (partial.borrow().iter())
        .map(|(k, v)| (as_int(k), relation(v)))
        .collect();
    let (smooth, proper) = ok(qs::trial_division_stage(
        &n,
        m,
        &base,
        &array,
        &polynomial(&poly),
        &mut known,
        float(error, 25.0),
    ));
    *partial.borrow_mut() = known
        .into_iter()
        .map(|(k, v)| (Obj::Int(k), relation_obj(v)))
        .collect();
    let smooth = smooth.into_iter().map(relation_obj).collect();
    Obj::tuple(vec![Obj::list(smooth), set(proper)])
}

pub(super) fn method(i: &Rc<Instance>, name: &str, mut args: Args) -> Option<Obj> {
    Some(match (i.class_name().as_str(), name) {
        ("Point", "add") => {
            let [q, diff] = args.bind(["Q", "diff"], 2).map(|o| match o {
                Some(Obj::Inst(p)) if p.is(POINT) => coordinates(&p),
                _ => not_ported("Point.add of another object"),
            });
            point_obj(as_point(&coordinates(i)).add(&as_point(&q), &as_point(&diff)))
        }
        ("Point", "double") => {
            let [] = args.bind([], 0);
            point_obj(as_point(&coordinates(i)).double())
        }
        ("Point", "mont_ladder") => {
            let [k] = args.bind(["k"], 1);
            point_obj(as_point(&coordinates(i)).mont_ladder(&whole(k)))
        }
        ("SievePolynomial", "eval_u") => {
            let [x] = args.bind(["x"], 1);
            Obj::Int(polynomial(i).eval_u(&whole(x)))
        }
        ("SievePolynomial", "eval_v") => {
            let [x] = args.bind(["x"], 1);
            Obj::Int(polynomial(i).eval_v(&whole(x)))
        }
        _ => return None,
    })
}

// ---------------------------------------------------------------------------
// the sieve and the cache

/// A method of `sympy.sieve` or `sympy.factor_cache`.
pub(super) fn global_method(class: &str, name: &str, mut args: Args) -> Option<Obj> {
    Some(match (class, name) {
        ("Sieve", "_reset" | "extend" | "extend_to_no" | "_primerange") => {
            return sieve::shared_method(name, args);
        }
        ("Sieve", "primerange") => {
            let [a, b] = args.bind(["a", "b"], 1);
            let (a, b) = match given(b) {
                None => (Int::from(2), ceiling(a)),
                b => (ceiling(a), ceiling(b)),
            };
            if b < 100_000 {
                let range = Args::new(vec![Obj::Int(a), Obj::Int(b)], vec![]);
                return sieve::shared_method(name, range);
            }
            if a < b {
                sieve::grow(size(&b));
            }
            int_iter(nt::primerange(&a, &b).into_iter())
        }
        ("Sieve", "totientrange" | "mobiusrange") => {
            let [a, b] = args.bind(["a", "b"], 2).map(|o| size(&ceiling(o)));
            if b < 100_000 {
                let range = Args::new(vec![int(a), int(b)], vec![]);
                return sieve::shared_method(name, range);
            }
            let a = a.max(1);
            if a >= b {
                return Some(int_list::<Int>(vec![]));
            }
            let f = if name == "totientrange" {
                nt::totientrange
            } else {
                nt::mobiusrange
            };
            int_list(f(a as usize, b as usize))
        }
        ("Sieve", "search") => {
            let [n] = args.bind(["n"], 1);
            let n = need(n);
            if n < 2 {
                value_error(format!("n should be >= 2 but got: {n}"));
            }
            sieve::grow(size(&n));
            let b = nt::primepi(&n);
            let next = if nt::isprime(&n) {
                b.clone()
            } else {
                &b + &Int::ONE
            };
            pair((b, next))
        }
        ("FactorCache", "maxsize") => with_nt(|c| {
            (c.factor_cache.maxsize()).map_or(Obj::None, |n| Obj::Int(Int::from(n as i64)))
        }),
        // (nothing is asked for unless its user sets one)
        ("FactorCache", "get_external") => {
            let [_] = args.bind(["n"], 1);
            Obj::None
        }
        ("FactorCache", "cache_clear") => {
            let [] = args.bind([], 0);
            with_nt(|c| c.factor_cache.clear());
            Obj::None
        }
        ("FactorCache", "get") => {
            let [n, default] = args.bind(["n", "default"], 1);
            let n = whole(n);
            with_nt(|c| c.factor_cache.get(&n)).map_or(default.unwrap_or(Obj::None), Obj::Int)
        }
        ("FactorCache", "add") => {
            let [n, f] = args.bind(["n", "factors"], 2);
            let mut n = whole(n);
            let mut f = int_items(&required(f));
            f.in_order();
            for p in f.iter().rev() {
                cache_set(&Obj::Int(n.clone()), &Obj::Int(p.clone()));
                n = ok(nt::remove(&n, p)).0;
            }
            Obj::None
        }
        ("FactorCache", "__setitem__") => {
            let [n, f] = args.bind(["n", "factor"], 2).map(required);
            cache_set(&n, &f);
            Obj::None
        }
        ("FactorCache", "__delitem__") => {
            let [n] = args.bind(["n"], 1);
            let n = whole(n);
            if !with_nt(|c| c.factor_cache.remove(&n)) {
                raise(ErrorKind::KeyError, format!("{n} does not exist."));
            }
            Obj::None
        }
        _ => return None,
    })
}

/// `factor_cache.maxsize = n`.
pub(super) fn set_cache_size(n: &Obj) {
    let n = (!is_none(n)).then(|| small(n));
    if n.is_some_and(|n| n <= 0) {
        value_error("maxsize must be None or a non-negative integer.");
    }
    with_nt(|c| c.factor_cache.set_maxsize(n.map(|n| n as usize)));
}

pub(super) fn cache_set(n: &Obj, f: &Obj) {
    let (n, f) = (whole(Some(n.clone())), whole(Some(f.clone())));
    if !(f > 1 && f <= n && rem(&n, &f).is_zero() && nt::isprime(&f)) {
        value_error(format!("{f} is not a prime factor of {n}"));
    }
    with_nt(|c| c.factor_cache.set(&n, &f));
}

pub(super) fn cache_item(n: &Obj) -> Obj {
    let n = whole(Some(n.clone()));
    match with_nt(|c| c.factor_cache.get(&n)) {
        Some(f) => Obj::Int(f),
        None => raise(ErrorKind::KeyError, format!("{n} does not exist.")),
    }
}

pub(super) fn cache_contains(n: &Obj) -> bool {
    let n = whole(Some(n.clone()));
    with_nt(|c| c.factor_cache.contains(&n))
}

pub(super) fn sieve_item(i: &Obj) -> Obj {
    let starts_at_1 = || -> ! { raise(ErrorKind::IndexError, "Sieve indices start at 1.") };
    if let Obj::Slice(s) = i {
        let (start, stop, step) = &**s;
        let stop = as_int(stop);
        let start = if is_none(start) { 0 } else { small(start) };
        if start < 1 {
            starts_at_1();
        }
        let step = if is_none(step) { 1 } else { small(step) };
        let stop = size(&stop);
        if step < 1 || stop < 1 {
            not_ported("a slice of the sieve that goes backwards");
        }
        let primes = (start..stop)
            .step_by(step as usize)
            .map(|i| ok(nt::prime(&Int::from(i))));
        let typecode = vec![("typecode", Obj::str("L"))];
        return Obj::Inst(Instance::new(ARRAY, int_list(primes), typecode));
    }
    let n = as_int(i);
    if n < 1 {
        starts_at_1();
    }
    sieve::grow_to_no(size(&n));
    Obj::Int(ok(nt::prime(&n)))
}

pub(super) fn sieve_contains(x: &Obj) -> bool {
    match x {
        Obj::Expr(e) if !is_plain(e) => not_ported("in for the sieve and this object"),
        _ => index(x).is_some_and(|n| {
            if n >= 2 && n.is_odd() {
                // (`search(n)` makes it grow)
                sieve::grow(size(&n));
            }
            n >= 2 && nt::isprime(&n)
        }),
    }
}

// ---------------------------------------------------------------------------
// factor_

fn factors(f: &nt::Factors) -> Obj {
    dict(
        f.iter()
            .map(|(p, e)| (Obj::Int(p.clone()), int(e as i64)))
            .collect(),
    )
}

/// `Mul(*[Pow(p, e, evaluate=False) ...], evaluate=False)`, -1 in front.
pub(in crate::parsing) fn visual_factors(mut f: Vec<(Int, i64)>) -> Expr {
    if f.is_empty() {
        return s::one();
    }
    f.in_order();
    let minus = Int::from(-1);
    let mut parts = Vec::new();
    if let Some(i) = f.iter().position(|(p, _)| *p == minus) {
        f.remove(i);
        parts.push(s::negative_one());
    }
    for (p, e) in f {
        parts.push(pow_with(&Expr::integer(p), &Expr::integer(e), false));
    }
    mul_with(parts, false)
}

/// The keywords of `factorint` that `factorrat` has too.
fn factor_options(args: &mut Args) -> (FactorOpts, Option<Obj>, bool) {
    let on = |o: Option<Obj>| o.is_none_or(|v| v.truthy());
    let opts = FactorOpts {
        limit: given(args.take("limit")).map(|o| whole(Some(o))),
        use_trial: on(args.take("use_trial")),
        use_rho: on(args.take("use_rho")),
        use_pm1: on(args.take("use_pm1")),
        use_ecm: true,
        verbose: false,
    };
    if flag(args.take("verbose"), false) {
        not_ported("factorrat(verbose=True)");
    }
    let visual = args.take("visual");
    let multiple = flag(args.take("multiple"), false);
    (opts, visual, multiple)
}

/// `p` for each time it divides, `1/p` where the exponent is negative.
fn repeated(p: &Int, e: i64) -> impl Iterator<Item = Obj> {
    let o = if e > 0 {
        Obj::Int(p.clone())
    } else {
        expr(Expr::rational(Int::ONE, p.clone()))
    };
    rsympy_num::limit::repeated(o, e.unsigned_abs() as usize)
}

/// Adds `e` to the exponent of `p`.
fn bump(f: &mut Vec<(Int, i64)>, p: Int, e: i64) {
    match f.iter_mut().find(|(q, _)| *q == p) {
        Some(slot) => slot.1 += e,
        None => f.push((p, e)),
    }
}

/// `factorint(n)` for a `Mul` or a dict of factors.
pub(in crate::parsing) fn factor_product(
    n: &Obj,
    opts: &FactorOpts,
    visual: Option<&Obj>,
    multiple: bool,
) -> Obj {
    let mut f: Vec<(Int, i64)> = match n {
        Obj::Dict(d) => (d.borrow().iter())
            .map(|(k, v)| (whole(Some(k.clone())), small(v)))
            .collect(),
        Obj::Expr(e) => (e.as_powers_dict().iter())
            .map(|(k, v)| {
                let v = match v {
                    Exponent::Int(i) => Some(i.clone()),
                    Exponent::Expr(e) => e.as_int().cloned(),
                    Exponent::Float(_) => None,
                };
                match (k.as_rational().map(|k| trunc(&k)), v) {
                    (Some(k), Some(v)) => (k, small(&Obj::Int(v))),
                    _ => not_ported("factorint of a Mul with other than integers"),
                }
            })
            .fold(vec![], |mut f, (k, v)| {
                // (int(1/2) and int(1/3) are both 0)
                match f.iter_mut().find(|(q, _)| *q == k) {
                    Some(slot) => slot.1 = v,
                    None => f.push((k, v)),
                }
                f
            }),
        _ => unreachable!("a Mul or a dict"),
    };
    let keys: Vec<Int> = f.iter().map(|(k, _)| k.clone()).collect();
    for key in keys {
        if nt::isprime(&key) {
            continue;
        }
        let at = f.iter().position(|(k, _)| *k == key).expect("a key");
        let (_, e) = f.remove(at);
        for (p, v) in with_nt(|c| nt::factorint(c, &key, opts)).iter() {
            bump(&mut f, p.clone(), v as i64 * e);
        }
        // (`factordict` is the dict that was given)
        if let Obj::Dict(d) = n {
            *d.borrow_mut() = f
                .iter()
                .map(|(p, e)| (Obj::Int(p.clone()), int(*e)))
                .collect();
        }
    }
    if multiple {
        f.in_order();
        return Obj::list(f.iter().flat_map(|(p, e)| repeated(p, *e)).collect());
    }
    let shown = match visual {
        Some(v) if v.truthy() => true,
        Some(Obj::Bool(false)) => false,
        _ => matches!(n, Obj::Dict(_)),
    };
    if shown {
        return expr(visual_factors(f));
    }
    dict(f.into_iter().map(|(p, e)| (Obj::Int(p), int(e))).collect())
}

fn factorrat(mut args: Args) -> Obj {
    let (opts, visual, multiple) = factor_options(&mut args);
    let [r] = args.bind(["rat"], 1);
    let r = match r {
        Some(Obj::Expr(e)) if e.is_Rational() => e,
        _ => not_ported("factorrat of other than a Rational"),
    };
    let mut f: Vec<(Int, i64)> = (with_nt(|c| nt::factorint(c, &r.p(), &opts)).iter())
        .map(|(p, e)| (p.clone(), e as i64))
        .collect();
    for (p, e) in with_nt(|c| nt::factorint(c, &r.q(), &opts)).iter() {
        bump(&mut f, p.clone(), -(e as i64));
    }
    if f.len() > 1 {
        f.retain(|(p, _)| !p.is_one());
    }
    if multiple {
        // sorted by p, or by 1/p where the exponent is negative
        let value = |(p, e): &(Int, i64)| {
            if *e > 0 {
                Rational::from_int(p.clone())
            } else {
                Rational::new(Int::ONE, p.clone()).expect("a factor")
            }
        };
        f.in_order_by_key(value);
        return Obj::list(f.iter().flat_map(|(p, e)| repeated(p, *e)).collect());
    }
    if visual.is_some_and(|v| v.truthy()) {
        return expr(if f.is_empty() {
            mul_with(vec![], false)
        } else {
            visual_factors(f)
        });
    }
    dict(f.into_iter().map(|(p, e)| (Obj::Int(p), int(e))).collect())
}

/// A Python int or a SymPy `Rational`.
fn rational(o: &Obj) -> Option<Rational> {
    match o {
        Obj::Int(i) => Some(Rational::from_int(i.clone())),
        Obj::Expr(e) => e.as_rational(),
        _ => None,
    }
}

fn multiplicity(p: &Obj, n: &Obj) -> Int {
    let mult = |p: &Int, n: &Int| -> Int {
        if n.is_zero() {
            value_error(format!(
                "no such integer exists: multiplicity of {n} is not-defined"
            ));
        }
        Int::from(ok(nt::multiplicity(p, n)))
    };
    let whole_number = |o: &Obj| match o {
        Obj::Bool(_) => None,
        o => index(o),
    };
    if let (Some(p), Some(n)) = (whole_number(p), whole_number(n)) {
        return mult(&p, &n);
    }
    if let (Some(p), Some(n)) = (rational(p), rational(n)) {
        let (pp, pq, np, nq) = (p.numer(), p.denom(), n.numer(), n.denom());
        if pq.is_one() {
            if np.is_one() {
                return -mult(pp, nq);
            }
            return &mult(pp, np) - &mult(pp, nq);
        }
        if pp.is_one() {
            return mult(pq, nq);
        }
        let like = mult(pp, np).min(mult(pq, nq));
        let cross = mult(pq, np).min(mult(pp, nq));
        return &like - &cross;
    }
    if let (Some(p), Obj::Expr(e)) = (whole_number(p), n)
        && e.is_cls(C::Factorial)
        && let Some(n) = e.arg(0).as_int()
        && !n.is_negative()
    {
        return ok(with_nt(|c| nt::multiplicity_in_factorial(c, &p, n)));
    }
    value_error("expecting ints or fractions")
}

/// `_randint(a + b)` takes no SymPy Integer. (`n` below `least` fails before.)
fn check_seed(n: &Int, least: i64, terms: [&Option<Obj>; 2]) {
    if *n >= least && terms.iter().any(|t| matches!(t, Some(Obj::Expr(_)))) {
        value_error("_randint got an unexpected arg");
    }
}

fn perfect_power(mut args: Args) -> Obj {
    let [n, candidates, big, factor] = args.bind(["n", "candidates", "big", "factor"], 1);
    let n = required(n);
    let candidates_given = given(candidates);
    let candidates: Option<Vec<Int>> = (candidates_given.as_ref())
        .map(|c| items(c).iter().map(|i| whole(Some(i.clone()))).collect());
    // (the exponent is one of them)
    let of_expr = |c: &Obj| items(c).iter().any(|i| matches!(i, Obj::Expr(_)));
    let integer = candidates_given.as_ref().is_some_and(of_expr);
    let (big, factor) = (flag(big, true), flag(factor, true));
    let answer = |r: Option<(Obj, Int)>| match r {
        None => Obj::Bool(false),
        Some((b, e)) if integer => Obj::tuple(vec![b, expr(Expr::integer(e))]),
        Some((b, e)) => Obj::tuple(vec![b, Obj::Int(e)]),
    };
    let of_int = |n: &Int, c: Option<&[Int]>, big: bool| {
        ok(with_nt(|nc| nt::perfect_power_with(nc, n, c, big, factor)))
    };
    match &n {
        Obj::Int(n) => {
            let r = of_int(n, candidates.as_deref(), big);
            answer(r.map(|(b, e)| (Obj::Int(b), e)))
        }
        Obj::Expr(e) if e.is_Integer() => {
            // (the base is a Python int)
            let r = of_int(e.as_int().expect("an Integer"), candidates.as_deref(), big);
            answer(r.map(|(b, e)| (Obj::Int(b), e)))
        }
        Obj::Expr(e) if e.is_Rational() => {
            let r = e.as_rational().expect("a Rational");
            answer(
                rational_power(&r, candidates.as_deref(), big, factor)
                    .map(|(b, e)| (expr(Expr::from_rational(&b)), e)),
            )
        }
        Obj::Expr(_) => not_ported("perfect_power of an expression"),
        // n < 0 is no comparison for a str; a float is no integer
        Obj::Float(_) => value_error("a float is not an integer"),
        o => type_error(format!("perfect_power of a {}", type_name(o))),
    }
}

fn neg(r: &Rational) -> Rational {
    Rational::from_reduced(-r.numer(), r.denom().clone())
}

/// `int(r)`.
fn trunc(r: &Rational) -> Int {
    if r.is_negative() { r.ceil() } else { r.floor() }
}

/// `perfect_power` of a fraction.
fn rational_power(
    r: &Rational,
    candidates: Option<&[Int]>,
    big: bool,
    factor: bool,
) -> Option<(Rational, Int)> {
    let two = Int::from(2);
    let go = |n: &Int, c: Option<&[Int]>, big: bool| {
        ok(with_nt(|nc| nt::perfect_power_with(nc, n, c, big, factor)))
    };
    let rat = |p: Int, q: Int| Rational::new(p, q).expect("a denominator");
    if r.is_negative() {
        let positive = r.abs();
        let Some(candidates) = candidates else {
            let (b, e) = rational_power(&positive, None, true, factor)?;
            let e2 = Int::ONE << e.trailing_zeros().expect("an exponent");
            let pow = |b: &Rational, e: &Int| {
                let e = e.as_u64().expect("a small exponent");
                rat(b.numer().pow(e), b.denom().pow(e))
            };
            let b = pow(&b, &e2);
            let e = e.div_exact(&e2);
            if e.is_one() {
                return None;
            }
            if big || nt::isprime(&e) {
                return Some((neg(&b), e));
            }
            let p = (nt::primerange(&Int::from(3), &(&e + 1)).into_iter())
                .find(|p| rem(&e, p).is_zero())?;
            return Some((neg(&pow(&b, &e.div_exact(&p))), p));
        };
        let odd: Vec<Int> = candidates.iter().filter(|i| i.is_odd()).cloned().collect();
        if odd.is_empty() {
            return None;
        }
        let (b, e) = rational_power(&positive, Some(&odd), big, factor)?;
        return Some((neg(&b), e));
    }
    let (p, q) = (r.numer(), r.denom());
    if p.is_one() {
        let (b, e) = go(q, candidates, big)?;
        return Some((rat(Int::ONE, b), e));
    }
    let (num_base, num_exp) = go(p, None, true)?;
    let (den_base, den_exp) = go(q, None, true)?;
    let compute = |e: Int| {
        let part = |x: &Int| x.div_exact(&e).as_u64().expect("a small exponent");
        let base = rat(num_base.pow(part(&num_exp)), den_base.pow(part(&den_exp)));
        Some((base, e))
    };
    let divides = |i: &Int, n: &Int| rem(n, i).is_zero();
    if let Some(c) = candidates.filter(|c| !c.is_empty()) {
        let valid = c
            .iter()
            .filter(|i| divides(i, &num_exp) && divides(i, &den_exp));
        let e = if big { valid.max() } else { valid.min() }?;
        return compute(e.clone());
    }
    let g = num_exp.gcd(&den_exp);
    if g.is_one() {
        return None;
    }
    if big {
        return compute(g);
    }
    let p = nt::primerange(&two, &(&g + 1))
        .into_iter()
        .find(|p| divides(p, &g))?;
    compute(p)
}

fn smoothness_p(mut args: Args) -> Obj {
    let [n, m, power, visual] = args.bind(["n", "m", "power", "visual"], 1);
    let n = required(n);
    let m = m.map_or(Int::from(-1), |m| whole(Some(m)));
    let power = flag(power, false);
    let visual = match visual {
        Some(Obj::Bool(b)) => Some(b),
        Some(o) => index(&o).and_then(|i| match i.as_i64() {
            Some(0) => Some(false),
            Some(1) => Some(true),
            _ => None,
        }),
        None => None,
    };
    let mut facs: Vec<(Int, i64)> = Vec::new();
    let mut product = false;
    match &n {
        Obj::Str(t) => {
            if visual == Some(true) {
                return n;
            }
            for line in t.lines() {
                // 'p**i=2**3 has ...'
                let numbers = line.split("has").next().unwrap_or("").split('=').nth(1);
                let mut numbers =
                    (numbers.unwrap_or("").split("**")).map(|t| calls::int_of_str(t.trim()));
                match (numbers.next(), numbers.next(), numbers.next()) {
                    (Some(k), Some(v), None) => facs.push((k, size(&v))),
                    _ => not_ported("smoothness_p of this text"),
                }
            }
            let d = dict(
                (facs.iter())
                    .map(|(k, v)| (Obj::Int(k.clone()), int(*v)))
                    .collect(),
            );
            if visual.is_none() {
                return d;
            }
            let args = Args {
                name: args.name,
                pos: vec![d],
                kw: vec![("visual".to_string(), Obj::Bool(false))],
            };
            return smoothness_p(args);
        }
        Obj::Tuple(_) => {}
        Obj::Dict(_) => {
            facs = factor_pairs(&factor_product(
                &n,
                &FactorOpts::default(),
                Some(&Obj::Bool(false)),
                false,
            ));
        }
        Obj::Expr(e) if e.is_Mul() => {
            product = true;
            facs = factor_pairs(&factor_product(
                &n,
                &FactorOpts::default(),
                Some(&Obj::Bool(false)),
                false,
            ));
        }
        n => {
            let i = as_int(n);
            let f = with_nt(|c| nt::factorint(c, &i, &FactorOpts::default()));
            facs = f.iter().map(|(p, e)| (p.clone(), e as i64)).collect();
        }
    }
    let rv = if let Obj::Tuple(_) = &n {
        n.clone()
    } else {
        let mut rows: Vec<(Int, [Int; 3])> = facs
            .into_iter()
            .map(|(f, e)| {
                let (a, b) = ok(with_nt(|c| nt::smoothness(c, &(&f + &m))));
                (f, [Int::from(e), a, b])
            })
            .collect();
        let k = if power { 2 } else { 1 };
        rows.in_order_by(|x, y| (&x.1[k], &x.0).cmp(&(&y.1[k], &y.0)));
        let rows = rows.into_iter().map(|(f, r)| {
            let r = Obj::tuple(r.into_iter().map(Obj::Int).collect());
            Obj::tuple(vec![Obj::Int(f), r])
        });
        Obj::tuple(vec![Obj::Int(m.clone()), Obj::list(rows.collect())])
    };
    if visual == Some(false) || visual.is_none() && (matches!(n, Obj::Int(_)) || product) {
        return rv;
    }
    let mut lines = Vec::new();
    for row in items(&items(&rv)[1]) {
        let row = items(&row);
        let (f, r) = (&row[0], items(&row[1]));
        let [f, e, b, bp] = [f, &r[0], &r[1], &r[2]].map(as_int);
        let sign = if m.is_negative() { "" } else { "+" };
        lines.push(format!("p**i={f}**{e} has p{sign}{m} B={b}, B-pow={bp}"));
    }
    Obj::str(&lines.join("\n"))
}

fn factor_pairs(o: &Obj) -> Vec<(Int, i64)> {
    match o {
        Obj::Dict(d) => (d.borrow().iter())
            .map(|(k, v)| (as_int(k), small(v)))
            .collect(),
        _ => unreachable!("factorint(visual=False) gives a dict"),
    }
}

fn factor(name: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match name {
        "factorrat" => factorrat(args),
        "multiplicity" => {
            let [p, n] = args.bind(["p", "n"], 2).map(required);
            Obj::Int(multiplicity(&p, &n))
        }
        "multiplicity_in_factorial" => {
            let [p, n] = args.bind(["p", "n"], 2).map(need);
            Obj::Int(ok(with_nt(|c| nt::multiplicity_in_factorial(c, &p, &n))))
        }
        "perfect_power" => perfect_power(args),
        "_perfect_power" => {
            let [n, next] = args.bind(["n", "next_p"], 1);
            let (n, next) = (whole(n), maybe(next, 2));
            let next = next.as_u64().unwrap_or_else(|| not_ported("this next_p"));
            match with_nt(|c| nt::perfect_power_raw(c, &n, next)) {
                None => Obj::Bool(false),
                Some((b, e)) => pair((b, Int::from(e))),
            }
        }
        "pollard_rho" => {
            let names = ["n", "s", "a", "retries", "seed", "max_steps", "F"];
            let [n, s, a, retries, seed, steps, f] = args.bind(names, 1);
            let n = whole(n);
            check_seed(&n, 5, [&retries, &seed]);
            let (s, a) = (loose(s, 2), loose(a, 1));
            let (retries, seed) = (loose(retries, 5), loose(seed, 1234));
            if retries < Int::ZERO {
                // (`for i in range(retries + 1)` does nothing)
                if n < Int::from(5) {
                    raise(ErrorKind::ValueError, "pollard_rho should receive n > 4");
                }
                return Ok(Obj::None);
            }
            let steps = given(steps).map(|o| whole(Some(o)));
            if let Some(f) = given(f).filter(Obj::truthy) {
                let f = |x: &Int| {
                    as_int(&crate::parsing::eval::call(
                        &f,
                        vec![Obj::Int(x.clone())],
                        vec![],
                    ))
                };
                let starts = ok(with_nt(|c| {
                    nt::pollard_rho_starts(c, &n, s, size(&retries) as u64, &seed)
                }));
                let mut starts = starts.into_iter();
                return Ok(option(
                    starts.find_map(|v| nt::pollard_rho_round(&n, v, steps.as_ref(), &f)),
                ));
            }
            option(ok(with_nt(|c| {
                nt::pollard_rho_from(c, &n, (s, a), size(&retries) as u64, &seed, steps.as_ref())
            })))
        }
        "pollard_pm1" => {
            let [n, b, a, retries, seed] = args.bind(["n", "B", "a", "retries", "seed"], 1);
            let n = whole(n);
            check_seed(&n, 4, [&b, &seed]);
            let (b, a, retries) = (maybe(b, 10), maybe(a, 2), maybe(retries, 0));
            let (retries, seed) = (size(&retries).max(-1), maybe(seed, 1234));
            option(ok(with_nt(|c| {
                nt::pollard_pm1_from(c, &n, &b, a, retries, &seed)
            })))
        }
        "divisors" => {
            let [n, generator, proper] = args.bind(["n", "generator", "proper"], 1);
            let (n, proper) = (magnitude(n), flag(proper, false));
            listed(with_nt(|c| nt::divisors_unsorted(c, &n, proper)), generator)
        }
        "proper_divisors" => {
            let [n, generator] = args.bind(["n", "generator"], 1);
            let n = magnitude(n);
            listed(with_nt(|c| nt::divisors_unsorted(c, &n, true)), generator)
        }
        "udivisors" => {
            let [n, generator] = args.bind(["n", "generator"], 1);
            let n = magnitude(n);
            listed(with_nt(|c| nt::udivisors_unsorted(c, &n)), generator)
        }
        "antidivisors" => {
            let [n, generator] = args.bind(["n", "generator"], 1);
            let n = magnitude(n);
            listed(with_nt(|c| nt::antidivisors_unsorted(c, &n)), generator)
        }
        "divisor_count" | "proper_divisor_count" => {
            let (n, modulus, proper) = if name == "divisor_count" {
                let [n, m, p] = args.bind(["n", "modulus", "proper"], 1);
                (n, m, flag(p, false))
            } else {
                let [n, m] = args.bind(["n", "modulus"], 1);
                (n, m, true)
            };
            let (n, modulus) = (whole(n), modulus.map_or(Int::ONE, |m| whole(Some(m))));
            count_divisors(&n, &modulus, proper)
        }
        "udivisor_count" => {
            let [n] = args.bind(["n"], 1);
            let n = whole(n);
            Obj::Int(with_nt(|c| nt::udivisor_count(c, &n)))
        }
        "antidivisor_count" => {
            let [n] = args.bind(["n"], 1);
            let n = magnitude(n);
            let v = ok(with_nt(|c| nt::antidivisor_count(c, &n)));
            if n <= 2 {
                Obj::Int(v)
            } else {
                expr(Expr::integer(v))
            }
        }
        "_divisor_sigma" => {
            let [n, k] = args.bind(["n", "k"], 1);
            let (n, k) = (whole(n), maybe(k, 1));
            let k = k.as_u64().unwrap_or_else(|| not_ported("this k"));
            Obj::Int(ok(with_nt(|c| nt::divisor_sigma(c, &n, k))))
        }
        "core" => {
            let [n, t] = args.bind(["n", "t"], 1);
            let (n, t) = (need(n), maybe(t, 2));
            Obj::Int(ok(with_nt(|c| nt::core(c, &n, &t))))
        }
        "smoothness" => {
            let [n] = args.bind(["n"], 1);
            let n = whole(n);
            pair(ok(with_nt(|c| nt::smoothness(c, &n))))
        }
        "smoothness_p" => smoothness_p(args),
        "mersenne_prime_exponent" => {
            let [n] = args.bind(["nth"], 1);
            Obj::Int(ok(nt::mersenne_prime_exponent(&need(n))))
        }
        "is_perfect" => {
            let [n] = args.bind(["n"], 1);
            nt::is_perfect(&need(n)).map_or(Obj::None, Obj::Bool)
        }
        "abundance" => {
            let [n] = args.bind(["n"], 1);
            let of_expr = matches!(n, Some(Obj::Expr(_)));
            // (as_int refuses a bool)
            if let Some(Obj::Bool(b)) = n {
                value_error(if b {
                    "True is not an integer"
                } else {
                    "False is not an integer"
                });
            }
            let n = whole(n);
            let a = ok(with_nt(|c| nt::abundance(c, &n)));
            if of_expr {
                expr(Expr::integer(a))
            } else {
                Obj::Int(a)
            }
        }
        "is_abundant" | "is_deficient" => {
            let [n] = args.bind(["n"], 1);
            let n = need(n);
            if nt::is_perfect(&n) == Some(true) {
                return Ok(Obj::Bool(false));
            }
            let abundant = name == "is_abundant";
            if abundant && rem(&n, &Int::from(6)).is_zero() {
                return Ok(Obj::Bool(true));
            }
            let a = ok(with_nt(|c| nt::abundance(c, &n)));
            Obj::Bool(if abundant {
                a.is_positive()
            } else {
                a.is_negative()
            })
        }
        "is_amicable" => {
            let [m, n] = args.bind(["m", "n"], 2).map(whole);
            let sigma = |n: &Int| ok(with_nt(|c| nt::divisor_sigma(c, n, 1)));
            Obj::Bool(m != n && &m + &n == sigma(&m) && sigma(&m) == sigma(&n))
        }
        "is_carmichael" => {
            let [n] = args.bind(["n"], 1);
            // `n % 2 and ...`: the 0 of an even number has the type of `n`
            let integer = matches!(n, Some(Obj::Expr(_)));
            let n = whole(n);
            match with_nt(|c| nt::is_carmichael(c, &n)) {
                Some(b) => Obj::Bool(b),
                None if integer => Obj::Expr(Expr::integer(0)),
                None => int(0),
            }
        }
        "find_carmichael_numbers_in_range" => {
            let [x, y] = args.bind(["x", "y"], 2).map(whole);
            int_list(ok(with_nt(|c| {
                nt::find_carmichael_numbers_in_range(c, &x, &y)
            })))
        }
        "find_first_n_carmichaels" => {
            let [n] = args.bind(["n"], 1);
            let n = whole(n);
            int_list(with_nt(|c| nt::find_first_n_carmichaels(c, &n)))
        }
        "dra" | "drm" => {
            let [n, b] = args.bind(["n", "b"], 2).map(need);
            Obj::Int(ok(if name == "dra" {
                nt::dra(&n, &b)
            } else {
                nt::drm(&n, &b)
            }))
        }
        _ => return Err(args),
    })
}

/// `divisor_count`: a `Mul`, so an `Integer`, unless it is 0 at once.
fn count_divisors(n: &Int, modulus: &Int, proper: bool) -> Obj {
    if modulus.is_zero() || n.is_zero() || !modulus.is_one() && !rem(n, modulus).is_zero() {
        return int(0);
    }
    let v = ok(with_nt(|c| nt::divisor_count(c, n, modulus, proper)));
    expr(Expr::integer(v))
}

// ---------------------------------------------------------------------------
// residue_ntheory

fn residues(name: &str, mut args: Args) -> Result<Obj, Args> {
    // a % p with p == 0 raises before as_int looks at the numbers
    let nonzero = |p: &Int| {
        if p.is_zero() {
            raise(ErrorKind::ZeroDivisionError, "integer modulo by zero");
        }
    };
    let lazy = |mut v: Box<dyn Iterator<Item = Int>>| {
        let first: Vec<Int> = v.by_ref().take(4000).collect();
        if first.len() < 4000 {
            return int_list(first);
        }
        let all = first.into_iter().chain(v).map(Obj::Int);
        Obj::Iter(Rc::new(crate::parsing::pyobj::PyIter::new(all)))
    };
    Ok(match name {
        "n_order" => {
            let [a, n] = args.bind(["a", "n"], 2).map(need);
            Obj::Int(ok(with_nt(|c| residue::n_order(c, &a, &n))))
        }
        "_primitive_root_prime_iter" => {
            let [p] = args.bind(["p"], 1).map(whole);
            lazy(with_nt(|c| residue::primitive_root_prime_iter(c, &p)))
        }
        "_primitive_root_prime_power_iter" | "_primitive_root_prime_power2_iter" => {
            let [p, e] = args.bind(["p", "e"], 2).map(whole);
            let e = natural(&e, name) as u64;
            lazy(with_nt(|c| {
                if name.contains("power2") {
                    residue::primitive_root_prime_power2_iter(c, &p, e)
                } else {
                    residue::primitive_root_prime_power_iter(c, &p, e)
                }
            }))
        }
        "primitive_root" => {
            let [p, smallest] = args.bind(["p", "smallest"], 1);
            let (p, smallest) = (need(p), flag(smallest, true));
            option(ok(with_nt(|c| residue::primitive_root(c, &p, smallest))))
        }
        "is_primitive_root" => {
            let [a, p] = args.bind(["a", "p"], 2).map(need);
            Obj::Bool(ok(with_nt(|c| residue::is_primitive_root(c, &a, &p))))
        }
        "sqrt_mod" => {
            let [a, p, all] = args.bind(["a", "p", "all_roots"], 2);
            let (a, p) = (need(a), need(p));
            if flag(all, false) {
                int_list(ok(with_nt(|c| residue::sqrt_mod_all(c, &a, &p))))
            } else {
                option(ok(with_nt(|c| residue::sqrt_mod(c, &a, &p))))
            }
        }
        "sqrt_mod_iter" => {
            let [a, p, domain] = args.bind(["a", "p", "domain"], 2);
            let (a, p) = (need(a), need(p));
            let roots = ok(with_nt(|c| residue::sqrt_mod_iter(c, &a, &p)));
            let mut roots = roots.map(ok);
            match domain {
                None => lazy(Box::new(roots)),
                Some(f) => {
                    let first: Vec<Int> = roots.by_ref().take(4000).collect();
                    let ends = first.len() < 4000;
                    let all = (first.into_iter().chain(roots))
                        .map(move |r| dispatch::call(&f, vec![Obj::Int(r)], vec![]));
                    if ends {
                        Obj::list(all.collect())
                    } else {
                        Obj::Iter(Rc::new(crate::parsing::pyobj::PyIter::new(all)))
                    }
                }
            }
        }
        "_sqrt_mod_prime_power" => {
            let [a, p, k] = args.bind(["a", "p", "k"], 3).map(whole);
            let k = natural(&k, name) as u64;
            ok(with_nt(|c| residue::sqrt_mod_prime_power(c, &a, &p, k))).map_or(Obj::None, int_list)
        }
        "is_quad_residue" => {
            let [a, p] = args.bind(["a", "p"], 2).map(need);
            Obj::Bool(ok(with_nt(|c| residue::is_quad_residue(c, &a, &p))))
        }
        "is_nthpow_residue" => {
            let [a, n, m] = args.bind(["a", "n", "m"], 3);
            let (a, n, m) = (residue_of(a, &m), need(n), need(m));
            Obj::Bool(ok(with_nt(|c| residue::is_nthpow_residue(c, &a, &n, &m))))
        }
        "_nthroot_mod1" => {
            let [s, q, p, all] = args.bind(["s", "q", "p", "all_roots"], 4);
            let [s, q, p] = [s, q, p].map(whole);
            let roots = ok(with_nt(|c| residue::nthroot_mod1(c, &s, &q, &p)));
            match flag(all, false) {
                true => int_list(roots),
                false => Obj::Int(roots.into_iter().min().expect("a root")),
            }
        }
        "_sqrt_mod_tonelli_shanks" => {
            let [a, p] = args.bind(["a", "p"], 2).map(whole);
            Obj::Int(ok(with_nt(|c| residue::sqrt_mod_tonelli_shanks(c, &a, &p))))
        }
        "_nthroot_mod_prime_power" => {
            let [a, n, p, k] = args.bind(["a", "n", "p", "k"], 4).map(whole);
            let k = size(&k) as u64;
            int_list(ok(with_nt(|c| {
                residue::nthroot_mod_prime_power(c, &a, &n, &p, k)
            })))
        }
        "nthroot_mod" => {
            let [a, n, p, all] = args.bind(["a", "n", "p", "all_roots"], 3);
            let (a, n, p) = (residue_of(a, &p), need(n), need(p));
            let all = flag(all, false);
            ok(with_nt(|c| nthroot_mod(c, &a, &n, &p, all)))
        }
        "quadratic_residues" => {
            let [p] = args.bind(["p"], 1);
            int_list(ok(residue::quadratic_residues(&need(p))))
        }
        "_discrete_log_trial_mul" => {
            let [n, a, b, order] = args.bind(["n", "a", "b", "order"], 3);
            let ([n, a, b], order) = ([n, a, b].map(whole), given(order).map(|o| as_int(&o)));
            Obj::Int(ok(residue::discrete_log_trial_mul(
                &n,
                &a,
                &b,
                order.as_ref(),
            )))
        }
        "_discrete_log_shanks_steps" => {
            let [n, a, b, order] = args.bind(["n", "a", "b", "order"], 3);
            let ([n, a, b], order) = ([n, a, b].map(whole), given(order).map(|o| as_int(&o)));
            Obj::Int(ok(with_nt(|c| {
                residue::discrete_log_shanks_steps(c, &n, &a, &b, order.as_ref())
            })))
        }
        "_discrete_log_pollard_rho" => {
            let names = ["n", "a", "b", "order", "retries", "rseed"];
            let [n, a, b, order, retries, seed] = args.bind(names, 3);
            let ([n, a, b], order) = ([n, a, b].map(whole), given(order).map(|o| as_int(&o)));
            let retries = size(&maybe(retries, 10)) as u64;
            let seed = given(seed).map(|o| as_int(&o));
            Obj::Int(ok(with_nt(|c| {
                let (order, seed) = (order.as_ref(), seed.as_ref());
                residue::discrete_log_pollard_rho(c, &n, &a, &b, order, retries, seed)
            })))
        }
        "_discrete_log_index_calculus" => {
            let [n, a, b, order, seed] = args.bind(["n", "a", "b", "order", "rseed"], 4);
            let [n, a, b, order] = [n, a, b, order].map(whole);
            if n < Int::ONE || order < Int::ONE {
                not_ported("_discrete_log_index_calculus of a modulus or order below 1");
            }
            let seed = given(seed).map(|o| as_int(&o));
            Obj::Int(ok(with_nt(|c| {
                residue::discrete_log_index_calculus(c, &n, &a, &b, &order, seed.as_ref())
            })))
        }
        "_discrete_log_pohlig_hellman" => {
            let [n, a, b, order, f] = args.bind(["n", "a", "b", "order", "order_factors"], 3);
            if given(f).is_some() {
                not_ported("_discrete_log_pohlig_hellman with order_factors");
            }
            let ([n, a, b], order) = ([n, a, b].map(whole), given(order).map(|o| as_int(&o)));
            Obj::Int(ok(with_nt(|c| {
                residue::discrete_log_pohlig_hellman(c, &n, &a, &b, order.as_ref(), None)
            })))
        }
        "discrete_log" => {
            let [n, a, b, order, prime] = args.bind(["n", "a", "b", "order", "prime_order"], 3);
            let ([n, a, b], order) = ([n, a, b].map(need), given(order).map(|o| as_int(&o)));
            let prime = given(prime).map(|p| p.truthy());
            Obj::Int(ok(with_nt(|c| {
                residue::discrete_log(c, &n, &a, &b, order.as_ref(), prime)
            })))
        }
        "quadratic_congruence" => {
            let [a, b, c, n] = args.bind(["a", "b", "c", "n"], 4).map(need);
            typed(ok(with_nt(|x| {
                residue::quadratic_congruence(x, &a, &b, &c, &n)
            })))
        }
        "polynomial_congruence" => {
            let [e, m] = args.bind(["expr", "m"], 2);
            let e = match e {
                Some(Obj::Expr(e)) if is_plain(&e) => e,
                _ => not_ported("polynomial_congruence of other than an expression"),
            };
            let (coeffs, m) = (integer_coefficients(&e), whole(m));
            nonzero(&m);
            typed(ok(with_nt(|c| {
                residue::polynomial_congruence(c, &coeffs, &m)
            })))
        }
        "binomial_mod" => {
            let [n, m, k] = args.bind(["n", "m", "k"], 3).map(whole);
            match ok(with_nt(|c| nt::binomial_mod(c, &n, &m, &k))) {
                Some(v) => Obj::Int(v),
                None => not_ported("binomial_mod with a huge prime"),
            }
        }
        "_binomial_mod_prime_power" => {
            let [n, m, p, q] = args.bind(["n", "m", "p", "q"], 4).map(whole);
            if size(&p) < 2 {
                not_ported("_binomial_mod_prime_power of no prime");
            }
            Obj::Int(ok(nt::binomial_mod_prime_power(
                &n,
                &m,
                size(&p),
                natural(&q, name) as u64,
            )))
        }
        _ => return Err(args),
    })
}

fn nthroot_mod(c: &mut NtCtx, a: &Int, n: &Int, p: &Int, all: bool) -> nt::NtResult<Obj> {
    if *n == 2 && p.is_positive() && !all {
        let a = rem(a, p);
        return Ok(option(residue::sqrt_mod(c, &a, p)?));
    }
    let mut v = residue::nthroot_mod_all(c, a, n, p)?;
    Ok(if all {
        int_list(v)
    } else if v.is_empty() {
        Obj::None
    } else {
        Obj::Int(v.swap_remove(0))
    })
}

/// `as_int(a % p)`, where `a` may be an expression.
fn residue_of(a: Option<Obj>, p: &Option<Obj>) -> Int {
    let (a, p) = (required(a), required(p.clone()));
    if let (Some(a), Some(p)) = (index(&a), index(&p)) {
        return rem(&a, &p);
    }
    as_int(&super::super::eval::binop(Kind::Mod, &a, &p))
}

/// `_valid_expr(expr)`: the coefficients, highest power first.
fn integer_coefficients(e: &Expr) -> Vec<Int> {
    if e.is_polynomial(&[]) != Some(true) {
        value_error("The expression should be a polynomial");
    }
    let e = e.expand(true, &Hints::default());
    let terms = if e.is_Add() {
        e.args().to_vec()
    } else {
        vec![e.clone()]
    };
    let mut gen_: Option<Expr> = None;
    let mut coeffs: Vec<(usize, Int)> = Vec::new();
    for t in &terms {
        let factors = if t.is_Mul() {
            t.args().to_vec()
        } else {
            vec![t.clone()]
        };
        let (mut c, mut power) = (Int::ONE, 0);
        for f in &factors {
            if let Some(i) = f.as_int() {
                c = &c * i;
                continue;
            }
            if f.is_Number() {
                value_error("The expression should should have integer coefficients");
            }
            let (b, x) = if f.is_Pow() {
                (f.arg(0).clone(), f.arg(1).as_int().and_then(Int::as_usize))
            } else {
                (f.clone(), Some(1))
            };
            let Some(x) = x.filter(|x| *x < 10_000) else {
                not_ported("polynomial_congruence of this expression")
            };
            if !b.is_Symbol() {
                not_ported("polynomial_congruence with other generators than symbols");
            }
            match &gen_ {
                Some(g) if *g != b => value_error("The expression should be univariate"),
                _ => gen_ = Some(b),
            }
            power += x;
        }
        coeffs.push((power, c));
    }
    if gen_.is_none() {
        not_ported("polynomial_congruence of a constant");
    }
    let degree = coeffs.iter().map(|(p, _)| *p).max().unwrap_or(0);
    let mut out = vec![Int::ZERO; degree + 1];
    for (p, c) in coeffs {
        out[degree - p] = &out[degree - p] + &c;
    }
    out
}

// ---------------------------------------------------------------------------
// fractions

/// `egypt_harmonic(r)`: the first unit fractions and what is left.
fn egypt_harmonic(r: Rational) -> (Vec<Int>, Rational) {
    let mut out = Vec::new();
    let mut d = Int::ONE;
    let mut left = r;
    loop {
        let part = Rational::new(Int::ONE, d.clone()).expect("d > 0");
        if part > left {
            break;
        }
        let den = left.denom() * &d;
        let num = &(left.numer() * &d) - left.denom();
        left = Rational::new(num, den).expect("d > 0");
        out.push(d.clone());
        d = &d + 1;
    }
    (out, left)
}

fn egyptian_fraction(mut args: Args) -> Obj {
    let [r, algorithm] = args.bind(["r", "algorithm"], 1);
    let r = match required(r) {
        Obj::Expr(e) if e.is_Rational() => e.as_rational().expect("a Rational"),
        t @ (Obj::Tuple(_) | Obj::Expr(_)) => match t {
            Obj::Expr(ref e) if !e.is_cls(C::Tuple) => {
                value_error("Value must be a Rational or tuple of ints")
            }
            _ => match items(&t).as_slice() {
                [p, q] => {
                    let (p, q) = (whole(Some(p.clone())), whole(Some(q.clone())));
                    if q.is_zero() {
                        not_ported("an egyptian_fraction over 0");
                    }
                    Rational::new(p, q).expect("a denominator")
                }
                _ => value_error("Value must be a Rational or tuple of ints"),
            },
        },
        _ => value_error("Value must be a Rational or tuple of ints"),
    };
    if !r.numer().is_positive() {
        value_error("Value must be positive");
    }
    let whole_list =
        |v: Vec<Int>| Obj::list(v.into_iter().map(|i| expr(Expr::integer(i))).collect());
    let (x, y) = (r.numer().clone(), r.denom().clone());
    if y.is_one() && x == 2 {
        return whole_list([1, 2, 3, 6].map(Int::from).to_vec());
    }
    if x == &y + 1 {
        return whole_list(vec![Int::ONE, y]);
    }
    let (mut out, left) = egypt_harmonic(r);
    if left.is_zero() {
        return whole_list(out);
    }
    let (x, y) = (left.numer(), left.denom());
    let count = || size(x) as usize;
    out.extend(match algorithm {
        None => nt::egypt_greedy(x, y),
        Some(Obj::Str(a)) => match &*a {
            "Greedy" => nt::egypt_greedy(x, y),
            "Graham Jewett" => nt::egypt_graham_jewett(count(), y),
            "Takenouchi" => nt::egypt_takenouchi(count(), y),
            "Golomb" => ok(nt::egypt_golomb(x, y)),
            _ => value_error("Entered invalid algorithm"),
        },
        Some(_) => value_error("Entered invalid algorithm"),
    });
    whole_list(out)
}

/// An int or a SymPy number as an expression.
fn number(o: &Obj) -> Expr {
    match o {
        Obj::Int(i) => Expr::integer(i.clone()),
        Obj::Expr(e) if is_plain(e) => e.clone(),
        o => not_ported(format!("a continued fraction with a {}", type_name(o))),
    }
}

/// `continued_fraction_iterator(x)`, up to 64 terms.
fn iterator(x: &Expr) -> Obj {
    if let Some(r) = x.as_rational() {
        return Obj::iter(rational_terms(&r).into_iter());
    }
    let mut rest = Some(x.clone());
    Obj::iter(std::iter::from_fn(move || {
        let x = rest.take()?;
        let i = functions::floor(&x);
        let x = ops::sub(&x, &i);
        if x != s::zero() {
            rest = Some(ops::div(&s::one(), &x));
        }
        Some(expr(i))
    }))
}

fn rational_terms(r: &Rational) -> Vec<Obj> {
    let (mut p, mut q) = (r.numer().clone(), r.denom().clone());
    let mut out = Vec::new();
    while !q.is_zero() {
        let (i, rest) = p.div_mod(&q).expect("q is not zero");
        out.push(expr(Expr::integer(i)));
        (p, q) = (q, rest);
    }
    out
}

fn convergents(terms: impl Iterator<Item = Expr>) -> impl Iterator<Item = Expr> {
    let step = |a: &Expr, x: &Expr, y: &Expr| ops::add(&ops::mul(a, x), y);
    let (mut p2, mut q2) = (s::zero(), s::one());
    let (mut p1, mut q1) = (s::one(), s::zero());
    terms.map(move |a| {
        let (p, q) = (step(&a, &p1, &p2), step(&a, &q1, &q2));
        let out = ops::div(&p, &q);
        (p2, q2) = (std::mem::replace(&mut p1, p), std::mem::replace(&mut q1, q));
        out
    })
}

fn is_half(e: &Expr) -> bool {
    e.as_rational() == Rational::new(Int::ONE, Int::from(2)).ok()
}

/// The `c` of `sqrt(c)`, an integer.
fn under_root(e: &Expr) -> Option<Int> {
    (e.is_Pow() && is_half(e.arg(1)))
        .then(|| e.arg(0).as_int().cloned())
        .flatten()
}

fn continued_fraction(e: &Expr) -> Obj {
    let fail = || -> ! { value_error("expecting a rational or quadratic irrational") };
    if !crate::basic::atoms(e, &[]).iter().all(Expr::is_Rational) {
        fail();
    }
    let zero = Int::ZERO;
    if let Some(r) = e.as_rational() {
        return continued_fraction_periodic(r.numer().clone(), r.denom().clone(), zero, Int::ONE);
    }
    if let Some(c) = under_root(e) {
        return continued_fraction_periodic(zero, Int::ONE, c, Int::ONE);
    }
    if let (true, [a, b]) = (e.is_Mul(), e.args())
        && let (Some(a), Some(c)) = (a.as_rational(), under_root(b))
    {
        return continued_fraction_periodic(zero, a.denom().clone(), c, a.numer().clone());
    }
    let (p, d) = e.expand(true, &Hints::default()).as_numer_denom();
    let Some(d) = d.as_int().cloned() else { fail() };
    if let Some(p) = p.as_rational() {
        if !p.denom().is_one() {
            fail(); // as_int raises
        }
        return continued_fraction_periodic(p.numer().clone(), d, zero, Int::ONE);
    }
    let (a, bc) = match p.args() {
        [a, bc] if p.is_Add() => (a.clone(), bc.clone()),
        _ => (s::zero(), p.clone()),
    };
    let Some(a) = a.as_int() else { fail() };
    let (b, c) = match bc.args() {
        [b, c] if bc.is_Mul() => (b.as_int().cloned(), c.clone()),
        _ if bc.is_Pow() => (Some(Int::ONE), bc.clone()),
        _ => fail(),
    };
    match (b, under_root(&c)) {
        (Some(b), Some(c)) => continued_fraction_periodic(a.clone(), d, c, b),
        _ => fail(),
    }
}

/// `continued_fraction_periodic(p, q, d, s)`: of `(p + s*sqrt(d))/q`.
fn continued_fraction_periodic(p: Int, q: Int, d: Int, s: Int) -> Obj {
    if d.is_negative() {
        value_error(format!("expected non-negative for `d` but got {d}"));
    }
    if q.is_zero() {
        value_error("The denominator cannot be 0.");
    }
    let d = if s.is_zero() { Int::ZERO } else { d };
    if let (root, true) = root_of_square(&d) {
        let r = Rational::new(&p + &(&s * &root), q).expect("q is not 0");
        return Obj::list(rational_terms(&r));
    }
    let (mut p, mut q, s) = if q.is_negative() {
        (-p, -q, -s)
    } else {
        (p, q, s)
    };
    // the surd is sign*sqrt(d) from here on
    let negative = s.is_negative();
    let mut d = &d * &(&s * &s);
    let floor = |p: &Int, q: &Int, d: &Int| {
        let root = nt::sqrtrem(d).0;
        let surd = if negative { -(&root + 1) } else { root };
        if q.is_negative() {
            // floor((p + x)/q) = floor((-p - x)/-q)
            let up = -(&surd + 1);
            (&up - p).floor_div(&-q).expect("q is not 0")
        } else {
            (p + &surd).floor_div(q).expect("q is not 0")
        }
    };
    let first = floor(&p, &q, &d);
    if first.is_negative() {
        // w = floor(-n), and the fraction of 1 + n + w
        let w = -&(&first + 1);
        let shifted = &p + &(&q * &(&w + 1));
        let s = if negative { Int::from(-1) } else { Int::ONE };
        let rest = continued_fraction_periodic(shifted, q, d, s);
        let Obj::List(l) = &rest else {
            unreachable!("a list")
        };
        let head = l.borrow()[0].clone();
        let Obj::Expr(head) = head else {
            // [[...]]: list - int
            type_error("unsupported operand type(s) for -=: 'list' and 'Integer'")
        };
        l.borrow_mut()[0] = expr(ops::sub(&head, &Expr::integer(&w + 1)));
        return rest;
    }
    if !rem(&(&d - &(&p * &p)), &q).is_zero() {
        d = &d * &(&q * &q);
        p = &p * &q;
        q = &q * &q;
    }
    let mut terms: Vec<Obj> = Vec::new();
    let mut seen: rsympy_num::HashMap<(Int, Int), usize> = Default::default();
    loop {
        if let Some(i) = seen.get(&(p.clone(), q.clone())) {
            let period = terms.split_off(*i);
            terms.push(Obj::list(period));
            return Obj::list(terms);
        }
        seen.insert((p.clone(), q.clone()), terms.len());
        let t = floor(&p, &q, &d);
        p = &(&t * &q) - &p;
        q = (&d - &(&p * &p)).floor_div(&q).expect("d is no square");
        terms.push(expr(Expr::integer(t)));
    }
}

fn root_of_square(d: &Int) -> (Int, bool) {
    let r = nt::sqrtrem(d).0;
    let exact = &r * &r == *d;
    (r, exact)
}

fn continued_fraction_reduce(cf: &Obj) -> Obj {
    let mut period: Vec<Expr> = Vec::new();
    let mut terms: Vec<Expr> = Vec::new();
    for t in items(cf) {
        if let Obj::List(l) = &t {
            period.extend(l.borrow().iter().map(number));
            break;
        }
        terms.push(number(&t));
    }
    expr(reduce(terms, period))
}

fn reduce(mut terms: Vec<Expr>, mut period: Vec<Expr>) -> Expr {
    let last = |terms: &[Expr]| {
        convergents(terms.iter().cloned())
            .last()
            .unwrap_or_else(s::zero)
    };
    if period.is_empty() {
        return without_minus(last(&terms));
    }
    if let Some(e) = reduce_integers(&terms, &period) {
        return e;
    }
    let y = crate::symbol::dummy(Some("y"), &[]);
    period.push(y.clone());
    let value = reduce(period, vec![]);
    let mut solns = crate::polyhooks::solve(&ops::sub(&value, &y), &y);
    // (`list.sort` puts each solution before the first one that it is less
    // than; there are two at most)
    match &solns[..] {
        [] => raise(ErrorKind::IndexError, "list index out of range"),
        [_] => {}
        [a, b] => {
            if crate::assumptions::truth(&ops::lt(b, a)) {
                solns.swap(0, 1);
            }
        }
        _ => not_ported("a period with more than two solutions"),
    }
    let pure = solns.pop().expect("a solution");
    let x = crate::symbol::dummy(Some("x"), &[]);
    terms.push(x.clone());
    let v = last(&terms).subs(&x, &pure);
    without_minus(crate::radsimp::radsimp(&v, true, 4))
}

/// The usual fraction (integers, all positive except possibly the first),
/// whose value is a quadratic irrational: without `solve`.
fn reduce_integers(terms: &[Expr], period: &[Expr]) -> Option<Expr> {
    // (others need the forms that `solve` and `radsimp` give)
    let positive = |t: &Expr| t.as_int().is_some_and(Int::is_positive);
    if !terms.iter().skip(1).chain(period).all(positive) {
        return None;
    }
    // the matrix [[p1, p2], [q1, q2]] of (p1*x + p2)/(q1*x + q2)
    let matrix = |terms: &[Expr]| {
        let mut m = [Int::ONE, Int::ZERO, Int::ZERO, Int::ONE];
        for t in terms {
            let a = t.as_int()?;
            m = [
                &(a * &m[0]) + &m[1],
                m[0].clone(),
                &(a * &m[2]) + &m[3],
                m[2].clone(),
            ];
        }
        Some(m)
    };
    // the period's value y = (a*y + b)/(c*y + d)
    let [a, b, c, d] = matrix(period)?;
    // c*y**2 + (d - a)*y - b = 0; the larger root is (h + sqrt(n))/(2*c)
    let h = &a - &d;
    let n = &(&h * &h) + &(&(&b * &c) * 4);
    let two_c = &c * 2;
    if !c.is_positive() || !n.is_positive() || root_of_square(&n).1 {
        return None;
    }
    // (e*y + f)/(g*y + j) with y = (h + r)/w, r**2 = n
    let [e, f, g, j] = matrix(terms)?;
    let (top, bottom) = (&(&e * &h) + &(&f * &two_c), &(&g * &h) + &(&j * &two_c));
    // (top + e*r)/(bottom + g*r) = (top + e*r)*(bottom - g*r)/(bottom^2 - g^2*n)
    let mut den = &(&bottom * &bottom) - &(&(&g * &g) * &n);
    let mut u = &(&top * &bottom) - &(&(&e * &g) * &n);
    let mut v = &(&e * &bottom) - &(&g * &top);
    if den.is_negative() {
        (den, u, v) = (-den, -u, -v);
    }
    Some(surd(u, v, n, den, g.is_zero()))
}

/// A sum through `factor_terms`, but -(a + b) as -a - b.
fn without_minus(rv: Expr) -> Expr {
    if !rv.is_Add() {
        return rv;
    }
    let rv = exprtools::factor_terms(&rv, false, false, false, true);
    if rv.is_Mul() && rv.arg(0).as_int().is_some_and(|i| *i == -1) {
        return crate::mul::mul(rv.args().to_vec());
    }
    rv
}

/// `(u + v*sqrt(n))/den` as `radsimp` and `factor_terms` leave it; `pure` if
/// it is a number and the sum that `solve` gave.
fn surd(u: Int, v: Int, n: Int, den: Int, pure: bool) -> Expr {
    let root = crate::power::pow(&Expr::integer(n), &Expr::rational(1, 2));
    // v*sqrt(n) = c*sqrt(m)
    let (c, root) = match root.args() {
        [c, r] if root.is_Mul() => (c.as_int().expect("an integer").clone(), r.clone()),
        _ => (Int::ONE, root.clone()),
    };
    let v = &v * &c;
    let g = u.gcd(&v).gcd(&den);
    let [u, v, den] = [u, v, den].map(|x| x.div_exact(&g));
    let over = |i: Int| {
        if pure {
            Expr::rational(i, den.clone())
        } else {
            Expr::integer(i)
        }
    };
    let sum = ops::add(&over(u), &ops::mul(&over(v), &root));
    let rv = if den.is_one() || pure {
        sum
    } else if sum.is_Add() {
        mul_with(vec![Expr::rational(Int::ONE, den), sum], false)
    } else {
        ops::mul(&Expr::rational(Int::ONE, den), &sum)
    };
    without_minus(rv)
}

/// A count or exponent of `name`: a negative one is left out (SymPy gives
/// something odd or fails in its own way there; these were a panic).
fn natural(n: &Int, name: &str) -> usize {
    usize::try_from(size(n))
        .unwrap_or_else(|_| not_ported(format!("{name} with a negative number")))
}
