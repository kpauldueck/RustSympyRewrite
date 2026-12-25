//! `special` against scipy's own values (oracle/gen_diff_scipy_special.py).

use std::collections::BTreeMap;

use rsympy_scipy::special as sp;
use serde_json::Value;

fn number(v: &Value) -> f64 {
    v.as_f64()
        .unwrap_or_else(|| v.as_str().unwrap().parse().unwrap())
}

fn factorial(x: f64) -> f64 {
    if x < 0.0 { 0.0 } else { sp::gamma(x + 1.0) }
}

fn got(name: &str, args: &[Value]) -> Vec<f64> {
    if let Some((Value::Array(z), reals)) = args.split_last() {
        let reals: Vec<f64> = reals.iter().map(number).collect();
        let values = sp::complex(name, &reals, (number(&z[0]), number(&z[1])));
        let values = values.unwrap_or_else(|| panic!("no function {name} of complex numbers"));
        return values.into_iter().flat_map(|w| [w.0, w.1]).collect();
    }
    let a: Vec<f64> = args.iter().map(number).collect();
    let n = match args[0].as_i64() {
        Some(n) if args[0].is_i64() => sp::Order::Int(n),
        _ => sp::Order::Real(a[0]),
    };
    let int = a[0] as i64;
    vec![match (name, a.as_slice()) {
        ("gamma", [x]) => sp::gamma(*x),
        ("gammaln", [x]) => sp::gammaln(*x),
        ("rgamma", [x]) => sp::rgamma(*x),
        ("factorial", [x]) => factorial(*x),
        ("erf", [x]) => sp::erf(*x),
        ("erfc", [x]) => sp::erfc(*x),
        ("expi", [x]) => sp::expi(*x),
        ("exp1", [x]) => sp::exp1(*x),
        ("psi", [x]) => sp::psi(*x),
        ("zeta", [x]) => sp::riemann_zeta(*x),
        ("cosm1", [x]) => sp::cosm1(*x),
        ("expm1", [x]) => sp::expm1(*x),
        ("log1p", [x]) => sp::log1p(*x),
        ("sici", [x]) => return <[f64; 2]>::from(sp::sici(*x)).to_vec(),
        ("fresnel", [x]) => return <[f64; 2]>::from(sp::fresnel(*x)).to_vec(),
        ("airy", [x]) => return <[f64; 4]>::from(sp::airy(*x)).to_vec(),
        ("lambertw", [x, k]) => {
            return <[f64; 2]>::from(sp::lambertw((*x, 0.0), *k as i64)).to_vec();
        }
        ("beta", [x, y]) => sp::beta(*x, *y),
        ("poch", [x, y]) => sp::poch(*x, *y),
        ("binom", [x, y]) => sp::binom(*x, *y),
        ("gammainc", [x, y]) => sp::gammainc(*x, *y),
        ("gammaincc", [x, y]) => sp::gammaincc(*x, *y),
        ("jv", [x, y]) => sp::jv(*x, *y),
        ("yv", [x, y]) => sp::yv(*x, *y),
        ("iv", [x, y]) => sp::iv(*x, *y),
        ("kv", [x, y]) => sp::kv(*x, *y),
        ("powm1", [x, y]) => sp::powm1(*x, *y),
        ("polygamma", [x, y]) => sp::polygamma(*x, *y),
        ("zeta", [x, y]) => sp::hurwitz(*x, *y),
        ("spherical_jn", [_, x]) => sp::spherical_jn(int, *x),
        ("spherical_yn", [_, x]) => sp::spherical_yn(int, *x),
        ("betainc", [p, q, x]) => sp::exact::betainc(*p, *q, *x),
        ("lpmv", [m, v, x]) => sp::lpmv(*m, *v, *x),
        ("eval_jacobi", [_, p, q, x]) => sp::jacobi(n, *p, *q, *x),
        ("eval_gegenbauer", [_, p, x]) => sp::gegenbauer(n, *p, *x),
        ("eval_genlaguerre", [_, p, x]) => sp::genlaguerre(n, *p, *x),
        ("eval_laguerre", [_, x]) => sp::laguerre(n, *x),
        ("eval_legendre", [_, x]) => sp::legendre(n, *x),
        ("eval_chebyt", [_, x]) => sp::chebyt(n, *x),
        ("eval_chebyu", [_, x]) => sp::chebyu(n, *x),
        ("eval_hermite", [_, x]) => sp::hermite(int, *x),
        ("eval_hermitenorm", [_, x]) => sp::hermitenorm(int, *x),
        _ => panic!("no function {name} of {} arguments", a.len()),
    }]
}

/// How far a value may be off: nothing where scipy's own steps are followed,
/// and scipy's own error where it uses AMOS, Boost or a hypergeometric
/// function and this crate the exact value.
fn allowed(name: &str, args: &[Value], expected: f64) -> f64 {
    let real_order = !args[0].is_i64();
    match name {
        "jv" | "yv" => 1e-13 * expected.abs() + 1e-14,
        "iv" | "kv" | "powm1" | "betainc" | "spherical_jn" => 2e-13 * expected.abs(),
        // (the sine of a big number, whose last digits scipy has rounded off)
        "airy" if number(&args[0]).abs() > 10.0 => {
            1e-12f64.max(1e-15 * number(&args[0]).abs().powf(1.5)) * expected.abs()
        }
        "lambertw" => 1e-15 * expected.abs(),
        _ if name.starts_with("eval_") && real_order => 5e-11 * expected.abs() + 1e-13,
        _ => 0.0,
    }
}

#[test]
fn scipys_values() {
    let text = include_str!("../../../oracle/diff/scipy_special.json");
    let all: Vec<(String, Vec<Value>, Vec<Value>)> = serde_json::from_str(text).unwrap();
    let mut wrong: BTreeMap<&str, Vec<String>> = BTreeMap::new();
    for (name, args, expected) in &all {
        let expected: Vec<f64> = expected.iter().map(number).collect();
        let out = got(name, args);
        // (a complex value has the exact one's digits, not those of scipy)
        let size = expected.iter().fold(0.0, |m: f64, v| m.max(v.abs()));
        let of_complex = args.last().is_some_and(Value::is_array);
        let alike = out.len() == expected.len()
            && out.iter().zip(&expected).all(|(a, b)| {
                a == b
                    || a.is_nan() && b.is_nan()
                    || if of_complex {
                        (a - b).abs() <= 1e-12 * size
                    } else {
                        (a - b).abs() <= allowed(name, args, *b)
                    }
            });
        if !alike {
            let args = Value::from(args.clone()).to_string();
            let line = format!("{name}{args}: {out:?}, scipy {expected:?}");
            wrong.entry(name).or_default().push(line);
        }
    }
    let count: usize = wrong.values().map(Vec::len).sum();
    for lines in wrong.values() {
        println!("{} wrong:", lines.len());
        for line in lines.iter().take(5) {
            println!("  {line}");
        }
    }
    assert_eq!(count, 0, "of {}", all.len());
}
