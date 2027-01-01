//! `quad` and `brentq` against scipy's own values
//! (oracle/gen_diff_scipy_quad.py).

use rsympy_scipy::integrate::{Interval, quad};
use rsympy_scipy::optimize::{Method, root};
use serde_json::Value;

fn number(v: &Value) -> f64 {
    v.as_f64()
        .unwrap_or_else(|| v.as_str().unwrap().parse().unwrap())
}

fn function(name: &str) -> fn(f64) -> f64 {
    match name {
        "exp(-x)" => |x| (-x).exp(),
        "exp(-x*x)" => |x| (-x * x).exp(),
        "sqrt(|x|)" => |x| x.abs().sqrt(),
        "1/sqrt(|x|)" => |x| if x == 0.0 { 0.0 } else { 1.0 / x.abs().sqrt() },
        "log(|x|)" => |x| if x == 0.0 { 0.0 } else { x.abs().ln() },
        "sin(50*x)" => |x| (50.0 * x).sin(),
        "1/x" => |x| if x == 0.0 { 0.0 } else { 1.0 / x },
        "1/(1+x*x)" => |x| 1.0 / (1.0 + x * x),
        "step" => |x| if x > 0.3 { 1.0 } else { 0.0 },
        "x**3-2" => |x| x * x * x - 2.0,
        "cos(x)" => |x| x.cos(),
        "sin(1/x)" => |x| if x == 0.0 { 0.0 } else { (1.0 / x).sin() },
        "zero" => |_| 0.0,
        "x/(1+x)" => |x| if x == -1.0 { 0.0 } else { x / (1.0 + x) },
        _ => panic!("no function {name}"),
    }
}

#[test]
fn scipys_integrals_and_roots() {
    let text = include_str!("../../../oracle/diff/scipy_quad.json");
    let all: Vec<Vec<Value>> = serde_json::from_str(text).unwrap();
    let mut wrong = 0;
    let same = |a: f64, b: f64| a == b || a.is_nan() && b.is_nan();
    for v in &all {
        let mut f = function(v[0].as_str().unwrap());
        let (a, b) = (number(&v[1]), number(&v[2]));
        let (alike, got) = if v.len() == 4 {
            let r = root(Method::Brentq, &mut f, a, b, 2e-12, 4.0 * f64::EPSILON, 100);
            let r = r.filter(|r| r.converged).map(|r| r.x);
            (r == v[3].as_f64(), format!("{r:?}"))
        } else {
            let limit = v[3].as_u64().unwrap() as usize;
            let r = quad(&mut f, Interval::new(a, b), 1.49e-8, 1.49e-8, limit);
            let alike = same(r.value, number(&v[4]))
                && same(r.error, number(&v[5]))
                && r.evaluations as u64 == v[6].as_u64().unwrap()
                && u64::from(r.ier) == v[7].as_u64().unwrap();
            (alike, format!("{r:?}"))
        };
        if !alike {
            wrong += 1;
            println!("{v:?}: {got}");
        }
    }
    assert_eq!(wrong, 0, "of {}", all.len());
}
