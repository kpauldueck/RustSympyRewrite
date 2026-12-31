//! The numbers of `numpy.random` against numpy's own
//! (oracle/gen_diff_numpy.py).

use rsympy_numpy::random::{Generator, parameters};
use rsympy_numpy::{Buf, Error, ErrorKind, NdArray, NoObject, Scalar};
use serde_json::Value;

type A = NdArray<NoObject>;

fn array(v: &Value) -> A {
    let rows = v.as_array();
    match rows {
        None => {
            let x = v.as_f64().unwrap();
            A::scalar(rsympy_numpy::FLOAT64, Scalar::Float(x))
        }
        Some(rows) => rsympy_numpy::stack(&rows.iter().map(array).collect::<Vec<_>>(), 0).unwrap(),
    }
}

fn floats(v: &Value) -> Vec<f64> {
    v.as_array()
        .unwrap()
        .iter()
        .map(|x| x.as_f64().unwrap())
        .collect()
}

fn got(old: bool, seed: &Value, name: &str, args: &[Value], shape: &Value) -> Result<A, Error> {
    let mut g = if old {
        Generator::legacy(Some(seed.as_u64().unwrap() as u32))
    } else {
        Generator::new(Some(u128::from(seed.as_u64().unwrap())))
    };
    let shape: Option<Vec<usize>> = shape
        .as_array()
        .map(|s| s.iter().map(|n| n.as_u64().unwrap() as usize).collect());
    match name {
        "integers" => {
            let n = |i: usize| args[i].as_str().unwrap().parse().unwrap();
            g.integers(n(0), n(1), false, &shape.unwrap())
        }
        "multinomial" => g.multinomial(
            args[0].as_i64().unwrap(),
            &floats(&args[1]),
            &shape.unwrap(),
        ),
        "dirichlet" => g.dirichlet(&floats(&args[0]), &shape.unwrap()),
        "mixed" => {
            let mut out = Vec::new();
            for _ in 0..6 {
                out.push(g.standard_normal());
                out.push(g.integers::<NoObject>(0, 100, false, &[])?.to_floats()?[0]);
                out.push(g.random());
            }
            Ok(A::floats(vec![out.len()], out))
        }
        _ => {
            let mut given: Vec<A> = args.iter().map(array).collect();
            for (_, default) in &parameters(name).unwrap()[given.len()..] {
                given.push(A::scalar(
                    rsympy_numpy::FLOAT64,
                    Scalar::Float(default.unwrap()),
                ));
            }
            g.array(name, &given, shape.as_deref())
        }
    }
}

#[test]
fn numpys_numbers() {
    let text = include_str!("../../../oracle/diff/numpy_random.json");
    let all: Value = serde_json::from_str(text).unwrap();
    let mut wrong = Vec::new();
    let vectors = all["vectors"].as_array().unwrap();
    for v in vectors {
        let (old, name) = (v[0].as_bool().unwrap(), v[2].as_str().unwrap());
        let expected = v[5].as_array().unwrap();
        let out = got(old, &v[1], name, v[3].as_array().unwrap(), &v[4]);
        let same = match (&out, expected.first()) {
            (Err(e), Some(Value::String(class))) => {
                let mine = match e.kind {
                    ErrorKind::Value => "ValueError",
                    ErrorKind::Type => "TypeError",
                    ErrorKind::Overflow => "OverflowError",
                    _ => "other",
                };
                mine == class && Some(e.message.as_str()) == expected[1].as_str()
            }
            (Ok(a), Some(x)) if !x.is_string() => {
                a.size() == expected.len()
                    && match a.to_buf() {
                        Buf::Int(v) => v.iter().zip(expected).all(|(a, b)| Some(*a) == b.as_i64()),
                        _ => a
                            .to_floats()
                            .unwrap()
                            .iter()
                            .zip(expected)
                            .all(|(a, b)| Some(*a) == b.as_f64()),
                    }
            }
            _ => false,
        };
        if !same {
            wrong.push(format!(
                "old {old} seed {} {name}{}: {:?}\n  expected {:.300}",
                v[1],
                v[3],
                out.map(|a| a.repr("array").chars().take(200).collect::<String>()),
                v[5].to_string()
            ));
        }
    }
    assert!(
        wrong.is_empty(),
        "{} of {} are wrong:\n{}",
        wrong.len(),
        vectors.len(),
        wrong[..wrong.len().min(25)].join("\n")
    );
}
