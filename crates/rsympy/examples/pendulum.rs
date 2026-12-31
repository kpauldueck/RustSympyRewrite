//! The equations of motion of a double pendulum, worked out from its energy,
//! then integrated as fast numeric code: what a simulation needs from a
//! computer algebra system.
//!
//! ```sh
//! cargo run --release -p rsympy --example pendulum
//! ```

use std::time::Instant;

use rsympy::{Expr, Lambdified, Matrix, Result, apply, diff, lambdify, parse, rational, symbol};

/// The accelerations of both angles, and the energy, as functions of the
/// angles, their speeds, and the numbers of the pendulum.
fn equations() -> Result<Lambdified> {
    let t = symbol("t");
    let [a, b] = [apply("a", [&t])?, apply("b", [&t])?];
    let [va, vb] = [diff(&a, &t)?, diff(&b, &t)?];
    let numbers = ["m1", "m2", "l1", "l2", "g"].map(symbol);
    let [m1, m2, _, _, g] = &numbers;

    // where the two weights are
    let first = [parse("l1*sin(a(t))")?, parse("-l1*cos(a(t))")?];
    let second = [
        &first[0] + parse("l2*sin(b(t))")?,
        &first[1] - parse("l2*cos(b(t))")?,
    ];
    let kinetic = |m: &Expr, p: &[Expr; 2]| -> Result<Expr> {
        let [x, y] = [diff(&p[0], &t)?, diff(&p[1], &t)?];
        Ok(rational(1, 2) * m * (&x * &x + &y * &y))
    };
    let moving = kinetic(m1, &first)? + kinetic(m2, &second)?;
    let height = m1 * g * &first[1] + m2 * g * &second[1];
    let lagrangian = &moving - &height;

    // d/dt (dL/dv) - dL/dq = 0, which is linear in the accelerations
    let mut lines = vec![];
    for (q, v) in [(&a, &va), (&b, &vb)] {
        lines.push(diff(diff(&lagrangian, v)?, &t)? - diff(&lagrangian, q)?);
    }
    let accelerations = [diff(&va, &t)?, diff(&vb, &t)?];
    let lines = Matrix::column(lines)?;
    let mass = lines.jacobian(&accelerations)?;
    let mut force = lines;
    for x in &accelerations {
        force = force.subs(x, 0)?;
    }
    let found = mass.solve(&force.scale(-1)?)?.simplify()?;
    println!("a'' = {}", found.get(0, 0).expect("two rows"));

    let mut inputs = vec![a, b, va, vb];
    inputs.extend(numbers);
    let mut outputs = found.entries();
    outputs.push(moving + height);
    lambdify(inputs, outputs)
}

fn main() -> Result<()> {
    let start = Instant::now();
    let f = equations()?;
    println!(
        "worked out in {:.1} ms",
        start.elapsed().as_secs_f64() * 1e3
    );

    // (angles, speeds, then what stays the same)
    let mut state = [2.0, 1.0, 0.0, 0.0, 1.0, 0.5, 1.0, 0.8, 9.81];
    let slope = |s: &[f64; 9]| {
        let mut out = [0.0; 3];
        f.eval_into(s, &mut out);
        ([s[2], s[3], out[0], out[1]], out[2])
    };
    let (_, energy) = slope(&state);
    let (steps, h) = (100_000, 1e-4);
    let start = Instant::now();
    for _ in 0..steps {
        // the rule of Runge and Kutta
        let shifted = |k: &[f64; 4], h: f64| {
            let mut s = state;
            (0..4).for_each(|i| s[i] += h * k[i]);
            s
        };
        let (k1, _) = slope(&state);
        let (k2, _) = slope(&shifted(&k1, h / 2.0));
        let (k3, _) = slope(&shifted(&k2, h / 2.0));
        let (k4, _) = slope(&shifted(&k3, h));
        for i in 0..4 {
            state[i] += h / 6.0 * (k1[i] + 2.0 * k2[i] + 2.0 * k3[i] + k4[i]);
        }
    }
    let each = start.elapsed().as_secs_f64() / f64::from(4 * steps) * 1e9;
    println!("after 10 s: a = {:.6}, b = {:.6}", state[0], state[1]);
    println!("one evaluation takes {each:.0} ns");
    let drift = (slope(&state).1 - energy).abs() / energy.abs();
    println!("the energy changed by {drift:.1e} of itself");
    assert!(drift < 1e-9);
    Ok(())
}
