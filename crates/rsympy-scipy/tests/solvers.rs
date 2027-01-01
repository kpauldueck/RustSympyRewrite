//! MINPACK's and ODEPACK's solvers against SciPy's numbers in `solvers.txt`,
//! which `oracle/gen_diff_solvers.py` writes: the same problems by the same
//! names, with the numbers of steps and evaluations.

use rsympy_scipy::{lsoda, minpack};

/// The numbers under this name.
fn expected(name: &str) -> Vec<f64> {
    let line = include_str!("solvers.txt")
        .lines()
        .find_map(|l| l.strip_prefix(name)?.strip_prefix(' '))
        .expect("in the file");
    line.split(' ')
        .map(|x| x.parse().expect("a number"))
        .collect()
}

fn compare(name: &str, got: &[f64], tolerance: f64) {
    let there = expected(name);
    assert_eq!(got.len(), there.len(), "{name}");
    for (i, (a, b)) in got.iter().zip(&there).enumerate() {
        assert!(
            (a - b).abs() <= tolerance * b.abs().max(1e-6),
            "{name}[{i}]: {a} instead of {b}\n{got:?}\n{there:?}"
        );
    }
}

fn rosen(x: &[f64], r: &mut [f64]) {
    r[0] = 10.0 * (x[1] - x[0] * x[0]);
    r[1] = 1.0 - x[0];
}

fn tridiagonal(x: &[f64], r: &mut [f64]) {
    for i in 0..x.len() {
        r[i] = (3.0 - 2.0 * x[i]) * x[i] + 1.0;
        if i > 0 {
            r[i] -= x[i - 1];
        }
        if i + 1 < x.len() {
            r[i] -= 2.0 * x[i + 1];
        }
    }
}

fn options(evaluations: usize) -> minpack::Options {
    minpack::Options {
        ftol: 1.49012e-8,
        xtol: 1.49012e-8,
        gtol: 0.0,
        evaluations,
        factor: 100.0,
        scales: None,
    }
}

#[test]
fn equations() {
    use minpack::Jacobian::{Band, Differences, Exact};
    let check = |name, f: minpack::Function, jacobian, x: &[f64]| {
        let s = minpack::hybrid(f, jacobian, x, &options(200 * (x.len() + 1)));
        let counts = [f64::from(s.info), s.evaluations as f64];
        let all = [&s.x[..], &s.values, &counts, &s.qtf, &s.r].concat();
        compare(name, &all, 1e-6);
    };
    let eps = f64::EPSILON;
    let mut matrix = |x: &[f64], m: &mut [f64]| {
        m.copy_from_slice(&[-20.0 * x[0], -1.0, 10.0, 0.0]);
    };
    check("rosen", &mut rosen, Differences(eps), &[-1.2, 1.0]);
    check("jrosen", &mut rosen, Exact(&mut matrix), &[-1.2, 1.0]);
    check("trid", &mut tridiagonal, Differences(eps), &[-1.0; 9]);
    check("band", &mut tridiagonal, Band(eps, 1, 1), &[-1.0; 9]);
}

const BARD: [f64; 15] = [
    0.14, 0.18, 0.22, 0.25, 0.29, 0.32, 0.35, 0.39, 0.37, 0.58, 0.73, 0.96, 1.34, 2.10, 4.39,
];

fn bard(x: &[f64], r: &mut [f64]) {
    for i in 0..15 {
        let u = i as f64 + 1.0;
        let v = 16.0 - u;
        r[i] = BARD[i] - (x[0] + u / (v * x[1] + u.min(v) * x[2]));
    }
}

fn decay(p: &[f64], r: &mut [f64]) {
    for (i, r) in r.iter_mut().enumerate() {
        let t = i as f64 * 4.0 / 19.0;
        let there = 2.5 * (-1.3 * t).exp() + 0.5 + 0.01 * (37.0 * t).sin();
        *r = p[0] * (-p[1] * t).exp() + p[2] - there;
    }
}

#[test]
fn fits() {
    use minpack::Jacobian::{Differences, Exact};
    let check = |name, f: minpack::Function, m: usize, jacobian| {
        let s = minpack::least_squares(f, jacobian, &[1.0; 3], m, &options(800));
        let counts = [f64::from(s.info), s.evaluations as f64];
        let order: Vec<f64> = s.order.iter().map(|&i| i as f64).collect();
        let diagonal: Vec<f64> = (0..3).map(|i| s.factors[i * m + i]).collect();
        compare(
            name,
            &[&s.x[..], &counts, &s.qtf, &order, &diagonal].concat(),
            1e-2,
        );
    };
    let mut matrix = |p: &[f64], j: &mut [f64]| {
        for i in 0..20 {
            let t = i as f64 * 4.0 / 19.0;
            let e = (-p[1] * t).exp();
            (j[i], j[20 + i], j[40 + i]) = (e, -p[0] * t * e, 1.0);
        }
    };
    check("bard", &mut bard, 15, Differences(f64::EPSILON));
    check("exp", &mut decay, 20, Differences(f64::EPSILON));
    check("jexp", &mut decay, 20, Exact(&mut matrix));
}

fn pendulum(_: f64, y: &[f64], d: &mut [f64]) {
    d[0] = y[1];
    d[1] = -0.25 * y[1] - 5.0 * y[0].sin();
}

fn robertson(_: f64, y: &[f64], d: &mut [f64]) {
    d[0] = -0.04 * y[0] + 1e4 * y[1] * y[2];
    d[1] = 0.04 * y[0] - 1e4 * y[1] * y[2] - 3e7 * (y[1] * y[1]);
    d[2] = 3e7 * (y[1] * y[1]);
}

fn van_der_pol(_: f64, y: &[f64], d: &mut [f64]) {
    d[0] = y[1];
    d[1] = 1000.0 * (1.0 - y[0] * y[0]) * y[1] - y[0];
}

fn equations_in_time(
    name: &str,
    f: lsoda::Function,
    mut jacobian: lsoda::Jacobian,
    y: &[f64],
    times: &[f64],
    settings: lsoda::Settings,
    before: Option<f64>,
) {
    let mut s = lsoda::Lsoda::new(y.len(), times[0], settings);
    let mut y = y.to_vec();
    let mut values = vec![];
    let mut rows: [Vec<f64>; 8] = Default::default();
    for &t in &times[1..] {
        let task = match before {
            Some(b) if t <= b => lsoda::Task::ToBefore(t, b),
            _ => lsoda::Task::To(t),
        };
        s.advance(&mut *f, &mut jacobian, &mut y, task)
            .expect("a solution");
        values.extend_from_slice(&y);
        let numbers = [
            s.hu,
            s.tn,
            s.steps as f64,
            s.evaluations as f64,
            s.jacobians as f64,
            s.order as f64,
            if s.is_stiff() { 2.0 } else { 1.0 },
            s.changed,
        ];
        for (row, x) in rows.iter_mut().zip(numbers) {
            row.push(x);
        }
    }
    // (the last digits of the logarithms decide a little about each step)
    compare(name, &[values, rows.concat()].concat(), 1e-3);
}

#[test]
fn over_time() {
    use lsoda::Jacobian::{Differences, Exact};
    let settings = lsoda::Settings::default;
    let whole = |n: usize, h: f64| (0..n).map(|i| i as f64 * h).collect::<Vec<f64>>();
    let start = [3.041_592_653_5, 0.0];
    equations_in_time(
        "pend",
        &mut pendulum,
        Differences,
        &start,
        &whole(11, 1.0),
        settings(),
        None,
    );
    let stiff = || lsoda::Settings {
        rtol: vec![1e-4],
        atol: vec![1e-6, 1e-10, 1e-6],
        ..settings()
    };
    let times = [0.0, 0.4, 4.0, 40.0, 400.0, 4000.0];
    equations_in_time(
        "rob",
        &mut robertson,
        Differences,
        &[1.0, 0.0, 0.0],
        &times,
        stiff(),
        None,
    );
    let mut matrix = |_: f64, y: &[f64], m: &mut [f64]| {
        m.copy_from_slice(&[
            -0.04,
            0.04,
            0.0, //
            1e4 * y[2],
            -1e4 * y[2] - 6e7 * y[1],
            6e7 * y[1], //
            1e4 * y[1],
            -1e4 * y[1],
            0.0,
        ]);
    };
    equations_in_time(
        "jrob",
        &mut robertson,
        Exact(&mut matrix),
        &[1.0, 0.0, 0.0],
        &times,
        stiff(),
        None,
    );
    let many = lsoda::Settings {
        steps: 5000,
        ..settings()
    };
    equations_in_time(
        "vdp",
        &mut van_der_pol,
        Differences,
        &[2.0, 0.0],
        &whole(7, 500.0),
        many,
        None,
    );
    equations_in_time(
        "crit",
        &mut pendulum,
        Differences,
        &[1.0, 0.0],
        &whole(4, 1.0),
        settings(),
        Some(1.5),
    );
}

fn rosenbrock(x: &[f64], g: &mut [f64]) -> f64 {
    g.fill(0.0);
    let mut f = 0.0;
    for i in 0..x.len() - 1 {
        let a = x[i + 1] - x[i] * x[i];
        f += 100.0 * a * a + (1.0 - x[i]).powi(2);
        g[i] += -400.0 * x[i] * a - 2.0 * (1.0 - x[i]);
        g[i + 1] += 200.0 * a;
    }
    f
}

#[test]
fn least_values() {
    use rsympy_scipy::lbfgsb::{Lbfgsb, Task};
    let inf = f64::INFINITY;
    let check = |name, x: &[f64], lower: &[f64], upper: &[f64], (m, factr, pgtol)| {
        let mut x = x.to_vec();
        let mut s = Lbfgsb::new(lower, upper, m, factr, pgtol, 20);
        let (mut f, mut g) = (0.0, vec![0.0; x.len()]);
        let (mut evaluations, mut iterations) = (0, 0);
        let n = x.len();
        loop {
            match s.advance(&mut x, &mut f, &mut g) {
                Task::Evaluate => {
                    f = rosenbrock(&x, &mut g);
                    evaluations += 1;
                }
                Task::Iterated => {
                    iterations += 1;
                    // (from then on the last digits decide)
                    if iterations == 30 && n > 8 {
                        break;
                    }
                }
                _ => break,
            }
        }
        let numbers = [f, f64::from(evaluations), f64::from(iterations)];
        let near = expected(name);
        assert_eq!(
            numbers[1..],
            near[n + 1..n + 3],
            "{name}: evaluations, steps"
        );
        compare(name, &[&x[..], &numbers, &near[n + 3..]].concat(), 1e-4);
    };
    let usual = (10, 2.220446049250313e-9 / f64::EPSILON, 1e-5);
    let x = [-1.2, 1.0, -1.2, 1.0, 0.5];
    check("free", &x, &[-inf; 5], &[inf; 5], usual);
    let (lower, upper) = ([-2.0, 0.3, -inf, -1.0, -inf], [0.8, inf, 0.7, 2.0, inf]);
    check("bound", &x, &lower, &upper, usual);
    check("small", &[3.0; 8], &[1.5; 8], &[5.0; 8], usual);
    let x: Vec<f64> = (0..20)
        .map(|i| if i % 2 == 0 { -1.2 } else { 1.0 })
        .collect();
    check("mem", &x, &[-inf; 20], &[inf; 20], (3, usual.1, usual.2));
    let upper: Vec<f64> = (0..20).map(|i| 0.9 + 0.02 * f64::from(i)).collect();
    check(
        "tight",
        &x,
        &[-1.5; 20],
        &upper,
        (4, 1e-15 / f64::EPSILON, 1e-9),
    );
}

#[test]
fn roots() {
    use rsympy_scipy::optimize::{Method, root};
    let mut cube = |x: f64| x.powi(3) - 2.0 * x - 5.0;
    let mut cosine = |x: f64| x.cos() - x;
    let mut decay = |x: f64| (-x).exp() - 1e-3 * x;
    for (name, method) in [
        ("bisect", Method::Bisect),
        ("ridder", Method::Ridder),
        ("brentq", Method::Brentq),
        ("brenth", Method::Brenth),
    ] {
        let check = |i: usize, f: &mut dyn FnMut(f64) -> f64, a, b| {
            let r = root(method, f, a, b, 2e-12, 4.0 * f64::EPSILON, 100).expect("a root");
            let numbers = [r.x, r.evaluations as f64, r.iterations as f64];
            assert!(r.converged);
            compare(&format!("{name}{i}"), &numbers, 1e-13);
        };
        check(0, &mut cube, 2.0, 3.0);
        check(1, &mut cosine, 0.0, 1.0);
        check(2, &mut decay, -1.0, 20.0);
    }
}

/// The function with its gradient, and the constraints with theirs by rows.
type Problem<'a> = &'a dyn Fn(&[f64], &mut [f64]) -> (f64, Vec<f64>, Vec<Vec<f64>>);

#[test]
fn constraints() {
    use rsympy_scipy::linalg::Matrix;
    use rsympy_scipy::slsqp::{Slsqp, Values};
    let nan = f64::NAN;
    let check = |name, problem: Problem, x: &[f64], meq: usize, lower: &[f64], upper: &[f64]| {
        let n = x.len();
        let mut x = x.to_vec();
        let mut g = vec![0.0; n];
        let (mut f, mut d, mut rows) = problem(&x, &mut g);
        let m = d.len();
        let mut s = Slsqp::new(n, m, meq, 1e-6, 100);
        loop {
            let mut normals = Matrix::zeros(m, n);
            for i in 0..m {
                for j in 0..n {
                    normals[(i, j)] = rows[i][j];
                }
            }
            let values = Values {
                f,
                gradient: &g,
                constraints: &d,
                normals: &normals,
            };
            s.advance(&mut x, &values, lower, upper);
            match s.mode {
                1 => (f, d, _) = problem(&x, &mut vec![0.0; n]),
                -1 => (f, d, rows) = problem(&x, &mut g),
                _ => break,
            }
        }
        let there = expected(name);
        let numbers = [
            f,
            f64::from(s.mode),
            s.iterations as f64,
            there[n + 3],
            there[n + 4],
        ];
        let multipliers = if s.mode == 0 {
            &s.multipliers
        } else {
            &there[n + 5..]
        };
        compare(name, &[&x[..], &numbers, multipliers].concat(), 1e-4);
    };
    let quadratic = |x: &[f64], g: &mut [f64]| {
        g.copy_from_slice(&[2.0 * (x[0] - 1.0), 2.0 * (x[1] - 2.5)]);
        (x[0] - 1.0).powi(2) + (x[1] - 2.5).powi(2)
    };
    let lines = |x: &[f64], g: &mut [f64]| {
        let d = [
            x[0] - 2.0 * x[1] + 2.0,
            -x[0] - 2.0 * x[1] + 6.0,
            -x[0] + 2.0 * x[1] + 2.0,
        ];
        let rows = vec![vec![1.0, -2.0], vec![-1.0, -2.0], vec![-1.0, 2.0]];
        (quadratic(x, g), d.to_vec(), rows)
    };
    check("quad", &lines, &[2.0, 0.0], 0, &[0.0; 2], &[nan; 2]);
    let hs71 = |x: &[f64], g: &mut [f64]| {
        let (a, b, c, d) = (x[0], x[1], x[2], x[3]);
        g.copy_from_slice(&[d * (2.0 * a + b + c), a * d, a * d + 1.0, a * (a + b + c)]);
        let values = vec![a * a + b * b + c * c + d * d - 40.0, a * b * c * d - 25.0];
        let rows = vec![
            x.iter().map(|x| 2.0 * x).collect(),
            vec![b * c * d, a * c * d, a * b * d, a * b * c],
        ];
        (a * d * (a + b + c) + c, values, rows)
    };
    check(
        "hs71",
        &hs71,
        &[1.0, 5.0, 5.0, 1.0],
        1,
        &[1.0; 4],
        &[5.0; 4],
    );
    let free = |x: &[f64], g: &mut [f64]| (rosenbrock(x, g), vec![], vec![]);
    check(
        "ros",
        &free,
        &[-1.2, 1.0, -1.2, 1.0, 0.5],
        0,
        &[nan; 5],
        &[nan; 5],
    );
    let disc = |x: &[f64], g: &mut [f64]| {
        let row = vec![-2.0 * x[0], -2.0 * x[1]];
        (
            rosenbrock(x, g),
            vec![1.0 - x[0] * x[0] - x[1] * x[1]],
            vec![row],
        )
    };
    check("circle", &disc, &[0.1, 0.1], 0, &[nan; 2], &[nan; 2]);
}
