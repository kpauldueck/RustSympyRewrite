//! Differential tests against SymPy: replays `oracle/diff/core_sequences.json`
//! (`sympy.discrete`, `sympy.series.sequences`, `.fourier` and `.formal`; see
//! `oracle/gen_diff_sequences.py`).

mod common;

use common::{Value, Vector, run_partial};
use rsympy_core::discrete::{convolutions, recurrences, transforms};
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_core::series::formal::{self, compute, product};
use rsympy_core::series::fourier;
use rsympy_core::series::sequences::{self, Limits};
use rsympy_core::series::series_class;
use rsympy_core::{ClassId as C, Expr, construct, ops, s, symbol, testing};

/// The generator's `canon`: the Dummies of `text` renumbered by first
/// appearance.
fn canon(text: &str) -> String {
    const INDEX: &str = ", dummy_index=";
    let mut out = String::new();
    let mut seen: Vec<(&str, &str)> = Vec::new();
    let mut rest = text;
    while let Some(pos) = rest.find("Dummy('") {
        let (before, dummy) = rest.split_at(pos);
        let at = dummy.find(INDEX).expect("a Dummy has its dummy_index");
        let digits = &dummy[at + INDEX.len()..];
        let end = digits.find(')').expect("closing paren");
        let name = dummy["Dummy('".len()..].split('\'').next();
        let key = (name.expect("a name"), &digits[..end]);
        let number = seen.iter().position(|k| *k == key).unwrap_or_else(|| {
            seen.push(key);
            seen.len() - 1
        });
        out.push_str(before);
        out.push_str(&dummy[..at + INDEX.len()]);
        out.push_str(&number.to_string());
        rest = &digits[end..];
    }
    out + rest
}

/// The generator's `render` of a SymPy object.
fn text(e: &Expr) -> String {
    // (the encoding names some classes with their module)
    let mut code = testing::encode(e);
    for module in ["fourier", "formal", "sequences"] {
        code = code.replace(&format!("sympy.series.{module}."), "");
    }
    format!("{code} ~ {e}")
}

/// The generator's `render` of a list.
fn list(items: impl IntoIterator<Item = Expr>) -> String {
    joined(items.into_iter().map(|e| text(&e)))
}

fn joined(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join("; "))
}

fn int(n: i64) -> Expr {
    Expr::integer(n)
}

/// The items of the Tuple that argument `i` is.
fn items(v: &Vector, i: usize) -> Vec<Expr> {
    v.expr(i).args().to_vec()
}

fn flag(v: &Vector, key: &str) -> bool {
    v.params[key].as_bool().unwrap_or(false)
}

/// `sequence(*args[i:i + 2])`.
fn sequence(v: &Vector, i: usize) -> Expr {
    sequences::sequence(&v.expr(i), Limits::from_items(v.expr(i + 1).args()))
}

fn list_of(v: Vec<Expr>) -> Obj {
    Obj::list(v.into_iter().map(Obj::Expr).collect())
}

/// `render` of what the function of `sympy.discrete` gives.
fn by_name(name: &str, args: Vec<Obj>, kwargs: Vec<(String, Obj)>) -> String {
    let f = dispatch::object(&format!("sympy.discrete.{name}"), false);
    let out = dispatch::iterate(&dispatch::call(&f, args, kwargs));
    joined(out.iter().map(|o| match o {
        Obj::Int(i) => i.to_string(),
        Obj::Expr(e) => text(e),
        _ => unreachable!("numbers only"),
    }))
}

fn discrete(v: &Vector) -> String {
    let dps = v.params["dps"].as_i64();
    let a = || items(v, 0);
    let b = || items(v, 1);
    let subset = flag(v, "subset");
    match v.op.as_str() {
        "fft" => list(transforms::fft(&a(), dps)),
        "ifft" => list(transforms::ifft(&a(), dps)),
        "fwht" => list(transforms::fwht(&a())),
        "ifwht" => list(transforms::ifwht(&a())),
        name @ ("ntt" | "intt") => {
            let prime = Obj::Int(v.int(1));
            by_name(
                &format!("transforms.{name}"),
                vec![list_of(a()), prime],
                vec![],
            )
        }
        "mobius_transform" => list(transforms::mobius_transform(&a(), subset)),
        "inverse_mobius_transform" => list(transforms::inverse_mobius_transform(&a(), subset)),
        "convolution_fft" => list(convolutions::convolution_fft(&a(), &b(), None)),
        "convolution_fwht" => list(convolutions::convolution_fwht(&a(), &b())),
        "convolution_subset" => list(convolutions::convolution_subset(&a(), &b())),
        "covering_product" => list(convolutions::covering_product(&a(), &b())),
        "intersecting_product" => list(convolutions::intersecting_product(&a(), &b())),
        "convolution_ntt" => {
            let args = vec![list_of(a()), list_of(b()), Obj::Int(v.int(2))];
            by_name("convolutions.convolution_ntt", args, vec![])
        }
        "convolution" => {
            let given = |o: Option<Obj>| o.unwrap_or(Obj::None);
            let cycle = v.params["cycle"].as_i64().unwrap_or(0);
            let options = vec![
                ("cycle".to_string(), Obj::Int(cycle.into())),
                ("dps".to_string(), given(dps.map(|n| Obj::Int(n.into())))),
                (
                    "dyadic".to_string(),
                    given(flag(v, "dyadic").then_some(Obj::Bool(true))),
                ),
                (
                    "subset".to_string(),
                    given(subset.then_some(Obj::Bool(true))),
                ),
            ];
            by_name(
                "convolutions.convolution",
                vec![list_of(a()), list_of(b())],
                options,
            )
        }
        "linrec" => text(&recurrences::linrec(&a(), &b(), &v.int(2))),
        _ => unreachable!("not an op of sympy.discrete"),
    }
}

fn sequence_property(e: &Expr, name: &str) -> String {
    match name {
        "gen" => text(&sequences::generator(e)),
        "interval" => text(&sequences::interval(e)),
        "start" => text(&sequences::start(e)),
        "stop" => text(&sequences::stop(e)),
        "length" => text(&sequences::length(e)),
        "variables" => list(sequences::variables(e)),
        _ => panic!("no property {name}"),
    }
}

fn recursive(v: &Vector) -> String {
    let e = sequences::recursive_seq(&v.expr(0), &v.expr(1), &v.expr(2), &items(v, 3), &v.expr(4));
    let first = sequences::slice(&e, None, Some(&int(7)), None);
    joined([
        text(&e),
        text(&e.args()[3]),
        text(&sequences::recurrence(&e)),
        // (its interval is a tuple)
        list([sequences::start(&e), sequences::stop(&e)]),
        list(first),
        text(&sequences::coeff(&e, &int(9))),
    ])
}

fn fourier_op(e: &Expr, name: &str) -> String {
    if name == "self" {
        return text(e);
    }
    let x = fourier::x(e).clone();
    let two = int(2);
    let half = Expr::rational(1, 2);
    match name {
        "truncate" => list([1, 3, 5].map(|n| fourier::truncate(e, Some(n)))),
        "sigma_approximation" => list([1, 3].map(|n| fourier::sigma_approximation(e, &int(n)))),
        "shift" => text(&fourier::shift(e, &int(3))),
        "shift_y" => text(&fourier::shift(e, &symbol::symbol("y"))),
        "shift_x" => text(&fourier::shift(e, &x)),
        "shiftx" => text(&fourier::shiftx(e, &half)),
        "shiftx_x" => text(&fourier::shiftx(e, &ops::add(&x, &s::one()))),
        "scale" => text(&fourier::scale(e, &two)),
        "scalex" => text(&fourier::scalex(e, &int(3))),
        "neg" => text(&ops::neg(e)),
        "properties" => {
            let (from, to) = fourier::period(e);
            let (a0, _, _) = fourier::coefficients(e);
            list([
                fourier::function(e).clone(),
                x,
                from.clone(),
                to.clone(),
                a0.clone(),
                series_class::interval(e),
                series_class::start(e),
                series_class::stop(e),
                series_class::length(e),
                fourier::half_period(e),
            ])
        }
        "terms" => list((0..4).map(|n| series_class::term(e, &int(n)))),
        "add_x" => text(&ops::add(e, &x)),
        "add_y" => text(&ops::add(e, &symbol::symbol("y"))),
        _ => panic!("no fourier op {name}"),
    }
}

/// `FourierSeries(f, limits, (a0, an, bn))` from the formulas of an and bn.
fn fourier_of_parts(v: &Vector) -> Expr {
    let n = symbol::symbol("n");
    let formula = |i| {
        let limits = Limits::Full(n.clone(), s::one(), s::infinity());
        sequences::seq_formula(&v.expr(i), limits)
    };
    let parts = construct::raw(C::Tuple, vec![v.expr(2), formula(3), formula(4)]);
    construct::raw(C::FourierSeries, vec![v.expr(0), v.expr(1), parts])
}

/// `fps(f, x, x0, dir)`.
fn fps(f: &Expr, x: &Expr, x0: &Expr, dir: &Expr) -> Expr {
    compute::fps(f, Some(x), x0, dir, compute::Options::default())
}

/// `FormalPowerSeries(f, x, x0, dir, (ak, xk, ind))` from argument `i` on, with
/// the formulas of ak and xk.
fn formal_of_parts(v: &Vector, i: usize) -> Expr {
    let k = symbol::symbol("k");
    let formula = |j| {
        let limits = Limits::Full(k.clone(), s::zero(), s::infinity());
        sequences::seq_formula(&v.expr(i + j), limits)
    };
    let parts = [formula(3), formula(4), v.expr(i + 5)];
    let x = symbol::symbol("x");
    formal::new(v.expr(i), &x, &v.expr(i + 1), &v.expr(i + 2), parts)
}

/// What the generator records of a product, composition or inverse.
fn pair_text(e: &Expr) -> String {
    list([
        e.clone(),
        formal::truncate(e, &int(4)),
        formal::function(product::ffps(e)),
        formal::function(product::gfps(e)),
        series_class::interval(e),
        formal::parts(e).2.clone(),
    ])
}

fn formal_op(e: &Expr, name: &str) -> String {
    let x = symbol::symbol("x");
    let y = symbol::symbol("y");
    match name {
        "self" => text(e),
        // what `fps` gives back as it is
        "self_truncate" if !formal::is_formal(e) => text(e),
        "self_truncate" => list([e.clone(), formal::truncate(e, &int(4))]),
        "truncate" => list([6, 3].map(|n| formal::truncate(e, &int(n)))),
        "polynomial" => list([1, 4, 7].map(|n| formal::polynomial(e, &int(n)))),
        "terms" => list((0..6).map(|n| series_class::term(e, &int(n)))),
        "properties" => list([
            formal::function(e),
            formal::x(e).clone(),
            formal::x0(e).clone(),
            formal::dir(e).clone(),
            series_class::interval(e),
            series_class::start(e),
            series_class::stop(e),
            series_class::length(e),
            formal::infinite(e),
        ]),
        "diff" => text(&e.diff(&x)),
        "diff_y" => text(&e.diff(&y)),
        "integrate" => text(&formal::integrate(e, &x)),
        "neg" => text(&ops::neg(e)),
        "mul" => text(&ops::mul(e, &int(3))),
        "mul_y" => text(&ops::mul(&y, e)),
        "add_x" => text(&ops::add(e, &ops::pow(&x, &int(2)))),
        "leading" => text(&rsympy_core::series::protocol::as_leading_term(
            e,
            &x,
            None,
            &s::zero(),
        )),
        "coeff_bell" => text(&formal::coeff_bell(e, &int(3))),
        _ => panic!("no fps op {name}"),
    }
}

fn call(v: &Vector) -> String {
    let x = symbol::symbol("x");
    let k = symbol::symbol("k");
    let unknown = |name: &str| {
        let f = testing::parse_function(&format!("Function('{name}')"));
        compute::Unknown(f.expect("a Function"))
    };
    match v.op.as_str() {
        "sequence" => text(&sequence(v, 0)),
        "property" => sequence_property(&sequence(v, 0), v.param_str("name")),
        "coeff" => text(&sequences::coeff(&sequence(v, 0), &v.expr(2))),
        "_ith_point" => text(&sequences::ith_point(&sequence(v, 0), &v.expr(2))),
        "coeff_mul" => text(&sequences::coeff_mul(&sequence(v, 0), &v.expr(2))),
        "neg" => text(&ops::neg(&sequence(v, 0))),
        "slice" => {
            let bound = |key: &str| v.params[key].as_i64().map(int);
            let (lo, hi, step) = (bound("lo"), bound("hi"), bound("step"));
            list(sequences::slice(
                &sequence(v, 0),
                lo.as_ref(),
                hi.as_ref(),
                step.as_ref(),
            ))
        }
        "binary" => {
            let (a, b) = (sequence(v, 0), sequence(v, 2));
            text(&match v.param_str("symbol") {
                "+" => ops::add(&a, &b),
                "-" => ops::sub(&a, &b),
                _ => ops::mul(&a, &b),
            })
        }
        "SeqAdd" | "SeqMul" => {
            let cls = if v.op == "SeqAdd" {
                C::SeqAdd
            } else {
                C::SeqMul
            };
            let parts = [sequence(v, 0), sequence(v, 2), sequence(v, 4)];
            let e = sequences::seq_op(cls, &parts, flag(v, "evaluate"));
            let interval = sequences::interval(&e);
            let first = sequences::slice(&e, None, Some(&int(4)), None);
            joined([text(&e), text(&interval), list(first)])
        }
        "recursive" => recursive(v),
        "fourier" => fourier_op(&fourier_of_parts(v), v.param_str("name")),
        "finite_fourier" => {
            let limits = Limits::from_items(v.expr(1).args());
            let e = fourier::fourier_series(&v.expr(0), limits, true);
            fourier_op(&e, v.param_str("name"))
        }
        "fps" => {
            let e = fps(&v.expr(0), &v.expr(1), &v.expr(2), &v.expr(3));
            formal_op(&e, v.param_str("name"))
        }
        "formal" => formal_op(&formal_of_parts(v, 0), v.param_str("name")),
        "formal_binary" => {
            let (a, b) = (formal_of_parts(v, 0), formal_of_parts(v, 6));
            text(&match v.param_str("symbol") {
                "+" => ops::add(&a, &b),
                _ => ops::sub(&a, &b),
            })
        }
        "formal_pair" => {
            let (a, b) = (formal_of_parts(v, 0), formal_of_parts(v, 6));
            pair_text(&match v.param_str("name") {
                "product" => product::product(&a, &b),
                _ => product::compose(&a, &b),
            })
        }
        "formal_inverse" => pair_text(&product::inverse(&formal_of_parts(v, 0))),
        "formal_inverse_term" => {
            let e = product::inverse(&formal_of_parts(v, 0));
            text(&series_class::term(&e, &int(2)))
        }
        "rational_independent" => list(compute::rational_independent(&items(v, 0), &x)),
        "simpleDE" => {
            let (e, f) = (v.expr(0), unknown("f"));
            let des = compute::simple_de(&e, &x, &f, 4);
            let pair = |(de, k): (Expr, i64)| joined([text(&de), k.to_string()]);
            joined(des.map(pair).take(2))
        }
        "rational_algorithm" => match compute::rational_algorithm(&v.expr(0), &x, &k, 3, false) {
            Some((a, b, i)) => joined([text(&a), text(&b), i.to_string()]),
            None => "None".to_string(),
        },
        "exp_re" => text(&compute::exp_re(&v.expr(0), &unknown("r"), &k)),
        "hyper_re" => text(&compute::hyper_re(&v.expr(0), &unknown("r"), &k)),
        _ => discrete(v),
    }
}

#[test]
fn vectors_match_sympy() {
    run_partial("sequences", 0, |v| Value::Str(canon(&call(v))));
}
