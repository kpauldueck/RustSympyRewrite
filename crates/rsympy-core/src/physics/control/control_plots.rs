//! `sympy.physics.control.control_plots`: the numbers and the expressions
//! that the plots of a system show, and the plots as they are without
//! matplotlib: most stop at its name.

use super::lti::{is_siso_class, to_expr, var};
use crate::error::{ErrorKind, not_ported, raise};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, fk, or, tup, v};
use crate::plotting::array::NdArray;
use crate::plotting::series::{latex, to_float};

pub(super) const PATH: &str = "sympy.physics.control.control_plots.";

fn value_error(msg: &str) -> ! {
    raise(ErrorKind::ValueError, msg)
}

/// `_check_system(system)`.
fn check_system(system: &V) {
    if !is_siso_class(system) {
        raise(
            ErrorKind::NotImplementedError,
            "Only SISO LTI systems are currently supported.",
        );
    }
    let sys = to_expr(system).expr();
    if sys.free_symbols().len() > 1 {
        value_error(
            "Extra degree of freedom found. Make sure that there are no free symbols in the \
             dynamical system other than the variable of Laplace transform.",
        );
    }
    if sys.has_cls(C::Exp) {
        raise(
            ErrorKind::NotImplementedError,
            "Time delay terms are not supported.",
        );
    }
}

fn dummy_w() -> V {
    fk("Dummy", args!["w"], vec![("real", Obj::Bool(true))])
}

/// `LineOver1DRangeSeries(expr, (x, start, end), **kwargs).get_points()`.
fn points(expr: V, range: [V; 3], kwargs: Vec<(String, Obj)>) -> V {
    let kwargs = kwargs.iter().map(|(k, x)| (&**k, x.clone())).collect();
    let range = Obj::tuple(range.into_iter().map(|x| x.0).collect());
    let line = "sympy.plotting.series.LineOver1DRangeSeries";
    call(line, args![expr, range], kwargs).m("get_points", vec![])
}

/// `pole_zero_numerical_data(system)`.
fn pole_zero(system: &V) -> V {
    check_system(system);
    let system = system.m("doit", vec![]);
    let roots = |name: &str| {
        let poly = f("Poly", args![system.attr(name), var(&system)]);
        let domain = poly.attr("domain").str();
        let rational = domain == "QQ" || domain == "ZZ";
        let roots = if rational { "all_roots" } else { "nroots" };
        let number = |r: V| {
            let class = if r.attr("is_real").truthy() {
                "float"
            } else {
                "complex"
            };
            let class = crate::parsing::dispatch::object(&format!("builtins.{class}"), true);
            crate::parsing::dispatch::call(&class, vec![r.0], vec![])
        };
        let roots = poly.m(roots, vec![]).items();
        Obj::list(roots.into_iter().map(number).collect())
    };
    let zeros = roots("num");
    V(Obj::tuple(vec![zeros, roots("den")]))
}

/// The rest of the `*_response_numerical_data` functions, for the Laplace
/// transform of the response.
fn response(expr: V, system: &V, prec: Obj, ends: [Obj; 2], a: Args) -> V {
    let x = f("Dummy", args!["x"]);
    let full = vec![("full", Obj::Bool(true))];
    let expr = fk("apart", args![expr, var(system)], full);
    let y = fast_inverse_laplace(&expr, &var(system), &x).m("evalf", vec![prec]);
    let [start, end] = ends.map(V);
    points(y, [x, start, end], a.kw)
}

/// `sympy.integrals.laplace._fast_inverse_laplace(e, s, t)`, for a rational
/// function that `apart` took apart.
fn fast_inverse_laplace(e: &V, s: &V, t: &V) -> V {
    let not_implemented = || raise(ErrorKind::NotImplementedError, "");
    let each = |e: &V| fast_inverse_laplace(e, s, t);
    if !e.m("has", args![s]).truthy() {
        return e.clone();
    }
    if e.attr("is_Add").truthy() {
        let terms = e.attr("args").items().iter().map(|x| each(x).0).collect();
        return f("Add", terms);
    }
    if e.attr("is_Mul").truthy() {
        let parts = e.m("as_independent", args![s]);
        let (coeff, expr) = (parts.at(0), parts.at(1));
        if expr.attr("is_Mul").truthy() {
            not_implemented();
        }
        return coeff * each(&expr);
    }
    if e.attr("is_Pow").truthy() {
        let wild = |name: &str| {
            let exclude = vec![("exclude", Obj::list(args![s]))];
            fk("Wild", args![name], exclude)
        };
        let [a, b, n] = ["a", "b", "n"].map(wild);
        let found = e.m("match", args![(&a * s + &b).pow(&n)]);
        if found.is_none() {
            not_implemented();
        }
        let [nm, am, bm] = [n, a, b].map(|x| found.at(x));
        let decay = || f("exp", args![-(&bm / &am) * t]);
        if nm.attr("is_Integer").truthy() && nm.cmp("<", 0) {
            return t.pow(-&nm - 1) * decay() / (am.pow(-&nm) * f("gamma", args![-&nm]));
        }
        if nm == 1 {
            return decay() / &am;
        }
        not_implemented();
    }
    if e.is_a("sympy.polys.rootoftools.RootSum") {
        let fun = e.attr("fun");
        let variables = fun.attr("variables").items();
        let [variable] = &variables[..] else {
            value_error("too many values to unpack (expected 1)");
        };
        let inner = f("together", args![each(&fun.attr("expr"))]);
        let fun = f("Lambda", args![variable, inner]);
        return f("RootSum", args![e.attr("poly"), fun]);
    }
    not_implemented()
}

/// `plt`, where matplotlib is not installed.
fn no_pyplot() -> ! {
    raise(ErrorKind::NameError, "name 'plt' is not defined")
}

/// The plot functions that draw with matplotlib: they work out what they
/// would show, with the function and the parameters named here, and fail.
fn pyplot(name: &str, mut a: Args) -> Result<Obj, Args> {
    const RESPONSE: [&str; 8] = [
        "system",
        "color",
        "prec",
        "lower_limit",
        "upper_limit",
        "show_axes",
        "grid",
        "show",
    ];
    const BODE: [&str; 8] = [
        "system",
        "initial_exp",
        "final_exp",
        "color",
        "show_axes",
        "grid",
        "show",
        "freq_unit",
    ];
    const LIMITS: [&str; 4] = ["system", "prec", "lower_limit", "upper_limit"];
    let (names, used, rest): (Vec<&str>, Vec<&str>, bool) = match name {
        "bode_plot" => {
            first(&mut a, ["system"]);
            no_pyplot();
        }
        "pole_zero_plot" => (vec!["system"], vec!["system"], false),
        "step_response_plot" | "impulse_response_plot" => {
            (RESPONSE.to_vec(), LIMITS.to_vec(), true)
        }
        "ramp_response_plot" => {
            let mut names = RESPONSE.to_vec();
            names.insert(1, "slope");
            (names, [&["slope"], &LIMITS[..]].concat(), true)
        }
        "bode_magnitude_plot" => {
            let used = ["system", "initial_exp", "final_exp", "freq_unit"];
            (BODE.to_vec(), used.to_vec(), false)
        }
        "bode_phase_plot" => {
            let phase = ["phase_unit", "phase_unwrap"];
            let used = ["system", "initial_exp", "final_exp", "freq_unit"];
            (
                [&BODE[..], &phase].concat(),
                [&used[..], &phase].concat(),
                false,
            )
        }
        _ => return Err(a),
    };
    for (i, x) in std::mem::take(&mut a.pos).into_iter().enumerate() {
        match names.get(i) {
            Some(n) => a.kw.push((n.to_string(), x)),
            None if name == "pole_zero_plot" => {}
            None => crate::parsing::eval::type_error("too many positional arguments"),
        }
    }
    let known = |k: &str| names.contains(&k);
    a.kw.retain(|(k, _)| used.contains(&&**k) || rest && !known(k));
    let data = name.replace("_plot", "_numerical_data");
    if function(&data, a).is_err() {
        unreachable!("the data of each plot");
    }
    no_pyplot()
}

/// `nyquist_plot` and `nichols_plot`.
fn parametric(name: &str, mut a: Args) -> V {
    let names = ["system", "initial_omega", "final_omega", "show", "color"];
    let [system, start, end, show, color] = first(&mut a, names);
    let system = V(system.expect("required"));
    check_system(&system);
    let nyquist = name == "nyquist_plot";
    let expr = if nyquist {
        "nyquist_plot_expr"
    } else {
        "nichols_plot_expr"
    };
    let parts = call(&format!("{PATH}{expr}"), args![system], vec![]);
    let (x, y, w) = (parts.at(0), parts.at(1), parts.at(2));
    let range = tup(args![w, or(start, 0.01), or(end, 100)]);
    let kwargs = a.kw.into_iter().map(|(k, x)| (Obj::str(&k), x)).collect();
    let latex = latex(&system).str();
    let title = if nyquist { "Nyquist" } else { "Nichols" };
    let title = Obj::str(&format!("{title} Plot of ${latex}$"));
    let mut options = vec![
        ("show", Obj::Bool(false)),
        ("line_color", or(color, "b")),
        ("title", title),
        ("size", tup(args![6, 5]).0),
        ("kwargs", Obj::dict(kwargs)),
    ];
    let curves = if nyquist {
        options.extend([
            ("adaptive", Obj::Bool(true)),
            ("xlabel", Obj::str("Real Axis")),
            ("ylabel", Obj::str("Imaginary Axis")),
        ]);
        args![tup(args![x, y]), tup(args![x, -&y]), range]
    } else {
        options.extend([
            ("xlabel", Obj::str("Phase [deg]")),
            ("ylabel", Obj::str("Magnitude [dB]")),
        ]);
        args![tup(args![y, x]), range]
    };
    let p = call("sympy.plotting.plot.plot_parametric", curves, options);
    if V(or(show, true)).truthy() {
        p.m("show", vec![]);
        return V(Obj::None);
    }
    p
}

/// `system.to_expr()` at `I*w`, or at `2*pi*I*w` for a frequency in Hz.
fn at_frequency(system: &V, unit: &Obj, w: &V) -> V {
    let repl = v(s::imaginary_unit()) * w;
    let repl = match unit {
        Obj::Str(u) if &**u == "Hz" => repl * 2 * s::pi(),
        _ => repl,
    };
    to_expr(system).m("subs", args![Obj::dict(vec![(var(system).0, repl.0)])])
}

fn one_of(x: &Obj, allowed: [&str; 2], msg: &str) {
    if !matches!(x, Obj::Str(s) if allowed.contains(&&**s)) {
        value_error(msg);
    }
}

/// The series over the frequencies from `10**initial_exp` on.
fn over_frequencies(expr: V, w: V, ends: [Obj; 2], a: Args) -> V {
    let mut kwargs = a.kw;
    if kwargs.iter().any(|(k, _)| k == "xscale") {
        raise(
            ErrorKind::TypeError,
            "LineOver1DRangeSeries() got multiple values for keyword argument 'xscale'",
        );
    }
    kwargs.insert(0, ("xscale".into(), Obj::str("log")));
    let [start, end] = ends.map(|e| v(10).pow(e));
    points(expr, [w, start, end], kwargs)
}

/// The loop of `bode_phase_numerical_data` that takes out the jumps.
fn unwrap(y: &V, half: &V) -> V {
    let Some(a) = NdArray::read(&y.0) else {
        not_ported("unwrapping phases that are in no array")
    };
    let mut y = a.reals();
    let unit = 2 * half;
    for i in 1..y.len() {
        let diff = y[i] - y[i - 1];
        // (assigning to an item of the array makes a float of it)
        if v(diff).cmp(">", half) {
            y[i] = to_float(&(v(y[i]) - &unit));
        } else if v(diff).cmp("<", -half) {
            y[i] = to_float(&(v(y[i]) + &unit));
        }
    }
    V(NdArray::floats(y).obj())
}

/// The module's functions.
pub(super) fn function(name: &str, mut a: Args) -> Result<Obj, Args> {
    let need = |o: Option<Obj>| V(o.expect("required"));
    Ok(match name {
        "pole_zero_numerical_data" => {
            let [system] = a.bind(["system"], 1).map(need);
            pole_zero(&system)
        }
        "step_response_numerical_data"
        | "impulse_response_numerical_data"
        | "ramp_response_numerical_data" => {
            let ramp = name.starts_with("ramp");
            let (system, slope, prec, lower, upper) = if ramp {
                let names = ["system", "slope", "prec", "lower_limit", "upper_limit"];
                let [system, slope, prec, lower, upper] = first(&mut a, names);
                (system, slope, prec, lower, upper)
            } else {
                let names = ["system", "prec", "lower_limit", "upper_limit"];
                let [system, prec, lower, upper] = first(&mut a, names);
                (system, None, prec, lower, upper)
            };
            let (system, slope) = (need(system), v(or(slope, 1)));
            if slope.cmp("<", 0) {
                value_error("Slope must be greater than or equal to zero.");
            }
            let lower = or(lower, 0);
            if v(&lower).cmp("<", 0) {
                value_error("Lower limit of time must be greater than or equal to zero.");
            }
            check_system(&system);
            let (expr, s) = (to_expr(&system), var(&system));
            response(
                match name {
                    "step_response_numerical_data" => expr / s,
                    "impulse_response_numerical_data" => expr,
                    _ => slope * expr / s.squared(),
                },
                &system,
                or(prec, 8),
                [lower, or(upper, 10)],
                a,
            )
        }
        "bode_magnitude_numerical_data" => {
            let names = ["system", "initial_exp", "final_exp", "freq_unit"];
            let [system, start, end, unit] = first(&mut a, names);
            let (system, unit) = (need(system), or(unit, "rad/sec"));
            check_system(&system);
            one_of(&unit, ["rad/sec", "Hz"], FREQUENCY);
            let w = dummy_w();
            let w_expr = at_frequency(&system, &unit, &w);
            let mag = 20 * f("log", args![f("Abs", args![w_expr]), 10]);
            over_frequencies(mag, w, [or(start, -5), or(end, 5)], a)
        }
        "bode_phase_numerical_data" => {
            let names = [
                "system",
                "initial_exp",
                "final_exp",
                "freq_unit",
                "phase_unit",
                "phase_unwrap",
            ];
            let [system, start, end, unit, phase_unit, unwraps] = first(&mut a, names);
            let (system, unit) = (need(system), or(unit, "rad/sec"));
            let phase_unit = or(phase_unit, "rad");
            check_system(&system);
            one_of(&unit, ["rad/sec", "Hz"], FREQUENCY);
            let msg = "Only \"rad\" and \"deg\" are accepted phase units.";
            one_of(&phase_unit, ["rad", "deg"], msg);
            let w = dummy_w();
            let phase = f("arg", args![at_frequency(&system, &unit, &w)]);
            let degrees = matches!(&phase_unit, Obj::Str(u) if &**u == "deg");
            let (phase, half) = if degrees {
                (phase * 180 / s::pi(), v(180))
            } else {
                (phase, v(s::pi()))
            };
            let xy = over_frequencies(phase, w, [or(start, -5), or(end, 5)], a);
            if v(or(unwraps, true)).truthy() {
                let y = unwrap(&xy.at(1), &half);
                V(Obj::tuple(vec![xy.at(0).0, y.0]))
            } else {
                xy
            }
        }
        "nyquist_plot_expr" => {
            let [system] = a.bind(["system"], 1).map(need);
            let w = dummy_w();
            let parts = at_frequency(&system, &Obj::None, &w).m("as_real_imag", vec![]);
            V(Obj::tuple(vec![parts.at(0).0, parts.at(1).0, w.0]))
        }
        "nichols_plot_expr" => {
            let [system] = a.bind(["system"], 1).map(need);
            let w = dummy_w();
            let iw = v(s::imaginary_unit()) * &w;
            let h = to_expr(&system).m("subs", args![var(&system), iw]);
            let mag = 20 * f("log", args![f("Abs", args![h]), 10]);
            // sympy.geometry.polygon.deg
            let phase = f("arg", args![h]) / s::pi() * 180;
            V(Obj::tuple(vec![mag.0, phase.0, w.0]))
        }
        "nyquist_plot" | "nichols_plot" => parametric(name, a),
        _ => return pyplot(name, a),
    }
    .0)
}

const FREQUENCY: &str = "Only \"rad/sec\" and \"Hz\" are accepted frequency units.";

/// Binds the parameters of a function that also takes `**kwargs`, which stay
/// in `a`; the first one is required.
fn first<const K: usize>(a: &mut Args, names: [&str; K]) -> [Option<Obj>; K] {
    let kwargs = std::mem::take(&mut a.kw);
    let (named, rest) = kwargs.into_iter().partition(|(k, _)| names.contains(&&**k));
    a.kw = named;
    let bound = a.bind(names, 1);
    a.kw = rest;
    bound
}
