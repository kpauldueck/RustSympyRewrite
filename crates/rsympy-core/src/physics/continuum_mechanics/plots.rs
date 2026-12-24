//! The plots of a `Beam`.

use crate::error::{ErrorKind, raise};
use crate::parsing::eval::Args;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, class, dict, f, tup, v};

const SYMBOL: &str = "sympy.core.symbol.Symbol";

/// The title, the label of the y axis and the color of a plot.
type Look = (&'static str, &'static str, &'static str);

const SHEAR_FORCE: Look = ("Shear Force", r"$\mathrm{V}$", "g");
const BENDING_MOMENT: Look = ("Bending Moment", r"$\mathrm{M}$", "b");
const SLOPE: Look = ("Slope", r"$\theta$", "m");
const DEFLECTION: Look = ("Deflection", r"$\delta$", "r");
const SHEAR_STRESS: Look = ("Shear Stress", r"$\tau$", "r");

/// `me.name(subs=None)`, if it is one of these methods.
pub(super) fn method(me: &V, name: &str, args: &mut Args) -> Option<V> {
    let (curve, look) = match name {
        "plot_shear_force" => ("shear_force", SHEAR_FORCE),
        "plot_bending_moment" => ("bending_moment", BENDING_MOMENT),
        "plot_slope" => ("slope", SLOPE),
        "plot_deflection" => ("deflection", DEFLECTION),
        "plot_shear_stress" => ("shear_stress", SHEAR_STRESS),
        "plot_loading_results" | "plot_ild_reactions" | "plot_ild_shear" | "plot_ild_moment" => {
            ("", SHEAR_FORCE)
        }
        "draw" => raise(
            ErrorKind::ImportError,
            "To use this function numpy module is required",
        ),
        _ => return None,
    };
    let [subs] = args.bind(["subs"], 0);
    let subs = match subs {
        None | Some(Obj::None) => dict::<V, V>([]),
        Some(d) => V(d),
    };
    let (variable, length) = (me.attr("variable"), me.attr("length"));
    let curve_of = |name: &str| me.m(name, vec![]);
    if name.starts_with("plot_ild") {
        return Some(influence(me, name, &subs));
    }
    if name == "plot_loading_results" {
        given(&curve_of("deflection"), &variable, &subs);
        let all = [
            ("shear_force", SHEAR_FORCE),
            ("bending_moment", BENDING_MOMENT),
            ("slope", SLOPE),
            ("deflection", DEFLECTION),
        ];
        let length = replaced(&length, &subs);
        let plots = all.map(|(curve, look)| {
            let curve = curve_of(curve).m("subs", args![subs]);
            plot(&curve, &variable, &length, look, false).0
        });
        return Some(grid(4, plots.to_vec()));
    }
    let curve = curve_of(curve);
    given(&curve, &variable, &subs);
    let length = replaced(&length, &subs);
    Some(plot(
        &curve.m("subs", args![subs]),
        &variable,
        &length,
        look,
        true,
    ))
}

/// The length, if `subs` has it as it is.
fn replaced(length: &V, subs: &V) -> V {
    match subs.has(length) {
        true => subs.at(length),
        false => length.clone(),
    }
}

/// Raises unless `subs` has every symbol of `e` but `variable`.
fn given(e: &V, variable: &V, subs: &V) {
    for s in e.m("atoms", args![class(SYMBOL)]).members() {
        if s != *variable && !subs.has(&s) {
            raise(
                ErrorKind::ValueError,
                format!("Value of {} was not passed.", s.str()),
            );
        }
    }
}

fn plot(curve: &V, variable: &V, length: &V, (title, label, color): Look, show: bool) -> V {
    let label = v(label);
    drawn(
        curve,
        variable,
        length,
        title,
        [&v(r"$\mathrm{x}$"), &label],
        color,
        show,
    )
}

fn drawn(
    curve: &V,
    variable: &V,
    length: &V,
    title: &str,
    labels: [&V; 2],
    color: &str,
    show: bool,
) -> V {
    call(
        "sympy.plotting.plot.plot",
        args![curve, tup(args![variable, 0, length])],
        vec![
            ("title", Obj::str(title)),
            ("xlabel", labels[0].0.clone()),
            ("ylabel", labels[1].0.clone()),
            ("line_color", Obj::str(color)),
            ("show", Obj::Bool(show)),
        ],
    )
}

fn grid(rows: i64, plots: Vec<Obj>) -> V {
    let mut all = args![rows, 1];
    all.extend(plots);
    call("sympy.plotting.plotgrid.PlotGrid", all, vec![])
}

/// The plots of influence lines.
fn influence(me: &V, name: &str, subs: &V) -> V {
    let what = name.strip_prefix("plot_ild_").expect("the caller's names");
    let lines = me.attr(&format!("_ild_{what}"));
    if !lines.truthy() {
        let singular = what.trim_end_matches('s');
        raise(
            ErrorKind::ValueError,
            format!(
                "I.L.D. {singular} equation{} not found. Please use solve_for_ild_{what}() to \
                 generate the I.L.D. {singular} equations.",
                if what == "reactions" { "s" } else { "" }
            ),
        );
    }
    let (a, length) = (me.attr("ild_variable"), me.attr("_length"));
    let length = f("sympify", args![length]);
    if what == "reactions" {
        let lines = lines.pairs();
        lines.iter().for_each(|(_, line)| given(line, &a, subs));
        given(&length, &a, subs);
        let length = length.m("subs", args![subs]);
        let one = |(reaction, line): &(V, V)| {
            let line = line.m("subs", args![subs]);
            let title = "I.L.D. for Reactions";
            drawn(&line, &a, &length, title, [&a, reaction], "blue", false).0
        };
        let plots: Vec<Obj> = lines.iter().map(one).collect();
        return grid(plots.len() as i64, plots);
    }
    given(&lines, &a, subs);
    given(&length, &a, subs);
    let (title, label) = match what {
        "shear" => ("I.L.D. for Shear", r"$\mathrm{V}$"),
        _ => ("I.L.D. for Moment", r"$\mathrm{M}$"),
    };
    let labels = [&v(r"$\mathrm{a}$"), &v(label)];
    let line = lines.m("subs", args![subs]);
    drawn(&line, &a, &length, title, labels, "blue", true)
}
