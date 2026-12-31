//! `sympy.plotting.plot_implicit`.

use super::series::to_float;
use crate::error::{ErrorKind, raise};
use crate::parsing::eval::Args;
use crate::parsing::protocol::ObjectArea;
use crate::parsing::pyobj::Obj;
use crate::physics::pyval::{V, args, call, f, tup, v};

pub(crate) static OBJECTS: ObjectArea = ObjectArea {
    prefix: "sympy.plotting.plot_implicit.",
    function: |path, args| match path {
        "sympy.plotting.plot_implicit.plot_implicit" => Some(plot_implicit(args).0),
        _ => None,
    },
    ..ObjectArea::NONE
};

/// `plot_implicit(expr, x_var, y_var, adaptive, depth, n, line_color, show,
/// **kwargs)`
fn plot_implicit(args: &mut Args) -> V {
    const NAMES: [&str; 8] = [
        "expr",
        "x_var",
        "y_var",
        "adaptive",
        "depth",
        "n",
        "line_color",
        "show",
    ];
    let mut kw = std::mem::take(&mut args.kw);
    args.kw = kw.extract_if(.., |(k, _)| NAMES.contains(&&**k)).collect();
    let [expr, x_var, y_var, adaptive, depth, n, line_color, show] = args.bind(NAMES, 1);
    let expr = V(expr.expect("required"));
    let given = |x: Option<Obj>| x.filter(|x| !matches!(x, Obj::None)).map(V);
    let mut variables: Vec<V> = [given(x_var), given(y_var)].into_iter().flatten().collect();

    let free = expr.attr("free_symbols").members();
    let flat = call(
        "sympy.utilities.iterables.flatten",
        args![v(variables.clone())],
        vec![],
    );
    let flat = f("Tuple", flat.items().into_iter().map(|x| x.0).collect());
    let ranges = flat.attr("free_symbols").members();
    let undeclared: Vec<&V> = free.iter().filter(|x| !ranges.contains(x)).collect();
    if free.len() - undeclared.len() > 2 {
        raise(
            ErrorKind::NotImplementedError,
            "Implicit plotting is not implemented for more than 2 variables",
        );
    }
    let range = |s: &V| {
        if s.is_a("sympy.core.symbol.Symbol") {
            f("Tuple", args![s, -5, 5])
        } else if s.len() == 3 {
            f("Tuple", s.items().into_iter().map(|x| x.0).collect())
        } else {
            raise(
                ErrorKind::ValueError,
                format!(
                    "symbol or `(symbol, min, max)` expected but got {}",
                    s.str()
                ),
            )
        }
    };
    if variables.is_empty() {
        let sorted = call(
            "sympy.polys.polyutils._sort_gens",
            args![v(free.clone())],
            vec![],
        );
        variables = sorted.items();
    }
    let x_range = match variables.first() {
        Some(x) => range(x),
        None => raise(ErrorKind::IndexError, "list index out of range"),
    };
    let x = x_range.at(0);
    if variables.len() != 2 {
        let other = match undeclared.first() {
            Some(y) if !undeclared.contains(&&x) => (*y).clone(),
            _ => f("Dummy", args![format!("f({})", x.attr("name").str())]),
        };
        variables.push(other);
    }
    let y_range = range(&variables[1]);

    let keywords = vec![
        ("adaptive", adaptive.unwrap_or(Obj::Bool(true))),
        ("depth", depth.unwrap_or(v(0).0)),
        ("n", n.unwrap_or(v(300).0)),
        ("line_color", line_color.unwrap_or(Obj::str("blue"))),
    ];
    let s = call(
        "sympy.plotting.series.ImplicitSeries",
        args![expr, x_range, y_range],
        keywords,
    );
    let limits = |r: &V| tup(args![to_float(&r.at(1)), to_float(&r.at(2))]).0;
    kw.retain(|(k, _)| k != "xlim" && k != "ylim");
    kw.push(("xlim".to_string(), limits(&x_range)));
    kw.push(("ylim".to_string(), limits(&y_range)));
    for (name, r) in [("xlabel", &x_range), ("ylabel", &y_range)] {
        if !kw.iter().any(|(k, _)| k == name) {
            kw.push((name.to_string(), r.at(0).0));
        }
    }
    let p = super::plot::plot_factory(vec![s.0], kw);
    if show.is_none_or(|x| x.truthy()) {
        p.m("show", vec![]);
    }
    p
}
