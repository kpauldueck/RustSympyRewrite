//! Replays `oracle/diff/core_categories.json`
//! (`oracle/gen_diff_categories.py`).

use std::rc::Rc;

use crate::common::{Value, Vector};
use rsympy_core::categories::baseclasses::{
    Given, composite_morphism, diagram, identity_morphism, named_morphism, object,
};
use rsympy_core::categories::diagram_drawing::{
    ArrowStringDescription, DiagramGrid, Group, Hints, Layout, XypicDiagramDrawer,
};
use rsympy_core::printing::{
    Obj,
    latex::latex,
    pretty::{PrettySettings, pretty},
    str::sstr,
};
use rsympy_core::{Expr, numbers::s, sets, symbol};

fn list(v: &Value) -> &[Value] {
    match v {
        Value::List(v) => v,
        v => panic!("not a list: {v:?}"),
    }
}

fn text(v: &Value) -> &str {
    match v {
        Value::Str(s) => s,
        v => panic!("not a str: {v:?}"),
    }
}

struct Case {
    diagram: Expr,
    by_name: Vec<(String, Expr)>,
    /// Not laid out to print the diagram: that can be an error.
    grid: Option<DiagramGrid>,
}

fn laid_out(c: &Case) -> &DiagramGrid {
    c.grid.as_ref().expect("a grid")
}

fn hints(v: &Value) -> Hints {
    let Value::Dict(d) = v else {
        panic!("not a dict: {v:?}")
    };
    let mut hints = Hints::default();
    for (k, v) in d {
        match text(k) {
            "layout" => {
                assert_eq!(text(v), "sequential");
                hints.layout = Layout::Sequential;
            }
            "transpose" => hints.transpose = *v == Value::Bool(true),
            k => panic!("no hint {k}"),
        }
    }
    hints
}

fn case(v: &Vector) -> Case {
    let mut by_name: Vec<(String, Expr)> = Vec::new();
    for m in list(&v.args[0]) {
        let [d, c, name] = [0, 1, 2].map(|i| text(&list(m)[i]));
        let m = if name.is_empty() {
            identity_morphism(&object(d))
        } else {
            named_morphism(&object(d), &object(c), name)
        };
        match by_name.iter_mut().find(|(n, _)| n == name) {
            Some((_, old)) => *old = m,
            None => by_name.push((name.to_string(), m)),
        }
    }
    let named = |n: &Value| {
        let found = by_name.iter().find(|(m, _)| m == text(n));
        found.expect("a morphism").1.clone()
    };
    let conclusions = list(&v.args[1]).iter().map(|c| {
        let components: Vec<Expr> = list(&list(c)[0]).iter().map(named).collect();
        let props = list(&list(c)[1]).iter();
        // FiniteSet("unique") has a Symbol
        let props = props.map(|p| symbol::symbol(text(p))).collect();
        (composite_morphism(&components), sets::finite_set(props))
    });
    let diagram = diagram(
        &Given::List(by_name.iter().map(|(_, m)| m.clone()).collect()),
        Some(&Given::Dict(conclusions.collect())),
    );
    let one_hint = v.args[4] == Value::Bool(true);
    let groups: Option<Vec<Group>> = (v.args[2] != Value::None).then(|| {
        let groups = list(&v.args[2]).iter().enumerate();
        let group = |(i, g): (usize, &Value)| Group {
            group: match g {
                Value::List(l) => sets::finite_set(l.iter().map(|o| object(text(o))).collect()),
                g => object(text(g)),
            },
            hints: (one_hint && i % 2 == 1).then(|| Hints {
                transpose: true,
                ..Hints::default()
            }),
        };
        groups.map(group).collect()
    });
    let grid =
        (v.op != "print").then(|| DiagramGrid::new(&diagram, groups.as_deref(), hints(&v.args[3])));
    Case {
        diagram,
        by_name,
        grid,
    }
}

fn printed(v: &Vector) -> Value {
    let c = case(v);
    let find = |n: &Value| {
        let found = c.by_name.iter().find(|(m, _)| m == text(n));
        found.expect("a morphism").1.clone()
    };
    let composites = list(&v.args[1]).iter().map(|c| {
        let components: Vec<Expr> = list(&list(c)[0]).iter().map(find).collect();
        composite_morphism(&components)
    });
    let mut all = vec![c.diagram.clone()];
    all.extend(c.by_name.iter().map(|(_, m)| m.clone()));
    all.extend(composites);
    let pretty = |e: &Expr, unicode| {
        let settings = PrettySettings {
            use_unicode: Some(unicode),
            ..PrettySettings::default()
        };
        pretty(&Obj::Expr(e.clone()), settings)
    };
    let print = |e: &Expr| [sstr(e), latex(e), pretty(e, false), pretty(e, true)];
    Value::List(all.iter().flat_map(print).map(Value::Str).collect())
}

fn grid(c: &Case) -> Value {
    let name = |o: &Option<Expr>| match o {
        Some(o) if *o == s::empty_set() => panic!("an empty group"),
        Some(o) => Value::Str(o.name().expect("an Object").to_string()),
        None => Value::None,
    };
    let row = |r: &Vec<Option<Expr>>| Value::List(r.iter().map(name).collect());
    Value::List(laid_out(c).grid.array.iter().map(row).collect())
}

fn draw(v: &Vector) -> Value {
    let c = case(v);
    let mut drawer = XypicDiagramDrawer::new();
    drawer.arrow_formatters.push((
        "unique".to_string(),
        Rc::new(|a: &mut ArrowStringDescription| a.arrow_style = "{-->}".to_string()),
    ));
    let masked: Vec<Expr> = list(&v.args[5])
        .iter()
        .map(|n| {
            let found = c.by_name.iter().find(|(m, _)| m == text(n));
            found.expect("a morphism").1.clone()
        })
        .collect();
    Value::Str(drawer.draw(&c.diagram, laid_out(&c), &masked, v.str(6)))
}

fn arrow(v: &Vector) -> Value {
    let text = |i: usize| v.str(i).to_string();
    let arrow = ArrowStringDescription {
        unit: text(0),
        curving: text(1),
        curving_amount: match &v.args[2] {
            Value::Int(i) => i.as_i64(),
            _ => None,
        },
        looping_start: text(3),
        looping_end: text(4),
        horizontal_direction: text(5),
        vertical_direction: text(6),
        label_position: text(7),
        label: text(8),
        label_displacement: text(9),
        arrow_style: text(10),
        forced_label_position: false,
    };
    Value::Str(arrow.to_string())
}

#[test]
fn categories_match_sympy() {
    crate::common::run("categories", |v| match v.op.as_str() {
        "grid" => grid(&case(v)),
        "draw" => draw(v),
        "print" => printed(v),
        "arrow" => arrow(v),
        _ => v.unknown_op(),
    });
}
