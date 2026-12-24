//! Differential tests against SymPy: replays
//! `oracle/diff/core_diffgeom.json` (`sympy.diffgeom`; see
//! `oracle/gen_diff_diffgeom.py`).

mod common;

use common::{Value, run_partial};
use rsympy_core::diffgeom::rn;
use rsympy_core::functions::undefined_function;
use rsympy_core::parsing::{Obj, dispatch, parse_expr_with};
use rsympy_core::printing::latex::{LatexSettings, latex_obj};
use rsympy_core::printing::obj_from_py;
use rsympy_core::printing::repr::{ReprSettings, srepr_obj};
use rsympy_core::printing::str::{StrSettings, sstr_obj};
use rsympy_core::py::PyDict;
use rsympy_core::testing::parse;

const SYSTEMS: [&str; 7] = ["R2_r", "R2_p", "R3_r", "R3_c", "R3_s", "cs", "other"];

/// `locals_()` in the generator.
fn locals() -> PyDict<String, Obj> {
    let mut d = PyDict::new();
    for name in [
        "R2",
        "R3",
        "R2_origin",
        "R2_r",
        "R2_p",
        "R3_r",
        "R3_c",
        "R3_s",
    ] {
        let e = rn::object(name).expect("an object of sympy.diffgeom.rn");
        d.insert(name.to_string(), Obj::Expr(e));
    }
    for (name, is_class) in [
        ("Manifold", true),
        ("Patch", true),
        ("CoordSystem", true),
        ("BaseScalarField", true),
        ("BaseVectorField", true),
        ("Commutator", true),
        ("Differential", true),
        ("TensorProduct", true),
        ("WedgeProduct", true),
        ("LieDerivative", true),
        ("BaseCovarDerivativeOp", true),
        ("CovarDerivativeOp", true),
        ("contravariant_order", false),
        ("covariant_order", false),
        ("vectors_in_basis", false),
        ("twoform_to_matrix", false),
        ("metric_to_Christoffel_1st", false),
        ("metric_to_Christoffel_2nd", false),
        ("metric_to_Riemann_components", false),
        ("metric_to_Ricci_components", false),
    ] {
        let path = format!("sympy.diffgeom.diffgeom.{name}");
        d.insert(name.to_string(), dispatch::object(&path, is_class));
    }
    for (name, text) in [
        ("x", "Symbol('x')"),
        ("y", "Symbol('y')"),
        ("p", "Symbol('p', positive=True)"),
    ] {
        d.insert(name.to_string(), Obj::Expr(parse(text)));
    }
    for name in ["f", "g"] {
        let f = undefined_function(name, &[]);
        d.insert(name.to_string(), Obj::UndefFunction(f));
    }
    for (name, code) in [
        ("m", "Manifold('m', 2)"),
        ("patch", "Patch('P_1', m)"),
        ("cs", "CoordSystem('cs', patch, [x, p])"),
        ("other", "CoordSystem('other_a', patch)"),
    ] {
        let e = parse_expr_with(code, Some(d.clone()), &[], None, true);
        d.insert(name.to_string(), e);
    }
    d
}

#[test]
fn diffgeom_matches_sympy() {
    let repr = |o: &Obj| srepr_obj(&obj_from_py(o), ReprSettings::default());
    run_partial("diffgeom", 13, |v| {
        let names = locals();
        let o = parse_expr_with(v.str(0), Some(names.clone()), &[], None, true);
        let printed = obj_from_py(&o);
        let mut text = repr(&o);
        for n in SYSTEMS {
            text = text.replace(&repr(names.get(n).expect("a system")), n);
        }
        // (SymPy's dummy indices are random)
        let mut parts = text.split("dummy_index=");
        let mut text = parts.next().unwrap_or_default().to_string();
        for p in parts {
            let digits = |c: char| c.is_ascii_digit() || c == '-';
            text += &format!("dummy_index={}", p.trim_start_matches(digits));
        }
        Value::List(vec![
            Value::Str(sstr_obj(&printed, StrSettings::default())),
            Value::Str(text),
            Value::Str(latex_obj(&printed, LatexSettings::default())),
        ])
    });
}
