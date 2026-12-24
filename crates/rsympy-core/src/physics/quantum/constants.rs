//! `sympy.physics.quantum.constants`: `hbar`.

use super::Module;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::parsing::Obj;

pub(super) static MODULE: Module = Module {
    name: "constants",
    class_method: |class, name, _, a| {
        ((class, name) == ("HBar", "__new__") && a.pos.is_empty()).then(|| Obj::Expr(hbar()))
    },
    print: |class, name, _, _| match (class, name) {
        ("HBar", "_sympyrepr") => Some("HBar()".into()),
        ("HBar", "_sympystr") => Some("hbar".into()),
        ("HBar", "_latex") => Some(r"\hbar".into()),
        _ => None,
    },
    ..Module::NONE
};

/// `hbar`.
pub(crate) fn hbar() -> Expr {
    crate::construct::raw(C::HBar, vec![])
}

/// `HBar._as_mpf_val(prec)`: `mlib.from_float(1.05457162e-34, prec)`.
pub(crate) const HBAR: f64 = 1.05457162e-34;
