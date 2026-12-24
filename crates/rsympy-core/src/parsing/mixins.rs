//! The base classes that `Basic` shares with classes that are not `Basic`:
//! `Printable` and `EvalfMixin`.

use crate::parsing::eval::type_error;
use crate::parsing::instance::int;
use crate::printing::obj_from_py;
use crate::printing::str::{StrSettings, sstr_obj};

use super::protocol::{ObjectArea, special};
use super::pyobj::Obj;

pub(super) static PRINTABLE: ObjectArea = ObjectArea {
    prefix: "sympy.printing.defaults.",
    method: |_, name, obj, args| match name {
        "__str__" | "__repr__" => {
            let _: [Option<Obj>; 0] = args.bind([], 0);
            let o = obj_from_py(&Obj::Inst(obj.clone()));
            Some(Obj::str(&sstr_obj(&o, StrSettings::default())))
        }
        _ => None,
    },
    ..ObjectArea::NONE
};

pub(super) static LATEX: ObjectArea = ObjectArea {
    prefix: "sympy.printing.latex.",
    method: |_, name, obj, args| crate::physics::vector::printing::latex_printer(name, obj, args),
    ..ObjectArea::NONE
};

pub(super) static EVALF: ObjectArea = ObjectArea {
    prefix: "sympy.core.evalf.",
    method: |_, name, obj, args| match name {
        // `evalf(self, prec, options)` only knows what has an as_real_imag,
        // so what counts is `_eval_evalf`
        "evalf" | "n" => {
            let names = ["n", "subs", "maxn", "chop", "strict", "quad", "verbose"];
            let [n, subs, ..] = args.bind(names, 0);
            let n = match n {
                None | Some(Obj::None) => 15,
                Some(n) => super::eval::index(&n)
                    .and_then(|n| n.as_i64())
                    .unwrap_or_else(|| type_error("n must be an int")),
            };
            let prec = int(rsympy_mpf::dps_to_prec(n));
            let this = Obj::Inst(obj.clone());
            let this = match subs {
                None | Some(Obj::None) => this,
                Some(subs) => this.call_method("subs", vec![subs]),
            };
            let Obj::Inst(this) = &this else { return None };
            special(this, "_eval_evalf", vec![prec])
        }
        _ => None,
    },
    ..ObjectArea::NONE
};
