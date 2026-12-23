//! Routes to `sympy.printing`: the pretty printer and the code printers
//! (see [`super::routes`]).

use crate::error::{ErrorKind, not_ported, raise};
use crate::printing::pretty::{PrettySettings, pretty};
use crate::printing::str::FullPrec;

use super::eval::{Args, index};
use super::pyobj::Obj;
use super::routes::printed;

/// `Printer.__init__`'s check of its settings.
fn unknown_setting(k: &str) -> ! {
    raise(ErrorKind::TypeError, format!("Unknown setting '{k}'."))
}

fn pretty_settings(args: &mut Args) -> PrettySettings {
    let mut st = PrettySettings::default();
    for (k, v) in std::mem::take(&mut args.kw) {
        let text = || match &v {
            Obj::Str(t) => t.to_string(),
            _ => not_ported(format!("pretty with this {k}")),
        };
        match k.as_str() {
            "order" => st.order = (!matches!(v, Obj::None)).then(text),
            "full_prec" => {
                st.full_prec = match &v {
                    Obj::Str(t) if &**t == "auto" => FullPrec::Auto,
                    v if v.truthy() => FullPrec::True,
                    _ => FullPrec::False,
                }
            }
            "use_unicode" => st.use_unicode = Some(v.truthy()),
            "wrap_line" => {
                // `is False`
                st.wrap_line = !matches!(v, Obj::Bool(false));
            }
            "num_columns" => {
                st.num_columns = match &v {
                    Obj::None => None,
                    v => match index(v).and_then(|i| i.as_i64()) {
                        Some(n) => Some(n),
                        None => not_ported("pretty with this num_columns"),
                    },
                }
            }
            "use_unicode_sqrt_char" => st.use_unicode_sqrt_char = v.truthy(),
            "root_notation" => st.root_notation = v.truthy(),
            "mat_symbol_style" => st.mat_symbol_style = text(),
            "imaginary_unit" => {
                if !matches!(v, Obj::Str(_)) {
                    raise(ErrorKind::TypeError, "'imaginary_unit' must a string");
                }
                st.imaginary_unit = text();
            }
            "perm_cyclic" => st.perm_cyclic = v.truthy(),
            k => unknown_setting(k),
        }
    }
    st
}

/// Calls the printing function called `target`; gives the arguments back if
/// there is no route for it.
pub(super) fn call_function(target: &str, mut args: Args) -> Result<Obj, Args> {
    Ok(match target {
        "sympy.pretty" | "sympy.printing.pretty.pretty.pretty" => {
            let st = pretty_settings(&mut args);
            Obj::str(&pretty(&printed(&args), st))
        }
        _ => return Err(args),
    })
}
