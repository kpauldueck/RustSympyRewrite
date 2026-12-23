//! Routes to `sympy.tensor`: `IndexedBase`, `Indexed`, `Idx`,
//! `get_indices` and `get_contraction_structure`.

use crate::construct::raw;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::indexed;

use super::eval::{Args, assumptions, sympify_expr};
use super::pyobj::Obj;

/// The items of a sequence (`is_sequence`), sympified.
fn sequence(o: &Obj) -> Option<Vec<Expr>> {
    match o {
        Obj::Tuple(v) => Some(v.iter().map(sympify_expr).collect()),
        Obj::List(v) => Some(v.borrow().iter().map(sympify_expr).collect()),
        Obj::Expr(e) if e.is_cls(C::Tuple) => Some(e.args().to_vec()),
        Obj::Expr(e) if matches!(e.cls(), C::Dict | C::Range) || e.is_a(Tag::Set) => {
            not_ported("a set or Dict as a sequence")
        }
        _ => None,
    }
}

/// `cls(*args, **kwargs)`.
pub(super) fn construct(cls: C, mut args: Args) -> Expr {
    match cls {
        C::IndexedBase => {
            let mut given: Vec<Option<Obj>> = args.pos.drain(..).map(Some).collect();
            if given.len() > 2 {
                raise(ErrorKind::TypeError, "IndexedBase takes from 2 to 3 positional arguments");
            }
            given.resize(2, None);
            for (i, name) in ["label", "shape"].iter().enumerate() {
                if let Some(v) = args.take(name) {
                    given[i] = Some(v);
                }
            }
            for name in ["offset", "strides"] {
                if args.take(name).is_some() {
                    not_ported(format!("IndexedBase with {name}"));
                }
            }
            let shape = given.pop().flatten().filter(|s| !matches!(s, Obj::None));
            let shape = shape.map(|s| {
                crate::containers::tuple(sequence(&s).unwrap_or_else(|| vec![sympify_expr(&s)]))
            });
            let kw = assumptions(&args.kw);
            let label = match given.pop().flatten() {
                Some(Obj::Str(s)) => crate::symbol::symbol_with(&s, &kw),
                Some(_) if !kw.is_empty() => not_ported("IndexedBase of a Symbol with assumptions"),
                Some(o) if sequence(&o).is_some() => not_ported("IndexedBase of an iterable"),
                Some(o) => sympify_expr(&o),
                None => raise(ErrorKind::TypeError, "missing a required argument: 'label'"),
            };
            indexed::indexed_base(&label, shape)
        }
        C::Indexed => {
            let Some((base, indices)) = args.pos.split_first() else {
                raise(ErrorKind::TypeError, "missing a required argument: 'base'")
            };
            if !args.kw.is_empty() {
                not_ported("Indexed with keywords");
            }
            let indices: Vec<Expr> = indices.iter().map(sympify_expr).collect();
            match base {
                Obj::Str(s) => indexed::indexed(&crate::symbol::symbol(s), indices),
                Obj::Expr(e) => indexed::indexed(e, indices),
                _ => not_ported("Indexed of a Python object"),
            }
        }
        C::Idx => {
            let [label, range] = args.bind(["label", "range"], 1);
            let label = match label.expect("required") {
                Obj::Str(s) => {
                    crate::symbol::symbol_with(&s, &[(crate::facts::Fact::Integer, true)])
                }
                o => sympify_expr(&o),
            };
            let range = range.filter(|r| !matches!(r, Obj::None)).map(|r| match sequence(&r) {
                Some(v) => raw(C::Tuple, v),
                None => sympify_expr(&r),
            });
            indexed::idx(&label, range.as_ref())
        }
        _ => unreachable!("a class of sympy.tensor.indexed"),
    }
}

/// `base[index]` for an IndexedBase.
pub(super) fn subscript(base: &Expr, index: &Obj) -> Obj {
    Obj::Expr(match sequence(index) {
        Some(v) => indexed::getitem(base, v, true),
        None => indexed::getitem(base, vec![sympify_expr(index)], false),
    })
}
