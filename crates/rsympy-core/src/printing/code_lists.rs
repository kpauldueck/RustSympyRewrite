//! The code printers' methods for lists: `CodePrinter.doprint` makes a
//! `sympy.codegen.abstract_nodes.List` of a Python list. Also Mathematica's
//! and Octave's matrices that are printed as lists.

use super::Obj;
use super::codeprinter::CodePrinter;
use crate::error::not_ported;
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::matrices::{Mat, MatClass};

fn has_indexed(o: &Obj) -> bool {
    match o {
        Obj::Expr(e) => e.has_cls(C::IndexedBase),
        Obj::List(v) | Obj::Tuple(v) => v.iter().any(has_indexed),
        _ => false,
    }
}

impl CodePrinter {
    /// `self.doprint(v)` for a `List` or a `Tuple` with one in it, given as
    /// [`Obj::List`] and [`Obj::Tuple`].
    pub fn doprint_list(&self, v: &Obj) -> Obj {
        self.finish(|| self.print_list_item(v))
    }

    /// `self.doprint(v, assign_to)` for such a `List`, which is no Matrix.
    pub fn doprint_assigned_list(&self, v: &Obj, assign_to: &Expr) -> Obj {
        super::codeprinter::check_assignable(assign_to, &crate::numbers::s::zero());
        let known = matches!(
            self.find_method("Assignment"),
            Some(
                "CodePrinter._print_Assignment"
                    | "RCodePrinter._print_Assignment"
                    | "RustCodePrinter._print_Assignment"
            )
        );
        if !known || assign_to.has_cls(C::IndexedBase) || has_indexed(v) {
            not_ported("assigning this list");
        }
        self.finish(|| {
            let sides = || (self.print(assign_to), self.print_list_item(v));
            let (lhs, rhs) = self.base.nested(sides);
            self.statement(format!("{lhs} = {rhs}"))
        })
    }

    fn print_list_item(&self, o: &Obj) -> String {
        let (name, items) = match o {
            Obj::Expr(e) => return self.print(&super::codeprinter::handle_unevaluated_expr(e)),
            Obj::List(v) => ("List", v),
            Obj::Tuple(v) => ("Tuple", v),
            o => not_ported(format!("a list with {o:?} as code")),
        };
        let mut f = self.find_method(name).expect("a method");
        if f == "StrPrinter._print_List" {
            f = self.find_method("list").expect("a method");
        }
        // `', '.join(self.doprint(a) for a in expr)`
        let by_doprint = f == "MCodePrinter._print_list";
        self.base.nested(|| {
            let item = |x: &Obj| match by_doprint {
                true => self.text_of(self.finish(|| self.print_list_item(x))),
                false => self.print_list_item(x),
            };
            let items: Vec<String> = items.iter().map(item).collect();
            self.join_list(f, &items)
        })
    }

    /// What the function `f` makes of the printed items.
    fn join_list(&self, f: &str, items: &[String]) -> String {
        let l = items.join(", ");
        match f {
            "C89CodePrinter._print_Tuple"
            | "OctaveCodePrinter._print_list"
            | "MCodePrinter._print_list" => format!("{{{l}}}"),
            "StrPrinter._print_list" | "MapleCodePrinter._print_Tuple" => format!("[{l}]"),
            "JuliaCodePrinter._print_list" => format!("Any[{l}]"),
            "JuliaCodePrinter._print_tuple" | "StrPrinter._print_Tuple" => match items {
                [x] => format!("({x},)"),
                _ => format!("({l})"),
            },
            "GLSLPrinter._print_list" => {
                let n = items.len();
                match n <= 4 && self.flag("glsl_types") {
                    true => format!("vec{n}({l})"),
                    false => format!("{}[{n}]({l})", self.str_setting("array_type")),
                }
            }
            f => not_ported(format!("a list with {f}")),
        }
    }

    /// `MCodePrinter._print_ImmutableDenseMatrix` and
    /// `_print_ImmutableSparseMatrix`.
    pub(super) fn mathematica_matrix(&self, m: &Mat, sparse: bool) -> String {
        let text = |x: &Expr| self.doprint_text(x);
        let braces = |v: Vec<String>| format!("{{{}}}", v.join(", "));
        if !sparse {
            let rows = m.tolist();
            return braces(
                rows.iter()
                    .map(|r| braces(r.iter().map(text).collect()))
                    .collect(),
            );
        }
        // sorted(expr.todok().items(), key=default_sort_key)
        let mut items: Vec<Expr> = (m.row_list().into_iter())
            .map(|(i, j, v)| {
                let at = [i, j].map(|n| Expr::integer(n as i64)).to_vec();
                crate::containers::tuple(vec![crate::containers::tuple(at), v])
            })
            .collect();
        crate::compare::sorted_default(&mut items);
        let one = |t: &Expr, i: usize| t.arg(0).arg(i).as_int().and_then(|i| i.as_i64());
        let rule = |t: &Expr| {
            let [i, j] = [0, 1].map(|k| one(t, k).expect("an index") + 1);
            format!("{{{i}, {j}}} -> {}", text(t.arg(1)))
        };
        format!(
            "SparseArray[{}, {{{}, {}}}]",
            braces(items.iter().map(rule).collect()),
            m.rows(),
            m.cols()
        )
    }

    /// `_print_SparseRepMatrix` of Julia and Octave: the row and column
    /// numbers and the entries, column by column.
    pub(super) fn matlab_sparse(&self, m: &Mat, julia: bool) -> String {
        let mut l: Vec<(usize, usize, Expr)> = m.row_list();
        l.sort_by_key(|(i, j, _)| (*j, *i));
        let part = |f: &dyn Fn(&(usize, usize, Expr)) -> Expr| {
            let v: Vec<Expr> = l.iter().map(f).collect();
            // Matrix([[...]]) and Matrix([...])
            let (r, c) = match (julia, v.is_empty()) {
                (true, false) => (v.len(), 1),
                (true, true) => (0, 0),
                (false, false) => (1, v.len()),
                (false, true) => (1, 0),
            };
            let new = Mat::new(MatClass::Dense, r, c, v);
            self.print(&new.to_expr())
        };
        format!(
            "sparse({}, {}, {}, {}, {})",
            part(&|x| Expr::integer(x.0 as i64 + 1)),
            part(&|x| Expr::integer(x.1 as i64 + 1)),
            part(&|x| x.2.clone()),
            m.rows(),
            m.cols()
        )
    }
}
