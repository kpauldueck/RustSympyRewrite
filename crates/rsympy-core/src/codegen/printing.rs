//! How the nodes of `sympy.codegen` print themselves: `Token._sympyrepr`
//! and its like, which `StrPrinter` and `ReprPrinter` share.

use super::ast::{self, get};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::generated::{ClassId as C, Tag};
use crate::printing::repr::ReprPrinter;
use crate::printing::str::StrPrinter;

/// The printer a node prints itself with.
pub(crate) enum Printer<'a> {
    Str(&'a StrPrinter),
    Repr(&'a ReprPrinter),
}

fn spaces(n: i64) -> String {
    " ".repeat(n.max(0) as usize)
}

impl Printer<'_> {
    fn print(&self, e: &Expr) -> String {
        match self {
            Printer::Str(p) => p.print(e),
            Printer::Repr(p) => p.print(e),
        }
    }

    fn indent_level(&self) -> &std::cell::Cell<i64> {
        match self {
            Printer::Str(p) => &p.indent_level,
            Printer::Repr(p) => &p.indent_level,
        }
    }

    /// `self._print(e, joiner=joiner)`, where `e` may use it.
    fn print_joined(&self, e: &Expr, joiner: &str) -> String {
        match self {
            // Attribute._sympystr hands it on to the printing of its
            // parameters
            Printer::Str(_)
                if e.is_cls(C::Attribute)
                    && get(e, "parameters")
                        .args()
                        .iter()
                        .any(|p| !p.is_a(Tag::Token)) =>
            {
                raise(
                    ErrorKind::TypeError,
                    "got an unexpected keyword argument 'joiner'",
                )
            }
            // (a class with its own _sympystr has no use for it)
            Printer::Str(p) if !prints_as_repr(e) => p.print(e),
            _ if e.is_a(Tag::Token) => self.token(e, joiner),
            _ => self.print(e),
        }
    }

    /// `Token._sympyrepr(e, printer, joiner=joiner)`.
    pub(crate) fn token(&self, e: &Expr, joiner: &str) -> String {
        if ast::is_string(e) {
            let text = crate::py::repr_str(ast::text(e));
            return format!("{}({text})", e.class_name());
        }
        let info = ast::info(e.cls());
        let level = self.indent_level().get();
        let mut args = Vec::new();
        for (i, (f, value)) in info.fields.iter().zip(e.args()).enumerate() {
            // Skip attributes which have the default value
            if ast::default(f).is_some_and(|d| d == *value) {
                continue;
            }
            let is_indented = info.indented_args.contains(&f.name);
            self.indent_level()
                .set(if is_indented { level + 4 } else { 0 });
            let text = self.indented(is_indented, value);
            self.indent_level().set(level);
            let text = text.trim_start();
            args.push(match i {
                0 => text.to_string(),
                _ => format!("{}={text}", f.name),
            });
        }
        format!("{}({})", e.class_name(), args.join(joiner))
    }

    /// `Token._indented(e, printer, k, v)`.
    fn indented(&self, is_indented: bool, v: &Expr) -> String {
        let il = self.indent_level().get();
        let joiner = if is_indented {
            format!(",\n{}", spaces(il))
        } else {
            ", ".to_string()
        };
        if !matches!(v.cls(), C::Tuple | C::CodegenList | C::PyList) {
            return self.print_joined(v, &joiner);
        }
        let items: Vec<String> = v
            .args()
            .iter()
            .map(|a| self.print_joined(a, &joiner))
            .collect();
        let joined = items.join(&joiner);
        if is_indented {
            format!("(\n{}{joined},\n{})", spaces(il), spaces(il - 4))
        } else if v.args().len() == 1 {
            format!("({joined},)")
        } else {
            format!("({joined})")
        }
    }

    /// `CodeBlock._sympyrepr(e, printer)`.
    pub(crate) fn code_block(&self, e: &Expr) -> String {
        let il = self.indent_level().get();
        let args: Vec<String> = e.args().iter().map(|a| self.print(a)).collect();
        let joined = args.join(&format!(",\n{}", spaces(il)));
        format!(
            "{}{}(\n{}{joined}\n{})",
            spaces(il - 4),
            e.class_name(),
            spaces(il),
            spaces(il - 4)
        )
    }
}

/// Whether `_sympystr` of `e`'s class is `Token._sympyrepr`.
fn prints_as_repr(e: &Expr) -> bool {
    e.is_a(Tag::Token) && !ast::is_string(e) && !e.is_a(Tag::TypeToken) && !e.is_cls(C::Attribute)
}

/// `Attribute._sympystr(e, printer)`.
pub(crate) fn attribute_str(p: &StrPrinter, e: &Expr) -> String {
    let mut out = ast::text(get(e, "name")).to_string();
    let parameters = get(e, "parameters");
    if !parameters.args().is_empty() {
        let parameters: Vec<String> = parameters.args().iter().map(|a| p.print(a)).collect();
        out.push_str(&format!("({})", parameters.join(", ")));
    }
    out
}

/// `Extent._sympystr(e, printer)`.
pub(crate) fn extent_str(e: &Expr) -> String {
    if e.args().is_empty() {
        return ":".to_string();
    }
    let args: Vec<String> = e.args().iter().map(Expr::to_string).collect();
    args.join(":")
}
