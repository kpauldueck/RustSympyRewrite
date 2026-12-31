//! LaTeX of one's own: `LatexPrinter` with settings and other text for some
//! nodes.

use std::rc::Rc;
use std::sync::Arc;

use rsympy_core::Expr;
use rsympy_core::parsing::latex_printer;
use rsympy_core::printing::latex::LatexPrinter;
use rsympy_core::printing::obj_from_py;

use crate::error::Result;
use crate::value::Value;
use crate::worker::run;

type Print = Arc<dyn Fn(&Expr, &Inner<'_>) -> String + Send + Sync>;

/// How to print LaTeX, where [`latex`](crate::latex) is not enough: what a
/// class derived from `LatexPrinter` does in Python.
///
/// Logarithms with a base, which SymPy keeps as `log(x)/log(2)`:
///
/// ```
/// use rsympy::{Expr, Latex, Result, apply, parse, rewrite};
///
/// /// `log(a)/log(b)` as `logbase(a, b)`, in a product too.
/// fn with_bases(e: Expr) -> Result<Expr> {
///     rewrite(e, |part| {
///         let is_log = |e: &Expr| e.class_name() == "log";
///         let under = |e: &Expr| e.class_name() == "Pow" && e.arg(1) == &(-1).into();
///         let factors = part.args();
///         let above = factors.iter().position(is_log);
///         let below = factors.iter().position(|e| under(e) && is_log(e.arg(0)));
///         let (Some(a), Some(b), "Mul") = (above, below, part.class_name()) else {
///             return Ok(None);
///         };
///         let (x, base) = (factors[a].arg(0), factors[b].arg(0).arg(0));
///         let mut product = apply("logbase", [x, base])?;
///         for (n, factor) in factors.iter().enumerate() {
///             if n != a && n != b {
///                 product = product * factor;
///             }
///         }
///         Ok(Some(product))
///     })
/// }
///
/// let course = Latex::new().setting("ln_notation", true).print("logbase", |e, inner| {
///     format!(r"\log_{{{}}}\left({}\right)", inner.latex(e.arg(1)), inner.latex(e.arg(0)))
/// });
/// let e = with_bases(parse("3*log(x, 2) + log(x)")?)?;
/// assert_eq!(course.latex(e)?, r"3 \log_{2}\left(x\right) + \ln{\left(x \right)}");
/// # Ok::<(), rsympy::Error>(())
/// ```
#[derive(Clone, Default)]
pub struct Latex {
    settings: Vec<(String, Value)>,
    prints: Vec<(String, Print)>,
}

/// Prints the parts of a node, the same way as the whole.
pub struct Inner<'a>(&'a LatexPrinter);

impl Inner<'_> {
    /// The LaTeX of a part.
    pub fn latex(&self, part: &Expr) -> String {
        self.0.print(part)
    }
}

impl Latex {
    /// Prints like [`latex`](crate::latex) until told otherwise.
    pub fn new() -> Latex {
        Latex::default()
    }

    /// One of the settings of SymPy's `latex`.
    pub fn setting(mut self, name: &str, value: impl Into<Value>) -> Latex {
        self.settings.push((name.into(), value.into()));
        self
    }

    /// Prints the nodes of a class, or the function with this name, with
    /// `print`: `"log"`, `"Mul"`, `"Symbol"`, or a name for
    /// [`apply`](crate::apply). A power of it gets brackets.
    pub fn print(
        mut self,
        class: &str,
        print: impl Fn(&Expr, &Inner<'_>) -> String + Send + Sync + 'static,
    ) -> Latex {
        self.prints.push((class.into(), Arc::new(print)));
        self
    }

    /// The LaTeX of an expression, a matrix or a list.
    pub fn latex(&self, e: impl Into<Value>) -> Result<String> {
        let (own, e) = (self.clone(), e.into());
        run(move || {
            let settings = own
                .settings
                .into_iter()
                .map(|(k, v)| Ok((k, v.into_obj()?)));
            let mut printer = latex_printer(settings.collect::<Result<_>>()?);
            let prints = own.prints;
            printer.hook = Some(Rc::new(move |e, printer| {
                let class = e.class_name();
                let (_, print) = prints.iter().find(|(name, _)| name == class)?;
                Some(print(e, &Inner(printer)))
            }));
            Ok(printer.doprint_obj(&obj_from_py(&e.into_obj()?)))
        })
    }
}
