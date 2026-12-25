//! What a code printer does as an object, for `parsing::code_printers`: its
//! attributes, and its methods outside `doprint`.

use super::Obj;
use super::codeprinter::CodePrinter;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::generated_codeprinters::PRINT_NAMES;

impl CodePrinter {
    /// Says that `doprint` was not called yet: until then the printer has no
    /// `_not_supported` and no `_number_symbols`.
    pub fn never_printed(&self) {
        self.bare.set(true);
    }

    /// `self._not_supported.add(...)` without that attribute.
    pub(super) fn need_sets(&self, name: &str) {
        if self.bare.get() {
            raise(
                ErrorKind::AttributeError,
                format!("'{}' object has no attribute '{name}'", self.info.name),
            );
        }
    }

    /// `self.doprint(o)` of an object whose own method has written `text`.
    pub fn doprint_printed(&self, text: String) -> Obj {
        if self.info.name == "NumExprPrinter" {
            let f = self.module_format("numexpr.evaluate");
            return self.finish(|| format!("{f}('{text}', truediv=True)"));
        }
        self.finish(|| text)
    }

    /// Whether this is an `IntervalPrinter`, which prints `1` as `mpi('1')`.
    pub fn prints_mpi(&self) -> bool {
        self.info.name == "IntervalPrinter"
    }

    /// The setting `strict`.
    pub fn is_strict(&self) -> bool {
        self.flag("strict")
    }

    /// Whether `self.doprint` takes an object of any class: it only wraps it.
    pub fn takes_any(&self) -> bool {
        self.info.name == "NumExprPrinter"
    }

    /// Whether `_not_supported` or `_number_symbols` hold something.
    pub fn has_registered(&self) -> bool {
        !self.not_supported.borrow().is_empty() || !self.number_symbols.borrow().is_empty()
    }

    /// `self._print(o)`.
    pub fn print_any(&self, o: &Obj) -> String {
        self.base.print_obj(o)
    }

    /// `self._print_<name>(e)` called from outside. (Python would call it
    /// with an object of any class, which the methods here do not expect.)
    pub fn call_method(&self, name: &str, e: &Expr) -> String {
        if e.is_cls(C::AppliedUndef) || !PRINT_NAMES[e.cls() as usize].contains(&name) {
            not_ported(format!("_print_{name} of a {}", e.class_name()));
        }
        self.method(name, e)
    }

    /// `self._print_Pow(e, rational=True)` of a Python printer.
    pub fn print_rational_pow(&self, e: &Expr) -> String {
        if !e.is_Pow() {
            not_ported(format!("_print_Pow of a {}", e.class_name()));
        }
        let exp = e.arg(1);
        let negative = exp.is_integer() == Some(true) && exp.is_negative() == Some(true);
        match self.find_method("Pow").expect("a method") {
            // Workaround for negative integer power error
            "NumPyPrinter._print_Pow" if negative => {
                let exp = crate::evalf::evalf(exp, 15);
                self.print_python_Pow(&crate::power::pow_with(e.arg(0), &exp, false), true, "")
            }
            "LambdaPrinter._print_Pow" => self.base.print_Pow(e, true),
            "PythonCodePrinter._print_Pow"
            | "CmathPrinter._print_Pow"
            | "MpmathPrinter._print_Pow"
            | "SymPyPrinter._print_Pow"
            | "NumPyPrinter._print_Pow" => self.print_python_Pow(e, true, ""),
            "IntervalPrinter._print_Pow" => raise(
                ErrorKind::TypeError,
                "IntervalPrinter._print_Pow() got an unexpected keyword argument 'rational'",
            ),
            f => not_ported(format!("{f} with rational")),
        }
    }

    /// `hasattr(self, '_print_' + name)`, for a method that is not `None`.
    pub fn has_print_method(&self, name: &str) -> bool {
        self.find_method(name).is_some()
    }

    /// Whether it derives from `AbstractPythonCodePrinter`.
    pub fn is_python(&self) -> bool {
        self.language().starts_with("Python")
    }

    /// `self.language`, or `None` for `CodePrinter` itself.
    pub fn language_name(&self) -> Option<&'static str> {
        Some(self.language()).filter(|l| !l.is_empty())
    }

    /// `self.printmethod`.
    pub fn printmethod(&self) -> &'static str {
        self.info.printmethod
    }

    /// `self.reserved_words`, a set.
    pub fn reserved_words(&self) -> &'static [&'static str] {
        self.info.reserved_words
    }

    /// `self.standard` of the C printers.
    pub fn standard(&self) -> &'static str {
        self.info.standard
    }

    /// `self._ns` of the C and C++ printers.
    pub fn namespace(&self) -> String {
        self.own_attribute("_ns", self.info.ns)
    }

    /// `self._module` of the NumPy-like printers.
    pub fn module(&self) -> &'static str {
        self.info.module
    }

    /// `self.reserved_words.update(words)`.
    pub fn reserve(&self, words: &[String]) {
        self.reserved.borrow_mut().extend_from_slice(words);
    }

    /// `self._module_format(fqn, register)`.
    pub fn format_module(&self, fqn: &str, register: bool) -> String {
        let before = (!register).then(|| self.registered.borrow().clone());
        let name = self.module_format(fqn);
        if let Some(before) = before {
            self.registered.replace(before);
        }
        name
    }

    /// `self._get_comment(text)`.
    pub fn comment_line(&self, text: &str) -> String {
        self.comment(text)
    }
}
