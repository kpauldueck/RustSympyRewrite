//! What a printer of Python code has registered: `module_imports`.
//!
//! (`codegen_nodes.rs` has the same type and methods, with the headers of
//! the C printers too: once it is there this file can go.)

use super::codeprinter::CodePrinter;

/// What printing has registered, in the order it came in.
#[derive(Clone, Default)]
pub(crate) struct Registered {
    /// `module_imports`: the names of a module.
    pub modules: Vec<(String, Vec<String>)>,
}

impl CodePrinter {
    /// `self.module_imports[module].add(name)`.
    pub(super) fn use_module(&self, module: &str, name: &str) {
        let modules = &mut self.registered.borrow_mut().modules;
        let i = match modules.iter().position(|(m, _)| m == module) {
            Some(i) => i,
            None => {
                modules.push((module.to_string(), vec![]));
                modules.len() - 1
            }
        };
        if !modules[i].1.iter().any(|n| n == name) {
            modules[i].1.push(name.to_string());
        }
    }

    /// `printer.module_imports`.
    pub fn modules(&self) -> Vec<(String, Vec<String>)> {
        self.registered.borrow().modules.clone()
    }
}
