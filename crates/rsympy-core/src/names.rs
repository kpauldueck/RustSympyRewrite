//! Texts of the generated tables, kept as numbers.
//!
//! A table of `&'static str` costs 16 bytes for each text, and each is a
//! relocation: work before `main`, on pages that then stay in memory. So the
//! large tables hold every text once and `u16` numbers of them
//! (`oracle/pack.py` writes both).

use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

use crate::facts::Fact;
use crate::generated::{self, ALL_CLASSES, CLASSES, ClassId, ClassInfo, Method, NUM_CLASSES};
use crate::generated_codeprinters::{self, MODULES, PRINT_NAMES};
use crate::generated_compare::{self, CompareInfo};
use crate::generated_function::{self, FunctionInfo, Hook};
use crate::generated_mro::{self, MRO_NAMES};
use crate::generated_printing::{self, PrintInfo};

/// The texts and the lists of one generated file.
pub(crate) struct Pool {
    pub names: &'static [&'static str],
    pub lists: &'static [u16],
}

/// Where a list is in [`Pool::lists`].
#[derive(Clone, Copy)]
pub(crate) struct Span {
    pub at: u32,
    pub len: u16,
}

impl Pool {
    pub fn name(&self, i: u16) -> &'static str {
        self.names[usize::from(i)]
    }

    pub fn numbers(&self, s: Span) -> &'static [u16] {
        &self.lists[s.at as usize..][..usize::from(s.len)]
    }

    pub fn list(&'static self, s: Span) -> Names {
        Names::Packed(self, self.numbers(s))
    }

    /// A list of pairs of texts.
    pub fn pairs(&'static self, s: Span) -> impl Iterator<Item = (&'static str, &'static str)> {
        let (pairs, _) = self.numbers(s).as_chunks::<2>();
        pairs.iter().map(|&[a, b]| (self.name(a), self.name(b)))
    }
}

/// A list of texts of a table.
#[derive(Clone, Copy)]
pub(crate) enum Names {
    Packed(&'static Pool, &'static [u16]),
    Plain(&'static [&'static str]),
}

impl Names {
    pub fn len(self) -> usize {
        match self {
            Names::Packed(_, ids) => ids.len(),
            Names::Plain(v) => v.len(),
        }
    }

    /// The text at `i`, which must be there.
    pub fn at(self, i: usize) -> &'static str {
        match self {
            Names::Packed(pool, ids) => pool.name(ids[i]),
            Names::Plain(v) => v[i],
        }
    }

    pub fn iter(self) -> impl DoubleEndedIterator<Item = &'static str> + ExactSizeIterator + Clone {
        (0..self.len()).map(move |i| self.at(i))
    }

    pub fn contains(self, name: &str) -> bool {
        self.iter().any(|n| n == name)
    }

    /// [`Self::contains`] for a sorted list.
    pub fn has(self, name: &str) -> bool {
        match self {
            Names::Packed(pool, ids) => ids.binary_search_by(|&i| pool.name(i).cmp(name)).is_ok(),
            Names::Plain(v) => v.binary_search(&name).is_ok(),
        }
    }
}

/// The answers to a yes-or-no question about classes, each found once.
pub(crate) struct ClassAnswers([AtomicU8; NUM_CLASSES]);

impl ClassAnswers {
    pub const fn new() -> ClassAnswers {
        ClassAnswers([const { AtomicU8::new(0) }; NUM_CLASSES])
    }

    pub fn get(&self, class: ClassId, find: impl FnOnce(&'static ClassInfo) -> bool) -> bool {
        // (whoever comes at the same time finds the same)
        let known = &self.0[class as usize];
        match known.load(Relaxed) {
            0 => {
                let answer = find(&CLASSES[class as usize]);
                known.store(1 + u8::from(answer), Relaxed);
                answer
            }
            n => n == 2,
        }
    }
}

impl ClassInfo {
    /// The SymPy classes in `cls.__mro__`, by path, itself first.
    pub fn mro(&self) -> Names {
        generated::POOL.list(self.mro)
    }

    /// For a class of an area: what it does not have from Basic, Expr and
    /// their like, sorted. The core cannot answer for these names.
    pub fn own(&self) -> Names {
        generated::POOL.list(self.own)
    }

    /// The class that defines `method` for this class (`cls.__mro__`'s first
    /// class with it in `__dict__`), or "" if none.
    pub fn method_owner(&self, method: Method) -> &'static str {
        generated::POOL.name(self.method_owners[method as usize])
    }

    /// The SymPy method that handles a fact.
    pub fn handler_owner(&self, fact: Fact) -> Option<&'static str> {
        let (pairs, _) = generated::POOL
            .numbers(self.handler_owners)
            .as_chunks::<2>();
        let found = pairs.iter().find(|[f, _]| *f == fact as u16);
        found.map(|&[_, owner]| generated::POOL.name(owner))
    }
}

impl FunctionInfo {
    /// The classes (in `ClassId` order) this class is a subclass of, itself
    /// included.
    pub fn supers(&self) -> impl DoubleEndedIterator<Item = ClassId> + ExactSizeIterator {
        let ids = generated_function::POOL.numbers(self.supers);
        ids.iter().map(|&c| ALL_CLASSES[usize::from(c)])
    }

    /// `issubclass(self, cls)`.
    pub fn derives(&self, cls: ClassId) -> bool {
        generated_function::POOL
            .numbers(self.supers)
            .binary_search(&(cls as u16))
            .is_ok()
    }

    /// The class whose `__dict__` defines the hook first in the MRO, or ""
    /// if none does.
    pub fn hook(&self, hook: Hook) -> &'static str {
        generated_function::POOL.name(self.hooks[hook as usize])
    }

    /// `_eval_rewrite_as_<target>` methods: `(target, defining class)`.
    pub fn rewrites(&self) -> impl Iterator<Item = (&'static str, &'static str)> {
        generated_function::POOL.pairs(self.rewrites)
    }

    /// `_eval_expand_<hint>` methods: `(hint, defining class)`.
    pub fn expand_hints(&self) -> impl Iterator<Item = (&'static str, &'static str)> {
        generated_function::POOL.pairs(self.expand_hints)
    }
}

macro_rules! compare_info {
    ($($field:ident)*) => {
        impl CompareInfo {
            /// `cls.class_key()`.
            pub fn class_key(&self) -> (i32, i32, &'static str) {
                let (a, b, name) = self.class_key;
                (a, b, generated_compare::POOL.name(name))
            }

            $(pub fn $field(&self) -> &'static str {
                generated_compare::POOL.name(self.$field)
            })*
        }
    };
}

compare_info!(sort_key hashable_content compare sorted_args as_ordered_factors
    as_ordered_terms str_print);

impl PrintInfo {
    /// The `ReprPrinter` method `Printer._print` dispatches to.
    pub fn repr_print(&self) -> &'static str {
        generated_printing::POOL.name(self.repr_print)
    }

    /// The `LatexPrinter` method, or `Class._latex`.
    pub fn latex_print(&self) -> &'static str {
        generated_printing::POOL.name(self.latex_print)
    }
}

/// The names of the classes in `cls.__mro__`.
pub(crate) fn mro_names(cls: ClassId) -> Names {
    generated_mro::POOL.list(MRO_NAMES[cls as usize])
}

/// The class names `Printer._print` goes through.
pub(crate) fn print_names(cls: ClassId) -> Names {
    generated_codeprinters::POOL.list(PRINT_NAMES[cls as usize])
}

/// `cls.__module__`.
pub(crate) fn module_of(cls: ClassId) -> &'static str {
    generated_codeprinters::POOL.name(MODULES[cls as usize])
}
