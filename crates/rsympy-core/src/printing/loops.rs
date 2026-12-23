//! `CodePrinter._doprint_loops`: expressions with `Indexed` objects, which
//! correspond to arrays in the generated code, as loops over their indices.

use super::codeprinter::CodePrinter;
use super::str::Derived;
use super::str_of;
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::generated::ClassId as C;
use crate::index_methods::{Key, Value, get_contraction_structure, get_indices, same_set};
use crate::numbers::s;
use crate::ops;

/// `idx.lower` and `idx.upper`; `None` without a range.
fn bounds(i: &Expr) -> Option<(&Expr, &Expr)> {
    if !i.is_cls(C::Idx) {
        raise(
            ErrorKind::AttributeError,
            format!("'{}' object has no attribute 'label'", i.class_name()),
        );
    }
    let range = i.args().get(1)?.args();
    Some((range.first()?, range.get(1)?))
}

impl CodePrinter {
    /// `self._doprint_loops(expr, assign_to)`.
    pub(super) fn doprint_loops(&self, e: &Expr, assign_to: &Expr) -> String {
        // Setup loops over non-dummy indices -- all terms need these
        let indices = self.expression_indices(e, assign_to);
        // Setup loops over dummy indices -- each term needs separate
        // treatment
        let dummies = get_contraction_structure(e);
        let (open, close) = self.loop_opening_ending(&indices);

        // terms with no summations first
        let text = match dummies.iter().find(|d| d.0 == Key::None) {
            Some((_, Value::Terms(terms))) => self.print(&crate::add::add(terms.clone())),
            Some(_) => raise(ErrorKind::TypeError, "'Piecewise' object is not iterable"),
            // If all terms have summations we must initialize array to Zero
            None => self
                .base
                .nested(|| self.print_py(&super::Obj::Int(0.into()))),
        };

        // skip redundant assignments (where lhs == rhs)
        let lhs = self.print(assign_to);
        let mut lines = Vec::new();
        if text != lhs {
            lines.extend(open.iter().cloned());
            lines.push(self.statement(format!("{lhs} = {text}")));
            lines.extend(close.iter().cloned());
        }

        // then terms with summations
        for (d, terms) in &dummies {
            let (Key::Indices(d), Value::Terms(terms)) = (d, terms) else {
                continue;
            };
            let inner = self.sort_optimized(d, e, true);
            let (open_d, close_d) = self.loop_opening_ending(&inner);
            if terms.len() > 1 {
                not_ported("loops for the terms of a set: Python's set order");
            }
            for term in terms {
                if dummies.iter().any(|x| x.0 == Key::Node(term.clone())) {
                    // If one factor in the term has it's own internal
                    // contractions, those must be computed first.
                    raise(
                        ErrorKind::NotImplementedError,
                        "FIXME: no support for contractions in factor yet",
                    );
                }
                // We need the lhs expression as an accumulator for the
                // loops. We check if the expression already contains the
                // lhs, and raise an exception if it does, as that syntax is
                // currently undefined.
                if term.has(assign_to) {
                    raise(
                        ErrorKind::ValueError,
                        "FIXME: lhs present in rhs, this is undefined in CodePrinter",
                    );
                }
                lines.extend(open.iter().cloned());
                lines.extend(open_d.iter().cloned());
                let sum = self.print(&ops::add(assign_to, term));
                lines.push(self.statement(format!("{lhs} = {sum}")));
                lines.extend(close_d.iter().cloned());
                lines.extend(close.iter().cloned());
            }
        }
        lines.join("\n")
    }

    /// `self._get_expression_indices(expr, assign_to)`.
    fn expression_indices(&self, e: &Expr, assign_to: &Expr) -> Vec<Expr> {
        let mut rinds = get_indices(e);
        let linds = get_indices(assign_to);
        // support broadcast of scalar
        if !linds.is_empty() && rinds.is_empty() {
            rinds.clone_from(&linds);
        }
        if !same_set(&rinds, &linds) {
            raise(
                ErrorKind::ValueError,
                format!(
                    "lhs indices must match non-dummy rhs indices in {}",
                    str_of(e)
                ),
            );
        }
        self.sort_optimized(&rinds, assign_to, false)
    }

    /// `self._sort_optimized(indices, expr)`: determine optimized loop order
    /// by giving a score to each index the index with the highest score are
    /// put in the innermost loop. Without `ordered`, the indices are a set.
    fn sort_optimized(&self, indices: &[Expr], e: &Expr, ordered: bool) -> Vec<Expr> {
        let arrays = crate::basic::atoms(e, &[crate::basic::Pattern::Class(C::Indexed)]);
        let score = |i: &Expr| -> i64 {
            let positions = arrays.iter().flat_map(|a| a.args()[1..].iter().enumerate());
            positions
                .filter(|(_, x)| *x == i)
                .map(|(p, _)| self.rate_index_position(p as i64))
                .sum()
        };
        let mut scored: Vec<(i64, Expr)> = indices.iter().map(|i| (score(i), i.clone())).collect();
        scored.sort_by_key(|x| x.0);
        if !ordered && scored.windows(2).any(|w| w[0].0 == w[1].0) {
            not_ported("loops over a set of indices: Python's set order");
        }
        scored.into_iter().map(|x| x.1).collect()
    }

    /// `self._rate_index_position(p)`: a score based on position among
    /// indices.
    fn rate_index_position(&self, p: i64) -> i64 {
        match self.language() {
            "Fortran" => -p * 5,
            "C" | "C++" | "Julia" | "Octave" | "JavaScript" | "Rust" | "R" | "GLSL" => p * 5,
            _ => super::codeprinter::subclass_responsibility(),
        }
    }

    /// `self._get_loop_opening_ending(indices)`: the lines that open and
    /// close the loops.
    fn loop_opening_ending(&self, indices: &[Expr]) -> (Vec<String>, Vec<String>) {
        if self.language() == "C" && self.info.standard == "C89"
            || self.info.standard == "C++98"
            || self.language().starts_with("Python")
        {
            super::codeprinter::subclass_responsibility();
        }
        // whether arrays start at 1 and loops include their end
        let from_one = matches!(self.language(), "Fortran" | "Julia" | "Octave" | "R");
        let one = s::one();
        let open = |i: &Expr| {
            let range = bounds(i);
            let var = match self.language() {
                "Rust" => self.print(i),
                _ => self.print(i.arg(0)),
            };
            let Some((lower, upper)) = range else {
                raise(
                    ErrorKind::TypeError,
                    "unsupported operand type(s) for +: 'NoneType' and 'int'",
                )
            };
            let start = match from_one {
                true => self.print(&ops::add(lower, &one)),
                false => self.print(lower),
            };
            let end = self.print(&ops::add(upper, &one));
            match self.language() {
                "Fortran" => format!("do {var} = {start}, {end}"),
                "Julia" | "Octave" => format!("for {var} = {start}:{end}"),
                "R" => format!("for ({var} in {start}:{end}){{"),
                "Rust" => format!("for {var} in {start}..{end} {{"),
                "JavaScript" => {
                    format!("for (var {var}={start}; {var}<{end}; {var}++){{")
                }
                _ => format!("for (int {var}={start}; {var}<{end}; {var}++){{"),
            }
        };
        let close = match self.language() {
            "Fortran" => "end do",
            "Julia" | "Octave" => "end",
            _ => "}",
        };
        (
            indices.iter().map(open).collect(),
            vec![close.to_string(); indices.len()],
        )
    }
}
