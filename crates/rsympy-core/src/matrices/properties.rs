//! What a matrix is asked about: `is_diagonal`, `is_symmetric`, norms, ...

use super::determinant::{IsZero, Simp};
use super::{Mat, py_sum, sdm, shape_error, simp};
use crate::assume::fuzzy_and;
use crate::basic::{self, Pattern};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::{self, minmax, misc};
use crate::generated::ClassId as C;
use crate::numbers::s;
use crate::ops;

/// The `ord` of `Matrix.norm`.
pub enum Ord<'a> {
    None,
    Str(&'a str),
    Expr(&'a Expr),
}

impl Mat {
    /// `v.is_zero` of the stored entries for which `at(i, j)` holds.
    fn zeros_where(&self, at: impl Fn(usize, usize) -> bool) -> impl Iterator<Item = Option<bool>> {
        self.rep
            .items()
            .filter(move |((i, j), _)| at(*i, *j))
            .map(|(_, v)| v.is_zero())
    }

    fn all_zero_where(&self, at: impl Fn(usize, usize) -> bool) -> bool {
        self.zeros_where(at).all(|z| z == Some(true))
    }

    /// `self.is_diagonal()`.
    pub fn is_diagonal(&self) -> Option<bool> {
        fuzzy_and(self.zeros_where(|i, j| i != j))
    }

    /// `self.is_lower`.
    pub fn is_lower(&self) -> bool {
        self.all_zero_where(|i, j| i < j)
    }

    /// `self.is_upper`.
    pub fn is_upper(&self) -> bool {
        self.all_zero_where(|i, j| i > j)
    }

    /// `self.is_lower_hessenberg`.
    pub fn is_lower_hessenberg(&self) -> bool {
        self.all_zero_where(|i, j| i + 1 < j)
    }

    /// `self.is_upper_hessenberg`.
    pub fn is_upper_hessenberg(&self) -> bool {
        self.all_zero_where(|i, j| i > j + 1)
    }

    /// `self.is_nilpotent()`: whether the characteristic polynomial is
    /// `x**n`, which over the rationals means that `self**n` is zero.
    pub fn is_nilpotent(&self) -> bool {
        if self.is_empty() {
            return true;
        }
        if !self.is_square() {
            raise(
                ErrorKind::NonSquareMatrixError,
                "Nilpotency is valid only for square matrices",
            );
        }
        if !self.is_number_domain() {
            not_ported("charpoly over a domain of expressions");
        }
        let power = (1..self.rows()).fold(self.clone(), |p, _| p.matmul(self));
        power.flat().iter().all(super::sdm::is_zero_value)
    }

    /// `self.is_zero_matrix`.
    pub fn is_zero_matrix(&self) -> Option<bool> {
        fuzzy_and(self.zeros_where(|_, _| true))
    }

    /// `self.is_Identity`.
    pub fn is_identity(&self) -> bool {
        // RepMatrix._eval_is_Identity
        self.is_square()
            && (0..self.rows()).all(|i| self.get(i, i) == s::one())
            && self.rep.nnz() == self.rows()
    }

    /// `self.is_symmetric(simplify)`.
    pub fn is_symmetric(&self, simplify: bool) -> bool {
        self.is_symmetric_with(&|e| simplified(e, simplify))
    }

    /// `self.is_symmetric(simpfunc)`.
    pub fn is_symmetric_with(&self, simpfunc: Simp) -> bool {
        self.is_square()
            && self
                .sub(&self.transpose())
                .applyfunc(&mut |e| simpfunc(e))
                .rep
                .nnz()
                == 0
    }

    /// `self.is_anti_symmetric(simplify)`.
    pub fn is_anti_symmetric(&self, simplify: bool) -> Option<bool> {
        self.is_anti_symmetric_with(&|e| simplified(e, simplify))
    }

    /// `self.is_anti_symmetric(simpfunc)`.
    pub fn is_anti_symmetric_with(&self, simpfunc: Simp) -> Option<bool> {
        if !self.is_square() {
            return Some(false);
        }
        fuzzy_and(
            self.rep
                .items()
                .map(|((i, j), _)| simpfunc(&ops::add(&self.get(i, j), &self.get(j, i))).is_zero()),
        )
    }

    /// `self.is_hermitian`.
    pub fn is_hermitian(&self) -> Option<bool> {
        if !self.is_square() {
            return Some(false);
        }
        fuzzy_and(self.rep.items().map(|((i, j), _)| {
            let d = ops::sub(&self.get(i, j), &self.get(j, i).adjoint());
            simplified(&d, true).is_zero()
        }))
    }

    /// `self.is_weakly_diagonally_dominant`, or strongly.
    pub fn is_diagonally_dominant(&self, strongly: bool) -> Option<bool> {
        if !self.is_square() {
            return Some(false);
        }
        fuzzy_and((0..self.rows()).map(|i| {
            let abs = |j| functions::call(C::Abs, vec![self.get(i, j)]);
            let mut sum = s::zero();
            for j in 0..self.cols() {
                if i != j {
                    sum = ops::add(&sum, &abs(j));
                }
            }
            let d = ops::sub(&abs(i), &sum);
            if strongly {
                d.is_positive()
            } else {
                d.is_nonnegative()
            }
        }))
    }

    /// `self._has_positive_diagonals()`.
    pub fn has_positive_diagonals(&self) -> Option<bool> {
        fuzzy_and((0..self.rows()).map(|i| self.get(i, i).is_positive()))
    }

    /// `_fuzzy_positive_definite(M)`.
    pub fn fuzzy_positive_definite(&self) -> Option<bool> {
        let positive = self.has_positive_diagonals();
        if positive == Some(false) {
            return Some(false);
        }
        if positive == Some(true) && self.is_diagonally_dominant(true) == Some(true) {
            return Some(true);
        }
        None
    }

    /// `self.is_echelon`.
    pub fn is_echelon(&self) -> bool {
        let (rows, cols) = self.shape();
        let (mut r, mut c) = (0, 0);
        let zero = |i, j| self.get(i, j).is_zero() == Some(true);
        while r < rows && c < cols {
            if !(r + 1..rows).all(|i| zero(i, c)) {
                return false;
            }
            if !zero(r, c) {
                r += 1;
            }
            c += 1;
        }
        true
    }

    /// `self.has(*patterns)`.
    pub fn has(&self, patterns: &[Pattern]) -> bool {
        self.rep.nnz() != self.len() && basic::has(&s::zero(), patterns)
            || self.rep.items().any(|(_, v)| basic::has(v, patterns))
    }

    /// `self.free_symbols`, in the order they are met.
    pub fn free_symbols(&self) -> Vec<Expr> {
        let mut out: Vec<Expr> = Vec::new();
        for (_, v) in self.rep.items() {
            for x in v.free_symbols() {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
        }
        out
    }

    /// `self.atoms(*types)`, as a set.
    pub fn atoms(&self, types: &[Pattern]) -> Vec<Expr> {
        let default = [Pattern::Tag(crate::generated::Tag::Atom)];
        let types = if types.is_empty() { &default } else { types };
        let mut out: Vec<Expr> = Vec::new();
        if self.rep.nnz() < self.len() && types.iter().any(|t| t.isinstance(&s::zero())) {
            out.push(s::zero());
        }
        for (_, v) in self.rep.items() {
            for x in basic::atoms(v, types) {
                if !out.contains(&x) {
                    out.push(x);
                }
            }
        }
        out
    }

    /// `self.norm(ord)`.
    pub fn norm(&self, ord: Ord) -> Expr {
        let mut vals = self.values();
        if vals.is_empty() {
            vals.push(s::zero());
        }
        let abs = || vals.iter().map(ops::abs).collect::<Vec<_>>();
        let squares = |v: &[Expr]| {
            let v = v.iter().map(|i| ops::abs(i).powi(2)).collect();
            misc::sqrt(&crate::add::add(v), None)
        };
        let two = Expr::integer(2);
        if self.rows() == 1 || self.cols() == 1 {
            return match ord {
                Ord::None => squares(&vals),
                Ord::Str(_) => raise(ErrorKind::ValueError, "Expected order to be Number"),
                Ord::Expr(o) if *o == two => squares(&vals),
                Ord::Expr(o) if *o == s::one() => crate::add::add(abs()),
                Ord::Expr(o) if o.is_cls(C::Infinity) => minmax::max(abs()),
                Ord::Expr(o) if o.is_cls(C::NegativeInfinity) => minmax::min(abs()),
                Ord::Expr(o) => {
                    let v = abs().iter().map(|i| ops::pow(i, o)).collect();
                    crate::power::pow(&crate::add::add(v), &simp::invert(o))
                }
            };
        }
        let sums = |by_row: bool| {
            let m = self.applyfunc(&mut ops::abs);
            let n = if by_row { self.rows() } else { self.cols() };
            minmax::max(
                (0..n)
                    .map(|i| py_sum(if by_row { m.row(i) } else { m.col(i) }.flat()))
                    .collect(),
            )
        };
        match ord {
            Ord::None => squares(&self.vec().nonzero_or_zero()),
            Ord::Str(o)
                if ["f", "fro", "frobenius", "vector"].contains(&o.to_lowercase().as_str()) =>
            {
                squares(&self.vec().nonzero_or_zero())
            }
            Ord::Expr(o) if *o == s::one() => sums(false),
            Ord::Expr(o) if o.is_cls(C::Infinity) => sums(true),
            Ord::Expr(o) if *o == two || *o == Expr::integer(-2) => {
                not_ported("Matrix.singular_values")
            }
            _ => raise(
                ErrorKind::NotImplementedError,
                "Matrix Norms under development",
            ),
        }
    }

    fn nonzero_or_zero(&self) -> Vec<Expr> {
        let v = self.values();
        if v.is_empty() { vec![s::zero()] } else { v }
    }

    /// `self.normalized()`.
    pub fn normalized(&self, iszero: IsZero) -> Mat {
        if self.rows() != 1 && self.cols() != 1 {
            shape_error("A Matrix must be a vector to normalize.");
        }
        let norm = self.norm(Ord::None);
        if iszero(&norm) == Some(true) {
            return Mat::new(
                self.cls,
                self.rows(),
                self.cols(),
                vec![s::zero(); self.len()],
            );
        }
        self.applyfunc(&mut |i| ops::div(i, &norm))
    }

    /// The nonzero entries `(i, j, value)` row by row (`row_list`).
    pub fn row_list(&self) -> Vec<(usize, usize, Expr)> {
        let mut v = self.todok();
        v.sort_by_key(|(k, _)| *k);
        v.into_iter().map(|((i, j), e)| (i, j, e)).collect()
    }

    /// The strongly connected components of the graph of nonzero entries
    /// (`_strongly_connected_components`): lists of row numbers.
    pub fn strongly_connected_components(&self) -> Vec<Vec<usize>> {
        if !self.is_square() {
            super::non_square();
        }
        let n = self.rows();
        let edges: Vec<Vec<usize>> = (0..n).map(|i| self.rep.row_keys(i)).collect();
        scc(n, &edges)
    }

    /// `self.connected_components()`.
    pub fn connected_components(&self) -> Vec<Vec<usize>> {
        if !self.is_square() {
            super::non_square();
        }
        // utilities.iterables.connected_components: every edge both ways
        let n = self.rows();
        let mut edges = vec![Vec::new(); n];
        for (i, j, _) in self.row_list() {
            edges[i].push(j);
            edges[j].push(i);
        }
        scc(n, &edges)
    }
}

fn simplified(e: &Expr, simplify: bool) -> Expr {
    if simplify && !sdm::is_zero_value(e) {
        simp::simplify(e)
    } else {
        e.clone()
    }
}

/// `sympy.utilities.iterables._strongly_connected_components(V, Gmap)`.
fn scc(n: usize, gmap: &[Vec<usize>]) -> Vec<Vec<usize>> {
    // Non-recursive Tarjan's algorithm
    let mut lowlink: Vec<Option<usize>> = vec![None; n];
    let mut indices: Vec<Option<usize>> = vec![None; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut on_stack = vec![false; n];
    let mut out = Vec::new();
    for v in 0..n {
        if indices[v].is_some() {
            continue;
        }
        // (vertex, next edge)
        let mut callstack = vec![(v, 0)];
        indices[v] = Some(stack.len());
        lowlink[v] = Some(stack.len());
        stack.push(v);
        on_stack[v] = true;
        while let Some((v, at)) = callstack.last_mut() {
            let v = *v;
            if let Some(&w) = gmap[v].get(*at) {
                *at += 1;
                if indices[w].is_none() {
                    callstack.push((w, 0));
                    indices[w] = Some(stack.len());
                    lowlink[w] = Some(stack.len());
                    stack.push(w);
                    on_stack[w] = true;
                } else if on_stack[w] {
                    lowlink[v] = lowlink[v].min(indices[w]);
                }
                continue;
            }
            callstack.pop();
            if let Some((parent, _)) = callstack.last() {
                lowlink[*parent] = lowlink[*parent].min(lowlink[v]);
            }
            if lowlink[v] == indices[v] {
                let mut scc = Vec::new();
                loop {
                    let w = stack.pop().expect("v is on it");
                    on_stack[w] = false;
                    scc.push(w);
                    if w == v {
                        break;
                    }
                }
                scc.reverse();
                out.push(scc);
            }
        }
    }
    out
}
