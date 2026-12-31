//! `HolonomicFunction`'s series: `to_sequence`, `series`, `to_hyper`,
//! `to_expr` and `to_meijerg`.

use crate::compare::{ordered, py_sort_by};
use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::functions::factorials::rf;
use crate::functions::special::hyper::{hyper, meijerg};
use crate::generated::ClassId as C;
use crate::numbers::{equal_valued, int_valued, s};
use crate::ops;
use crate::parsing::Obj;
use crate::parsing::eval::sympify_expr;
use crate::polys::DMP;
use crate::polys::domains;
use crate::simplify::hyperexpand::hyperexpand;

use super::function::{Function, over_factorials};
use super::operators::{as_dmp, new_list, roots_of};
use super::py::{self, List, num, sym};
use super::recurrence::{RecurrenceAlgebra, RecurrenceOperator, Sequence};
use super::ring::Ring;
use super::sequence::{dmf_subs, extend_y0};

/// `a**b`, for an int `b`.
fn power(x: &Expr, n: &Obj) -> Expr {
    crate::power::pow(x, &sym(n))
}

/// `Symbol('n', integer=True)`.
fn index_symbol() -> Expr {
    crate::symbol::symbol_with("n", &[(crate::facts::Fact::Integer, true)])
}

/// `solve(eqs, *unknowns)` for linear equations: the values of unknowns;
/// `None` for the empty list, which stands for no solution or no equation.
fn solve_linear(eqs: &[Expr], unknowns: &[Expr]) -> Option<Vec<(Expr, Expr)>> {
    let eqs: Vec<&Expr> = eqs.iter().filter(|e| !e.is_cls(C::Zero)).collect();
    if eqs.is_empty() || unknowns.is_empty() {
        // (without unknowns the caller finds nothing in the answer)
        return None;
    }
    // augmented rows: the coefficients, and what is left
    let constant = |e: &Expr| !unknowns.iter().any(|u| e.has(u));
    let row = |e: &Expr| -> Option<Vec<Expr>> {
        let e = e.expand(true, &crate::functions::Hints::default());
        let mut row = vec![s::zero(); unknowns.len() + 1];
        for t in e.add_args() {
            let (i, c) = match unknowns.iter().position(|u| t.has(u)) {
                None => (unknowns.len(), t.clone()),
                Some(i) => (i, ops::div(&t, &unknowns[i])),
            };
            if !constant(&c) {
                return None;
            }
            row[i] = ops::add(&row[i], &c);
        }
        Some(row)
    };
    let rows: Option<Vec<Vec<Expr>>> = eqs.iter().map(|e| row(e)).collect();
    let Some(mut m) = rows else {
        not_ported("solve (sympy.solvers) for equations that are not linear");
    };
    let zero = |e: &Expr| e.is_cls(C::Zero);
    let n = unknowns.len();
    // an equation without unknowns is no equation: it has no solution
    if m.iter()
        .any(|r| r[..n].iter().all(zero) && r[n].is_Number() && !zero(&r[n]))
    {
        return None;
    }
    if !m.iter().flatten().all(Expr::is_Rational) {
        let args: Vec<&Expr> = unknowns.iter().collect();
        return match crate::polyhooks::solve_system(eqs.as_slice(), &args) {
            Obj::Dict(d) => {
                let pair = |(k, v): &(Obj, Obj)| (sympify_expr(k), sympify_expr(v));
                Some(d.borrow().iter().map(pair).collect())
            }
            _ => None,
        };
    }
    let mut pivots = Vec::new();
    for col in 0..=n {
        let top = pivots.len();
        let Some(r) = (top..m.len()).find(|&r| !zero(&m[r][col])) else {
            continue;
        };
        if col == n {
            return None;
        }
        m.swap(top, r);
        let lead = m[top][col].clone();
        for c in &mut m[top] {
            *c = ops::div(c, &lead);
        }
        let pivot = m[top].clone();
        for (r, row) in m.iter_mut().enumerate() {
            let k = row[col].clone();
            if r != top && !zero(&k) {
                for (c, p) in row.iter_mut().zip(&pivot) {
                    *c = ops::sub(c, &ops::mul(&k, p));
                }
            }
        }
        pivots.push(col);
    }
    let value = |row: &[Expr], col: usize| {
        let free = (0..n).filter(|&j| j != col && !zero(&row[j]));
        let mut terms: Vec<Expr> = free
            .map(|j| ops::neg(&ops::mul(&row[j], &unknowns[j])))
            .collect();
        terms.push(ops::neg(&row[n]));
        crate::add::add(terms)
    };
    let sol = pivots.iter().zip(&m);
    Some(
        sol.map(|(&col, row)| (unknowns[col].clone(), value(row, col)))
            .collect(),
    )
}

/// A dict from pairs of small ints to expressions, in insertion order.
type Terms = Vec<((i64, i64), Expr)>;

/// What the coefficients of the series satisfy, before the initial values
/// are looked for.
struct Shifts {
    terms: Terms,
    lower: i64,
    /// The recurrence.
    sol: RecurrenceOperator,
}

/// The state of `to_sequence` while it looks for more initial values.
struct Unknowns {
    letter: char,
    values: Vec<(i64, Obj)>,
    symbols: Vec<Expr>,
}

impl Unknowns {
    fn new(letter: char) -> Unknowns {
        Unknowns {
            letter,
            values: vec![],
            symbols: vec![],
        }
    }

    fn get(&self, i: i64) -> Option<Obj> {
        let v = self.values.iter().find(|(k, _)| *k == i);
        v.map(|(_, v)| v.clone())
    }

    fn set(&mut self, i: i64, v: Obj) {
        match self.values.iter_mut().find(|(k, _)| *k == i) {
            Some(slot) => slot.1 = v,
            None => self.values.push((i, v)),
        }
    }

    fn symbol(&self, i: i64) -> Expr {
        crate::symbol::symbol(&format!("{}_{i}", self.letter))
    }

    /// Appends to `u0` until it has `order` values, from the equations for
    /// the coefficients of `x**i`, `i` in `powers`. Whether `solve` gave a
    /// dict; `None` where that is not known.
    fn extend(
        &mut self,
        u0: &List,
        order: i64,
        terms: &Terms,
        powers: std::ops::Range<i64>,
        n: &Expr,
    ) -> Option<bool> {
        let known = u0.borrow().len() as i64;
        let mut eqs = Vec::new();
        for i in powers {
            let mut eq = s::zero();
            for ((shift, low), v) in terms {
                let at = i + shift;
                if at < 0 {
                    self.set(at, Obj::Expr(s::zero()));
                } else if at < known {
                    let v = u0.borrow()[at as usize].clone();
                    self.set(at, v);
                } else if self.get(at).is_none() {
                    let c = self.symbol(at);
                    self.set(at, Obj::Expr(c.clone()));
                    self.symbols.push(c);
                }
                if *low <= i {
                    let v = Obj::Expr(v.subs(n, &Expr::integer(i)));
                    let t = py::mul(&v, &self.get(at).expect("just set"));
                    eq = ops::add(&eq, &sym(&t));
                }
            }
            eqs.push(eq);
        }
        let found = solve_linear(&eqs, &self.symbols);
        // (without unknowns it solves for the symbols there are)
        let is_dict = match &found {
            None if self.symbols.is_empty() && eqs.iter().any(|e| !e.free_symbols().is_empty()) => {
                None
            }
            found => Some(found.is_some()),
        };
        let found = found.unwrap_or_default();
        for i in known..order {
            if self.get(i).is_none() {
                self.set(i, Obj::Expr(self.symbol(i)));
            }
            let v = self.get(i).expect("just set");
            let e = sym(&v);
            let known = found.iter().find(|(k, _)| *k == e);
            u0.borrow_mut()
                .push(known.map_or(v, |(_, v)| Obj::Expr(v.clone())));
        }
        is_dict
    }
}

impl Function {
    /// `RecurrenceOperators(dom.old_poly_ring(n), 'Sn')[0]`.
    fn shifts(&self) -> RecurrenceAlgebra {
        let ring = Ring::new(&self.base().dom, &[index_symbol()]);
        RecurrenceAlgebra::new(&ring, &Obj::str("Sn"))
    }

    /// The recurrence for the coefficients of `x**(n + p)`; `second` gives
    /// the second key of a term from the powers of `Dx` and `x`.
    fn recurrence(
        &self,
        parent: &RecurrenceAlgebra,
        p: Option<&Obj>,
        second: impl Fn(i64, i64) -> i64,
    ) -> Shifts {
        let n = index_symbol();
        let dom = self.base().dom;
        let mut terms: Terms = Vec::new();
        for (i, j) in self.annihilator().polys().iter().enumerate() {
            let i = i as i64;
            let coeffs = all_coeffs(j);
            let degree = coeffs.len() as i64 - 1;
            for k in 0..=degree {
                let c = &coeffs[(degree - k) as usize];
                if dom.is_zero(c) {
                    continue;
                }
                // n - k + 1 + p
                let start = ops::add(&ops::sub(&n, &Expr::integer(k)), &s::one());
                let start = match p {
                    None => start,
                    Some(p) => ops::add(&start, &sym(p)),
                };
                let t = ops::mul(&domains::to_sympy(&dom, c), &rf(&start, &Expr::integer(i)));
                let key = (i - k, second(i, k));
                match terms.iter_mut().find(|(k, _)| *k == key) {
                    Some((_, v)) => *v = ops::add(v, &t),
                    None => terms.push((key, t)),
                }
            }
        }
        let shifts = || terms.iter().map(|(k, _)| k.0);
        let (Some(lower), Some(upper)) = (shifts().min(), shifts().max()) else {
            raise(ErrorKind::ValueError, "min() iterable argument is empty");
        };
        let to = ops::sub(&n, &Expr::integer(lower));
        let sol = (lower..=upper)
            .map(|j| {
                let of_j = terms.iter().filter(|(k, _)| k.0 == j);
                let sum = of_j.fold(s::zero(), |sum, (_, v)| ops::add(&sum, &v.subs(&n, &to)));
                Obj::Expr(sum)
            })
            .collect();
        let sol = RecurrenceOperator::new(new_list(sol), parent);
        Shifts { terms, lower, sol }
    }

    /// `self.to_sequence(lb)`: a list of tuples.
    pub fn to_sequence(&self, lb: bool) -> Obj {
        if !py::eq(&self.x0(), &num(0)) {
            return self.shift_x(&self.x0()).to_sequence(true);
        }
        if self.annihilator().is_singular(&self.x0()) {
            return self.frobenius(lb);
        }
        let n = index_symbol();
        let Shifts { terms, lower, sol } = self.recurrence(&self.shifts(), None, |_, k| k);
        let degree = self.degree();
        let smallest_n = max_root(&sol, &n, lower + degree);
        let order = sol.order() as i64 + py::int(&smallest_n);
        let u0 = new_list(over_factorials(&py::items(&extend_y0(self, order))));
        if (u0.borrow().len() as i64) < order {
            Unknowns::new('C').extend(&u0, order, &terms, 0..degree, &n);
        }
        let seq = Sequence::new(&sol, Obj::List(u0)).obj();
        Obj::list(vec![match lb {
            true => Obj::tuple(vec![seq, smallest_n]),
            false => seq,
        }])
    }

    /// `self._frobenius(lb)`.
    pub fn frobenius(&self, lb: bool) -> Obj {
        let indicial = self.indicial();
        let multiplicity = |r: &Expr| indicial.iter().find(|(k, _)| k == r).expect("a root").1;
        let less = |a: &Expr, b: &Expr| py::test("<", &obj(a), &obj(b));
        let roots = ordered(indicial.iter().map(|(k, _)| k.clone()).collect());
        let (mut reals, mut compl) = (Vec::new(), Vec::new());
        for i in &roots {
            let times = multiplicity(i) as usize;
            if i.is_real() == Some(true) {
                reals.extend(rsympy_num::limit::repeated(i.clone(), times));
            } else {
                let (a, b) = i.as_real_imag();
                compl.extend(rsympy_num::limit::repeated((i.clone(), a, b), times));
            }
        }
        py_sort_by(&mut compl, |x, y| less(&x.1, &y.1));
        py_sort_by(&mut compl, |x, y| less(&x.2, &y.2));
        py_sort_by(&mut reals, less);
        // roots that differ by an integer are in one group
        let mut groups: Vec<Vec<Expr>> = Vec::new();
        for i in &reals {
            match groups.iter_mut().find(|g| int_valued(&ops::sub(&g[0], i))) {
                Some(g) => g.push(i.clone()),
                None => groups.push(vec![i.clone()]),
            }
        }
        let independent = groups.iter().all(|g| g.len() == 1);
        let not_negative = |i: &Expr| py::test(">=", &obj(i), &num(0));
        let allpos = reals.iter().all(not_negative);
        let allint = reals.iter().all(int_valued);
        // (`reals` is sorted)
        let least = |v: Vec<&Expr>| match v.first() {
            Some(i) => vec![obj(i)],
            None => raise(ErrorKind::ValueError, "min() iterable argument is empty"),
        };
        let y0 = self.y0();
        let consider: Vec<Obj> = if self.is_singularics() == Some(true) {
            let keys = py::items(&y0);
            let mut out = Vec::new();
            for i in ordered_objs(keys) {
                for j in &roots {
                    if equal_valued(j, &sym(&i)) {
                        out.push(i.clone());
                    }
                }
            }
            out
        } else if allpos && allint {
            least(reals.iter().collect())
        } else if independent {
            let firsts = groups.iter().map(|g| obj(&g[0]));
            firsts.chain(compl.iter().map(|j| obj(&j.0))).collect()
        } else if !allint {
            let whole = |i: &Expr| py::eq(&num(py::int(&obj(i))), &obj(i));
            reals.iter().filter(|i| !whole(i)).map(obj).collect()
        } else if !self.have_init_cond() || sym(&py::items(&y0)[0]).is_finite() == Some(false) {
            least(reals.iter().collect())
        } else {
            least(reals.iter().filter(|i| not_negative(i)).collect())
        };
        let n = index_symbol();
        let mut out = Vec::new();
        let mut letter = b'C';
        let parent = self.shifts();
        for (at, p) in consider.iter().enumerate() {
            let Shifts { terms, lower, sol } = self.recurrence(&parent, Some(p), |i, k| k - i);
            let seconds = || terms.iter().map(|(k, _)| k.1);
            let degree = seconds().max().expect("a term");
            let degree2 = seconds().min().expect("a term");
            let smallest_n = max_root(&sol, &n, lower + degree);
            let order = sol.order() as i64 + py::int(&smallest_n);
            let mut u0 = new_list(vec![]);
            if self.is_singularics() == Some(true) {
                let Obj::Dict(d) = &y0 else {
                    unreachable!("a dict")
                };
                u0 = match py::get(&d.borrow(), p) {
                    // (what is appended below stays in `self.y0`)
                    Some(Obj::List(l)) => l,
                    v => not_ported(format!("the initial conditions {v:?}")),
                };
            } else if self.is_singularics() == Some(false)
                && py::test(">=", p, &num(0))
                && py::eq(&num(py::int(p)), p)
                && consider.len() == 1
            {
                let p = py::int(p);
                let y0 = py::items(&extend_y0(self, order + p));
                if y0.len() as i64 > p {
                    u0 = new_list(over_factorials(&y0)[p as usize..].to_vec());
                }
            }
            let result = |u0: List| {
                let seq = Sequence::new(&sol, Obj::List(u0)).obj();
                match lb {
                    true => Obj::tuple(vec![seq, p.clone(), smallest_n.clone()]),
                    false => Obj::tuple(vec![seq, p.clone()]),
                }
            };
            let mut next = true;
            if (u0.borrow().len() as i64) < order {
                let mut unknowns = Unknowns::new(letter as char);
                next = match unknowns.extend(&u0, order, &terms, degree2..degree, &n) {
                    Some(is_dict) => !is_dict,
                    None if at + 1 == consider.len() => true,
                    None => not_ported("solve (sympy.solvers) for parameters"),
                };
            }
            out.push(result(u0));
            if next {
                letter += 1;
            }
        }
        Obj::list(out)
    }

    /// `self._indicial()`: the roots of the indicial equation.
    pub fn indicial(&self) -> Vec<(Expr, i64)> {
        if !py::eq(&self.x0(), &num(0)) {
            return self.shift_x(&self.x0()).indicial();
        }
        let ann = self.annihilator();
        let list = ann.polys();
        let r = self.base();
        let x = self.x();
        let pole_degree = |p: &DMP| {
            let roots = roots_of(&r.to_sympy(p), &x, Some("Z"));
            let at_0 = roots.iter().find(|(k, _)| k.is_cls(C::Zero));
            at_0.map_or(0, |(_, n)| *n)
        };
        let degree = self.degree();
        let inf = 10 * (degree.max(1) + (ann.order() as i64).max(1));
        let b = list
            .iter()
            .enumerate()
            .map(|(j, q)| {
                let d = if q.is_zero() { inf } else { pole_degree(q) };
                d - j as i64
            })
            .min()
            .expect("a coefficient");
        let mut s = (*as_dmp(&r.zero())).clone();
        let mut y = (*as_dmp(&r.one())).clone();
        for (i, j) in list.iter().enumerate() {
            let i = i as i64;
            let coeffs = all_coeffs(j);
            let degree = coeffs.len() as i64 - 1;
            if (0..=degree).contains(&(i + b)) {
                s = s.add(&y.mul_ground(&coeffs[(degree - i - b) as usize]));
            }
            y = y.mul(&r.from_sympy(&ops::sub(&x, &Expr::integer(i))));
        }
        roots_of(&r.to_sympy(&s), &x, None)
    }

    /// `self.series(n, coefficient, order, _recur)`.
    pub fn series(&self, n: i64, coefficient: bool, order: bool, recur: Option<Obj>) -> Obj {
        let recurrence = recur.unwrap_or_else(|| self.to_sequence(true));
        let (recurrence, constantpower) = match Recurrence::of(&recurrence) {
            Ok(r) => (r.sequence, r.power),
            Err(all) => {
                let each = |i: Obj| self.series(6, false, true, Some(i));
                return Obj::list(all.into_iter().map(each).collect());
            }
        };
        let n = n - py::int(&constantpower);
        let l = recurrence.u0().borrow().len() as i64 - 1;
        let op = recurrence.recurrence();
        let k = op.order() as i64;
        let ring = op.parent().base();
        let seq = op.fractions(&ring);
        let last = &seq[k as usize];
        let sub: Vec<_> = seq[..k as usize]
            .iter()
            .map(|f| f.neg().div(last))
            .collect();
        let mut sol = recurrence.u0().borrow().clone();
        for i in l + 1 - k..n - k {
            let coeff = (0..k)
                .filter(|j| i + j >= 0)
                .fold(obj(&s::zero()), |sum, j| {
                    let c = obj(&dmf_subs(&sub[j as usize], &num(i)));
                    py::add(&sum, &py::mul(&c, &sol[(i + j) as usize]))
                });
            sol.push(coeff);
        }
        if coefficient {
            return Obj::list(sol);
        }
        let x = self.x();
        let mut ser = sol.iter().enumerate().fold(s::zero(), |sum, (i, j)| {
            let p = py::add(&num(i as i64), &constantpower);
            ops::add(&sum, &sym(&py::mul(&obj(&power(&x, &p)), j)))
        });
        if order {
            let p = power(&x, &num(n + py::int(&constantpower)));
            ser = ops::add(&ser, &crate::order::order(&p, std::slice::from_ref(&x)));
        }
        Obj::Expr(self.back(&ser))
    }

    /// `e.subs(x, x - x0)` if x0 is not 0.
    fn back(&self, e: &Expr) -> Expr {
        let x0 = self.x0();
        if py::eq(&x0, &num(0)) {
            return e.clone();
        }
        let x = self.x();
        e.subs(&x, &sym(&py::sub(&obj(&x), &x0)))
    }

    /// `self.to_hyper(as_list=True, _recur)`: tuples of one or two factors.
    pub fn to_hyper_list(&self, recur: Option<Obj>) -> Vec<Vec<Expr>> {
        let recurrence = recur.unwrap_or_else(|| self.to_sequence(true));
        match Recurrence::of(&recurrence) {
            Err(all) => (all.into_iter())
                .flat_map(|i| self.to_hyper_list(Some(i)))
                .collect(),
            Ok(r) => self.hyper_terms(&r, true),
        }
    }

    /// `self.to_hyper(as_list=False, _recur)`.
    pub fn to_hyper(&self, recur: Option<Obj>) -> Expr {
        let recurrence = recur.unwrap_or_else(|| self.to_sequence(true));
        match Recurrence::of(&recurrence) {
            Err(all) => {
                let mut all = all.into_iter().map(|i| self.to_hyper(Some(i)));
                let Some(first) = all.next() else {
                    raise(ErrorKind::IndexError, "list index out of range");
                };
                all.fold(first, |sum, e| ops::add(&sum, &e))
            }
            Ok(r) => {
                let terms = self.hyper_terms(&r, false);
                terms.into_iter().next().expect("the sum").remove(0)
            }
        }
    }

    /// The hypergeometric terms: a list of tuples, or their sum as the only
    /// item.
    fn hyper_terms(&self, rec: &Recurrence, as_list: bool) -> Vec<Vec<Expr>> {
        let constantpower = &rec.power;
        let u0_list = rec.sequence.u0();
        let u0 = |i: i64| sym(&u0_list.borrow()[i as usize]);
        let len = u0_list.borrow().len() as i64;
        let r = rec.sequence.recurrence();
        let base = r.parent().base();
        let n = rec.sequence.n();
        let x = self.x();
        let m = r.order() as i64;
        let list = r.polys();
        if m == 0 {
            // the series ends
            let nonzero = roots_of(&base.to_sympy(&list[0]), &n, Some("R"));
            let mut sol = s::zero();
            for (j, (i, _)) in nonzero.iter().enumerate() {
                if py::test("<", &obj(i), &num(0)) || !int_valued(i) {
                    continue;
                }
                let i = py::int(&obj(i));
                let c = if i < len {
                    u0(i)
                } else {
                    crate::symbol::symbol(&format!("C_{j}"))
                };
                sol = ops::add(&sol, &ops::mul(&c, &power(&x, &num(i))));
            }
            let sol = ops::mul(&sol, &power(&x, constantpower));
            return vec![vec![self.back(&sol)]];
        }
        let Some(smallest_n) = &rec.smallest_n else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        let smallest_n = py::int(smallest_n);
        if smallest_n + m > len {
            raise(
                ErrorKind::NotImplementedError,
                "Can't compute sufficient Initial Conditions",
            );
        }
        if list[1..list.len() - 1].iter().any(|i| !i.is_zero()) {
            raise(
                ErrorKind::NotHyperSeriesError,
                format!(
                    "Power series expansion of {} about {} is not hypergeometric",
                    self.str(),
                    py::sstr(&self.x0())
                ),
            );
        }
        let (a, b) = (&list[0], &list[list.len() - 1]);
        if a.is_zero() {
            not_ported("to_hyper for a recurrence without its first term");
        }
        let lead = |p: &DMP| {
            let c = domains::to_sympy(&p.dom, &p.lc());
            ops::mul(&c, &Expr::integer(m).powi(p.degree(0)))
        };
        let c = ops::div(&ops::neg(&lead(a)), &lead(b));
        let arg1 = roots_of(&base.to_sympy(a), &n, None);
        let arg2 = roots_of(&base.to_sympy(b), &n, None);
        // substitute m*n + i for n
        let parameters = |roots: &[(Expr, i64)], i: i64| {
            let mut out = Vec::new();
            for k in ordered(roots.iter().map(|(k, _)| k.clone()).collect()) {
                let times = roots.iter().find(|(r, _)| *r == k).expect("a root").1;
                let v = ops::div(&ops::sub(&Expr::integer(i), &k), &Expr::integer(m));
                out.extend(rsympy_num::limit::repeated(nsimplify(&v), times as usize));
            }
            out
        };
        let mut sol = s::zero();
        let mut terms = Vec::new();
        for i in 0..smallest_n + m {
            let u = u0(i);
            let shifted = || {
                let p = py::add(&num(i), constantpower);
                self.back(&ops::mul(&u, &power(&x, &p)))
            };
            let xi = power(&x, &num(i));
            // the recurrence does not hold yet
            if i < smallest_n {
                match as_list {
                    true => terms.push(vec![shifted()]),
                    false => sol = ops::add(&sol, &ops::mul(&u, &xi)),
                }
                continue;
            }
            if py::eq(&obj(&u), &num(0)) {
                continue;
            }
            let mut ap = parameters(&arg1, i);
            let mut bq = parameters(&arg2, i);
            match bq.iter().position(|b| py::eq(&obj(b), &num(1))) {
                Some(i) => {
                    bq.remove(i);
                }
                None => ap.push(s::one()),
            }
            let h = hyper(&ap, &bq, &ops::mul(&c, &power(&x, &num(m))));
            if as_list {
                terms.push(vec![shifted(), self.back(&h)]);
            } else {
                sol = ops::add(&sol, &ops::mul(&ops::mul(&u, &h), &xi));
            }
        }
        if as_list {
            return terms;
        }
        let sol = ops::mul(&sol, &power(&x, constantpower));
        vec![vec![self.back(&sol)]]
    }

    /// `self.to_meijerg()`.
    pub fn to_meijerg(&self) -> Expr {
        let mut sol = s::zero();
        for i in self.to_hyper_list(None) {
            let term = match &i[..] {
                [c] => c.clone(),
                [c, h] => ops::mul(c, &hyper_to_meijerg(h)),
                _ => continue,
            };
            sol = ops::add(&sol, &term);
        }
        sol
    }
}

/// `self.to_expr()`.
pub(super) fn to_expr(f: &Function) -> Expr {
    simplify(&hyperexpand(
        &f.to_hyper(None),
        false,
        Some("default"),
        None,
    ))
}

/// One solution that `to_sequence` found.
struct Recurrence {
    sequence: Sequence,
    /// `constantpower`.
    power: Obj,
    smallest_n: Option<Obj>,
}

impl Recurrence {
    /// The cases at the top of `series` and `to_hyper`; the list itself if
    /// it has more than one solution.
    fn of(o: &Obj) -> Result<Recurrence, Vec<Obj>> {
        let one = |t: &[Obj]| -> Option<Recurrence> {
            let sequence = |o: &Obj| {
                Sequence::of(o).unwrap_or_else(|| not_ported(format!("the recurrence {o:?}")))
            };
            match t {
                [s, n] => Some(Recurrence {
                    sequence: sequence(s),
                    power: num(0),
                    smallest_n: Some(n.clone()),
                }),
                [s, p, n] => Some(Recurrence {
                    sequence: sequence(s),
                    power: p.clone(),
                    smallest_n: Some(n.clone()),
                }),
                _ => None,
            }
        };
        if let Obj::Tuple(t) = o
            && let Some(r) = one(t)
        {
            return Ok(r);
        }
        let all = py::items(o);
        if let [Obj::Tuple(t)] = &all[..]
            && let Some(r) = one(t)
        {
            return Ok(r);
        }
        Err(all)
    }
}

fn obj(e: &Expr) -> Obj {
    Obj::Expr(e.clone())
}

/// `ordered(keys)` where some keys may be ints.
fn ordered_objs(keys: Vec<Obj>) -> Vec<Obj> {
    if keys.len() < 2 {
        return keys;
    }
    let sorted = ordered(keys.iter().map(sym).collect());
    let place = |e: &Expr| keys.iter().find(|k| sym(k) == *e).expect("a key").clone();
    sorted.iter().map(place).collect()
}

/// `p.all_coeffs()`.
pub(super) fn all_coeffs(p: &DMP) -> Vec<rsympy_poly::El> {
    p.all_terms().into_iter().map(|(_, c)| c).collect()
}

/// `smallest_n`, or one more than the largest integer root of the leading
/// coefficient.
fn max_root(sol: &RecurrenceOperator, n: &Expr, smallest_n: i64) -> Obj {
    let last = sol.polys().last().cloned().expect("a coefficient");
    let base = sol.parent().base();
    let roots = roots_of(&base.to_sympy(&last), n, Some("Z"));
    let mut most: Option<Obj> = None;
    for (r, _) in &roots {
        if most.as_ref().is_none_or(|m| py::test(">", &obj(r), m)) {
            most = Some(obj(r));
        }
    }
    match most.map(|m| py::add(&m, &num(1))) {
        Some(m) if !py::test(">", &num(smallest_n), &m) => m,
        _ => num(smallest_n),
    }
}

/// `nsimplify(e)`. (It is SymPy's simplify that is missing here: this has
/// the small fractions, which it leaves alone or finds in a Float.)
pub(super) fn nsimplify(e: &Expr) -> Expr {
    let small = |q: &rsympy_num::Rational| {
        let within = |i: &rsympy_num::Int, n: i64| i.as_i64().is_some_and(|i| i.abs() <= n);
        within(q.numer(), 100) && within(q.denom(), 100)
    };
    match e.as_rational() {
        Some(q) if small(&q) => return e.clone(),
        _ => {}
    }
    if e.is_Float() {
        for q in 1..=20 {
            let p = crate::rounding::py_float(&ops::mul(e, &Expr::integer(q))).round();
            if p.abs() <= 60.0 {
                let v = Expr::rational(p as i64, q);
                if crate::evalf::evalf(&v, 15) == *e {
                    return v;
                }
            }
        }
    }
    not_ported("nsimplify")
}

/// `e.simplify()`, for what has nothing to simplify.
fn simplify(e: &Expr) -> Expr {
    crate::simplify::simplify(e)
}

/// `_hyper_to_meijerg(func)`.
fn hyper_to_meijerg(func: &Expr) -> Expr {
    let args = |i: usize| func.arg(i).args().to_vec();
    let (ap, bq) = (args(0), args(1));
    let ends =
        |i: &Expr| py::test("<=", &obj(i), &num(0)) && py::eq(&num(py::int(&obj(i))), &obj(i));
    if ap.iter().any(ends) {
        return hyperexpand(func, false, Some("default"), None);
    }
    let flip = |v: &[Expr]| -> Vec<Expr> { v.iter().map(|i| ops::sub(&s::one(), i)).collect() };
    let gamma = |i: &Expr| crate::functions::gamma::gamma(i);
    let mut k = s::one();
    for i in &bq {
        k = ops::mul(&k, &gamma(i));
    }
    for i in &ap {
        k = ops::div(&k, &gamma(i));
    }
    let z = ops::neg(func.arg(2));
    let g = meijerg(&flip(&ap), &[], &[s::zero()], &flip(&bq), &z);
    ops::mul(&k, &g)
}
