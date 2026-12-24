//! `combinatorics.coset_table`: coset enumeration.
//!
//! Column `2*k` of a table is for generator `k`, column `2*k + 1` for its
//! inverse ([`super::free::letter`]).

use std::rc::Rc;

use crate::error::{ErrorKind, raise};

use super::free::{self, Free, FreeGroup, W};

pub type Rows = Vec<Vec<Option<usize>>>;

/// A `CosetTable`.
#[derive(Clone)]
pub struct CosetTable {
    /// The free group of `fp_group`, and its relators.
    pub free: Free,
    pub relators: Rc<Vec<W>>,
    pub subgroup: Vec<W>,
    pub limit: usize,
    pub p: Vec<usize>,
    pub table: Rows,
    /// The place and column of each deduction.
    pub deduction_stack: Vec<(usize, usize)>,
    /// The free group on a symbol for each generator of the subgroup.
    pub grp: Free,
    /// `_grp.generators`.
    pub grp_gens: Vec<W>,
    pub words: Vec<Vec<Option<W>>>,
    pub p_p: Vec<(usize, W)>,
}

/// `coset_table_max_limit`.
pub const MAX_LIMIT: usize = 4_096_000;
thread_local! {
    static MAX_STACK: std::cell::Cell<usize> = const { std::cell::Cell::new(100) };
}

/// `CosetTable.max_stack_size`.
pub fn max_stack() -> usize {
    MAX_STACK.get()
}

pub fn set_max_stack(n: usize) {
    MAX_STACK.set(n);
}

/// The ValueError of a table that grew too long.
pub struct Full(usize);

impl Full {
    pub fn raise(&self) -> ! {
        raise(
            ErrorKind::ValueError,
            format!(
                "the coset enumeration has defined more than {} cosets. Try with a greater value \
                 max number of cosets ",
                self.0
            ),
        )
    }
}

fn none_error() -> ! {
    raise(ErrorKind::TypeError, "a coset is None")
}

impl CosetTable {
    pub fn new(
        free: &Free,
        relators: &Rc<Vec<W>>,
        subgroup: &[W],
        max_cosets: Option<usize>,
    ) -> CosetTable {
        let names: Vec<String> = (0..subgroup.len()).map(|i| format!("a_{i}")).collect();
        let width = 2 * free.rank();
        let grp = FreeGroup::named(&names);
        CosetTable {
            free: free.clone(),
            relators: relators.clone(),
            subgroup: subgroup.to_vec(),
            limit: max_cosets.filter(|&n| n != 0).unwrap_or(MAX_LIMIT),
            p: vec![0],
            table: vec![vec![None; width]],
            deduction_stack: vec![],
            grp_gens: super::fp::generators(&grp),
            grp,
            words: vec![vec![None; width]],
            p_p: vec![],
        }
    }

    pub fn width(&self) -> usize {
        2 * self.free.rank()
    }

    /// `copy()`.
    pub fn copy(&self) -> CosetTable {
        CosetTable {
            table: self.table.clone(),
            p: self.p.clone(),
            deduction_stack: self.deduction_stack.clone(),
            ..CosetTable::new(&self.free, &self.relators, &self.subgroup, None)
        }
    }

    pub fn omega(&self) -> Vec<usize> {
        (0..self.p.len()).filter(|&i| self.p[i] == i).collect()
    }

    pub fn n(&self) -> usize {
        if self.table.is_empty() {
            return 0;
        }
        match (0..self.p.len()).rev().find(|&i| self.p[i] == i) {
            Some(i) => i + 1,
            None => raise(ErrorKind::ValueError, "max() iterable argument is empty"),
        }
    }

    pub fn is_complete(&self) -> bool {
        (0..self.p.len()).all(|i| self.p[i] != i || self.table[i].iter().all(Option::is_some))
    }

    fn p_p(&self, k: usize) -> W {
        match self.p_p.iter().find(|p| p.0 == k) {
            Some(p) => p.1.clone(),
            None => raise(ErrorKind::KeyError, k.to_string()),
        }
    }

    fn set_p_p(&mut self, k: usize, w: W) {
        match self.p_p.iter_mut().find(|p| p.0 == k) {
            Some(p) => p.1 = w,
            None => self.p_p.push((k, w)),
        }
    }

    fn word(&self, k: usize, c: usize) -> W {
        self.words[k][c].clone().unwrap_or_else(|| {
            raise(
                ErrorKind::TypeError,
                "only FreeGroup elements of same FreeGroup can be multiplied",
            )
        })
    }

    pub fn define(&mut self, alpha: usize, x: usize, modified: bool) -> Result<(), Full> {
        let beta = self.table.len();
        if beta >= self.limit {
            return Err(Full(self.limit));
        }
        let width = self.width();
        self.table.push(vec![None; width]);
        self.words.push(vec![None; width]);
        self.p.push(beta);
        self.table[alpha][x] = Some(beta);
        self.table[beta][x ^ 1] = Some(alpha);
        if modified {
            self.words[alpha][x] = Some(free::identity());
            self.words[beta][x ^ 1] = Some(free::identity());
            self.set_p_p(beta, free::identity());
        }
        Ok(())
    }

    pub fn define_c(&mut self, alpha: usize, x: usize) -> Result<(), Full> {
        let beta = self.table.len();
        if beta >= self.limit {
            return Err(Full(self.limit));
        }
        self.table.push(vec![None; self.width()]);
        self.p.push(beta);
        self.table[alpha][x] = Some(beta);
        self.table[beta][x ^ 1] = Some(alpha);
        self.deduction_stack.push((alpha, x));
        Ok(())
    }

    /// `scan_c` and `scan_and_fill_c`.
    pub fn scan_c(&mut self, alpha: usize, word: &[usize], fill: bool) -> Result<(), Full> {
        let (mut f, mut b) = (alpha, alpha);
        let (mut i, mut j) = (0i64, word.len() as i64 - 1);
        loop {
            while i <= j {
                let Some(next) = self.table[f][word[i as usize]] else {
                    break;
                };
                f = next;
                i += 1;
            }
            if i > j {
                if f != b {
                    self.coincidence_c(f, b);
                }
                return Ok(());
            }
            while j >= i {
                let Some(next) = self.table[b][word[j as usize] ^ 1] else {
                    break;
                };
                b = next;
                j -= 1;
            }
            if j < i {
                self.coincidence_c(f, b);
            } else if j == i {
                let x = word[i as usize];
                self.table[f][x] = Some(b);
                self.table[b][x ^ 1] = Some(f);
                self.deduction_stack.push((f, x));
            } else if fill {
                self.define_c(f, word[i as usize])?;
            }
            if !fill {
                return Ok(());
            }
        }
    }

    pub fn coincidence_c(&mut self, alpha: usize, beta: usize) {
        let mut q = Vec::new();
        self.merge(alpha, beta, &mut q, None);
        let mut k = 0;
        while k < q.len() {
            let gamma = q[k];
            k += 1;
            for x in 0..self.width() {
                let Some(delta) = self.table[gamma][x] else {
                    continue;
                };
                self.table[delta][x ^ 1] = None;
                self.deduction_stack.push((delta, x ^ 1));
                self.join(gamma, delta, x, &mut q);
            }
        }
    }

    /// Moves the entry `gamma^x = delta` to the cosets these are now.
    fn join(&mut self, gamma: usize, delta: usize, x: usize, q: &mut Vec<usize>) {
        let mu = self.rep(gamma, false);
        let nu = self.rep(delta, false);
        if let Some(t) = self.table[mu][x] {
            self.merge(nu, t, q, None);
        } else if let Some(t) = self.table[nu][x ^ 1] {
            self.merge(mu, t, q, None);
        } else {
            self.table[mu][x] = Some(nu);
            self.table[nu][x ^ 1] = Some(mu);
        }
    }

    /// `scan(alpha, word, y, fill, modified)`: with a `y`, the modified one.
    pub fn scan(
        &mut self,
        alpha: usize,
        word: &[usize],
        y: Option<&W>,
        fill: bool,
    ) -> Result<(), Full> {
        let (mut f, mut b) = (alpha, alpha);
        let (mut i, mut j) = (0i64, word.len() as i64 - 1);
        let mut f_p = free::identity();
        let mut b_p = y.cloned();
        loop {
            while i <= j {
                let x = word[i as usize];
                let Some(next) = self.table[f][x] else {
                    break;
                };
                if y.is_some() {
                    f_p = free::mul(&f_p, &self.word(f, x));
                }
                f = next;
                i += 1;
            }
            if i > j {
                if f != b {
                    match y {
                        Some(y) => {
                            let w = free::mul(&free::inv(&f_p), y);
                            self.modified_coincidence(f, b, &w);
                        }
                        None => self.coincidence(f, b),
                    }
                }
                return Ok(());
            }
            while j >= i {
                let x = word[j as usize] ^ 1;
                let Some(next) = self.table[b][x] else {
                    break;
                };
                if let Some(w) = &b_p {
                    b_p = Some(free::mul(w, &self.word(b, x)));
                }
                b = next;
                j -= 1;
            }
            if j < i {
                match &b_p {
                    Some(b_p) => {
                        let w = free::mul(&free::inv(&f_p), b_p);
                        self.modified_coincidence(f, b, &w);
                    }
                    None => self.coincidence(f, b),
                }
            } else if j == i {
                let x = word[i as usize];
                self.table[f][x] = Some(b);
                self.table[b][x ^ 1] = Some(f);
                if let Some(b_p) = &b_p {
                    self.words[f][x] = Some(free::mul(&free::inv(&f_p), b_p));
                    self.words[b][x ^ 1] = Some(free::mul(&free::inv(b_p), &f_p));
                }
                return Ok(());
            } else if fill {
                self.define(f, word[i as usize], y.is_some())?;
            }
            if !fill {
                return Ok(());
            }
        }
    }

    pub fn scan_check(&mut self, alpha: usize, word: &[usize]) -> bool {
        let (mut f, mut b) = (alpha, alpha);
        let (mut i, mut j) = (0i64, word.len() as i64 - 1);
        while i <= j {
            let Some(next) = self.table[f][word[i as usize]] else {
                break;
            };
            f = next;
            i += 1;
        }
        if i > j {
            return f == b;
        }
        while j >= i {
            let Some(next) = self.table[b][word[j as usize] ^ 1] else {
                break;
            };
            b = next;
            j -= 1;
        }
        if j < i {
            return false;
        }
        if j == i {
            let x = word[i as usize];
            self.table[f][x] = Some(b);
            self.table[b][x ^ 1] = Some(f);
        }
        true
    }

    /// `merge(k, lamda, q, w, modified)`: with a `w`, the modified one.
    pub fn merge(&mut self, k: usize, lamda: usize, q: &mut Vec<usize>, w: Option<&W>) {
        let phi = self.rep(k, w.is_some());
        let psi = self.rep(lamda, w.is_some());
        if phi == psi {
            return;
        }
        let (mu, v) = (phi.min(psi), phi.max(psi));
        self.p[v] = mu;
        if let Some(w) = w {
            let new = if v == phi {
                free::product(&[&free::inv(&self.p_p(k)), w, &self.p_p(lamda)])
            } else {
                free::product(&[&free::inv(&self.p_p(lamda)), &free::inv(w), &self.p_p(k)])
            };
            self.set_p_p(v, new);
        }
        q.push(v);
    }

    pub fn rep(&mut self, k: usize, modified: bool) -> usize {
        let mut lamda = k;
        let mut rho = self.p[lamda];
        let mut s = if modified { self.p.clone() } else { vec![] };
        while rho != lamda {
            if modified {
                s[rho] = lamda;
            }
            lamda = rho;
            rho = self.p[lamda];
        }
        if modified {
            rho = s[lamda];
            while rho != k {
                let mu = rho;
                rho = s[mu];
                self.p[rho] = lamda;
                let w = free::mul(&self.p_p(rho), &self.p_p(mu));
                self.set_p_p(rho, w);
            }
        } else {
            let mut mu = k;
            rho = self.p[mu];
            while rho != lamda {
                self.p[mu] = lamda;
                mu = rho;
                rho = self.p[mu];
            }
        }
        lamda
    }

    pub fn coincidence(&mut self, alpha: usize, beta: usize) {
        let mut q = Vec::new();
        self.merge(alpha, beta, &mut q, None);
        let mut k = 0;
        while k < q.len() {
            let gamma = q[k];
            k += 1;
            for x in 0..self.width() {
                let Some(delta) = self.table[gamma][x] else {
                    continue;
                };
                self.table[delta][x ^ 1] = None;
                self.join(gamma, delta, x, &mut q);
            }
        }
    }

    pub fn modified_coincidence(&mut self, alpha: usize, beta: usize, w: &W) {
        let mut q = Vec::new();
        self.merge(alpha, beta, &mut q, Some(w));
        let mut k = 0;
        while k < q.len() {
            let gamma = q[k];
            k += 1;
            for x in 0..self.width() {
                let Some(delta) = self.table[gamma][x] else {
                    continue;
                };
                self.table[delta][x ^ 1] = None;
                let mu = self.rep(gamma, true);
                let nu = self.rep(delta, true);
                let inv = |w: &W| free::inv(w);
                if let Some(t) = self.table[mu][x] {
                    let v = free::product(&[
                        &inv(&self.p_p(delta)),
                        &inv(&self.word(gamma, x)),
                        &self.p_p(gamma),
                        &self.word(mu, x),
                    ]);
                    self.merge(nu, t, &mut q, Some(&v));
                } else if let Some(t) = self.table[nu][x ^ 1] {
                    let v = free::product(&[
                        &inv(&self.p_p(gamma)),
                        &self.word(gamma, x),
                        &self.p_p(delta),
                        &self.word(mu, x ^ 1),
                    ]);
                    self.merge(mu, t, &mut q, Some(&v));
                } else {
                    self.table[mu][x] = Some(nu);
                    self.table[nu][x ^ 1] = Some(mu);
                    let v = free::product(&[
                        &inv(&self.p_p(gamma)),
                        &self.word(gamma, x),
                        &self.p_p(delta),
                    ]);
                    self.words[nu][x ^ 1] = Some(inv(&v));
                    self.words[mu][x] = Some(v);
                }
            }
        }
    }

    pub fn look_ahead(&mut self) {
        let relators: Vec<Vec<usize>> = self.relators.iter().map(|w| w.letters()).collect();
        for beta in self.omega() {
            for w in &relators {
                // (it defines nothing)
                let _ = self.scan(beta, w, None, false);
                if self.p[beta] < beta {
                    break;
                }
            }
        }
    }

    pub fn process_deductions(&mut self, r_x: &[Vec<usize>], r_x_inv: &[Vec<usize>]) {
        while !self.deduction_stack.is_empty() {
            if self.deduction_stack.len() >= max_stack() {
                self.look_ahead();
                self.deduction_stack.clear();
                continue;
            }
            let (alpha, x) = self.deduction_stack.pop().expect("not empty");
            if self.p[alpha] == alpha {
                for w in r_x {
                    let _ = self.scan_c(alpha, w, false);
                    if self.p[alpha] < alpha {
                        break;
                    }
                }
            }
            if let Some(beta) = self.table[alpha][x]
                && self.p[beta] == beta
            {
                for w in r_x_inv {
                    let _ = self.scan_c(beta, w, false);
                    if self.p[beta] < beta {
                        break;
                    }
                }
            }
        }
    }

    pub fn process_deductions_check(&mut self, r_x: &[Vec<usize>], r_x_inv: &[Vec<usize>]) -> bool {
        while let Some((alpha, x)) = self.deduction_stack.pop() {
            if !r_x.iter().all(|w| self.scan_check(alpha, w)) {
                return false;
            }
            if let Some(beta) = self.table[alpha][x]
                && !r_x_inv.iter().all(|w| self.scan_check(beta, w))
            {
                return false;
            }
        }
        true
    }

    pub fn switch(&mut self, beta: usize, gamma: usize) {
        for x in 0..self.width() {
            let z = self.table[gamma][x];
            self.table[gamma][x] = self.table[beta][x];
            self.table[beta][x] = z;
            for alpha in 0..self.p.len() {
                if self.p[alpha] == alpha {
                    let t = &mut self.table[alpha][x];
                    if *t == Some(beta) {
                        *t = Some(gamma);
                    } else if *t == Some(gamma) {
                        *t = Some(beta);
                    }
                }
            }
        }
    }

    pub fn standardize(&mut self) {
        let mut gamma = 1;
        for alpha in 0..self.n() {
            for x in 0..self.width() {
                let beta = self.table[alpha][x].unwrap_or_else(|| none_error());
                if beta >= gamma {
                    if beta > gamma {
                        self.switch(gamma, beta);
                    }
                    gamma += 1;
                    if gamma == self.n() {
                        return;
                    }
                }
            }
        }
    }

    pub fn compress(&mut self) {
        let gone: Vec<usize> = (0..self.p.len()).filter(|&i| self.p[i] != i).collect();
        let mut len = 0;
        for (gamma, alpha) in self.omega().into_iter().enumerate() {
            len = gamma + 1;
            if gamma != alpha {
                let row = self.table[alpha].clone();
                if row.contains(&None) {
                    none_error();
                }
                self.table[gamma] = row;
            }
        }
        self.p = (0..len).collect();
        self.table.truncate(len);
        for t in self.table.iter_mut().flatten() {
            let k = t.unwrap_or_else(|| none_error());
            *t = Some(k - gone.partition_point(|&g| g < k));
        }
    }

    /// `conjugates(R)`, by the first letter.
    pub fn conjugates(&self, r: &[W]) -> Vec<Vec<W>> {
        let all = free::distinct(r.iter().flat_map(|w| {
            let mut v = w.cyclic_conjugates();
            v.extend(free::inv(w).cyclic_conjugates());
            v
        }));
        let mut out = vec![vec![]; self.width()];
        for w in all {
            out[w.letters()[0]].push(w);
        }
        out
    }

    /// `coset_representative(coset)`; `None` if no entry leads back.
    pub fn coset_representative(&self, coset: usize) -> Option<W> {
        let mut tail = Vec::new();
        let mut coset = coset;
        while coset != 0 {
            let mut next = None;
            for x in 0..self.width() {
                let gamma = self.table[coset][x].unwrap_or_else(|| none_error());
                if gamma < coset {
                    next = Some((gamma, x));
                    break;
                }
            }
            let (gamma, x) = next?;
            tail.push(free::letter(x ^ 1));
            coset = gamma;
        }
        let mut w = free::identity();
        for x in tail.iter().rev() {
            w = free::mul(&w, x);
        }
        Some(w)
    }
}

fn columns(v: &[W]) -> Vec<Vec<usize>> {
    v.iter().map(|w| w.letters()).collect()
}

/// What an enumeration is asked for.
#[derive(Default)]
pub struct Options<'a> {
    pub max_cosets: Option<usize>,
    pub draft: Option<&'a CosetTable>,
    /// Return the table that is full instead of raising the ValueError.
    pub incomplete: bool,
    pub modified: bool,
}

/// `coset_enumeration_r(fp_grp, Y, ...)`.
pub fn enumerate_r(free: &Free, relators: &Rc<Vec<W>>, y: &[W], o: &Options) -> CosetTable {
    let mut c = CosetTable::new(free, relators, y, o.max_cosets);
    if let Some(d) = o.draft {
        c.table = d.table.clone();
        c.p = d.p.clone();
    }
    let r = columns(relators);
    for (i, w) in y.iter().enumerate() {
        let by = o.modified.then(|| c.grp_gens[i].clone());
        if let Err(e) = c.scan(0, &w.letters(), by.as_ref(), true) {
            e.raise();
        }
    }
    let mut alpha = 0;
    while alpha < c.n() {
        if c.p[alpha] == alpha
            && let Err(e) = fill_row(&mut c, alpha, &r, o.modified)
        {
            if o.incomplete {
                return c;
            }
            e.raise();
        }
        alpha += 1;
    }
    c
}

fn fill_row(
    c: &mut CosetTable,
    alpha: usize,
    r: &[Vec<usize>],
    modified: bool,
) -> Result<(), Full> {
    for w in r {
        let by = modified.then(free::identity);
        c.scan(alpha, w, by.as_ref(), true)?;
        if c.p[alpha] < alpha {
            break;
        }
    }
    if c.p[alpha] == alpha {
        for x in 0..c.width() {
            if c.table[alpha][x].is_none() {
                c.define(alpha, x, modified)?;
            }
        }
    }
    Ok(())
}

/// `coset_enumeration_c(fp_grp, Y, ...)`.
pub fn enumerate_c(free: &Free, relators: &Rc<Vec<W>>, y: &[W], o: &Options) -> CosetTable {
    let mut c = CosetTable::new(free, relators, y, o.max_cosets);
    if let Some(d) = o.draft {
        c.table = d.table.clone();
        c.p = d.p.clone();
        c.deduction_stack = d.deduction_stack.clone();
        for (alpha, row) in c.table.iter().enumerate() {
            for x in (0..row.len()).step_by(2) {
                if row[x].is_some() {
                    c.deduction_stack.push((alpha, x));
                }
            }
        }
    }
    let reduced: Vec<W> = relators
        .iter()
        .map(free::identity_cyclic_reduction)
        .collect();
    let r: Vec<Vec<Vec<usize>>> = c.conjugates(&reduced).iter().map(|v| columns(v)).collect();
    for w in y {
        if let Err(e) = c.scan_c(0, &w.letters(), true) {
            e.raise();
        }
    }
    for x in 0..c.width() {
        c.process_deductions(&r[x], &r[x ^ 1]);
    }
    let mut alpha = 0;
    while alpha < c.table.len() {
        if c.p[alpha] == alpha {
            for x in 0..c.width() {
                if c.p[alpha] != alpha {
                    break;
                }
                if c.table[alpha][x].is_none() {
                    if let Err(e) = c.define_c(alpha, x) {
                        if o.incomplete {
                            return c;
                        }
                        e.raise();
                    }
                    c.process_deductions(&r[x], &r[x ^ 1]);
                }
            }
        }
        alpha += 1;
    }
    c
}

// ---------------------------------------------------------------------------
// subgroups of small index (`fp_groups`)

struct Search {
    found: Vec<CosetTable>,
    short: Vec<Vec<Vec<usize>>>,
    long: Vec<Vec<usize>>,
    n: usize,
    y: Vec<Vec<usize>>,
}

/// `low_index_subgroups(G, N, Y)`.
pub fn low_index_subgroups(
    free: &Free,
    relators: &Rc<Vec<W>>,
    n: usize,
    y: &[W],
) -> Vec<CosetTable> {
    let mut c = CosetTable::new(free, relators, &[], None);
    let all = free::distinct(relators.iter().cloned());
    let (long, short): (Vec<W>, Vec<W>) = all.into_iter().partition(|w| w.len() > 5);
    let short = free::distinct(short.iter().map(free::identity_cyclic_reduction));
    let mut s = Search {
        found: vec![],
        short: c.conjugates(&short).iter().map(|v| columns(v)).collect(),
        long: columns(&long),
        n,
        y: columns(y),
    };
    s.descend(&mut c);
    s.found
}

impl Search {
    /// `descendant_subgroups`.
    fn descend(&mut self, c: &mut CosetTable) {
        if c.is_complete() {
            let omega = c.omega();
            for w in &self.long {
                if !omega.iter().all(|&a| c.scan_check(a, w)) {
                    return;
                }
            }
            self.found.push(c.clone());
            return;
        }
        let free = (c.table.iter().enumerate())
            .find_map(|(a, row)| row.iter().position(Option::is_none).map(|x| (a, x)));
        let Some((alpha, x)) = free else {
            raise(
                ErrorKind::UnboundLocalError,
                "cannot access local variable 'undefined_gen'",
            );
        };
        let n = c.n();
        let mut reach = c.omega();
        reach.push(n);
        for beta in reach {
            if beta < self.n && (beta == n || c.table[beta][x ^ 1].is_none()) {
                self.try_descendant(c, alpha, x, beta);
            }
        }
    }

    fn try_descendant(&mut self, c: &CosetTable, alpha: usize, x: usize, beta: usize) {
        let mut d = c.copy();
        if beta == d.n() && beta < self.n {
            d.table.push(vec![None; d.width()]);
            d.p.push(beta);
        }
        d.table[alpha][x] = Some(beta);
        d.table[beta][x ^ 1] = Some(alpha);
        d.deduction_stack.push((alpha, x));
        if !d.process_deductions_check(&self.short[x], &self.short[x ^ 1]) {
            return;
        }
        if !self.y.iter().all(|w| d.scan_check(0, w)) {
            return;
        }
        if first_in_class(&d, &self.y) {
            self.descend(&mut d);
        }
    }
}

/// `first_in_class(C, Y)`; the words of `Y` are single letters there.
pub fn first_in_class(c: &CosetTable, y: &[Vec<usize>]) -> bool {
    let n = c.n();
    let mut lamda: i64 = -1;
    let mut nu: Vec<Option<usize>> = vec![None; n];
    let mut mu: Vec<Option<usize>> = vec![None; n];
    'alpha: for alpha in 1..n {
        for beta in 0..=lamda {
            if let Some(m) = mu[beta as usize] {
                nu[m] = None;
            }
        }
        for w in y {
            let &[x] = &w[..] else {
                raise(ErrorKind::KeyError, "a word that is no generator");
            };
            if c.table[alpha][x] != Some(alpha) {
                continue 'alpha;
            }
        }
        mu[0] = Some(alpha);
        nu[alpha] = Some(0);
        lamda = 0;
        for beta in 0..n {
            for x in 0..c.width() {
                let gamma = c.table[beta][x];
                let m = mu[beta].unwrap_or_else(|| none_error());
                let (Some(gamma), Some(delta)) = (gamma, c.table[m][x]) else {
                    continue 'alpha;
                };
                let place = *nu[delta].get_or_insert_with(|| {
                    lamda += 1;
                    mu[lamda as usize] = Some(delta);
                    lamda as usize
                });
                if place < gamma {
                    return false;
                }
                if place > gamma {
                    continue 'alpha;
                }
            }
        }
    }
    true
}
