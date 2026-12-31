//! The groups with names: `named_groups`, `group_constructs`, `generators`,
//! `galois` and `group_numbers`.

use rsympy_num::HashSet;
use std::collections::BTreeMap;
use std::rc::Rc;

use rsympy_num::Int;

use super::group::{Group, P};
use super::perm::{self as pm, Af};
use crate::error::{ErrorKind, raise};

fn value_error(m: impl Into<String>) -> ! {
    raise(ErrorKind::ValueError, m)
}

fn group(gens: Vec<Af>) -> Group {
    Group::new(gens.into_iter().map(Rc::new).collect())
}

fn assignment_index_error() -> ! {
    raise(ErrorKind::IndexError, "list index out of range")
}

/// `[1, 2, ..., n - 1, 0]`.
fn turn(n: usize) -> Af {
    rsympy_num::limit::room_of::<usize>(n);
    let mut a: Af = (1..n).collect();
    a.push(0);
    a
}

/// `set_alternating_group_properties(G, n, degree)`.
pub fn alternating_properties(g: &Group, n: usize) {
    g.is_abelian.set(Some(n < 4));
    g.is_nilpotent.set(Some(n < 4));
    g.is_solvable.set(Some(n < 5));
    g.is_transitive.set(Some(true));
    g.is_dihedral.set(Some(false));
}

/// `set_symmetric_group_properties(G, n, degree)`.
pub fn symmetric_properties(g: &Group, n: usize) {
    g.is_abelian.set(Some(n < 3));
    g.is_nilpotent.set(Some(n < 3));
    g.is_solvable.set(Some(n < 5));
    g.is_transitive.set(Some(true));
    g.is_dihedral.set(Some(n == 2 || n == 3));
}

pub fn alternating_group(n: usize) -> Group {
    rsympy_num::limit::room_of::<usize>(n);
    if n == 1 || n == 2 {
        return group(vec![vec![0]]);
    }
    if n == 0 {
        assignment_index_error();
    }
    let mut a = pm::identity(n);
    a[..3].rotate_left(1);
    let second = if n % 2 == 1 {
        turn(n)
    } else {
        let mut b = vec![0];
        b.extend(2..n);
        b.push(1);
        b
    };
    let mut gens = vec![Rc::new(a), Rc::new(second)];
    if gens[0] == gens[1] {
        gens.pop();
    }
    let g = Group::with(gens, false, None);
    alternating_properties(&g, n);
    g.is_alt.set(Some(true));
    g
}

pub fn cyclic_group(n: usize) -> Group {
    let g = group(vec![turn(n)]);
    g.is_abelian.set(Some(true));
    g.is_nilpotent.set(Some(true));
    g.is_solvable.set(Some(true));
    g.is_transitive.set(Some(true));
    g.set_order(Int::from(n as i64));
    g.is_dihedral.set(Some(n == 2));
    g
}

pub fn dihedral_group(n: usize) -> Group {
    if n == 1 {
        return group(vec![vec![1, 0]]);
    }
    if n == 2 {
        return group(vec![vec![1, 0, 3, 2], vec![2, 3, 0, 1], vec![3, 2, 1, 0]]);
    }
    let g = group(vec![turn(n), (0..n).rev().collect()]);
    g.is_nilpotent.set(Some(n & n.wrapping_sub(1) == 0));
    g.is_dihedral.set(Some(true));
    g.is_abelian.set(Some(false));
    g.is_solvable.set(Some(true));
    g.is_transitive.set(Some(true));
    g.set_order(Int::from(2 * n as i64));
    g
}

pub fn symmetric_group(n: usize) -> Group {
    rsympy_num::limit::room_of::<usize>(n);
    let g = match n {
        0 => assignment_index_error(),
        1 => group(vec![vec![0]]),
        2 => group(vec![vec![1, 0]]),
        _ => {
            let mut b = pm::identity(n);
            b.swap(0, 1);
            group(vec![turn(n), b])
        }
    };
    symmetric_properties(&g, n);
    g.is_sym.set(Some(true));
    g
}

/// `DirectProduct(*groups)`.
pub fn direct_product(groups: &[Group]) -> Group {
    let total: usize = groups.iter().map(|g| g.degree).sum();
    let mut gens: Vec<P> = Vec::new();
    let mut seen = HashSet::default();
    let mut at = 0;
    for g in groups {
        for x in &g.gens {
            let mut a = pm::identity(total);
            for (i, &y) in x.iter().enumerate() {
                a[at + i] = at + y;
            }
            let a = Rc::new(a);
            if seen.insert(a.clone()) {
                gens.push(a);
            }
        }
        at += g.degree;
    }
    Group::with(gens, false, None)
}

pub fn abelian_group(orders: &[usize]) -> Group {
    let groups: Vec<Group> = orders.iter().map(|&n| cyclic_group(n)).collect();
    let g = direct_product(&groups);
    g.is_abelian.set(Some(true));
    let order = (orders.iter()).fold(Int::ONE, |o, &n| &o * &Int::from(n as i64));
    g.set_order(order);
    g
}

// ---------------------------------------------------------------------------
// combinatorics.generators

/// The permutations of `0..n` in lexicographic order.
pub fn symmetric(n: usize) -> Vec<Af> {
    let mut out = vec![pm::identity(n)];
    if n > 0 {
        while let Some(next) = pm::next_lex(&out[out.len() - 1]) {
            out.push(next);
        }
    }
    out
}

pub fn cyclic(n: usize) -> Vec<Af> {
    (0..n)
        .map(|k| (0..n).map(|i| (i + k) % n).collect())
        .collect()
}

pub fn alternating(n: usize) -> Vec<Af> {
    let mut v = symmetric(n);
    v.retain(|a| pm::parity(a) == 0);
    v
}

pub fn dihedral(n: usize) -> Vec<Af> {
    match n {
        1 => vec![vec![0, 1], vec![1, 0]],
        2 => vec![
            vec![0, 1, 2, 3],
            vec![1, 0, 3, 2],
            vec![2, 3, 0, 1],
            vec![3, 2, 1, 0],
        ],
        _ => (cyclic(n).into_iter())
            .flat_map(|g| {
                let back = g.iter().rev().copied().collect();
                [g, back]
            })
            .collect(),
    }
}

/// The product of these cycles in the points `0..size`.
fn cycles(size: usize, c: &[&[usize]]) -> Af {
    let c: Vec<Vec<usize>> = c.iter().map(|c| c.to_vec()).collect();
    pm::from_cycles(&c, Some(size))
}

pub fn rubik_cube_generators() -> Vec<Af> {
    type Move = [[usize; 4]; 5];
    static MOVES: [Move; 6] = [
        [
            [1, 3, 8, 6],
            [2, 5, 7, 4],
            [9, 33, 25, 17],
            [10, 34, 26, 18],
            [11, 35, 27, 19],
        ],
        [
            [9, 11, 16, 14],
            [10, 13, 15, 12],
            [1, 17, 41, 40],
            [4, 20, 44, 37],
            [6, 22, 46, 35],
        ],
        [
            [17, 19, 24, 22],
            [18, 21, 23, 20],
            [6, 25, 43, 16],
            [7, 28, 42, 13],
            [8, 30, 41, 11],
        ],
        [
            [25, 27, 32, 30],
            [26, 29, 31, 28],
            [3, 38, 43, 19],
            [5, 36, 45, 21],
            [8, 33, 48, 24],
        ],
        [
            [33, 35, 40, 38],
            [34, 37, 39, 36],
            [3, 9, 46, 32],
            [2, 12, 47, 29],
            [1, 14, 48, 27],
        ],
        [
            [41, 43, 48, 46],
            [42, 45, 47, 44],
            [14, 22, 30, 38],
            [15, 23, 31, 39],
            [16, 24, 32, 40],
        ],
    ];
    (MOVES.iter())
        .map(|m| {
            let c: Vec<Vec<usize>> = (m.iter())
                .map(|c| c.iter().map(|i| i - 1).collect())
                .collect();
            pm::from_cycles(&c, Some(48))
        })
        .collect()
}

/// The faces of an `n`-cube, each by its rows.
struct Cube {
    n: usize,
    /// U, F, R, B, L, D.
    faces: [Vec<usize>; 6],
}

const U: usize = 0;
const F: usize = 1;
const R: usize = 2;
const B: usize = 3;
const L: usize = 4;
const D: usize = 5;

impl Cube {
    fn col(&self, f: usize, c: usize) -> Vec<usize> {
        (0..self.n).map(|r| self.faces[f][r * self.n + c]).collect()
    }

    fn row(&self, f: usize, r: usize) -> Vec<usize> {
        self.faces[f][r * self.n..(r + 1) * self.n].to_vec()
    }

    fn set_col(&mut self, f: usize, c: usize, v: &[usize]) {
        for (r, &x) in v.iter().enumerate() {
            self.faces[f][r * self.n + c] = x;
        }
    }

    fn set_row(&mut self, f: usize, r: usize, v: &[usize]) {
        self.faces[f][r * self.n..(r + 1) * self.n].copy_from_slice(v);
    }

    /// `cw(F, r)`: a face by itself.
    fn cw(&mut self, f: usize, times: usize) {
        let n = self.n;
        for _ in 0..times {
            let face = &self.faces[f];
            self.faces[f] = (0..n)
                .flat_map(|c| (0..n).rev().map(move |r| r * n + c))
                .map(|i| face[i])
                .collect();
        }
    }

    /// `fcw(i, r)`: the slice `i` behind the front face.
    fn fcw(&mut self, i: usize, times: usize) {
        let n = self.n;
        let back = |mut v: Vec<usize>| {
            v.reverse();
            v
        };
        for _ in 0..times {
            if i == 0 {
                self.cw(F, 1);
            }
            let temp = self.col(L, n - i - 1);
            let v = self.row(D, i);
            self.set_col(L, n - i - 1, &v);
            let v = back(self.col(R, i));
            self.set_row(D, i, &v);
            let v = self.row(U, n - i - 1);
            self.set_col(R, i, &v);
            self.set_row(U, n - i - 1, &back(temp));
        }
    }

    /// `FCW(r)`: the whole cube about the axis through its front.
    #[allow(non_snake_case)]
    fn FCW(&mut self, times: usize) {
        for _ in 0..times {
            self.cw(F, 1);
            self.cw(B, 3);
            self.cw(U, 1);
            let t = self.faces[U].clone();
            self.cw(L, 1);
            self.faces[U] = self.faces[L].clone();
            self.cw(D, 1);
            self.faces[L] = self.faces[D].clone();
            self.cw(R, 1);
            self.faces[D] = self.faces[R].clone();
            self.faces[R] = t;
        }
    }

    #[allow(non_snake_case)]
    fn UCW(&mut self, times: usize) {
        for _ in 0..times {
            self.cw(U, 1);
            self.cw(D, 3);
            let t = self.faces[F].clone();
            self.faces[F] = self.faces[R].clone();
            self.faces[R] = self.faces[B].clone();
            self.faces[B] = self.faces[L].clone();
            self.faces[L] = t;
        }
    }

    fn perm(&self) -> Af {
        self.faces.concat()
    }
}

/// `rubik(n)`.
pub fn rubik(n: usize) -> Vec<Af> {
    if n < 2 {
        value_error("dimension of cube must be > 1");
    }
    let nn = n * n;
    let mut c = Cube {
        n,
        faces: std::array::from_fn(|f| (f * nn..(f + 1) * nn).collect()),
    };
    let mut g = Vec::new();
    for i in 0..n - 1 {
        c.fcw(i, 1);
        g.push(c.perm());
        c.fcw(i, 3);
    }
    c.UCW(1);
    for i in 0..n - 1 {
        c.fcw(i, 1);
        c.UCW(3);
        g.push(c.perm());
        c.UCW(1);
        c.fcw(i, 3);
    }
    c.UCW(3);
    c.FCW(1);
    c.UCW(3);
    c.FCW(3);
    for i in 0..n - 1 {
        c.fcw(i, 1);
        c.FCW(1);
        c.UCW(1);
        c.FCW(3);
        g.push(c.perm());
        c.FCW(1);
        c.UCW(3);
        c.FCW(3);
        c.fcw(i, 3);
    }
    g
}

// ---------------------------------------------------------------------------
// combinatorics.galois

/// The groups of `combinatorics.galois`: what `<class>.<member>` and the
/// functions of the module give.
pub fn galois(class: &str, member: &str) -> Option<Group> {
    let of =
        |size: usize, gens: &[&[&[usize]]]| group(gens.iter().map(|c| cycles(size, c)).collect());
    let sym = |n: usize, g: Group| {
        symmetric_properties(&g, n);
        g
    };
    let alt = |n: usize, g: Group| {
        alternating_properties(&g, n);
        g
    };
    Some(match (class, member) {
        ("S1TransitiveSubgroups", "S1") => symmetric_group(1),
        ("S2TransitiveSubgroups", "S2") => symmetric_group(2),
        ("S3TransitiveSubgroups", "A3") => alternating_group(3),
        ("S3TransitiveSubgroups", "S3") => symmetric_group(3),
        ("S4TransitiveSubgroups", "C4") => cyclic_group(4),
        ("S4TransitiveSubgroups", "V") | ("", "four_group") => {
            of(4, &[&[&[0, 1], &[2, 3]], &[&[0, 2], &[1, 3]]])
        }
        ("S4TransitiveSubgroups", "D4") => dihedral_group(4),
        ("S4TransitiveSubgroups", "A4") => alternating_group(4),
        ("S4TransitiveSubgroups", "S4") => symmetric_group(4),
        ("S5TransitiveSubgroups", "C5") => cyclic_group(5),
        ("S5TransitiveSubgroups", "D5") => dihedral_group(5),
        ("S5TransitiveSubgroups", "M20") | ("", "M20") => {
            let g = of(5, &[&[&[0, 1, 2, 3, 4]], &[&[1, 2, 4, 3]]]);
            g.set_order(Int::from(20));
            g.is_transitive.set(Some(true));
            for flag in [&g.is_sym, &g.is_alt, &g.is_cyclic, &g.is_dihedral] {
                flag.set(Some(false));
            }
            g
        }
        ("S5TransitiveSubgroups", "A5") => alternating_group(5),
        ("S5TransitiveSubgroups", "S5") => symmetric_group(5),
        ("S6TransitiveSubgroups", "C6") => cyclic_group(6),
        ("S6TransitiveSubgroups", "S3") | ("", "S3_in_S6") => sym(
            3,
            of(
                6,
                &[&[&[0, 1, 2], &[3, 4, 5]], &[&[0, 3], &[2, 4], &[1, 5]]],
            ),
        ),
        ("S6TransitiveSubgroups", "D6") => dihedral_group(6),
        ("S6TransitiveSubgroups", "A4") | ("", "A4_in_S6") => alt(
            4,
            of(6, &[&[&[0, 4, 5], &[1, 3, 2]], &[&[0, 1, 2], &[3, 5, 4]]]),
        ),
        ("S6TransitiveSubgroups", "G18") | ("", "G18") => of(
            6,
            &[&[&[0, 1, 2]], &[&[3, 4, 5]], &[&[0, 4], &[1, 5], &[2, 3]]],
        ),
        ("S6TransitiveSubgroups", "A4xC2") | ("", "A4xC2") => of(
            6,
            &[
                &[&[0, 4, 5], &[1, 3, 2]],
                &[&[0, 1, 2], &[3, 5, 4]],
                &[&[2, 4]],
            ],
        ),
        ("S6TransitiveSubgroups", "S4m") | ("", "S4m") => {
            sym(4, of(6, &[&[&[1, 4, 5, 3]], &[&[0, 4], &[1, 5], &[2, 3]]]))
        }
        ("S6TransitiveSubgroups", "S4p") | ("", "S4p") => {
            sym(4, of(6, &[&[&[0, 2, 4, 1], &[3, 5]], &[&[0, 3], &[4, 5]]]))
        }
        ("S6TransitiveSubgroups", "G36m") | ("", "G36m") => of(
            6,
            &[
                &[&[0, 1, 2]],
                &[&[3, 4, 5]],
                &[&[1, 2], &[3, 5]],
                &[&[0, 4], &[1, 5], &[2, 3]],
            ],
        ),
        ("S6TransitiveSubgroups", "G36p") | ("", "G36p") => of(
            6,
            &[&[&[0, 1, 2]], &[&[3, 4, 5]], &[&[0, 5, 2, 3], &[1, 4]]],
        ),
        ("S6TransitiveSubgroups", "S4xC2") | ("", "S4xC2") => of(
            6,
            &[
                &[&[1, 4, 5, 3]],
                &[&[0, 4], &[1, 5], &[2, 3]],
                &[&[1, 4], &[3, 5]],
            ],
        ),
        ("S6TransitiveSubgroups", "PSL2F5") | ("", "PSL2F5") => {
            alt(5, of(6, &[&[&[0, 4, 5], &[1, 3, 2]], &[&[0, 4, 3, 1, 5]]]))
        }
        ("S6TransitiveSubgroups", "G72") | ("", "G72") => of(
            6,
            &[
                &[&[0, 1, 2]],
                &[&[0, 4, 1, 3], &[2, 5]],
                &[&[0, 3], &[1, 4], &[2, 5]],
            ],
        ),
        ("S6TransitiveSubgroups", "PGL2F5") | ("", "PGL2F5") => sym(
            5,
            of(6, &[&[&[0, 1, 2, 3, 4]], &[&[0, 5], &[1, 2], &[3, 4]]]),
        ),
        ("S6TransitiveSubgroups", "A6") => alternating_group(6),
        ("S6TransitiveSubgroups", "S6") => symmetric_group(6),
        _ => return None,
    })
}

/// How many elements a group has of each order.
fn order_profile(g: &Group) -> BTreeMap<Int, usize> {
    let mut profile = BTreeMap::new();
    for x in g.elements() {
        *profile.entry(pm::order(x)).or_default() += 1;
    }
    profile
}

/// What a group that `find_transitive_subgroups_of_S6` looks for is like.
#[derive(Default)]
struct Wanted {
    order: usize,
    alt: Option<bool>,
    profile: Option<BTreeMap<Int, usize>>,
    anti_profile: Option<BTreeMap<Int, usize>>,
}

/// `find_transitive_subgroups_of_S6(*targets)`: the names and the groups, in
/// the order in which they are found.
pub fn transitive_subgroups_of_s6(targets: &[&str]) -> Vec<(&'static str, Option<Group>)> {
    let s6 = symmetric_group(6);
    let a6 = alternating_group(6);
    let search = |existing: &[P], orders: &[i64], wanted: &Wanted| -> Option<Group> {
        let pools: Vec<Vec<&P>> = (orders.iter())
            .map(|n| {
                let n = Int::from(*n);
                s6.elements().iter().filter(|x| pm::order(x) == n).collect()
            })
            .collect();
        let count: usize = pools.iter().map(Vec::len).product();
        (0..count).find_map(|mut k| {
            // itertools.product: the last one changes first
            let mut gens: Vec<P> = Vec::new();
            for pool in pools.iter().rev() {
                gens.insert(0, pool[k % pool.len()].clone());
                k /= pool.len();
            }
            if gens.iter().collect::<HashSet<_>>().len() < gens.len() {
                return None;
            }
            let g = Group::new(existing.iter().cloned().chain(gens).collect());
            let found = g.order() == Int::from(wanted.order)
                && g.is_transitive()
                && wanted.alt.is_none_or(|alt| g.is_subgroup(&a6, true) == alt)
                && (wanted.profile.as_ref()).is_none_or(|p| order_profile(&g) == *p)
                && (wanted.anti_profile.as_ref()).is_none_or(|p| order_profile(&g) != *p);
            found.then_some(g)
        })
    };
    let known = |g: &Group, alt: Option<bool>| {
        let orders: Vec<i64> = (g.gens.iter())
            .map(|x| pm::order(x).as_i64().expect("small"))
            .collect();
        let wanted = Wanted {
            order: g.order().as_i64().expect("small") as usize,
            alt,
            profile: Some(order_profile(g)),
            ..Wanted::default()
        };
        search(&[], &orders, &wanted)
    };
    let wants = |name: &str| targets.contains(&name);
    let gens = |g: &Option<Group>| g.as_ref().expect("found").gens.clone();
    let of_order = |order, alt| Wanted {
        order,
        alt,
        ..Wanted::default()
    };
    let mut found = Vec::new();
    let mut a4 = None;
    if wants("A4") || wants("A4xC2") {
        a4 = known(&alternating_group(4), None);
        found.push(("A4", a4.clone()));
    }
    let mut s4m = None;
    if wants("S4m") || wants("S4xC2") {
        s4m = known(&symmetric_group(4), Some(false));
        found.push(("S4m", s4m.clone()));
    }
    if wants("S4p") {
        found.push(("S4p", known(&symmetric_group(4), Some(true))));
    }
    if wants("A4xC2") {
        let wanted = Wanted {
            order: 24,
            anti_profile: Some(order_profile(&symmetric_group(4))),
            ..Wanted::default()
        };
        found.push(("A4xC2", search(&gens(&a4), &[2], &wanted)));
    }
    if wants("S4xC2") {
        found.push(("S4xC2", search(&gens(&s4m), &[2], &of_order(48, None))));
    }
    // N = C3^2, a normal factor of the G_n
    let n = group(vec![cycles(6, &[&[0, 1, 2]]), cycles(6, &[&[3, 4, 5]])]);
    for (name, orders, order, alt) in [
        ("G18", &[2][..], 18, None),
        ("G36m", &[2, 2], 36, Some(false)),
        ("G36p", &[4], 36, Some(true)),
        ("G72", &[4, 2], 72, None),
    ] {
        if wants(name) {
            found.push((name, search(&n.gens, orders, &of_order(order, alt))));
        }
    }
    type Make = fn() -> Group;
    let rest: [(&'static str, Make); 7] = [
        ("PSL2F5", || alternating_group(5)),
        ("PGL2F5", || symmetric_group(5)),
        ("C6", || cyclic_group(6)),
        ("S3", || symmetric_group(3)),
        ("D6", || dihedral_group(6)),
        ("A6", || alternating_group(6)),
        ("S6", || symmetric_group(6)),
    ];
    for (name, make) in rest {
        if wants(name) {
            found.push((name, known(&make(), None)));
        }
    }
    found
}

// ---------------------------------------------------------------------------
// combinatorics.group_numbers

type Factors = [(Int, u64)];

fn rem(a: &Int, b: &Int) -> Int {
    a.py_mod(b).expect("a prime")
}

/// `_is_nilpotent_number(factors)`.
pub fn is_nilpotent_number(factors: &Factors) -> bool {
    factors.iter().all(|(p, _)| {
        factors.iter().all(|(q, e)| {
            let mut m = Int::ONE;
            (0..*e).all(|_| {
                m = rem(&(&m * q), p);
                m != 1
            })
        })
    })
}

/// `_holder_formula(prime_factors)`.
pub fn holder_formula(primes: &[Int]) -> Int {
    let is_one = |q: &Int, p: &Int| rem(q, p) == 1;
    let (f, m): (Vec<&Int>, Vec<&Int>) =
        (primes.iter()).partition(|p| primes.iter().all(|q| !is_one(q, p)));
    let mut s = Int::ZERO;
    if m.len() > 24 {
        crate::error::not_ported("groups_count of a number with this many primes");
    }
    for mask in 0u32..1 << m.len() {
        let chosen = |i: usize| mask >> i & 1 == 1;
        let mut prod = Int::ONE;
        for (i, p) in m.iter().enumerate() {
            if chosen(i) {
                continue;
            }
            let c = f.iter().filter(|q| is_one(q, p)).count()
                + (m.iter().enumerate())
                    .filter(|(j, q)| chosen(*j) && is_one(q, p))
                    .count();
            let n = &p.pow(c as u64) - &Int::ONE;
            prod = &prod * &n.floor_div(&(*p - &Int::ONE)).expect("p > 1");
            if prod.is_zero() {
                break;
            }
        }
        s = &s + &prod;
    }
    s
}

/// `groups_count(n)`.
pub fn groups_count(n: &Int, factors: &Factors) -> Int {
    let int = |i: i64| Int::from(i);
    if let [(p, e)] = factors {
        let e = *e;
        const TWO: [i64; 11] = [1, 1, 2, 5, 14, 51, 267, 2328, 56092, 10494213, 49487367289];
        const THREE: [i64; 10] = [1, 1, 2, 5, 15, 67, 504, 9310, 1396077, 5937876645];
        if *p == 2
            && let Some(&c) = TWO.get(e as usize)
        {
            return int(c);
        }
        if *p == 3
            && let Some(&c) = THREE.get(e as usize)
        {
            return int(c);
        }
        let gcd = |k: i64| (p - &Int::ONE).gcd(&int(k));
        // the value at p of a polynomial
        let poly = |c: &[i64]| c.iter().fold(Int::ZERO, |v, &x| &(&v * p) + &int(x));
        let sum = |v: &[Int]| v.iter().fold(Int::ZERO, |a, b| &a + b);
        match e {
            0..=2 => return Int::from(e as i64),
            3 => return int(5),
            4 => return int(15),
            5 => return sum(&[poly(&[2, 61]), &int(2) * &gcd(3), gcd(4)]),
            6 => {
                return sum(&[
                    poly(&[3, 39, 344]),
                    &int(24) * &gcd(3),
                    &int(11) * &gcd(4),
                    &int(2) * &gcd(5),
                ]);
            }
            7 => {
                if *p == 5 {
                    return int(34297);
                }
                return sum(&[
                    poly(&[3, 12, 44, 170, 707, 2455]),
                    &poly(&[4, 44, 291]) * &gcd(3),
                    &poly(&[1, 19, 135]) * &gcd(4),
                    &poly(&[3, 31]) * &gcd(5),
                    &int(4) * &gcd(7),
                    &int(5) * &gcd(8),
                    gcd(9),
                ]);
            }
            _ => {}
        }
    }
    if factors.iter().any(|f| f.1 > 1) {
        const SMALL: [(i64, i64); 23] = [
            (12, 5),
            (18, 5),
            (20, 5),
            (24, 15),
            (28, 4),
            (36, 14),
            (40, 14),
            (44, 4),
            (45, 2),
            (48, 52),
            (50, 5),
            (52, 5),
            (54, 15),
            (56, 13),
            (60, 13),
            (63, 4),
            (68, 5),
            (72, 50),
            (75, 3),
            (76, 4),
            (80, 52),
            (84, 15),
            (88, 12),
        ];
        const REST: [(i64, i64); 2] = [(90, 10), (92, 4)];
        let found = SMALL.iter().chain(&REST).find(|x| int(x.0) == *n);
        return match found {
            Some(&(_, c)) => int(c),
            None => value_error("Number of groups of order n is unknown or not implemented"),
        };
    }
    if factors.len() == 2 {
        let (a, b) = (&factors[0].0, &factors[1].0);
        let (p, q) = if a < b { (a, b) } else { (b, a) };
        return int(if rem(q, p) == 1 { 2 } else { 1 });
    }
    let primes: Vec<Int> = factors.iter().map(|f| f.0.clone()).collect();
    holder_formula(&primes)
}
