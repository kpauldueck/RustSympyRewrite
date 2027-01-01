//! `liealgebras`: the Cartan types with their roots and diagrams, root
//! systems and Weyl groups.

use rsympy_num::Rational;

use super::super::routes::expr;
use super::*;
use crate::expr::Expr;
use crate::matrices::{Mat, MatClass};

const TYPE: &str = "sympy.liealgebras.type_";
const STANDARD: &str = "sympy.liealgebras.cartan_type.Standard_Cartan";
const GENERATOR: &str = "sympy.liealgebras.cartan_type.CartanType_generator";
const ROOTS: &str = "sympy.liealgebras.root_system.RootSystem";
const WEYL: &str = "sympy.liealgebras.weyl_group.WeylGroup";

pub(super) const OURS: &[&str] = &[
    STANDARD,
    ROOTS,
    WEYL,
    GENERATOR,
    "sympy.liealgebras.type_a.TypeA",
    "sympy.liealgebras.type_b.TypeB",
    "sympy.liealgebras.type_c.TypeC",
    "sympy.liealgebras.type_d.TypeD",
    "sympy.liealgebras.type_e.TypeE",
    "sympy.liealgebras.type_f.TypeF",
    "sympy.liealgebras.type_g.TypeG",
];

pub(super) fn ours(i: &Instance) -> bool {
    OURS.contains(&i.path())
}

/// Those of the classes that are `Basic`: all but `CartanType`'s.
pub(super) fn is_basic(path: &str) -> bool {
    OURS.contains(&path) && path != GENERATOR
}

/// Whether it is a Cartan type.
pub(super) fn is_type(i: &Instance) -> bool {
    i.is(STANDARD) || i.path().starts_with(TYPE)
}

/// A `Standard_Cartan`: its series and `n`.
#[derive(Clone, Copy)]
struct Cartan {
    series: char,
    n: i64,
}

/// A list of numbers; the root is in the order of its entries.
type Root = Vec<Obj>;

fn matrix(m: &Square) -> Obj {
    let v = m.v.iter().map(Expr::from_rational).collect();
    super::super::matobj::wrap(Mat::new(MatClass::Dense, m.n, m.n, v))
}

fn atom(path: &str, attributes: Vec<(&str, Obj)>) -> Obj {
    Obj::Inst(Instance::new(path, Obj::tuple(vec![]), attributes))
}

fn standard(path: &str, series: Obj, n: Obj) -> Obj {
    atom(path, vec![("n", n), ("series", series)])
}

/// `root[i] = v`, where a negative index counts from the end.
fn put(root: &mut [Obj], i: i64, v: Obj) {
    let len = root.len() as i64;
    let i = if i < 0 { i + len } else { i };
    match usize::try_from(i).ok().and_then(|i| root.get_mut(i)) {
        Some(slot) => *slot = v,
        None => raise(ErrorKind::IndexError, "list assignment index out of range"),
    }
}

/// `n` zeros, and these entries set one after the other.
fn root(n: i64, entries: &[(i64, i64)]) -> Root {
    let n = usize::try_from(n).unwrap_or(0);
    super::super::eval::room_for(n);
    let mut v = vec![int(0); n];
    for &(i, x) in entries {
        put(&mut v, i, int(x));
    }
    v
}

fn half(sign: i64) -> Obj {
    expr(Expr::rational(sign, 2))
}

fn halves(signs: &[i64]) -> Root {
    signs.iter().map(|&s| half(s)).collect()
}

/// `'---'.join(...)` of `k` nodes.
fn nodes(k: i64) -> String {
    (0..k).map(|_| "0").collect::<Vec<_>>().join("---")
}

/// The numbers under the nodes.
fn labels(numbers: std::ops::Range<i64>) -> String {
    numbers
        .map(|i| i.to_string())
        .collect::<Vec<_>>()
        .join("   ")
}

impl Cartan {
    /// `TypeX(n)`.
    fn object(series: char, n: &Obj) -> Obj {
        let k = small(n);
        let bad = match series {
            'A' if k < 1 => "n cannot be less than 1",
            'B' if k < 2 => "n cannot be less than 2",
            'C' | 'D' if k < 3 => "n cannot be less than 3",
            'E' if !(6..=8).contains(&k) => "Invalid value of n",
            'F' if k != 4 => "n should be 4",
            'G' if k != 2 => "n should be 2",
            _ => "",
        };
        if !bad.is_empty() {
            value_error(bad);
        }
        let path = format!("{TYPE}{}.Type{series}", series.to_ascii_lowercase());
        standard(&path, Obj::str(&series.to_string()), n.clone())
    }

    /// `CartanType(*args)`.
    fn parse(args: &[Obj]) -> Obj {
        let Some(c) = args.first() else {
            raise(ErrorKind::IndexError, "tuple index out of range");
        };
        let (letter, n) = match c {
            Obj::List(l) => {
                let l = l.borrow();
                let [letter, n, ..] = &l[..] else {
                    raise(ErrorKind::IndexError, "list index out of range");
                };
                let n = match n {
                    Obj::Str(s) => parse_int(s),
                    n => super::perm::to_int(n),
                };
                let letter = match letter {
                    Obj::Str(s) => s.to_string(),
                    _ => String::new(),
                };
                (letter, n)
            }
            Obj::Str(s) => {
                let mut chars = s.chars();
                let Some(letter) = chars.next() else {
                    raise(ErrorKind::IndexError, "string index out of range");
                };
                (letter.to_string(), parse_int(chars.as_str()))
            }
            _ => type_error("Argument must be a string (e.g. 'A3') or a list (e.g. ['A', 3])"),
        };
        if n.is_negative() {
            value_error("Lie algebra rank cannot be negative");
        }
        let k = n.as_i64().unwrap_or(i64::MAX);
        let n = Obj::Int(n);
        match letter.as_str() {
            "A" => Cartan::object('A', &n),
            "B" => Cartan::object('B', &n),
            "C" => Cartan::object('C', &n),
            "D" => Cartan::object('D', &n),
            "E" if (6..=8).contains(&k) => Cartan::object('E', &n),
            "F" if k == 4 => Cartan::object('F', &n),
            "G" if k == 2 => Cartan::object('G', &n),
            _ => Obj::None,
        }
    }

    /// The type of an object; what comes of a bad letter has none.
    fn read(o: &Obj) -> Cartan {
        let Obj::Inst(i) = o else {
            attribute_error(o, "rank");
        };
        match (i.get("series"), i.path().starts_with(TYPE)) {
            (Obj::Str(s), true) if s.chars().count() == 1 => Cartan {
                series: s.chars().next().unwrap_or(' '),
                n: small(&i.get("n")),
            },
            _ => not_ported("a Standard_Cartan of its own"),
        }
    }

    fn dimension(self) -> i64 {
        match self.series {
            'A' => self.n + 1,
            'E' => 8,
            'G' => 3,
            _ => self.n,
        }
    }

    fn basic_root(self, i: i64, j: i64) -> Root {
        match self.series {
            'G' => raise(
                ErrorKind::AttributeError,
                "'TypeG' object has no attribute 'basic_root'",
            ),
            'E' => root(8, &[(i, -1), (j, 1)]),
            _ => root(self.dimension(), &[(i, 1), (j, -1)]),
        }
    }

    fn simple_root(self, i: i64) -> Obj {
        let n = self.n;
        let v = match self.series {
            'B' | 'C' | 'D' if i >= n => match self.series {
                'B' => root(n, &[(n - 1, 1)]),
                'C' => root(n, &[(n - 1, 2)]),
                _ => root(n, &[(n - 2, 1), (n - 1, 1)]),
            },
            'E' => match i {
                1 => {
                    let mut v = vec![Obj::Float(-0.5); 8];
                    v[0] = Obj::Float(0.5);
                    v[7] = Obj::Float(0.5);
                    v
                }
                2 => root(8, &[(1, 1), (0, 1)]),
                7 | 8 if n == 6 => value_error("E6 only has six simple roots!"),
                8 if n == 7 => value_error("E7 only has seven simple roots!"),
                _ => self.basic_root(i - 3, i - 2),
            },
            'F' if i >= 3 => match i {
                3 => root(4, &[(3, 1)]),
                4 => halves(&[-1; 4]),
                _ => return Obj::None,
            },
            'G' if i == 1 => root(3, &[(1, 1), (2, -1)]),
            'G' => root(3, &[(0, 1), (1, -2), (2, 1)]),
            _ => self.basic_root(i - 1, i),
        };
        Obj::list(v)
    }

    fn positive_roots(self) -> Vec<Root> {
        let n = self.n;
        let mut out = Vec::new();
        match self.series {
            'A' => {
                for i in 0..n {
                    out.extend((i + 1..=n).map(|j| self.basic_root(i, j)));
                }
            }
            'G' => {
                let v: [[i64; 3]; 6] = [
                    [0, 1, -1],
                    [1, -2, 1],
                    [1, -1, 0],
                    [1, 0, 1],
                    [1, 1, -2],
                    [2, -1, -1],
                ];
                out.extend(v.iter().map(|r| ints(r.iter().copied())));
            }
            'E' => {
                let k = if n == 8 { 8 } else { n - 1 };
                for i in 0..k {
                    for j in i + 1..k {
                        out.push(self.basic_root(i, j));
                        out.push(root(8, &[(i, 1), (j, 1)]));
                    }
                }
                if n == 7 {
                    out.push(root(8, &[(5, 1), (6, 1)]));
                }
                // (the root is not reset between two of them)
                let mut signs = [1, 1, 1, 1, 1, -1, -1, 1];
                let bits = usize::try_from(n - 1).expect("6 to 8");
                for m in 0..1u32 << bits {
                    if m.count_ones() % 2 == 1 {
                        continue;
                    }
                    for (b, sign) in signs.iter_mut().enumerate().take(bits) {
                        if m >> (bits - 1 - b) & 1 == 1 {
                            *sign = if b < 5 { -1 } else { 1 };
                        }
                    }
                    out.push(halves(&signs));
                }
            }
            _ => {
                for i in 0..n - 1 {
                    for j in i + 1..n {
                        out.push(self.basic_root(i, j));
                        out.push(root(n, &[(i, 1), (j, 1)]));
                    }
                }
                let long = if self.series == 'C' { 2 } else { 1 };
                if self.series != 'D' {
                    out.extend((0..n).map(|i| root(n, &[(i, long)])));
                }
                if self.series == 'F' {
                    let signs = [
                        [1, 1, 1, 1],
                        [1, -1, 1, 1],
                        [1, 1, -1, 1],
                        [1, 1, 1, -1],
                        [1, 1, -1, -1],
                        [1, -1, 1, -1],
                        [1, -1, -1, 1],
                        [1, -1, -1, -1],
                    ];
                    out.extend(signs.iter().map(|s| halves(s)));
                }
            }
        }
        out
    }

    /// The number of roots.
    fn roots(self) -> Obj {
        let n = Int::from(self.n);
        let one = Int::ONE;
        Obj::Int(match (self.series, self.n) {
            ('A', _) => &n * &(&n + &one),
            ('B' | 'C', _) => &(&n * &n) * &Int::from(2),
            ('D', _) => &(&n * &(&n - &one)) * &Int::from(2),
            ('E', 6) => Int::from(72),
            ('E', 7) => Int::from(126),
            ('E', _) => Int::from(240),
            ('F', _) => Int::from(48),
            _ => Int::from(12),
        })
    }

    fn basis(self) -> Obj {
        let n = self.n;
        let half = |i: i64| Obj::Float(i as f64 / 2.0);
        if n > 1 << 20 {
            not_ported("a Lie algebra of so large a rank");
        }
        match (self.series, n) {
            ('A', _) => int(n * n - 1),
            ('B', _) => half(n * n - n),
            ('C', _) => int(n * (2 * n + 1)),
            ('D', _) => half(n * (n - 1)),
            ('E', 6) => int(78),
            ('E', 7) => int(133),
            ('E', _) => int(248),
            ('F', _) => int(52),
            _ => int(14),
        }
    }

    fn cartan_matrix(self) -> Square {
        let n = self.n;
        match self.series {
            'F' => Square::of(
                1,
                &[
                    &[2, -1, 0, 0],
                    &[-1, 2, -2, 0],
                    &[0, -1, 2, -1],
                    &[0, 0, -1, 2],
                ],
            ),
            'G' => Square::of(1, &[&[2, -1], &[-3, 2]]),
            series => {
                let mut v: Vec<(i64, i64, i64)> = (0..n).map(|i| (i, i, 2)).collect();
                let inner = match series {
                    'D' => 1..n - 2,
                    'E' => 3..n - 1,
                    _ => 1..n - 1,
                };
                for i in inner {
                    v.extend([(i, i + 1, -1), (i, i - 1, -1)]);
                }
                match series {
                    'A' => v.extend([(0, 1, -1), (n - 1, n - 2, -1)]),
                    'B' => v.extend([(0, 1, -1), (n - 2, n - 1, -2), (n - 1, n - 2, -1)]),
                    'C' => v.extend([(0, 1, -1), (n - 1, n - 2, -2)]),
                    'D' => v.extend([
                        (n - 2, n - 3, -1),
                        (n - 3, n - 1, -1),
                        (n - 1, n - 3, -1),
                        (0, 1, -1),
                    ]),
                    _ => v.extend([
                        (0, 2, -1),
                        (2, 0, -1),
                        (1, 3, -1),
                        (3, 1, -1),
                        (2, 3, -1),
                        (n - 1, n - 2, -1),
                    ]),
                }
                Square::with(n, &v)
            }
        }
    }

    fn lie_algebra(self) -> String {
        match self.series {
            'A' => format!("su({})", self.n + 1),
            'C' => format!("sp({})", 2 * self.n),
            'B' | 'D' => format!("so({})", 2 * self.n),
            s => raise(
                ErrorKind::AttributeError,
                format!("'Type{s}' object has no attribute 'lie_algebra'"),
            ),
        }
    }

    fn dynkin_diagram(self) -> String {
        let n = self.n;
        match self.series {
            'A' => format!("{}\n{}", nodes(n), labels(1..n + 1)),
            'B' => format!("{}=>=0\n{}", nodes(n - 1), labels(1..n + 1)),
            'C' => format!("{}=<=0\n{}", nodes(n - 1), labels(1..n + 1)),
            'D' => {
                let gap = " ".repeat(usize::try_from(4 * (n - 3)).unwrap_or(0));
                format!(
                    "{gap}{}\n{gap}0\n{gap}|\n{gap}|\n{}\n{}   {n}",
                    n - 1,
                    nodes(n - 1),
                    labels(1..n - 1)
                )
            }
            'E' => {
                let gap = " ".repeat(8);
                format!(
                    "{gap}2\n{gap}0\n{gap}|\n{gap}|\n{}\n1   {}",
                    nodes(n - 1),
                    labels(3..n + 1)
                )
            }
            'F' => format!("0---0=>=0---0\n{}", labels(1..5)),
            _ => "0≡<≡0\n1   2".to_string(),
        }
    }
}

/// `int(text)`.
fn parse_int(text: &str) -> Int {
    let plain = text.trim();
    if plain.contains('_') || !plain.is_ascii() {
        not_ported("int() of this text");
    }
    match plain.strip_prefix('+').unwrap_or(plain).parse::<Int>() {
        Ok(i) if !plain.starts_with("+-") => i,
        _ => value_error(format!("invalid literal for int() with base 10: '{text}'")),
    }
}

fn numbered(roots: impl IntoIterator<Item = Obj>) -> Vec<(Obj, Obj)> {
    (roots.into_iter().enumerate())
        .map(|(k, r)| (int(k as i64 + 1), r))
        .collect()
}

fn plus(a: &Obj, b: &Obj) -> Obj {
    super::super::eval::binop(Kind::Add, a, b)
}

pub(super) fn call(name: &str, args: &mut Args) -> Option<Obj> {
    Some(match name {
        "cartan_type.CartanType" => Cartan::parse(&args.pos),
        "cartan_type.Standard_Cartan" => {
            let [series, n] = args.bind(["series", "n"], 2);
            standard(STANDARD, required(series), required(n))
        }
        "cartan_type.CartanType_generator" => {
            Obj::Inst(Instance::new(GENERATOR, Obj::None, vec![]))
        }
        "dynkin_diagram.DynkinDiagram" => {
            let [t] = args.bind(["t"], 1);
            let t = Cartan::parse(&[required(t)]);
            if is_none(&t) {
                attribute_error(&t, "dynkin_diagram");
            }
            Obj::str(&Cartan::read(&t).dynkin_diagram())
        }
        "cartan_matrix.CartanMatrix" => {
            let [t] = args.bind(["ct"], 1);
            let t = Cartan::parse(&[required(t)]);
            if is_none(&t) {
                attribute_error(&t, "cartan_matrix");
            }
            matrix(&Cartan::read(&t).cartan_matrix())
        }
        "root_system.RootSystem" | "weyl_group.WeylGroup" => {
            let [t] = args.bind(["cartantype"], 1);
            let t = Cartan::parse(&[required(t)]);
            let path = format!("sympy.liealgebras.{name}");
            atom(&path, vec![("cartan_type", t)])
        }
        _ => {
            let [n] = args.bind(["n"], 1);
            let series = name.strip_prefix("type_")?.chars().next()?;
            Cartan::object(series.to_ascii_uppercase(), &required(n))
        }
    })
}

/// `CartanType(...)`.
pub(super) fn call_inst(i: &Instance, args: &Args) -> Option<Obj> {
    i.is(GENERATOR).then(|| Cartan::parse(&args.pos))
}

pub(super) fn method(i: &Instance, name: &str, args: &mut Args) -> Option<Obj> {
    if i.is(ROOTS) {
        return root_system(&i.get("cartan_type"), name, args);
    }
    if i.is(WEYL) {
        return weyl_group(&i.get("cartan_type"), name, args);
    }
    if i.is(GENERATOR) {
        return None;
    }
    if name == "rank" {
        return Some(i.get("n"));
    }
    if name == "series" {
        type_error("'str' object is not callable");
    }
    let t = Cartan::read(&Obj::Inst(Instance::new(
        i.path(),
        Obj::None,
        vec![("n", i.get("n")), ("series", i.get("series"))],
    )));
    Some(match name {
        "dimension" => int(t.dimension()),
        "basic_root" => {
            let [i, j] = args.bind(["i", "j"], 2);
            Obj::list(t.basic_root(small(&required(i)), small(&required(j))))
        }
        "simple_root" => {
            let [i] = args.bind(["i"], 1);
            t.simple_root(small(&required(i)))
        }
        "positive_roots" => dict(numbered(t.positive_roots().into_iter().map(Obj::list))),
        "highest_root" if t.series == 'A' => Obj::list(t.basic_root(0, t.n)),
        "highest_root" => raise(
            ErrorKind::AttributeError,
            format!("'Type{}' object has no attribute 'highest_root'", t.series),
        ),
        "roots" => t.roots(),
        "basis" => t.basis(),
        "lie_algebra" => Obj::str(&t.lie_algebra()),
        "dynkin_diagram" => Obj::str(&t.dynkin_diagram()),
        "cartan_matrix" => matrix(&t.cartan_matrix()),
        _ => return None,
    })
}

fn root_system(t: &Obj, name: &str, args: &mut Args) -> Option<Obj> {
    let c = Cartan::read(t);
    let simple = || (1..=c.n).map(|i| c.simple_root(i)).collect::<Vec<_>>();
    let all = || {
        let v = c.positive_roots();
        let negative: Vec<Root> = (v.iter())
            .map(|r| {
                r.iter()
                    .map(|x| super::super::eval::unary(Kind::USub, x))
                    .collect()
            })
            .collect();
        v.into_iter()
            .chain(negative)
            .map(Obj::list)
            .collect::<Vec<_>>()
    };
    let sum = |a: &Obj, b: &Obj| -> Obj {
        Obj::list(
            items(a)
                .iter()
                .zip(&items(b))
                .map(|(a, b)| plus(a, b))
                .collect(),
        )
    };
    Some(match name {
        "simple_roots" => dict(numbered(simple())),
        "all_roots" => dict(numbered(all())),
        "root_space" => {
            let v: Vec<String> = (1..=c.n).map(|i| format!("alpha[{i}]")).collect();
            Obj::str(&v.join(" + "))
        }
        "add_simple_roots" => {
            let [a, b] = args.bind(["root1", "root2"], 2);
            let (a, b) = (small(&required(a)), small(&required(b)));
            let alpha = simple();
            if a > c.n || b > c.n {
                value_error("You've used a root that doesn't exist!");
            }
            let at = |i: i64| {
                (usize::try_from(i - 1).ok())
                    .map(|i| &alpha[i])
                    .unwrap_or_else(|| raise(ErrorKind::KeyError, i.to_string()))
            };
            sum(at(a), at(b))
        }
        "add_as_roots" => {
            let [a, b] = args.bind(["root1", "root2"], 2);
            let new = sum(&required(a), &required(b));
            if all().iter().any(|r| super::super::eval::py_eq(r, &new)) {
                new
            } else {
                Obj::str("The sum of these two roots is not a root")
            }
        }
        "cartan_matrix" => matrix(&c.cartan_matrix()),
        "dynkin_diagram" => Obj::str(&c.dynkin_diagram()),
        _ => return None,
    })
}

/// A square matrix of rationals, row by row.
#[derive(Clone, PartialEq)]
struct Square {
    n: usize,
    v: Vec<Rational>,
}

impl Square {
    fn eye(n: i64) -> Square {
        let n = usize::try_from(n).unwrap_or(0);
        let one = |k: usize| Rational::from(i64::from(k.is_multiple_of(n + 1)));
        Square {
            n,
            v: (0..n * n).map(one).collect(),
        }
    }

    fn of(den: i64, rows: &[&[i64]]) -> Square {
        let entry = |&x: &i64| Rational::new(Int::from(x), Int::from(den)).expect("not zero");
        Square {
            n: rows.len(),
            v: rows.iter().flat_map(|r| r.iter().map(entry)).collect(),
        }
    }

    /// The unit matrix with these entries `m[i, j] = x`.
    fn with(n: i64, entries: &[(i64, i64, i64)]) -> Square {
        let mut m = Square::eye(n);
        for &(i, j, x) in entries {
            let at = |i: i64| {
                let k = if i < 0 { i + n } else { i };
                (usize::try_from(k).ok().filter(|_| k < n)).unwrap_or_else(|| {
                    raise(ErrorKind::IndexError, format!("Index out of range: a[{i}]"))
                })
            };
            let k = at(i) * m.n + at(j);
            m.v[k] = Rational::from(x);
        }
        m
    }

    /// The unit matrix with two rows exchanged.
    fn swap(n: i64, i: i64, j: i64) -> Square {
        Square::with(n, &[(i, i, 0), (i, j, 1), (j, i, 1), (j, j, 0)])
    }

    fn mul(&self, other: &Square) -> Square {
        let n = self.n;
        let entry = |k: usize| {
            (0..n).fold(Rational::from(0), |s, l| {
                &s + &(&self.v[k / n * n + l] * &other.v[l * n + k % n])
            })
        };
        Square {
            n,
            v: (0..n * n).map(entry).collect(),
        }
    }
}

/// `delete_doubles(reflections)`: the list changes while it is read.
fn delete_doubles<T: Clone>(v: &[T], eq: fn(&T, &T) -> bool) -> Vec<T> {
    let mut v = v.to_vec();
    let mut i = 0;
    while i < v.len() {
        if i + 1 < v.len() && eq(&v[i + 1], &v[i]) {
            v.drain(i..i + 2);
        }
        i += 1;
    }
    v
}

/// The matrix of one reflection.
fn reflection(c: Cartan, a: i64) -> Square {
    let n = c.n;
    match (c.series, a) {
        ('A', _) => Square::swap(n + 1, a - 1, a),
        ('D', _) if a < n => Square::swap(n, a - 1, a),
        ('D', _) => Square::with(
            n,
            &[
                (n - 2, n - 1, -1),
                (n - 2, n - 2, 0),
                (n - 1, n - 2, -1),
                (n - 1, n - 1, 0),
            ],
        ),
        ('B' | 'C', 1) => Square::with(n, &[(0, 0, -1)]),
        ('B' | 'C', _) => Square::swap(n, a - 2, a - 1),
        ('G', 1) => Square::swap(3, 1, 2),
        ('G', _) => Square::of(3, &[&[2, 2, -1], &[2, -1, 2], &[-1, 2, 2]]),
        ('F', 1) => Square::swap(4, 1, 2),
        ('F', 2) => Square::swap(4, 2, 3),
        ('F', 3) => Square::with(4, &[(3, 3, -1)]),
        ('F', _) => Square::of(
            2,
            &[
                &[1, 1, 1, 1],
                &[1, 1, -1, -1],
                &[1, -1, 1, -1],
                &[1, -1, -1, 1],
            ],
        ),
        // the reflection of the root (1, -1, ..., -1, 1)/2
        (_, 1) if rsympy_num::fixes::on() => Square::of(
            4,
            &[
                &[3, 1, 1, 1, 1, 1, 1, -1],
                &[1, 3, -1, -1, -1, -1, -1, 1],
                &[1, -1, 3, -1, -1, -1, -1, 1],
                &[1, -1, -1, 3, -1, -1, -1, 1],
                &[1, -1, -1, -1, 3, -1, -1, 1],
                &[1, -1, -1, -1, -1, 3, -1, 1],
                &[1, -1, -1, -1, -1, -1, 3, 1],
                &[-1, 1, 1, 1, 1, 1, 1, 3],
            ],
        ),
        (_, 1) => Square::of(
            4,
            &[
                &[3, 1, 1, 1, 1, 1, 1, -1],
                &[1, 3, -1, -1, -1, -1, 1, -1],
                &[1, -1, 3, -1, -1, -1, -1, 1],
                &[1, -1, -1, 3, -1, -1, -1, 1],
                &[1, -1, -1, -1, 3, -1, -1, 1],
                &[1, -1, -1, -1, -1, 3, -1, 1],
                &[1, -1, -1, -1, -1, -1, -3, 1],
                &[1, -1, -1, -1, -1, -1, -1, 3],
            ],
        ),
        (_, 2) => Square::with(8, &[(0, 0, 0), (0, 1, -1), (1, 0, -1), (1, 1, 0)]),
        _ => Square::swap(8, a - 3, a - 2),
    }
}

/// The letters of `weylelt` that name its reflections.
fn reflections(o: &Obj) -> Vec<String> {
    let letters: Vec<String> = match o {
        Obj::Str(s) => s.chars().map(String::from).collect(),
        _ => not_ported("an element of a Weyl group that is no text"),
    };
    letters.into_iter().skip(1).step_by(3).collect()
}

/// The product of the reflections.
fn matrix_form(c: Cartan, reflections: &[String]) -> Square {
    reflections.iter().fold(Square::eye(c.dimension()), |m, x| {
        m.mul(&reflection(c, parse_int(x).as_i64().expect("a digit")))
    })
}

fn element_order(c: Cartan, elt: &Obj) -> Obj {
    let r = reflections(elt);
    if c.series == 'G' {
        let mut r = r;
        let same = |a: &String, b: &String| a == b;
        let mut m = delete_doubles(&r, same);
        while delete_doubles(&m, same) != m {
            m = delete_doubles(&m, same);
            r = m.clone();
        }
        return match r.len() {
            0 => int(1),
            k if k % 2 == 1 => int(2),
            k => {
                let m = Int::from(k as i64 / 2);
                let six = Int::from(6);
                let gcd = m.gcd(&six).as_i64().expect("at most 6") as f64;
                let m = m.as_i64().expect("small") as f64;
                Obj::Float(6.0 * m / gcd / m)
            }
        };
    }
    let one = Square::eye(c.dimension());
    let a = matrix_form(c, &r);
    let mut power = a.clone();
    let mut order = 1;
    while power != one {
        power = power.mul(&a);
        order += 1;
        if order > 10_000 {
            not_ported("an element of a Weyl group whose powers do not end");
        }
    }
    int(order)
}

fn weyl_group(t: &Obj, name: &str, args: &mut Args) -> Option<Obj> {
    if name == "delete_doubles" {
        // (does not use the Cartan type)
        let [v] = args.bind(["reflections"], 1);
        let v = crate::parsing::dispatch::iterate(&required(v));
        return Some(Obj::list(delete_doubles(&v, crate::parsing::eval::py_eq)));
    }
    let c = Cartan::read(t);
    let n = c.n;
    Some(match name {
        "generators" => Obj::list((1..=n).map(|i| Obj::str(&format!("r{i}"))).collect()),
        "group_order" if matches!(c.series, 'A' | 'B' | 'C' | 'D') => {
            // mpmath's factorial
            let (n, twos) = match c.series {
                'A' => (n + 1, 0),
                'D' => (n, n - 1),
                _ => (n, n),
            };
            let f = crate::parsing::core::mpnum::factorial(n);
            let twos = Obj::Int(Int::from(2).pow(twos as u64));
            crate::parsing::dispatch::binary("*", &f, &twos)
        }
        "group_order" => int(match (c.series, n) {
            ('E', 6) => 51_840,
            ('E', 7) => 2_903_040,
            ('E', _) => 696_729_600,
            ('F', _) => 1152,
            _ => 12,
        }),
        "group_name" => Obj::str(&match (c.series, n) {
            ('A', _) => format!("S{0}: the symmetric group acting on {0} elements.", n + 1),
            ('B' | 'C', _) => {
                format!("The hyperoctahedral group acting on {} elements.", 2 * n)
            }
            ('D', _) => format!("The symmetry group of the {n}-dimensional demihypercube."),
            ('E', _) => format!("The symmetry group of the {n}-polytope."),
            ('F', _) => "The symmetry group of the 24-cell, or icositetrachoron.".to_string(),
            _ => {
                "D6, the dihedral group of order 12, and symmetry group of the hexagon.".to_string()
            }
        }),
        "element_order" => {
            let [w] = args.bind(["weylelt"], 1);
            element_order(c, &required(w))
        }
        "matrix_form" => {
            let [w] = args.bind(["weylelt"], 1);
            matrix(&matrix_form(c, &reflections(&required(w))))
        }
        "coxeter_diagram" => Obj::str(&match c.series {
            'B' | 'C' => format!("{}===0\n{}", nodes(n - 1), labels(1..n + 1)),
            'F' => format!("0---0===0---0\n{}", labels(1..5)),
            'G' => "0≡≡≡0\n1   2".to_string(),
            _ => c.dynkin_diagram(),
        }),
        _ => return None,
    })
}
