//! `sympy.liealgebras.cartan_type` and `type_a` ... `type_g`.

use crate::error::{ErrorKind, not_ported, raise};
use crate::expr::Expr;
use crate::numbers::s;

use super::{Coef, Root, place};

/// The series of a simple Lie algebra.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Series {
    A,
    B,
    C,
    D,
    E,
    F,
    G,
}

impl Series {
    pub fn letter(self) -> &'static str {
        match self {
            Series::A => "A",
            Series::B => "B",
            Series::C => "C",
            Series::D => "D",
            Series::E => "E",
            Series::F => "F",
            Series::G => "G",
        }
    }

    pub fn from_letter(letter: &str) -> Option<Series> {
        use Series::*;
        [A, B, C, D, E, F, G]
            .into_iter()
            .find(|s| s.letter() == letter)
    }
}

/// A `TypeA(n)`, ..., `TypeG(n)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CartanType {
    pub series: Series,
    pub n: i64,
}

/// The number of independent generators: `basis()` of types B and D
/// divides with `/`, which gives a float.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Count {
    Int(i64),
    Float(f64),
}

/// `CartanType([letter, n])`: `None` where SymPy's function ends without a
/// `return` (an unknown letter, or a rank that E, F or G does not have).
pub fn cartan_type(letter: &str, n: i64) -> Option<CartanType> {
    if n < 0 {
        raise(ErrorKind::ValueError, "Lie algebra rank cannot be negative");
    }
    let series = Series::from_letter(letter)?;
    let there = match series {
        Series::E => (6..=8).contains(&n),
        Series::F => n == 4,
        Series::G => n == 2,
        _ => true,
    };
    there.then(|| CartanType::new(series, n))
}

/// `CartanType("A3")`: a letter, then what `int()` takes.
pub fn cartan_type_str(text: &str) -> Option<CartanType> {
    let mut chars = text.chars();
    let Some(letter) = chars.next() else {
        raise(ErrorKind::IndexError, "string index out of range");
    };
    cartan_type(&letter.to_string(), python_int(chars.as_str()))
}

/// `int(text)`.
pub(crate) fn python_int(text: &str) -> i64 {
    if !text.is_ascii() {
        not_ported("int() of this string");
    }
    let t = text.trim_matches(|c: char| c.is_ascii_whitespace() || c == '\x0b');
    let digits = t.strip_prefix(['+', '-']).unwrap_or(t);
    // digits, with single underscores between them
    let mut groups = digits.split('_');
    if groups.any(|g| g.is_empty() || !g.bytes().all(|b| b.is_ascii_digit())) {
        raise(
            ErrorKind::ValueError,
            format!("invalid literal for int() with base 10: '{text}'"),
        );
    }
    let n = digits.replace('_', "").parse::<i64>();
    let n = n.unwrap_or_else(|_| not_ported("a rank this large"));
    if t.starts_with('-') { -n } else { n }
}

fn ints(v: &[i64]) -> Root {
    v.iter().map(|i| Coef::int(*i)).collect()
}

/// `basic_root(i, j)`: `at_i` at place `i`, `-at_i` at place `j`.
fn unit_root(len: i64, i: i64, j: i64, at_i: i64) -> Root {
    let len = usize::try_from(len).expect("a rank");
    rsympy_num::limit::room_of::<Coef>(len);
    let mut root = vec![Coef::int(0); len];
    root[place(len, i)] = Coef::int(at_i);
    root[place(len, j)] = Coef::int(-at_i);
    root
}

fn single(len: i64, i: i64, v: i64) -> Root {
    rsympy_num::limit::room_of::<Coef>(len as usize);
    let mut root = vec![Coef::int(0); len as usize];
    root[place(len as usize, i)] = Coef::int(v);
    root
}

fn half(sign: i64) -> Coef {
    Coef::Expr(if sign > 0 {
        s::half()
    } else {
        Expr::rational(-1, 2)
    })
}

/// `sep.join(str(i) for i in range(start, end))`.
fn labels(start: i64, end: i64) -> String {
    let v: Vec<String> = (start..end).map(|i| i.to_string()).collect();
    v.join("   ")
}

/// `"---".join("0" for i in range(n))`.
fn nodes(n: i64) -> String {
    vec!["0"; n.max(0) as usize].join("---")
}

impl CartanType {
    /// `TypeA(n)`, ...: checks the rank.
    pub fn new(series: Series, n: i64) -> CartanType {
        let (ok, message) = match series {
            Series::A => (n >= 1, "n cannot be less than 1"),
            Series::B => (n >= 2, "n cannot be less than 2"),
            Series::C | Series::D => (n >= 3, "n cannot be less than 3"),
            Series::E => ((6..=8).contains(&n), "Invalid value of n"),
            Series::F => (n == 4, "n should be 4"),
            Series::G => (n == 2, "n should be 2"),
        };
        if !ok {
            raise(ErrorKind::ValueError, message);
        }
        CartanType { series, n }
    }

    /// `rank()`.
    pub fn rank(&self) -> i64 {
        self.n
    }

    /// `dimension()` of the space the roots are in.
    pub fn dimension(&self) -> i64 {
        match self.series {
            Series::A => self.n + 1,
            Series::B | Series::C | Series::D => self.n,
            Series::E => 8,
            Series::F => 4,
            Series::G => 3,
        }
    }

    /// `basic_root(i, j)`. (Type G has none.)
    pub fn basic_root(&self, i: i64, j: i64) -> Root {
        match self.series {
            Series::A => unit_root(self.n + 1, i, j, 1),
            Series::E => unit_root(8, i, j, -1),
            Series::G => raise(
                ErrorKind::AttributeError,
                "'TypeG' object has no attribute 'basic_root'",
            ),
            _ => unit_root(self.n, i, j, 1),
        }
    }

    /// `simple_root(i)`. (`None`: a fifth simple root of F_4.)
    pub fn simple_root(&self, i: i64) -> Option<Root> {
        let n = self.n;
        Some(match self.series {
            Series::A => self.basic_root(i - 1, i),
            Series::B | Series::C | Series::D if i < n => self.basic_root(i - 1, i),
            Series::B => single(n, n - 1, 1),
            Series::C => single(n, n - 1, 2),
            Series::D => {
                let mut root = single(n, n - 2, 1);
                root[n as usize - 1] = Coef::int(1);
                root
            }
            Series::E => match i {
                1 => {
                    let mut root = vec![Coef::Float(-0.5); 8];
                    root[0] = Coef::Float(0.5);
                    root[7] = Coef::Float(0.5);
                    root
                }
                2 => ints(&[1, 1, 0, 0, 0, 0, 0, 0]),
                7 | 8 if n == 6 => raise(ErrorKind::ValueError, "E6 only has six simple roots!"),
                8 if n == 7 => raise(ErrorKind::ValueError, "E7 only has seven simple roots!"),
                _ => self.basic_root(i - 3, i - 2),
            },
            Series::F => match i {
                ..3 => self.basic_root(i - 1, i),
                3 => ints(&[0, 0, 0, 1]),
                4 => vec![half(-1); 4],
                _ => return None,
            },
            Series::G => match i {
                1 => ints(&[0, 1, -1]),
                _ => ints(&[1, -2, 1]),
            },
        })
    }

    /// `positive_roots()`: the root with the number `k` is at `k - 1`.
    pub fn positive_roots(&self) -> Vec<Root> {
        let n = self.n;
        let mut posroots = Vec::new();
        // the pairs (1, -1) and (1, 1) of types B, C, D and F
        let pairs = |posroots: &mut Vec<Root>| {
            for i in 0..n - 1 {
                for j in i + 1..n {
                    posroots.push(self.basic_root(i, j));
                    let mut root = self.basic_root(i, j);
                    root[j as usize] = Coef::int(1);
                    posroots.push(root);
                }
            }
        };
        match self.series {
            Series::A => {
                for i in 0..n {
                    for j in i + 1..n + 1 {
                        posroots.push(self.basic_root(i, j));
                    }
                }
            }
            Series::B | Series::C => {
                pairs(&mut posroots);
                let v = if self.series == Series::B { 1 } else { 2 };
                posroots.extend((0..n).map(|i| single(n, i, v)));
            }
            Series::D => pairs(&mut posroots),
            Series::E => {
                let m = if n == 8 { n } else { n - 1 };
                for i in 0..m {
                    for j in i + 1..m {
                        posroots.push(self.basic_root(i, j));
                        let mut root = self.basic_root(i, j);
                        root[i as usize] = Coef::int(1);
                        posroots.push(root);
                    }
                }
                if n == 7 {
                    posroots.push(ints(&[0, 0, 0, 0, 0, 1, 1, 0]));
                }
                // SymPy changes one list from choice to choice, and never
                // sets an entry back: most of these are repeated.
                let mut root: Root = [1, 1, 1, 1, 1, -1, -1, 1].map(half).to_vec();
                let bits = n as u32 - 1;
                for choice in 0..1u32 << bits {
                    if choice.count_ones() % 2 != 0 {
                        continue;
                    }
                    for k in 0..bits {
                        if choice >> (bits - 1 - k) & 1 == 1 {
                            root[k as usize] = half(if k < 5 { -1 } else { 1 });
                        }
                    }
                    posroots.push(root.clone());
                }
            }
            Series::F => {
                pairs(&mut posroots);
                posroots.extend((0..n).map(|i| single(n, i, 1)));
                for signs in [
                    [1, 1, 1, 1],
                    [1, -1, 1, 1],
                    [1, 1, -1, 1],
                    [1, 1, 1, -1],
                    [1, 1, -1, -1],
                    [1, -1, 1, -1],
                    [1, -1, -1, 1],
                    [1, -1, -1, -1],
                ] {
                    posroots.push(signs.map(half).to_vec());
                }
            }
            Series::G => {
                for r in [
                    [0, 1, -1],
                    [1, -2, 1],
                    [1, -1, 0],
                    [1, 0, 1],
                    [1, 1, -2],
                    [2, -1, -1],
                ] {
                    posroots.push(ints(&r));
                }
            }
        }
        posroots
    }

    /// `highest_root()` of type A.
    pub fn highest_root(&self) -> Root {
        if self.series != Series::A {
            raise(
                ErrorKind::AttributeError,
                format!(
                    "'Type{}' object has no attribute 'highest_root'",
                    self.series.letter()
                ),
            );
        }
        self.basic_root(0, self.n)
    }

    /// `roots()`: the number of roots.
    pub fn roots(&self) -> i64 {
        let n = self.n;
        match (self.series, n) {
            (Series::A, _) => n * (n + 1),
            (Series::B | Series::C, _) => 2 * n * n,
            (Series::D, _) => 2 * n * (n - 1),
            (Series::E, 6) => 72,
            (Series::E, 7) => 126,
            (Series::E, _) => 240,
            (Series::F, _) => 48,
            (Series::G, _) => 12,
        }
    }

    /// `basis()`.
    pub fn basis(&self) -> Count {
        let n = self.n;
        Count::Int(match (self.series, n) {
            (Series::A, _) => n * n - 1,
            (Series::B | Series::D, _) => return Count::Float((n * n - n) as f64 / 2.0),
            (Series::C, _) => n * (2 * n + 1),
            (Series::E, 6) => 78,
            (Series::E, 7) => 133,
            (Series::E, _) => 248,
            (Series::F, _) => 52,
            (Series::G, _) => 14,
        })
    }

    /// `lie_algebra()` of types A to D.
    pub fn lie_algebra(&self) -> String {
        let n = self.n;
        match self.series {
            Series::A => format!("su({})", n + 1),
            Series::B | Series::D => format!("so({})", 2 * n),
            Series::C => format!("sp({})", 2 * n),
            s => raise(
                ErrorKind::AttributeError,
                format!("'Type{}' object has no attribute 'lie_algebra'", s.letter()),
            ),
        }
    }

    /// `cartan_matrix()`, by rows.
    pub fn cartan_matrix(&self) -> Vec<Vec<i64>> {
        let n = self.n as usize;
        match self.series {
            Series::F => {
                return vec![
                    vec![2, -1, 0, 0],
                    vec![-1, 2, -2, 0],
                    vec![0, -1, 2, -1],
                    vec![0, 0, -1, 2],
                ];
            }
            Series::G => return vec![vec![2, -1], vec![-3, 2]],
            _ => {}
        }
        if n == 1 {
            // m[0,1] of A_1
            raise(ErrorKind::IndexError, "Index out of range: a[0,1]");
        }
        // m = 2 * eye(n)
        let mut m: Vec<Vec<i64>> = (0..n)
            .map(|i| (0..n).map(|j| if i == j { 2 } else { 0 }).collect())
            .collect();
        let inner = match self.series {
            Series::A | Series::B | Series::C => 1..n - 1,
            Series::D => 1..n - 2,
            _ => 3..n - 1,
        };
        for i in inner {
            m[i][i + 1] = -1;
            m[i][i - 1] = -1;
        }
        match self.series {
            Series::D => {
                m[n - 2][n - 3] = -1;
                m[n - 3][n - 1] = -1;
                m[n - 1][n - 3] = -1;
                m[0][1] = -1;
            }
            Series::E => {
                (m[0][2], m[2][0]) = (-1, -1);
                (m[1][3], m[3][1]) = (-1, -1);
                m[2][3] = -1;
                m[n - 1][n - 2] = -1;
            }
            _ => {
                m[0][1] = -1;
                if self.series == Series::B {
                    m[n - 2][n - 1] = -2;
                }
                m[n - 1][n - 2] = if self.series == Series::C { -2 } else { -1 };
            }
        }
        m
    }

    /// `dynkin_diagram()`.
    pub fn dynkin_diagram(&self) -> String {
        let n = self.n;
        match self.series {
            Series::A => format!("{}\n{}", nodes(n), labels(1, n + 1)),
            Series::B => format!("{}=>=0\n{}", nodes(n - 1), labels(1, n + 1)),
            Series::C => format!("{}=<=0\n{}", nodes(n - 1), labels(1, n + 1)),
            Series::D => {
                let pad = " ".repeat(4 * (n as usize - 3));
                format!(
                    "{pad}{}\n{pad}0\n{pad}|\n{pad}|\n{}\n{}   {n}",
                    n - 1,
                    nodes(n - 1),
                    labels(1, n - 1)
                )
            }
            Series::E => {
                let pad = " ".repeat(8);
                format!(
                    "{pad}2\n{pad}0\n{pad}|\n{pad}|\n{}\n1   {}",
                    nodes(n - 1),
                    labels(3, n + 1)
                )
            }
            Series::F => format!("0---0=>=0---0\n{}", labels(1, 5)),
            Series::G => "0≡<≡0\n1   2".to_string(),
        }
    }
}
