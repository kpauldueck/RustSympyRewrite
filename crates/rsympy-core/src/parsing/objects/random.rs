//! `_randrange(seed)` and `_randint(seed)` of `sympy.core.random`.

use rsympy_num::Int;

use crate::ctx::with_nt;

use super::super::eval::{index, type_name};
use super::super::pyobj::Obj;
use super::{items, value_error};

/// Where the numbers come from.
pub(super) enum Random {
    /// The generator that all of SymPy shares.
    Shared,
    /// The numbers of a list, the next one last.
    Listed(Vec<Int>),
}

impl Random {
    /// `None` goes on with the shared generator, and an int seeds it.
    pub(super) fn new(seed: Option<&Obj>) -> Random {
        match seed {
            None | Some(Obj::None) => Random::Shared,
            Some(Obj::Int(seed)) => {
                with_nt(|nt| {
                    nt.rng.seed(seed);
                    nt.seeded = true;
                });
                Random::Shared
            }
            Some(o @ (Obj::List(_) | Obj::Tuple(_))) => {
                let number = |o: &Obj| match index(o) {
                    Some(i) => i,
                    None => crate::error::not_ported(format!("a {} as a seed", type_name(o))),
                };
                Random::Listed(items(o).iter().rev().map(number).collect())
            }
            Some(_) => value_error("_randrange got an unexpected seed"),
        }
    }

    /// A number `x` with `a <= x <= b`.
    pub(super) fn randint(&mut self, a: &Int, b: &Int) -> Int {
        if a > b {
            value_error("_randint got empty range");
        }
        match self {
            Random::Shared => with_nt(|nt| nt.rng.randint(a, b)).expect("not empty"),
            Random::Listed(v) => loop {
                match v.pop() {
                    None => value_error("_randint sequence was too short"),
                    Some(x) if *a <= x && x <= *b => return x,
                    Some(_) => {}
                }
            },
        }
    }

    /// A number `x` with `a <= x < b`.
    pub(super) fn randrange(&mut self, a: &Int, b: &Int) -> Int {
        self.randint(a, &(b - 1))
    }

    /// [`Random::randrange`] from 0, for an index.
    pub(super) fn below(&mut self, n: usize) -> usize {
        self.randrange(&Int::ZERO, &Int::from(n as i64))
            .as_usize()
            .expect("an index")
    }
}
