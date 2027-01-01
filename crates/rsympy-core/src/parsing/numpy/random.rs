//! `numpy.random`: the hidden `RandomState` of the module's functions, and
//! generators as objects.

use std::any::Any;
use std::cell::RefCell;
use std::rc::Rc;

use rsympy_numpy::random::{Generator, parameters};
use rsympy_numpy::{self as np, NdArray};

use super::array::{asarray, sizes, to_obj};
use super::{functions, got};
use crate::error::{ErrorKind, not_ported, raise};
use crate::parsing::eval::{self, Args};
use crate::parsing::ext::PyObject;
use crate::parsing::pyobj::Obj;

thread_local! {
    static HIDDEN: RefCell<Option<Generator>> = const { RefCell::new(None) };
}

pub(super) fn forget() {
    HIDDEN.set(None);
}

struct Random(RefCell<Generator>);

fn seeded(seed: Option<Obj>, legacy: bool) -> Generator {
    let seed = match &seed {
        None | Some(Obj::None) => None,
        Some(o) => match eval::index(o).or_else(|| functions::integer(o)) {
            Some(n) if n.is_negative() => raise(
                ErrorKind::ValueError,
                if legacy {
                    "Seed must be between 0 and 2**32 - 1"
                } else {
                    "expected non-negative integer"
                },
            ),
            Some(n) => Some(n),
            None => not_ported("a numpy generator with this seed"),
        },
    };
    let number = seed.map(|n| {
        n.to_string()
            .parse::<u128>()
            .unwrap_or_else(|_| not_ported("a seed of more than 128 bits"))
    });
    if legacy {
        Generator::legacy(number.map(|n| {
            u32::try_from(n).unwrap_or_else(|_| {
                raise(
                    ErrorKind::ValueError,
                    "Seed must be between 0 and 2**32 - 1",
                )
            })
        }))
    } else {
        Generator::new(number)
    }
}

/// `numpy.random.name(*args)`.
pub(super) fn call(name: &str, mut args: Args) -> Obj {
    match name {
        "seed" => {
            let [seed] = args.bind(["seed"], 0);
            HIDDEN.set(Some(seeded(seed, true)));
            Obj::None
        }
        "default_rng" => match &args.pos[..] {
            [o @ Obj::Py(p)] if p.as_any().is::<Random>() => o.clone(),
            _ => {
                let [seed] = args.bind(["seed"], 0);
                Obj::Py(Rc::new(Random(RefCell::new(seeded(seed, false)))))
            }
        },
        "RandomState" => {
            let [seed] = args.bind(["seed"], 0);
            Obj::Py(Rc::new(Random(RefCell::new(seeded(seed, true)))))
        }
        name => HIDDEN.with_borrow_mut(|g| {
            draw(g.get_or_insert_with(|| Generator::legacy(None)), name, args)
        }),
    }
}

/// `generator.name(*args)`.
fn draw(g: &mut Generator, name: &str, mut args: Args) -> Obj {
    let size_of = |o: Option<Obj>| match o {
        None | Some(Obj::None) => None,
        Some(o) => Some(sizes(&o)),
    };
    let required = |o: Option<Obj>| o.expect("required");
    match name {
        "rand" | "randn" => {
            args.no_more_keywords();
            let shape: Vec<usize> = args.pos.iter().flat_map(sizes).collect();
            let of = if name == "rand" {
                "random"
            } else {
                "standard_normal"
            };
            to_obj(got(g.array(of, &[], Some(&shape))))
        }
        "randint" | "integers" => {
            args.take("dtype");
            let endpoint = args.take("endpoint").is_some_and(|e| e.truthy());
            let [low, high, size] = args.bind(["low", "high", "size"], 1);
            let whole = |o: &Obj| {
                functions::integer(o)
                    .and_then(|n| n.to_string().parse::<i128>().ok())
                    .unwrap_or_else(|| not_ported("random integers between these"))
            };
            let low = whole(&required(low));
            let (low, high) = match high {
                None | Some(Obj::None) => (0, low),
                Some(h) => (low, whole(&h)),
            };
            let size = size_of(size).unwrap_or_default();
            let r = got(g.integers(low, high, endpoint, &size));
            if g.is_legacy() && r.ndim() == 0 {
                // (RandomState gives Python's int)
                return super::array::flat(&r, true).remove(0);
            }
            to_obj(r)
        }
        "multinomial" => {
            let [n, pvals, size] = args.bind(["n", "pvals", "size"], 2);
            let n = functions::integer(&required(n)).and_then(|n| n.as_i64());
            let n = n.unwrap_or_else(|| not_ported("multinomial of this n"));
            let pvals = got(asarray(&required(pvals), None).to_floats());
            to_obj(got(g.multinomial(
                n,
                &pvals,
                &size_of(size).unwrap_or_default(),
            )))
        }
        "dirichlet" => {
            let [alpha, size] = args.bind(["alpha", "size"], 1);
            let alpha = got(asarray(&required(alpha), None).to_floats());
            to_obj(got(g.dirichlet(&alpha, &size_of(size).unwrap_or_default())))
        }
        "multivariate_normal" => {
            args.take("check_valid");
            args.take("tol");
            let [mean, cov, size] = args.bind(["mean", "cov", "size"], 2);
            let of = |o| asarray(&required(o), Some(np::FLOAT64));
            let (mean, cov) = (of(mean), of(cov));
            to_obj(got(g.multivariate_normal(
                &mean,
                &cov,
                &size_of(size).unwrap_or_default(),
            )))
        }
        name => {
            let name = if matches!(name, "random_sample" | "ranf" | "sample") {
                "random"
            } else {
                name
            };
            let Some(names) = parameters(name) else {
                not_ported(format!("numpy.random.{name}"));
            };
            let mut size = args.take("size");
            let mut values: Vec<NdArray<_>> = vec![];
            let mut given = std::mem::take(&mut args.pos).into_iter();
            for (parameter, default) in names {
                let o = given.next().or_else(|| args.take(parameter));
                values.push(match (o, default) {
                    (Some(o), _) => asarray(&o, None),
                    (None, Some(x)) => NdArray::scalar(np::FLOAT64, np::Scalar::Float(*x)),
                    (None, None) => raise(
                        ErrorKind::TypeError,
                        format!(
                            "{name}() takes at least {} positional argument",
                            names.len()
                        ),
                    ),
                });
            }
            size = size.or_else(|| given.next());
            args.no_more_keywords();
            let size = size_of(size);
            let r = got(g.array(name, &values, size.as_deref()));
            if r.ndim() == 0 && size.is_none() {
                // (one number of these is Python's own)
                return super::array::flat(&r, true).remove(0);
            }
            super::array::object(r)
        }
    }
}

impl PyObject for Random {
    fn class(&self) -> &'static str {
        if self.0.borrow().is_legacy() {
            "numpy.random.mtrand.RandomState"
        } else {
            "numpy.random._generator.Generator"
        }
    }

    fn as_any(&self) -> &dyn Any {
        self
    }

    fn text(&self) -> String {
        match self.0.borrow().is_legacy() {
            true => "RandomState(MT19937)".to_string(),
            false => "Generator(PCG64)".to_string(),
        }
    }

    fn repr(&self) -> Option<String> {
        Some(format!("{} at 0x7F0000000000", self.text()))
    }

    fn eq(&self, other: &Obj) -> bool {
        self.same(other) == Some(true)
    }

    fn same(&self, other: &Obj) -> Option<bool> {
        Some(match other {
            Obj::Py(p) => (p.as_any().downcast_ref()).is_some_and(|o| std::ptr::eq(self, o)),
            _ => false,
        })
    }

    fn truthy(&self) -> bool {
        true
    }

    fn method(&self, name: &str, args: Args) -> Obj {
        draw(&mut self.0.borrow_mut(), name, args)
    }
}
