//! Fast functions of numbers made from expressions.

use std::cell::RefCell;
use std::collections::HashMap;

use rsympy_core::Expr;
use rsympy_core::error::ErrorKind;
use rsympy_core::parsing::{Obj, dispatch};
use rsympy_scipy::special as sp;

use crate::error::{Error, Result};
use crate::worker::run;

/// Where a step finds a value: the number of the step that made it.
type At = u32;

/// One step; its value is kept under its number.
#[derive(Clone, Copy, Debug)]
enum Step {
    Number(f64),
    Input(u32),
    Add(At, At),
    Sub(At, At),
    Mul(At, At),
    Div(At, At),
    /// A whole power.
    Whole(At, i32),
    Pow(At, At),
    One(fn(f64) -> f64, At),
    Two(fn(f64, f64) -> f64, At, At),
    /// The second if the first is not 0, else the third.
    Choose(At, At, At),
}

/// Expressions as a function from numbers to numbers: what [`lambdify`] gives.
/// It can be cloned and used in several threads at once.
#[derive(Clone, Debug)]
pub struct Lambdified {
    steps: Vec<Step>,
    outputs: Vec<At>,
    inputs: usize,
}

/// `lambdify(inputs, outputs)`: the expressions as one fast function of `f64`s,
/// for integrating differential equations, fitting, plots, simulations.
///
/// It works with doubles as NumPy does: what has no real value is `NaN`, `1/0`
/// is infinite. What the expressions have in common is calculated once. Every
/// branch of a `Piecewise` is calculated, and one that fits none is `NaN`.
/// One step takes about a nanosecond; [`to_f64`](crate::to_f64) after
/// [`subs`](crate::subs) takes ten thousand times as long.
///
/// An input is a symbol, or a function or derivative such as `theta(t)`, which
/// then stands for one number. It is an error if the outputs contain another
/// symbol, `I`, or a function that is not there for doubles: integrals and sums
/// need [`doit`](crate::doit) first.
///
/// ```
/// use rsympy::{diff, lambdify, parse, symbols};
///
/// let [x, y] = symbols(["x", "y"]);
/// let f = parse("exp(-x**2)*sin(y)")?;
/// let slope = diff(&f, &x)?;
/// let both = lambdify([&x, &y], [&f, &slope])?;
/// let [value, slope] = both.eval(&[0.5, 1.0])[..] else { unreachable!() };
/// assert!((value - 0.655_338_4).abs() < 1e-6 && (slope + value).abs() < 1e-12);
/// # Ok::<(), rsympy::Error>(())
/// ```
pub fn lambdify<I, O>(
    inputs: impl IntoIterator<Item = I>,
    outputs: impl IntoIterator<Item = O>,
) -> Result<Lambdified>
where
    I: Into<Expr>,
    O: Into<Expr>,
{
    let inputs: Vec<Expr> = inputs.into_iter().map(Into::into).collect();
    let outputs: Vec<Expr> = outputs.into_iter().map(Into::into).collect();
    run(move || {
        let mut made = Maker {
            steps: vec![],
            known: HashMap::new(),
        };
        for (i, x) in inputs.iter().enumerate() {
            let at = made.push(Step::Input(i as u32))?;
            made.known.insert(x.clone(), at);
        }
        let outputs = outputs
            .iter()
            .map(|e| made.expr(e))
            .collect::<Result<_>>()?;
        Ok(Lambdified {
            steps: made.steps,
            outputs,
            inputs: inputs.len(),
        })
    })
}

thread_local! {
    /// The values of the steps, kept so that a call asks for no memory.
    static VALUES: RefCell<Vec<f64>> = const { RefCell::new(vec![]) };
}

impl Lambdified {
    /// How many numbers it takes.
    pub fn inputs(&self) -> usize {
        self.inputs
    }

    /// How many numbers it gives.
    pub fn outputs(&self) -> usize {
        self.outputs.len()
    }

    /// The values for these inputs, in the order of the expressions.
    ///
    /// # Panics
    ///
    /// If there are not as many numbers as inputs, as an index beyond the end
    /// of a slice does.
    pub fn eval(&self, x: &[f64]) -> Vec<f64> {
        let mut out = vec![0.0; self.outputs.len()];
        self.eval_into(x, &mut out);
        out
    }

    /// [`eval`](Self::eval) into a slice that is there, without asking for
    /// memory.
    ///
    /// # Panics
    ///
    /// If the slices are not as long as there are inputs and outputs.
    pub fn eval_into(&self, x: &[f64], out: &mut [f64]) {
        assert_eq!(x.len(), self.inputs, "numbers for the inputs");
        assert_eq!(out.len(), self.outputs.len(), "places for the outputs");
        VALUES.with_borrow_mut(|v| {
            v.clear();
            v.reserve(self.steps.len());
            for step in &self.steps {
                let at = |i: At| v[i as usize];
                let y = match *step {
                    Step::Number(y) => y,
                    Step::Input(i) => x[i as usize],
                    Step::Add(a, b) => at(a) + at(b),
                    Step::Sub(a, b) => at(a) - at(b),
                    Step::Mul(a, b) => at(a) * at(b),
                    Step::Div(a, b) => at(a) / at(b),
                    Step::Whole(a, n) => whole(at(a), n),
                    Step::Pow(a, b) => at(a).powf(at(b)),
                    Step::One(f, a) => f(at(a)),
                    Step::Two(f, a, b) => f(at(a), at(b)),
                    Step::Choose(c, a, b) => at(if at(c) != 0.0 { a } else { b }),
                };
                v.push(y);
            }
            for (y, i) in out.iter_mut().zip(&self.outputs) {
                *y = v[*i as usize];
            }
        });
    }
}

/// `x**n`; `powi` can be less exact on some machines for large `n`.
fn whole(x: f64, n: i32) -> f64 {
    match n {
        2 => x * x,
        3 => x * x * x,
        4 => (x * x) * (x * x),
        n => x.powf(f64::from(n)),
    }
}

struct Maker {
    steps: Vec<Step>,
    /// The parts that have a value already.
    known: HashMap<Expr, At>,
}

fn cannot<T>(e: &Expr, why: &str) -> Result<T> {
    Err(Error::Raised {
        kind: ErrorKind::ValueError,
        message: format!("{e} {why}"),
    })
}

impl Maker {
    fn push(&mut self, step: Step) -> Result<At> {
        self.steps.push(step);
        Ok(self.steps.len() as At - 1)
    }

    fn number(&mut self, x: f64) -> Result<At> {
        self.push(Step::Number(x))
    }

    fn one(&mut self, f: fn(f64) -> f64, a: At) -> Result<At> {
        self.push(Step::One(f, a))
    }

    fn expr(&mut self, e: &Expr) -> Result<At> {
        rsympy_core::check_stack();
        if let Some(at) = self.known.get(e) {
            return Ok(*at);
        }
        let at = if e.args().is_empty() || self.constant(e) {
            self.leaf(e)?
        } else {
            self.compound(e)?
        };
        self.known.insert(e.clone(), at);
        Ok(at)
    }

    /// Whether no input and no symbol is in it.
    fn constant(&self, e: &Expr) -> bool {
        e.is_number() && !e.preorder().iter().any(|part| self.known_input(part))
    }

    fn known_input(&self, e: &Expr) -> bool {
        let at = self.known.get(e);
        at.is_some_and(|at| matches!(self.steps[*at as usize], Step::Input(_)))
    }

    /// A symbol that is no input, or a number.
    fn leaf(&mut self, e: &Expr) -> Result<At> {
        match e.class_name() {
            "BooleanTrue" => return self.number(1.0),
            "BooleanFalse" => return self.number(0.0),
            "Infinity" => return self.number(f64::INFINITY),
            "NegativeInfinity" => return self.number(f64::NEG_INFINITY),
            "NaN" | "ComplexInfinity" => return self.number(f64::NAN),
            _ if e.is_symbol() => {
                return Err(Error::Raised {
                    kind: ErrorKind::NameError,
                    message: format!("name '{e}' is not defined"),
                });
            }
            _ => {}
        }
        let float = dispatch::object("builtins.float", true);
        match dispatch::call(&float, vec![Obj::Expr(e.clone())], vec![]) {
            Obj::Float(x) => self.number(x),
            _ => cannot(e, "is no real number"),
        }
    }

    fn compound(&mut self, e: &Expr) -> Result<At> {
        let args = e.args();
        let name = e.class_name();
        match name {
            "Add" => return self.sum(args),
            "Mul" => return self.product(args),
            "Pow" => return self.power(&args[0], &args[1]),
            "Piecewise" => {
                let mut at = self.number(f64::NAN)?;
                for pair in args.iter().rev() {
                    let (value, holds) = (self.expr(pair.arg(0))?, self.expr(pair.arg(1))?);
                    at = self.push(Step::Choose(holds, value, at))?;
                }
                return Ok(at);
            }
            "ITE" => {
                let [c, a, b] = [&args[0], &args[1], &args[2]].map(|a| self.expr(a));
                return self.push(Step::Choose(c?, a?, b?));
            }
            _ => {}
        }
        // (a function of the program's own, `f(x)`, can have any name)
        if e.undef_data().is_some() {
            return cannot(e, "is not among the inputs");
        }
        let joined: Option<fn(f64, f64) -> f64> = match name {
            "Max" => Some(|a, b| if a >= b || a.is_nan() { a } else { b }),
            "Min" => Some(|a, b| if a <= b || a.is_nan() { a } else { b }),
            "And" => Some(|a, b| truth(a != 0.0 && b != 0.0)),
            "Or" => Some(|a, b| truth(a != 0.0 || b != 0.0)),
            "Xor" => Some(|a, b| truth((a != 0.0) != (b != 0.0))),
            _ => None,
        };
        if matches!(
            name,
            "Integral" | "Sum" | "Product" | "Limit" | "Derivative"
        ) {
            return cannot(e, "has to be worked out first (doit), or be an input");
        }
        if joined.is_none() && one(name).is_none() && two(name).is_none() {
            return Err(Error::NotPorted(format!("lambdify: {name} of doubles")));
        }
        let mut at = Vec::with_capacity(args.len());
        for a in args {
            at.push(self.expr(a)?);
        }
        if let Some(f) = joined {
            let mut all = at.into_iter();
            let mut last = all.next().expect("a function of no arguments is a number");
            for a in all {
                last = self.push(Step::Two(f, last, a))?;
            }
            return Ok(last);
        }
        let found = match at[..] {
            [a] => one(name).map(|f| Step::One(f, a)),
            [a, b] => two(name).map(|f| Step::Two(f, a, b)),
            _ => None,
        };
        match found {
            Some(step) => self.push(step),
            None => Err(Error::NotPorted(format!("lambdify: {name} of doubles"))),
        }
    }

    fn sum(&mut self, args: &[Expr]) -> Result<At> {
        // (one that is added comes first: no step to change a sign)
        let minus =
            |e: &Expr| e.is_Mul() && e.arg(0).is_Number() && e.arg(0).to_string().starts_with('-');
        let first = args.iter().position(|a| !minus(a)).unwrap_or(0);
        let mut at = self.expr(&args[first])?;
        for (i, a) in args.iter().enumerate() {
            if i == first {
                continue;
            }
            at = if minus(a) && !self.known.contains_key(a) {
                let size = -a;
                let b = self.expr(&size)?;
                self.push(Step::Sub(at, b))?
            } else {
                let b = self.expr(a)?;
                self.push(Step::Add(at, b))?
            };
        }
        Ok(at)
    }

    fn product(&mut self, args: &[Expr]) -> Result<At> {
        let mut parts = [None, None];
        for a in args {
            let below = a.is_Pow() && !self.known.contains_key(a) && {
                let n = a.arg(1);
                n.is_Rational() && n.to_string().starts_with('-')
            };
            let b = if below {
                self.power(a.arg(0), &-a.arg(1))?
            } else {
                self.expr(a)?
            };
            let part = &mut parts[usize::from(below)];
            *part = Some(match *part {
                None => b,
                Some(before) => self.push(Step::Mul(before, b))?,
            });
        }
        match parts {
            [Some(above), None] => Ok(above),
            [above, Some(below)] => {
                let above = match above {
                    Some(above) => above,
                    None => self.number(1.0)?,
                };
                self.push(Step::Div(above, below))
            }
            [None, None] => self.number(1.0),
        }
    }

    /// `base**exp`, also where that is no part of the expression itself.
    fn power(&mut self, base: &Expr, exp: &Expr) -> Result<At> {
        let whole = |e: &Expr| e.as_int().and_then(|n| n.as_i64());
        let b = self.expr(base)?;
        if let Some(n) = whole(exp) {
            return match n {
                1 => Ok(b),
                n if (2..=1 << 20).contains(&n) => self.push(Step::Whole(b, n as i32)),
                n if (-1 << 20..0).contains(&n) => {
                    let one = self.number(1.0)?;
                    let below = self.power(base, &-exp)?;
                    self.push(Step::Div(one, below))
                }
                n => {
                    let n = self.number(n as f64)?;
                    self.push(Step::Pow(b, n))
                }
            };
        }
        if exp.is_Rational() && exp.q().as_i64() == Some(2) {
            match exp.p().as_i64() {
                Some(1) => return self.one(f64::sqrt, b),
                Some(-1) => return self.one(|x| 1.0 / x.sqrt(), b),
                _ => {}
            }
        }
        let n = self.expr(exp)?;
        self.push(Step::Pow(b, n))
    }
}

fn truth(b: bool) -> f64 {
    f64::from(u8::from(b))
}

/// The function of one double for a class of SymPy.
fn one(name: &str) -> Option<fn(f64) -> f64> {
    Some(match name {
        "exp" => f64::exp,
        "log" => f64::ln,
        "sin" => f64::sin,
        "cos" => f64::cos,
        "tan" => f64::tan,
        "cot" => |x| 1.0 / x.tan(),
        "sec" => |x| 1.0 / x.cos(),
        "csc" => |x| 1.0 / x.sin(),
        "asin" => f64::asin,
        "acos" => f64::acos,
        "atan" => f64::atan,
        "acot" => |x| (1.0 / x).atan(),
        "asec" => |x| (1.0 / x).acos(),
        "acsc" => |x| (1.0 / x).asin(),
        "sinh" => f64::sinh,
        "cosh" => f64::cosh,
        "tanh" => f64::tanh,
        "coth" => |x| 1.0 / x.tanh(),
        "sech" => |x| 1.0 / x.cosh(),
        "csch" => |x| 1.0 / x.sinh(),
        "asinh" => rsympy_numpy::libm::asinh,
        "acosh" => rsympy_numpy::libm::acosh,
        "atanh" => rsympy_numpy::libm::atanh,
        "acoth" => |x| rsympy_numpy::libm::atanh(1.0 / x),
        "asech" => |x| rsympy_numpy::libm::acosh(1.0 / x),
        "acsch" => |x| rsympy_numpy::libm::asinh(1.0 / x),
        "sinc" => |x| if x == 0.0 { 1.0 } else { x.sin() / x },
        "Abs" => f64::abs,
        "re" | "conjugate" => |x| x,
        "im" => |x| x * 0.0,
        "sign" => |x| {
            if x == 0.0 || x.is_nan() {
                x
            } else {
                x.signum()
            }
        },
        "floor" => f64::floor,
        "ceiling" => f64::ceil,
        "frac" => |x| x - x.floor(),
        "Not" => |x| truth(x == 0.0),
        "gamma" => sp::gamma,
        "factorial" => |n| sp::gamma(n + 1.0),
        // (the logarithm of a negative number is not real)
        "loggamma" => |x| if x < 0.0 { f64::NAN } else { sp::gammaln(x) },
        "erf" => sp::erf,
        "erfc" => sp::erfc,
        "Ei" => sp::expi,
        "Si" => |x| sp::sici(x).0,
        "Ci" => |x| sp::sici(x).1,
        "fresnels" => |x| sp::fresnel(x).0,
        "fresnelc" => |x| sp::fresnel(x).1,
        "airyai" => |x| sp::airy(x).0,
        "airyaiprime" => |x| sp::airy(x).1,
        "airybi" => |x| sp::airy(x).2,
        "airybiprime" => |x| sp::airy(x).3,
        _ => return None,
    })
}

/// The function of two doubles for a class of SymPy.
fn two(name: &str) -> Option<fn(f64, f64) -> f64> {
    Some(match name {
        "atan2" => f64::atan2,
        // (the sign of Python's `%` is that of the second)
        "Mod" => |x, y| {
            let r = x % y;
            if r != 0.0 && (r < 0.0) != (y < 0.0) {
                r + y
            } else {
                r
            }
        },
        "Heaviside" => |x, at_0| {
            if x == 0.0 {
                at_0
            } else if x.is_nan() {
                x
            } else {
                truth(x > 0.0)
            }
        },
        "Equality" => |a, b| truth(a == b),
        "Unequality" => |a, b| truth(a != b),
        "StrictLessThan" => |a, b| truth(a < b),
        "LessThan" => |a, b| truth(a <= b),
        "StrictGreaterThan" => |a, b| truth(a > b),
        "GreaterThan" => |a, b| truth(a >= b),
        "besselj" => sp::jv,
        "bessely" => sp::yv,
        "besseli" => sp::iv,
        "besselk" => sp::kv,
        "beta" => sp::beta,
        "binomial" => sp::binom,
        "polygamma" => sp::polygamma,
        "lowergamma" => |a, x| sp::gammainc(a, x) * sp::gamma(a),
        "uppergamma" => |a, x| sp::gammaincc(a, x) * sp::gamma(a),
        _ => return None,
    })
}
